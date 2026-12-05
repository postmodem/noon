//! Static schema-folding prover ($S_0 \to S_k \equiv S_{\text{program}}$),
//! SQL-lowerable `fill`/`using` checker & SQL emitter, and intermediate-schema
//! `backfill` verification & JS emission.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    self, BinaryOp, ColumnDecl, ColumnModifier, Expr, ExprKind, PatternKind, StorageTier, StrPart,
    TagTier, TypeExpr, UnaryOp,
};
use crate::diag::Diagnostic;
use crate::rir::{
    CanonicalColumn, CanonicalIndex, CanonicalSchema, CanonicalTable, CanonicalTableKind,
    hash_canonical_schema, is_reserved_table_name, sql_table_name,
};
use crate::source::Span;
use crate::sqlterm::q_ident;
use crate::tir::{
    ColumnInfo, ComponentInfo, ConstInfo, EntityInfo, EnumInfo, EnumVariantInfo, IndexInfo,
    ScopeInfo, TableRef, TagInfo, TirProgram, Ty,
};

use super::{
    CatalogSnapshot, ColCatalogSnapshot, CompiledMigration, CompiledStep, FillExpr,
    FkCatalogSnapshot, IndexCatalogSnapshot, MigrationDecl, MigrationFileEntry, MigrationStepKind,
    RiskClass, SqlParamKind, SqlStatementPlan, TableCatalogSnapshot, TrapGuardPlan,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableKind {
    Scope,
    Entity,
    Component,
    SyncedTag,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ColTy {
    Int,
    Float,
    Bool,
    String,
    Instant,
    OrderKey,
    Id(String),
    Scope(String),
    Entity(String),
    Enum(String),
    Option(Box<ColTy>),
}

impl ColTy {
    pub fn is_option(&self) -> bool {
        matches!(self, ColTy::Option(_))
    }

    pub fn unwrap_option(&self) -> (&ColTy, bool) {
        match self {
            ColTy::Option(inner) => (inner.as_ref(), true),
            other => (other, false),
        }
    }

    pub fn is_fk(&self) -> bool {
        matches!(
            self.unwrap_option().0,
            ColTy::Id(_) | ColTy::Scope(_) | ColTy::Entity(_)
        )
    }

    pub fn has_sqlite_check(&self) -> bool {
        matches!(
            self.unwrap_option().0,
            ColTy::Int | ColTy::Instant | ColTy::Bool | ColTy::Enum(_)
        )
    }

    pub fn sqlite_type(&self) -> &'static str {
        match self.unwrap_option().0 {
            ColTy::Int | ColTy::Instant | ColTy::Bool => "INTEGER",
            ColTy::Float => "REAL",
            ColTy::String
            | ColTy::OrderKey
            | ColTy::Id(_)
            | ColTy::Scope(_)
            | ColTy::Entity(_)
            | ColTy::Enum(_) => "TEXT",
            ColTy::Option(_) => "TEXT",
        }
    }

    pub fn display(&self) -> String {
        match self {
            ColTy::Int => "Int".into(),
            ColTy::Float => "Float".into(),
            ColTy::Bool => "Bool".into(),
            ColTy::String => "String".into(),
            ColTy::Instant => "Instant".into(),
            ColTy::OrderKey => "OrderKey".into(),
            ColTy::Id(t) => format!("Id<{t}>"),
            ColTy::Scope(s) => s.clone(),
            ColTy::Entity(e) => e.clone(),
            ColTy::Enum(e) => e.clone(),
            ColTy::Option(i) => format!("Option<{}>", i.display()),
        }
    }

    pub fn rename_table_ref(&mut self, old: &str, new: &str) {
        match self {
            ColTy::Id(t) | ColTy::Scope(t) | ColTy::Entity(t) if t == old => {
                *t = new.to_string();
            }
            ColTy::Option(inner) => inner.rename_table_ref(old, new),
            _ => {}
        }
    }

    pub fn references_table(&self, name: &str) -> bool {
        match self {
            ColTy::Id(t) | ColTy::Scope(t) | ColTy::Entity(t) => t == name,
            ColTy::Option(inner) => inner.references_table(name),
            _ => false,
        }
    }

    pub fn references_enum(&self, enum_name: &str) -> bool {
        match self {
            ColTy::Enum(e) => e == enum_name,
            ColTy::Option(inner) => inner.references_enum(enum_name),
            _ => false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ColSchema {
    pub name: String,
    pub ty: ColTy,
    pub modifier: ColumnModifier,
    pub default_expr: Option<Expr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdxSchema {
    pub name: String,
    pub unique: bool,
    pub columns: Vec<String>,
}

impl IdxSchema {
    pub fn resolved_sql_columns(&self, is_scoped: bool) -> Vec<String> {
        let mut cols = Vec::new();
        if is_scoped && !self.columns.iter().any(|c| c == "scope" || c == "_scope") {
            cols.push("_scope".to_string());
        }
        for c in &self.columns {
            if c == "scope" {
                cols.push("_scope".to_string());
            } else {
                cols.push(c.clone());
            }
        }
        cols
    }
}

#[derive(Clone, Debug)]
pub struct TableSchema {
    pub kind: TableKind,
    pub name: String,
    pub tier: StorageTier,
    pub parent: Option<String>,
    pub columns: Vec<ColSchema>,
    pub indexes: Vec<IdxSchema>,
}

impl TableSchema {
    pub fn is_scoped_entity(&self) -> bool {
        self.kind == TableKind::Entity && self.parent.is_some()
    }

    pub fn sql_name(&self) -> String {
        sql_table_name(&self.name)
    }

    pub fn pk_col_name(&self) -> &'static str {
        match self.kind {
            TableKind::Scope | TableKind::Entity => "id",
            TableKind::Component | TableKind::SyncedTag => "entity_id",
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SchemaState {
    pub enums: BTreeMap<String, Vec<String>>,
    pub tables: BTreeMap<String, TableSchema>,
    pub auth_user: Option<String>,
}

impl SchemaState {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn from_tir(tir: &TirProgram) -> Self {
        let mut state = SchemaState::empty();
        let mut used_enums: BTreeSet<String> = BTreeSet::new();

        let mut collect_col = |tname: &str, col: &ColumnInfo| -> ColSchema {
            let ty = col_ty_from_tir(tir, &col.ty, &mut used_enums);
            let default_expr = find_tir_col_default(tir, tname, &col.name);
            ColSchema {
                name: col.name.clone(),
                ty,
                modifier: col.modifier,
                default_expr,
            }
        };

        for s in &tir.scopes {
            let columns = s.columns.iter().map(|c| collect_col(&s.name, c)).collect();
            let indexes = s
                .indexes
                .iter()
                .map(|i| IdxSchema {
                    name: i.name.clone(),
                    unique: i.unique,
                    columns: i.columns.clone(),
                })
                .collect();
            state.tables.insert(
                s.name.clone(),
                TableSchema {
                    kind: TableKind::Scope,
                    name: s.name.clone(),
                    tier: StorageTier::Synced,
                    parent: None,
                    columns,
                    indexes,
                },
            );
        }

        for e in &tir.entities {
            let columns = e.columns.iter().map(|c| collect_col(&e.name, c)).collect();
            let indexes = e
                .indexes
                .iter()
                .map(|i| IdxSchema {
                    name: i.name.clone(),
                    unique: i.unique,
                    columns: i.columns.clone(),
                })
                .collect();
            let parent = e.scope.map(|sc| tir.scopes[sc].name.clone());
            state.tables.insert(
                e.name.clone(),
                TableSchema {
                    kind: TableKind::Entity,
                    name: e.name.clone(),
                    tier: e.tier,
                    parent,
                    columns,
                    indexes,
                },
            );
        }

        for c in &tir.components {
            let columns = c
                .columns
                .iter()
                .map(|col| collect_col(&c.name, col))
                .collect();
            let indexes = c
                .indexes
                .iter()
                .map(|i| IdxSchema {
                    name: i.name.clone(),
                    unique: i.unique,
                    columns: i.columns.clone(),
                })
                .collect();
            let parent = Some(tir.table_name(c.target).to_string());
            state.tables.insert(
                c.name.clone(),
                TableSchema {
                    kind: TableKind::Component,
                    name: c.name.clone(),
                    tier: c.tier,
                    parent,
                    columns,
                    indexes,
                },
            );
        }

        for t in &tir.tags {
            if t.tier != TagTier::Synced {
                continue;
            }
            state.tables.insert(
                t.name.clone(),
                TableSchema {
                    kind: TableKind::SyncedTag,
                    name: t.name.clone(),
                    tier: StorageTier::Synced,
                    parent: Some(tir.table_name(t.target).to_string()),
                    columns: Vec::new(),
                    indexes: Vec::new(),
                },
            );
        }

        for e in &tir.enums {
            if e.is_unit && used_enums.contains(&e.name) {
                let mut vars: Vec<String> = e.variants.iter().map(|v| v.name.clone()).collect();
                vars.sort();
                state.enums.insert(e.name.clone(), vars);
            }
        }

        state.auth_user = tir.auth_user.map(|i| tir.entities[i].name.clone());
        state
    }

    pub fn to_canonical_schema(&self) -> CanonicalSchema {
        let mut tables = Vec::new();
        for tbl in self.tables.values() {
            let kind = match (tbl.kind, tbl.parent.is_some()) {
                (TableKind::Scope, _) => CanonicalTableKind::Scope,
                (TableKind::Entity, false) => CanonicalTableKind::GlobalEntity,
                (TableKind::Entity, true) => CanonicalTableKind::ScopedEntity,
                (TableKind::Component, _) => CanonicalTableKind::Component,
                (TableKind::SyncedTag, _) => CanonicalTableKind::SyncedTag,
            };
            let is_scoped = tbl.is_scoped_entity();
            let columns = tbl
                .columns
                .iter()
                .map(|c| {
                    let (inner, optional) = c.ty.unwrap_option();
                    let ty_desc = match inner {
                        ColTy::Int => "Int".into(),
                        ColTy::Float => "Float".into(),
                        ColTy::Bool => "Bool".into(),
                        ColTy::String => "String".into(),
                        ColTy::Instant => "Instant".into(),
                        ColTy::OrderKey => "OrderKey".into(),
                        ColTy::Id(t) => format!("Id<{}>", sql_table_name(t)),
                        ColTy::Scope(s) => format!("Scope<{}>", sql_table_name(s)),
                        ColTy::Entity(e) => format!("Entity<{}>", sql_table_name(e)),
                        ColTy::Enum(en) => {
                            let mut vars = self.enums.get(en).cloned().unwrap_or_default();
                            vars.sort();
                            format!("Enum<{en}[{}]>", vars.join(","))
                        }
                        ColTy::Option(_) => "Option".into(),
                    };
                    CanonicalColumn {
                        name: c.name.clone(),
                        ty_desc,
                        optional,
                        modifier: c.modifier,
                    }
                })
                .collect();
            let indexes = tbl
                .indexes
                .iter()
                .map(|idx| CanonicalIndex {
                    name: idx.name.clone(),
                    unique: idx.unique,
                    sql_columns: idx.resolved_sql_columns(is_scoped),
                })
                .collect();
            tables.push(CanonicalTable {
                kind,
                name: tbl.name.clone(),
                sql_name: tbl.sql_name(),
                tier: tbl.tier,
                parent_sql_name: tbl.parent.as_deref().map(sql_table_name),
                columns,
                indexes,
            });
        }
        CanonicalSchema {
            tables,
            auth_sql_name: self.auth_user.as_deref().map(sql_table_name),
        }
    }

    pub fn schema_version(&self) -> String {
        hash_canonical_schema(&self.to_canonical_schema())
    }

    pub fn sql_column_def(&self, col: &ColSchema) -> String {
        let (inner, nullable) = col.ty.unwrap_option();
        let null_clause = if nullable { "" } else { " NOT NULL" };
        let qc = q_ident(&col.name);
        match inner {
            ColTy::Int | ColTy::Instant => format!(
                "{qc} INTEGER{null_clause} CHECK({qc} >= -9007199254740991 AND {qc} <= 9007199254740991)"
            ),
            ColTy::Float => format!("{qc} REAL{null_clause}"),
            ColTy::Bool => format!("{qc} INTEGER{null_clause} CHECK({qc} IN (0, 1))"),
            ColTy::String | ColTy::OrderKey => {
                format!("{qc} TEXT{null_clause}")
            }
            ColTy::Id(t) | ColTy::Scope(t) | ColTy::Entity(t) => {
                let target = sql_table_name(t);
                format!(
                    "{qc} TEXT{null_clause} REFERENCES {}(\"id\") ON DELETE CASCADE",
                    q_ident(&target)
                )
            }
            ColTy::Enum(en) => {
                let mut names = self.enums.get(en).cloned().unwrap_or_default();
                names.sort();
                let quoted: Vec<String> = names.iter().map(|n| format!("'{n}'")).collect();
                format!(
                    "{qc} TEXT{null_clause} CHECK({qc} IN ({}))",
                    quoted.join(", ")
                )
            }
            ColTy::Option(_) => format!("{qc} TEXT{null_clause}"),
        }
    }

    pub fn emit_create_table_sql(
        &self,
        tbl: &TableSchema,
        override_sql_name: Option<&str>,
        if_not_exists: bool,
    ) -> String {
        let sql_tbl = override_sql_name
            .map(|s| s.to_string())
            .unwrap_or_else(|| tbl.sql_name());
        let ine = if if_not_exists { "IF NOT EXISTS " } else { "" };
        let mut lines = Vec::new();
        match tbl.kind {
            TableKind::Scope => {
                lines.push("  \"id\" TEXT PRIMARY KEY".to_string());
            }
            TableKind::Entity => {
                lines.push("  \"id\" TEXT PRIMARY KEY".to_string());
                if let Some(sc) = &tbl.parent {
                    let sc_sql = sql_table_name(sc);
                    lines.push(format!(
                        "  \"_scope\" TEXT NOT NULL REFERENCES {}(\"id\") ON DELETE CASCADE",
                        q_ident(&sc_sql)
                    ));
                }
            }
            TableKind::Component | TableKind::SyncedTag => {
                let target_sql = sql_table_name(tbl.parent.as_deref().unwrap_or(""));
                lines.push(format!(
                    "  \"entity_id\" TEXT PRIMARY KEY REFERENCES {}(\"id\") ON DELETE CASCADE",
                    q_ident(&target_sql)
                ));
            }
        }
        for col in &tbl.columns {
            lines.push(format!("  {}", self.sql_column_def(col)));
        }
        format!(
            "CREATE TABLE {ine}{} (\n{}\n) STRICT;",
            q_ident(&sql_tbl),
            lines.join(",\n")
        )
    }

    pub fn emit_table_indexes_sql(&self, tbl: &TableSchema) -> Vec<String> {
        let sql_tbl = tbl.sql_name();
        let is_scoped = tbl.is_scoped_entity();
        let mut out = Vec::new();
        if is_scoped {
            out.push(format!(
                "CREATE INDEX IF NOT EXISTS {} ON {}(\"_scope\");",
                q_ident(&format!("idx_{sql_tbl}__scope")),
                q_ident(&sql_tbl)
            ));
        }
        for idx in &tbl.indexes {
            let unique = if idx.unique { "UNIQUE " } else { "" };
            let cols: Vec<String> = idx
                .resolved_sql_columns(is_scoped)
                .into_iter()
                .map(|c| q_ident(&c))
                .collect();
            out.push(format!(
                "CREATE {unique}INDEX IF NOT EXISTS {} ON {}({});",
                q_ident(&format!("idx_{sql_tbl}_{}", idx.name)),
                q_ident(&sql_tbl),
                cols.join(", ")
            ));
        }
        out
    }

    pub fn to_catalog_snapshot(&self) -> CatalogSnapshot {
        let mut tables = BTreeMap::new();
        for tbl in self.tables.values() {
            let sql_tbl = tbl.sql_name();
            let is_scoped = tbl.is_scoped_entity();
            let mut columns = BTreeMap::new();
            let mut fks = Vec::new();
            match tbl.kind {
                TableKind::Scope => {
                    columns.insert(
                        "id".into(),
                        ColCatalogSnapshot {
                            name: "id".into(),
                            sqlite_type: "TEXT".into(),
                            notnull: false,
                            pk: true,
                            enum_variants: None,
                            check_kind: None,
                        },
                    );
                }
                TableKind::Entity => {
                    columns.insert(
                        "id".into(),
                        ColCatalogSnapshot {
                            name: "id".into(),
                            sqlite_type: "TEXT".into(),
                            notnull: false,
                            pk: true,
                            enum_variants: None,
                            check_kind: None,
                        },
                    );
                    if let Some(sc) = &tbl.parent {
                        columns.insert(
                            "_scope".into(),
                            ColCatalogSnapshot {
                                name: "_scope".into(),
                                sqlite_type: "TEXT".into(),
                                notnull: true,
                                pk: false,
                                enum_variants: None,
                                check_kind: None,
                            },
                        );
                        fks.push(FkCatalogSnapshot {
                            from_col: "_scope".into(),
                            target_table: sql_table_name(sc),
                            to_col: "id".into(),
                            on_delete: "CASCADE".into(),
                        });
                    }
                }
                TableKind::Component | TableKind::SyncedTag => {
                    let target_sql = sql_table_name(tbl.parent.as_deref().unwrap_or(""));
                    columns.insert(
                        "entity_id".into(),
                        ColCatalogSnapshot {
                            name: "entity_id".into(),
                            sqlite_type: "TEXT".into(),
                            notnull: false,
                            pk: true,
                            enum_variants: None,
                            check_kind: None,
                        },
                    );
                    fks.push(FkCatalogSnapshot {
                        from_col: "entity_id".into(),
                        target_table: target_sql,
                        to_col: "id".into(),
                        on_delete: "CASCADE".into(),
                    });
                }
            }
            for col in &tbl.columns {
                let (inner, nullable) = col.ty.unwrap_option();
                let enum_variants = match inner {
                    ColTy::Enum(en) => {
                        let mut v = self.enums.get(en).cloned().unwrap_or_default();
                        v.sort();
                        Some(v)
                    }
                    _ => None,
                };
                let check_kind = match inner {
                    ColTy::Bool => Some("bool"),
                    ColTy::Int | ColTy::Instant => Some("safe_int"),
                    _ => None,
                };
                columns.insert(
                    col.name.clone(),
                    ColCatalogSnapshot {
                        name: col.name.clone(),
                        sqlite_type: col.ty.sqlite_type().into(),
                        notnull: !nullable,
                        pk: false,
                        enum_variants,
                        check_kind,
                    },
                );
                if let ColTy::Id(t) | ColTy::Scope(t) | ColTy::Entity(t) = inner {
                    fks.push(FkCatalogSnapshot {
                        from_col: col.name.clone(),
                        target_table: sql_table_name(t),
                        to_col: "id".into(),
                        on_delete: "CASCADE".into(),
                    });
                }
            }

            let mut indexes = BTreeMap::new();
            if is_scoped {
                let name = format!("idx_{sql_tbl}__scope");
                indexes.insert(
                    name.clone(),
                    IndexCatalogSnapshot {
                        name,
                        unique: false,
                        columns: vec!["_scope".into()],
                    },
                );
            }
            for idx in &tbl.indexes {
                let name = format!("idx_{sql_tbl}_{}", idx.name);
                indexes.insert(
                    name.clone(),
                    IndexCatalogSnapshot {
                        name,
                        unique: idx.unique,
                        columns: idx.resolved_sql_columns(is_scoped),
                    },
                );
            }
            fks.sort_by(|a, b| {
                a.from_col
                    .cmp(&b.from_col)
                    .then_with(|| a.target_table.cmp(&b.target_table))
            });
            tables.insert(
                sql_tbl.clone(),
                TableCatalogSnapshot {
                    name: sql_tbl,
                    columns,
                    indexes,
                    fks,
                },
            );
        }

        // System table `noon_clients` (always present).
        let mut nc_cols = BTreeMap::new();
        nc_cols.insert(
            "client_id".into(),
            ColCatalogSnapshot {
                name: "client_id".into(),
                sqlite_type: "TEXT".into(),
                notnull: false,
                pk: true,
                enum_variants: None,
                check_kind: None,
            },
        );
        nc_cols.insert(
            "last_mutation_id".into(),
            ColCatalogSnapshot {
                name: "last_mutation_id".into(),
                sqlite_type: "INTEGER".into(),
                notnull: true,
                pk: false,
                enum_variants: None,
                check_kind: None,
            },
        );
        nc_cols.insert(
            "last_response_json".into(),
            ColCatalogSnapshot {
                name: "last_response_json".into(),
                sqlite_type: "TEXT".into(),
                notnull: true,
                pk: false,
                enum_variants: None,
                check_kind: None,
            },
        );
        tables.insert(
            "noon_clients".into(),
            TableCatalogSnapshot {
                name: "noon_clients".into(),
                columns: nc_cols,
                indexes: BTreeMap::new(),
                fks: Vec::new(),
            },
        );

        // System table `noon_sessions` (present iff `auth` is active).
        if let Some(u_name) = &self.auth_user {
            let u_sql = sql_table_name(u_name);
            let mut ns_cols = BTreeMap::new();
            ns_cols.insert(
                "token_hash".into(),
                ColCatalogSnapshot {
                    name: "token_hash".into(),
                    sqlite_type: "TEXT".into(),
                    notnull: false,
                    pk: true,
                    enum_variants: None,
                    check_kind: None,
                },
            );
            ns_cols.insert(
                "user_id".into(),
                ColCatalogSnapshot {
                    name: "user_id".into(),
                    sqlite_type: "TEXT".into(),
                    notnull: true,
                    pk: false,
                    enum_variants: None,
                    check_kind: None,
                },
            );
            ns_cols.insert(
                "created_at".into(),
                ColCatalogSnapshot {
                    name: "created_at".into(),
                    sqlite_type: "INTEGER".into(),
                    notnull: true,
                    pk: false,
                    enum_variants: None,
                    check_kind: Some("safe_int"),
                },
            );
            ns_cols.insert(
                "expires_at".into(),
                ColCatalogSnapshot {
                    name: "expires_at".into(),
                    sqlite_type: "INTEGER".into(),
                    notnull: true,
                    pk: false,
                    enum_variants: None,
                    check_kind: Some("safe_int"),
                },
            );
            let mut ns_idxs = BTreeMap::new();
            ns_idxs.insert(
                "idx_noon_sessions_user_id".into(),
                IndexCatalogSnapshot {
                    name: "idx_noon_sessions_user_id".into(),
                    unique: false,
                    columns: vec!["user_id".into()],
                },
            );
            ns_idxs.insert(
                "idx_noon_sessions_expires_at".into(),
                IndexCatalogSnapshot {
                    name: "idx_noon_sessions_expires_at".into(),
                    unique: false,
                    columns: vec!["expires_at".into()],
                },
            );
            tables.insert(
                "noon_sessions".into(),
                TableCatalogSnapshot {
                    name: "noon_sessions".into(),
                    columns: ns_cols,
                    indexes: ns_idxs,
                    fks: vec![FkCatalogSnapshot {
                        from_col: "user_id".into(),
                        target_table: u_sql,
                        to_col: "id".into(),
                        on_delete: "CASCADE".into(),
                    }],
                },
            );
        }

        CatalogSnapshot { tables }
    }
}

fn col_ty_from_tir(tir: &TirProgram, ty: &Ty, used_enums: &mut BTreeSet<String>) -> ColTy {
    match ty {
        Ty::Int => ColTy::Int,
        Ty::Float => ColTy::Float,
        Ty::Bool => ColTy::Bool,
        Ty::String => ColTy::String,
        Ty::Instant => ColTy::Instant,
        Ty::OrderKey => ColTy::OrderKey,
        Ty::Id(tref) => ColTy::Id(tir.table_name(*tref).to_string()),
        Ty::Scope(i) => ColTy::Scope(tir.scopes[*i].name.clone()),
        Ty::Entity(i) => ColTy::Entity(tir.entities[*i].name.clone()),
        Ty::Enum(i) => {
            let name = tir.enums[*i].name.clone();
            used_enums.insert(name.clone());
            ColTy::Enum(name)
        }
        Ty::Option(inner) => ColTy::Option(Box::new(col_ty_from_tir(tir, inner, used_enums))),
        _ => ColTy::String,
    }
}

fn find_tir_col_default(tir: &TirProgram, table_name: &str, col_name: &str) -> Option<Expr> {
    for item in &tir.ast.items {
        let cols: &[ColumnDecl] = match &item.kind {
            ast::ItemKind::Scope(s) if s.name.name == table_name => &s.columns,
            ast::ItemKind::Entity(e) if e.name.name == table_name => &e.columns,
            ast::ItemKind::Component(c) if c.name.name == table_name => &c.columns,
            _ => continue,
        };
        if let Some(c) = cols.iter().find(|c| c.name.name == col_name) {
            return c.default.clone();
        }
    }
    None
}

/// Folds a sorted slice of parsed migrations from empty schema $S_0$ to final schema $S_k$.
pub fn fold_migrations(
    decls: &[(&MigrationFileEntry, MigrationDecl)],
    app_tir: &TirProgram,
) -> (Vec<CompiledMigration>, SchemaState, Vec<Diagnostic>) {
    let mut state = SchemaState::empty();
    let mut compiled = Vec::new();
    let mut errors = Vec::new();

    // Precompute schema-independent vs schema-dependent consts & pure defs from `app_tir`.
    let SchemaIndepPartition {
        indep_consts,
        indep_defs,
        schema_dep_names,
    } = partition_schema_independent(app_tir);

    for (entry, decl) in decls {
        let mut risk = RiskClass::Safe;
        let mut rebuild_tables = BTreeSet::new();
        let mut has_rebuild = false;
        let mut exposes_server_data = false;
        let mut uses_case_table = false;
        let mut steps_out: Vec<CompiledStep> = Vec::new();
        let mut backfill_despawn_spans: Vec<Span> = Vec::new();
        let mut backfill_pw_spans: Vec<Span> = Vec::new();
        let mut backfill_counter = 0usize;

        for step in &decl.steps {
            match &step.kind {
                MigrationStepKind::CreateEnum(ed) => {
                    if state.enums.contains_key(&ed.name.name)
                        || state.tables.contains_key(&ed.name.name)
                    {
                        errors.push(Diagnostic::new(
                            format!("duplicate schema type `{}`", ed.name.name),
                            ed.name.span,
                        ));
                        continue;
                    }
                    if ed.variants.is_empty() {
                        errors.push(Diagnostic::new(
                            format!("enum `{}` must have at least one variant", ed.name.name),
                            ed.name.span,
                        ));
                        continue;
                    }
                    let mut seen = HashSet::new();
                    let mut vars = Vec::new();
                    for v in &ed.variants {
                        if !seen.insert(v.name.name.clone()) {
                            errors.push(Diagnostic::new(
                                format!(
                                    "duplicate variant `{}` in enum `{}`",
                                    v.name.name, ed.name.name
                                ),
                                v.name.span,
                            ));
                        } else {
                            vars.push(v.name.name.clone());
                        }
                    }
                    vars.sort();
                    state.enums.insert(ed.name.name.clone(), vars);
                }
                MigrationStepKind::DropEnum(name) => {
                    risk = risk.max(RiskClass::Destructive);
                    if !state.enums.contains_key(&name.name) {
                        errors.push(Diagnostic::new(
                            format!("unknown enum `{}` in `drop_enum`", name.name),
                            name.span,
                        ));
                        continue;
                    }
                    let mut referencing = None;
                    for tbl in state.tables.values() {
                        for col in &tbl.columns {
                            if col.ty.references_enum(&name.name) {
                                referencing = Some((tbl.name.clone(), col.name.clone()));
                                break;
                            }
                        }
                        if referencing.is_some() {
                            break;
                        }
                    }
                    if let Some((tname, cname)) = referencing {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "cannot `drop_enum {}`: still referenced by `{tname}.{cname}`",
                                    name.name
                                ),
                                name.span,
                            )
                            .label("drop or alter all columns using this enum first"),
                        );
                        continue;
                    }
                    state.enums.remove(&name.name);
                }
                MigrationStepKind::AddEnumVariant { enum_name, variant } => {
                    let Some(vars) = state.enums.get_mut(&enum_name.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown enum `{}` in `add_enum_variant`", enum_name.name),
                            enum_name.span,
                        ));
                        continue;
                    };
                    if vars.iter().any(|v| v == &variant.name) {
                        errors.push(Diagnostic::new(
                            format!(
                                "variant `{}::{}` already exists",
                                enum_name.name, variant.name
                            ),
                            variant.span,
                        ));
                        continue;
                    }
                    vars.push(variant.name.clone());
                    vars.sort();
                    emit_enum_table_rebuilds(
                        &state,
                        &enum_name.name,
                        None,
                        &mut steps_out,
                        &mut rebuild_tables,
                        &mut has_rebuild,
                    );
                }
                MigrationStepKind::RenameEnumVariant {
                    enum_name,
                    old_variant,
                    new_variant,
                } => {
                    risk = risk.max(RiskClass::Risky);
                    let Some(vars) = state.enums.get_mut(&enum_name.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown enum `{}` in `rename_enum_variant`", enum_name.name),
                            enum_name.span,
                        ));
                        continue;
                    };
                    let Some(pos) = vars.iter().position(|v| v == &old_variant.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown variant `{}::{}`", enum_name.name, old_variant.name),
                            old_variant.span,
                        ));
                        continue;
                    };
                    if vars.iter().any(|v| v == &new_variant.name) {
                        errors.push(Diagnostic::new(
                            format!(
                                "variant `{}::{}` already exists",
                                enum_name.name, new_variant.name
                            ),
                            new_variant.span,
                        ));
                        continue;
                    }
                    vars[pos] = new_variant.name.clone();
                    vars.sort();
                    emit_enum_table_rebuilds(
                        &state,
                        &enum_name.name,
                        Some((&old_variant.name, &new_variant.name)),
                        &mut steps_out,
                        &mut rebuild_tables,
                        &mut has_rebuild,
                    );
                }
                MigrationStepKind::DropEnumVariant {
                    enum_name,
                    old_variant,
                    map_to,
                } => {
                    risk = risk.max(RiskClass::Destructive);
                    let Some(vars) = state.enums.get(&enum_name.name).cloned() else {
                        errors.push(Diagnostic::new(
                            format!("unknown enum `{}` in `drop_enum_variant`", enum_name.name),
                            enum_name.span,
                        ));
                        continue;
                    };
                    if !vars.iter().any(|v| v == &old_variant.name) {
                        errors.push(Diagnostic::new(
                            format!("unknown variant `{}::{}`", enum_name.name, old_variant.name),
                            old_variant.span,
                        ));
                        continue;
                    }
                    if vars.len() <= 1 {
                        errors.push(Diagnostic::new(
                            format!("cannot drop the last variant of enum `{}`", enum_name.name),
                            old_variant.span,
                        ));
                        continue;
                    }
                    let is_used = state.tables.values().any(|t| {
                        t.columns
                            .iter()
                            .any(|c| c.ty.references_enum(&enum_name.name))
                    });
                    let mapping = if let Some((target_enum, target_var)) = map_to {
                        if target_enum.name != enum_name.name {
                            errors.push(Diagnostic::new(
                                format!("`map_to` must reference enum `{}`", enum_name.name),
                                target_enum.span,
                            ));
                            continue;
                        }
                        if target_var.name == old_variant.name
                            || !vars.iter().any(|v| v == &target_var.name)
                        {
                            errors.push(Diagnostic::new(
                                format!(
                                    "`map_to {}::{}` must name a distinct remaining variant",
                                    enum_name.name, target_var.name
                                ),
                                target_var.span,
                            ));
                            continue;
                        }
                        Some((old_variant.name.as_str(), target_var.name.as_str()))
                    } else if is_used {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "`drop_enum_variant {}::{}` requires `map_to {}::<New>` because columns reference `{}`",
                                    enum_name.name, old_variant.name, enum_name.name, enum_name.name
                                ),
                                step.span,
                            )
                            .label("specify which remaining variant existing rows should map to"),
                        );
                        continue;
                    } else {
                        None
                    };
                    let remaining: Vec<String> = vars
                        .into_iter()
                        .filter(|v| v != &old_variant.name)
                        .collect();
                    state.enums.insert(enum_name.name.clone(), remaining);
                    emit_enum_table_rebuilds(
                        &state,
                        &enum_name.name,
                        mapping,
                        &mut steps_out,
                        &mut rebuild_tables,
                        &mut has_rebuild,
                    );
                }
                MigrationStepKind::CreateScope(sd) => {
                    if !check_new_table_name(&state, &sd.name, &mut errors) {
                        continue;
                    }
                    let cols = resolve_migration_columns(
                        &state,
                        &sd.name.name,
                        TableKind::Scope,
                        StorageTier::Synced,
                        &sd.columns,
                        app_tir,
                        &indep_consts,
                        &mut errors,
                    );
                    let idxs = resolve_migration_indexes(
                        &sd.name.name,
                        &sd.indexes,
                        &cols,
                        false,
                        &mut errors,
                    );
                    let tbl = TableSchema {
                        kind: TableKind::Scope,
                        name: sd.name.name.clone(),
                        tier: StorageTier::Synced,
                        parent: None,
                        columns: cols,
                        indexes: idxs,
                    };
                    let mut stmts = vec![plain_sql(state.emit_create_table_sql(&tbl, None, true))];
                    for idx_sql in state.emit_table_indexes_sql(&tbl) {
                        stmts.push(plain_sql(idx_sql));
                    }
                    state.tables.insert(tbl.name.clone(), tbl);
                    steps_out.push(CompiledStep::Sql(stmts));
                }
                MigrationStepKind::CreateEntity(ed) => {
                    if !check_new_table_name(&state, &ed.name, &mut errors) {
                        continue;
                    }
                    let parent = if let Some(sc) = &ed.scope {
                        if ed.tier == StorageTier::Server {
                            errors.push(Diagnostic::new(
                                format!(
                                    "`server entity {}` cannot be scoped `in {}`",
                                    ed.name.name, sc.name
                                ),
                                sc.span,
                            ));
                            continue;
                        }
                        match state.tables.get(&sc.name) {
                            Some(t) if t.kind == TableKind::Scope => Some(sc.name.clone()),
                            _ => {
                                errors.push(Diagnostic::new(
                                    format!(
                                        "unknown scope `{}` in `create synced entity`",
                                        sc.name
                                    ),
                                    sc.span,
                                ));
                                continue;
                            }
                        }
                    } else {
                        None
                    };
                    let cols = resolve_migration_columns(
                        &state,
                        &ed.name.name,
                        TableKind::Entity,
                        ed.tier,
                        &ed.columns,
                        app_tir,
                        &indep_consts,
                        &mut errors,
                    );
                    let idxs = resolve_migration_indexes(
                        &ed.name.name,
                        &ed.indexes,
                        &cols,
                        parent.is_some(),
                        &mut errors,
                    );
                    let tbl = TableSchema {
                        kind: TableKind::Entity,
                        name: ed.name.name.clone(),
                        tier: ed.tier,
                        parent,
                        columns: cols,
                        indexes: idxs,
                    };
                    let mut stmts = vec![plain_sql(state.emit_create_table_sql(&tbl, None, true))];
                    for idx_sql in state.emit_table_indexes_sql(&tbl) {
                        stmts.push(plain_sql(idx_sql));
                    }
                    state.tables.insert(tbl.name.clone(), tbl);
                    steps_out.push(CompiledStep::Sql(stmts));
                }
                MigrationStepKind::CreateComponent(cd) => {
                    if !check_new_table_name(&state, &cd.name, &mut errors) {
                        continue;
                    }
                    let Some(target_tbl) = state.tables.get(&cd.target.name) else {
                        let tier_kw = match cd.tier {
                            StorageTier::Synced => "synced",
                            StorageTier::Server => "server",
                        };
                        errors.push(Diagnostic::new(
                            format!(
                                "unknown target `{}` in `create {tier_kw} component`",
                                cd.target.name
                            ),
                            cd.target.span,
                        ));
                        continue;
                    };
                    if !matches!(target_tbl.kind, TableKind::Scope | TableKind::Entity) {
                        errors.push(Diagnostic::new(
                            format!(
                                "component `{}` target `{}` must be a `scope` or `entity`",
                                cd.name.name, cd.target.name
                            ),
                            cd.target.span,
                        ));
                        continue;
                    }
                    if cd.tier == StorageTier::Synced && target_tbl.tier == StorageTier::Server {
                        errors.push(Diagnostic::new(
                            format!(
                                "`synced component {}` cannot attach to `server entity {}`",
                                cd.name.name, cd.target.name
                            ),
                            cd.target.span,
                        ));
                        continue;
                    }
                    let cols = resolve_migration_columns(
                        &state,
                        &cd.name.name,
                        TableKind::Component,
                        cd.tier,
                        &cd.columns,
                        app_tir,
                        &indep_consts,
                        &mut errors,
                    );
                    let idxs = resolve_migration_indexes(
                        &cd.name.name,
                        &cd.indexes,
                        &cols,
                        false,
                        &mut errors,
                    );
                    let tbl = TableSchema {
                        kind: TableKind::Component,
                        name: cd.name.name.clone(),
                        tier: cd.tier,
                        parent: Some(cd.target.name.clone()),
                        columns: cols,
                        indexes: idxs,
                    };
                    let mut stmts = vec![plain_sql(state.emit_create_table_sql(&tbl, None, true))];
                    for idx_sql in state.emit_table_indexes_sql(&tbl) {
                        stmts.push(plain_sql(idx_sql));
                    }
                    state.tables.insert(tbl.name.clone(), tbl);
                    steps_out.push(CompiledStep::Sql(stmts));
                }
                MigrationStepKind::CreateTag(td) => {
                    if !check_new_table_name(&state, &td.name, &mut errors) {
                        continue;
                    }
                    let Some(target_tbl) = state.tables.get(&td.target.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown target `{}` in `create synced tag`", td.target.name),
                            td.target.span,
                        ));
                        continue;
                    };
                    if !matches!(target_tbl.kind, TableKind::Scope | TableKind::Entity) {
                        errors.push(Diagnostic::new(
                            format!(
                                "tag `{}` target `{}` must be a `scope` or `entity`",
                                td.name.name, td.target.name
                            ),
                            td.target.span,
                        ));
                        continue;
                    }
                    if target_tbl.tier == StorageTier::Server {
                        errors.push(Diagnostic::new(
                            format!(
                                "`synced tag {}` cannot attach to `server entity {}`",
                                td.name.name, td.target.name
                            ),
                            td.target.span,
                        ));
                        continue;
                    }
                    let tbl = TableSchema {
                        kind: TableKind::SyncedTag,
                        name: td.name.name.clone(),
                        tier: StorageTier::Synced,
                        parent: Some(td.target.name.clone()),
                        columns: Vec::new(),
                        indexes: Vec::new(),
                    };
                    let sql = state.emit_create_table_sql(&tbl, None, true);
                    state.tables.insert(tbl.name.clone(), tbl);
                    steps_out.push(CompiledStep::Sql(vec![plain_sql(sql)]));
                }
                MigrationStepKind::DropScope(name)
                | MigrationStepKind::DropEntity(name)
                | MigrationStepKind::DropComponent(name)
                | MigrationStepKind::DropTag(name) => {
                    risk = risk.max(RiskClass::Destructive);
                    let expected_kind = match &step.kind {
                        MigrationStepKind::DropScope(_) => TableKind::Scope,
                        MigrationStepKind::DropEntity(_) => TableKind::Entity,
                        MigrationStepKind::DropComponent(_) => TableKind::Component,
                        _ => TableKind::SyncedTag,
                    };
                    let Some(tbl) = state.tables.get(&name.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in drop step", name.name),
                            name.span,
                        ));
                        continue;
                    };
                    if tbl.kind != expected_kind {
                        errors.push(Diagnostic::new(
                            format!(
                                "`{}` is not the expected table kind for this drop operator",
                                name.name
                            ),
                            name.span,
                        ));
                        continue;
                    }
                    if state.auth_user.as_deref() == Some(name.name.as_str()) {
                        errors.push(
                            Diagnostic::new(
                                format!("cannot drop `auth` entity `{}`", name.name),
                                name.span,
                            )
                            .label("run `drop_auth` first"),
                        );
                        continue;
                    }
                    let mut dep: Option<String> = None;
                    for other in state.tables.values() {
                        if other.name == name.name {
                            continue;
                        }
                        if other.parent.as_deref() == Some(name.name.as_str())
                            || other
                                .columns
                                .iter()
                                .any(|c| c.ty.references_table(&name.name))
                        {
                            dep = Some(other.name.clone());
                            break;
                        }
                    }
                    if let Some(d) = dep {
                        errors.push(
                            Diagnostic::new(
                                format!("cannot drop `{}`: still referenced by `{d}`", name.name),
                                name.span,
                            )
                            .label("drop dependent tables or columns first"),
                        );
                        continue;
                    }
                    let sql_tbl = tbl.sql_name();
                    state.tables.remove(&name.name);
                    steps_out.push(CompiledStep::Sql(vec![plain_sql(format!(
                        "DROP TABLE {};",
                        q_ident(&sql_tbl)
                    ))]));
                }
                MigrationStepKind::RenameTable { old, new } => {
                    risk = risk.max(RiskClass::Risky);
                    let Some(mut tbl) = state.tables.remove(&old.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `rename_table`", old.name),
                            old.span,
                        ));
                        continue;
                    };
                    if old.name == new.name || !check_new_table_name(&state, new, &mut errors) {
                        state.tables.insert(old.name.clone(), tbl);
                        continue;
                    }
                    let old_sql = tbl.sql_name();
                    let new_sql = sql_table_name(&new.name);
                    let is_scoped = tbl.is_scoped_entity();
                    let old_indexes = tbl.indexes.clone();

                    tbl.name = new.name.clone();
                    state.tables.insert(new.name.clone(), tbl);
                    for other in state.tables.values_mut() {
                        if other.parent.as_deref() == Some(old.name.as_str()) {
                            other.parent = Some(new.name.clone());
                        }
                        for col in &mut other.columns {
                            col.ty.rename_table_ref(&old.name, &new.name);
                        }
                    }
                    if state.auth_user.as_deref() == Some(old.name.as_str()) {
                        state.auth_user = Some(new.name.clone());
                    }

                    let mut stmts = vec![plain_sql(format!(
                        "ALTER TABLE {} RENAME TO {};",
                        q_ident(&old_sql),
                        q_ident(&new_sql)
                    ))];
                    if is_scoped {
                        stmts.push(plain_sql(format!(
                            "DROP INDEX IF EXISTS {};",
                            q_ident(&format!("idx_{old_sql}__scope"))
                        )));
                        stmts.push(plain_sql(format!(
                            "CREATE INDEX IF NOT EXISTS {} ON {}(\"_scope\");",
                            q_ident(&format!("idx_{new_sql}__scope")),
                            q_ident(&new_sql)
                        )));
                    }
                    for idx in &old_indexes {
                        let unique = if idx.unique { "UNIQUE " } else { "" };
                        let cols: Vec<String> = idx
                            .resolved_sql_columns(is_scoped)
                            .into_iter()
                            .map(|c| q_ident(&c))
                            .collect();
                        stmts.push(plain_sql(format!(
                            "DROP INDEX IF EXISTS {};",
                            q_ident(&format!("idx_{old_sql}_{}", idx.name))
                        )));
                        stmts.push(plain_sql(format!(
                            "CREATE {unique}INDEX IF NOT EXISTS {} ON {}({});",
                            q_ident(&format!("idx_{new_sql}_{}", idx.name)),
                            q_ident(&new_sql),
                            cols.join(", ")
                        )));
                    }
                    steps_out.push(CompiledStep::Sql(stmts));
                }
                MigrationStepKind::ChangeTier { table, to } => {
                    risk = risk.max(RiskClass::Risky);
                    let Some(tbl) = state.tables.get(&table.name).cloned() else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `change_tier`", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    if !matches!(tbl.kind, TableKind::Entity | TableKind::Component) {
                        errors.push(Diagnostic::new(
                            format!(
                                "`change_tier` applies only to `entity` or `component`, not `{}`",
                                table.name
                            ),
                            table.span,
                        ));
                        continue;
                    }
                    if tbl.tier == StorageTier::Server && *to == StorageTier::Synced {
                        exposes_server_data = true;
                        if tbl.kind == TableKind::Component
                            && let Some(parent_name) = &tbl.parent
                            && let Some(parent_tbl) = state.tables.get(parent_name)
                            && parent_tbl.tier == StorageTier::Server
                        {
                            errors.push(Diagnostic::new(
                                format!(
                                    "cannot change `{}` to `synced` while target `{parent_name}` is `server`",
                                    table.name
                                ),
                                step.span,
                            ));
                            continue;
                        }
                    }
                    if *to == StorageTier::Server {
                        if state.auth_user.as_deref() == Some(table.name.as_str()) {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "cannot change `auth` entity `{}` to `server`",
                                        table.name
                                    ),
                                    step.span,
                                )
                                .label("run `drop_auth` first"),
                            );
                            continue;
                        }
                        if tbl.is_scoped_entity() {
                            errors.push(Diagnostic::new(
                                format!("cannot change scoped entity `{}` to `server`", table.name),
                                step.span,
                            ));
                            continue;
                        }
                        if state.tables.values().any(|other| {
                            matches!(other.kind, TableKind::Component | TableKind::SyncedTag)
                                && other.tier == StorageTier::Synced
                                && other.parent.as_deref() == Some(table.name.as_str())
                        }) {
                            errors.push(Diagnostic::new(
                                format!(
                                    "cannot change `{}` to `server`: targeted by a `synced` component or tag",
                                    table.name
                                ),
                                step.span,
                            ));
                            continue;
                        }
                        if tbl
                            .columns
                            .iter()
                            .any(|c| c.modifier != ColumnModifier::None)
                        {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "cannot change `{}` to `server` while columns have `server` or `stamped` modifiers",
                                        table.name
                                    ),
                                    step.span,
                                )
                                .label("clear column modifiers via `change_column_modifier` first"),
                            );
                            continue;
                        }
                    }
                    state.tables.get_mut(&table.name).unwrap().tier = *to;
                }
                MigrationStepKind::AddColumn { table, col, fill } => {
                    let Some(pre_tbl) = state.tables.get(&table.name).cloned() else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `add_column`", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    if pre_tbl.kind == TableKind::SyncedTag {
                        errors.push(Diagnostic::new(
                            format!("cannot add columns to `synced tag {}`", table.name),
                            step.span,
                        ));
                        continue;
                    }
                    if pre_tbl.columns.iter().any(|c| c.name == col.name.name) {
                        errors.push(Diagnostic::new(
                            format!(
                                "column `{}` already exists on `{}`",
                                col.name.name, table.name
                            ),
                            col.name.span,
                        ));
                        continue;
                    }
                    let Some(new_col) = resolve_single_column(
                        &state,
                        &pre_tbl.name,
                        pre_tbl.kind,
                        pre_tbl.tier,
                        col,
                        app_tir,
                        &indep_consts,
                        &mut errors,
                    ) else {
                        continue;
                    };

                    // Determine fill SQL and risk class.
                    let mut fill_guard = None;
                    let (fill_sql, fill_params, fill_display, is_row_lambda, is_none_fill) =
                        match fill {
                            Some(f) => {
                                let is_lam = matches!(f, FillExpr::RowLambda { .. });
                                let is_none = matches!(
                                    f,
                                    FillExpr::Pure(Expr {
                                        kind: ExprKind::TypeRef(t),
                                        ..
                                    }) if t == "None"
                                );
                                match lower_sql_fill(
                                    &state,
                                    &pre_tbl,
                                    &new_col.name,
                                    f,
                                    &new_col.ty,
                                    "fill",
                                    &indep_consts,
                                    &mut uses_case_table,
                                    &mut errors,
                                ) {
                                    Some((sql, guard)) => {
                                        fill_guard = guard;
                                        (sql.clone(), Vec::new(), sql, is_lam, is_none)
                                    }
                                    None => continue,
                                }
                            }
                            None => {
                                if new_col.ty.is_option() {
                                    ("NULL".into(), Vec::new(), "NULL".into(), false, true)
                                } else if new_col.modifier == ColumnModifier::Stamped {
                                    (
                                        "?".into(),
                                        vec![SqlParamKind::ClockNow],
                                        "? /* host.clock.now() */".into(),
                                        false,
                                        false,
                                    )
                                } else {
                                    errors.push(
                                        Diagnostic::new(
                                            format!(
                                                "`add_column {}.{}` requires an explicit `fill` value for non-`Option` column",
                                                table.name, col.name.name
                                            ),
                                            step.span,
                                        )
                                        .label("pass `fill <expr>` or `fill { r => <expr> }`"),
                                    );
                                    continue;
                                }
                            }
                        };

                    if is_row_lambda || new_col.ty.is_fk() {
                        risk = risk.max(RiskClass::Risky);
                    }

                    let needs_rebuild = !new_col.ty.is_option()
                        || new_col.modifier == ColumnModifier::Stamped
                        || new_col.ty.is_fk();
                    let col_def = state.sql_column_def(&new_col);
                    state
                        .tables
                        .get_mut(&table.name)
                        .unwrap()
                        .columns
                        .push(new_col.clone());

                    let sql_tbl = pre_tbl.sql_name();
                    if !needs_rebuild {
                        let mut stmts = vec![plain_sql(format!(
                            "ALTER TABLE {} ADD COLUMN {col_def};",
                            q_ident(&sql_tbl)
                        ))];
                        if !is_none_fill {
                            let qcol = q_ident(&new_col.name);
                            stmts.push(SqlStatementPlan {
                                sql: format!(
                                    "UPDATE {} SET {qcol} = {fill_sql};",
                                    q_ident(&sql_tbl)
                                ),
                                params: fill_params,
                                display_sql: format!(
                                    "UPDATE {} SET {qcol} = {fill_display};",
                                    q_ident(&sql_tbl)
                                ),
                                guard: fill_guard,
                            });
                        }
                        steps_out.push(CompiledStep::Sql(stmts));
                    } else {
                        let post_tbl = state.tables[&table.name].clone();
                        let mut col_exprs = BTreeMap::new();
                        col_exprs
                            .insert(new_col.name.clone(), (fill_sql, fill_params, fill_display));
                        steps_out.push(build_table_rebuild_step(
                            &state, &post_tbl, &col_exprs, fill_guard,
                        ));
                        rebuild_tables.insert(sql_tbl);
                        has_rebuild = true;
                    }
                }
                MigrationStepKind::DropColumn { table, col } => {
                    risk = risk.max(RiskClass::Destructive);
                    let Some(pre_tbl) = state.tables.get(&table.name).cloned() else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `drop_column`", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    if pre_tbl.kind == TableKind::SyncedTag
                        || matches!(col.name.as_str(), "id" | "_scope" | "scope" | "entity_id")
                    {
                        errors.push(Diagnostic::new(
                            format!(
                                "cannot drop reserved or tag column `{}.{}`",
                                table.name, col.name
                            ),
                            col.span,
                        ));
                        continue;
                    }
                    let Some(pos) = pre_tbl.columns.iter().position(|c| c.name == col.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown column `{}.{}`", table.name, col.name),
                            col.span,
                        ));
                        continue;
                    };
                    if let Some(idx) = pre_tbl
                        .indexes
                        .iter()
                        .find(|idx| idx.columns.iter().any(|c| c == &col.name))
                    {
                        let cols_display = idx.columns.join(", ");
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "cannot `drop_column {}.{}`: still referenced by index `[{cols_display}]`",
                                    table.name, col.name
                                ),
                                col.span,
                            )
                            .label(format!(
                                "run `drop_index {} [{cols_display}]` first",
                                table.name
                            )),
                        );
                        continue;
                    }
                    let dropped = pre_tbl.columns[pos].clone();
                    state
                        .tables
                        .get_mut(&table.name)
                        .unwrap()
                        .columns
                        .remove(pos);
                    let sql_tbl = pre_tbl.sql_name();
                    if dropped.ty.is_fk() || dropped.ty.has_sqlite_check() {
                        let post_tbl = state.tables[&table.name].clone();
                        steps_out.push(build_table_rebuild_step(
                            &state,
                            &post_tbl,
                            &BTreeMap::new(),
                            None,
                        ));
                        rebuild_tables.insert(sql_tbl);
                        has_rebuild = true;
                    } else {
                        steps_out.push(CompiledStep::Sql(vec![plain_sql(format!(
                            "ALTER TABLE {} DROP COLUMN {};",
                            q_ident(&sql_tbl),
                            q_ident(&col.name)
                        ))]));
                    }
                }
                MigrationStepKind::RenameColumn { table, old, new } => {
                    risk = risk.max(RiskClass::Risky);
                    let Some(tbl) = state.tables.get_mut(&table.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `rename_column`", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    if tbl.kind == TableKind::SyncedTag
                        || matches!(old.name.as_str(), "id" | "_scope" | "scope" | "entity_id")
                        || matches!(new.name.as_str(), "id" | "_scope" | "scope" | "entity_id")
                    {
                        errors.push(Diagnostic::new(
                            format!("cannot rename reserved column on `{}`", table.name),
                            step.span,
                        ));
                        continue;
                    }
                    if tbl.columns.iter().any(|c| c.name == new.name) {
                        errors.push(Diagnostic::new(
                            format!("column `{}.{}` already exists", table.name, new.name),
                            new.span,
                        ));
                        continue;
                    }
                    let Some(c) = tbl.columns.iter_mut().find(|c| c.name == old.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown column `{}.{}`", table.name, old.name),
                            old.span,
                        ));
                        continue;
                    };
                    c.name = new.name.clone();
                    let is_scoped = tbl.is_scoped_entity();
                    let sql_tbl = tbl.sql_name();
                    let mut stmts = vec![plain_sql(format!(
                        "ALTER TABLE {} RENAME COLUMN {} TO {};",
                        q_ident(&sql_tbl),
                        q_ident(&old.name),
                        q_ident(&new.name)
                    ))];
                    for idx in &mut tbl.indexes {
                        let mut touched = false;
                        for ic in &mut idx.columns {
                            if ic == &old.name {
                                *ic = new.name.clone();
                                touched = true;
                            }
                        }
                        if touched {
                            let old_idx_name = idx.name.clone();
                            idx.name = idx.columns.join("__");
                            let u_kw = if idx.unique { "UNIQUE " } else { "" };
                            let sql_cols: Vec<String> = idx
                                .resolved_sql_columns(is_scoped)
                                .into_iter()
                                .map(|col_name| q_ident(&col_name))
                                .collect();
                            stmts.push(plain_sql(format!(
                                "DROP INDEX IF EXISTS {};",
                                q_ident(&format!("idx_{sql_tbl}_{old_idx_name}"))
                            )));
                            stmts.push(plain_sql(format!(
                                "CREATE {u_kw}INDEX IF NOT EXISTS {} ON {}({});",
                                q_ident(&format!("idx_{sql_tbl}_{}", idx.name)),
                                q_ident(&sql_tbl),
                                sql_cols.join(", ")
                            )));
                        }
                    }
                    steps_out.push(CompiledStep::Sql(stmts));
                }
                MigrationStepKind::AlterColumn {
                    table,
                    col,
                    new_ty,
                    default,
                    using,
                } => {
                    let Some(pre_tbl) = state.tables.get(&table.name).cloned() else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `alter_column`", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    if pre_tbl.kind == TableKind::SyncedTag
                        || matches!(col.name.as_str(), "id" | "_scope" | "scope" | "entity_id")
                    {
                        errors.push(Diagnostic::new(
                            format!(
                                "cannot alter reserved or tag column `{}.{}`",
                                table.name, col.name
                            ),
                            col.span,
                        ));
                        continue;
                    }
                    let Some(pos) = pre_tbl.columns.iter().position(|c| c.name == col.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown column `{}.{}`", table.name, col.name),
                            col.span,
                        ));
                        continue;
                    };
                    let old_col = pre_tbl.columns[pos].clone();
                    let Some(resolved_new_ty) = resolve_migration_type(&state, new_ty, &mut errors)
                    else {
                        continue;
                    };
                    if resolved_new_ty == old_col.ty {
                        errors.push(Diagnostic::new(
                            format!(
                                "`alter_column {}.{}` specifies the same type `{}`",
                                table.name,
                                col.name,
                                old_col.ty.display()
                            ),
                            new_ty.span,
                        ));
                        continue;
                    }
                    if old_col.modifier == ColumnModifier::Stamped
                        && resolved_new_ty != ColTy::Instant
                    {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "cannot alter `stamped` column `{}.{}` to non-`Instant` type",
                                    table.name, col.name
                                ),
                                new_ty.span,
                            )
                            .label("remove `stamped` via `change_column_modifier` first"),
                        );
                        continue;
                    }
                    if old_col.modifier == ColumnModifier::Stamped && default.is_some() {
                        errors.push(Diagnostic::new(
                            format!(
                                "`stamped` column `{}.{}` cannot have a default",
                                table.name, col.name
                            ),
                            step.span,
                        ));
                        continue;
                    }

                    // Validate new `= default` if present.
                    if let Some(def_e) = default {
                        validate_migration_const_default(
                            &state,
                            def_e,
                            &resolved_new_ty,
                            app_tir,
                            &indep_consts,
                            &mut errors,
                        );
                    }

                    let is_widening =
                        matches!(&resolved_new_ty, ColTy::Option(inner) if **inner == old_col.ty);
                    if !is_widening {
                        risk = risk.max(RiskClass::Risky);
                    }
                    let (using_sql, using_guard) = match using {
                        Some(u) => match lower_sql_fill(
                            &state,
                            &pre_tbl,
                            &col.name,
                            u,
                            &resolved_new_ty,
                            "using",
                            &indep_consts,
                            &mut uses_case_table,
                            &mut errors,
                        ) {
                            Some(lowered) => lowered,
                            None => continue,
                        },
                        None => {
                            if is_widening {
                                (col.name.clone(), None)
                            } else {
                                errors.push(
                                    Diagnostic::new(
                                        format!(
                                            "`alter_column {}.{}` from `{}` to `{}` requires `using {{ r => ... }}`",
                                            table.name,
                                            col.name,
                                            old_col.ty.display(),
                                            resolved_new_ty.display()
                                        ),
                                        step.span,
                                    )
                                    .label("specify how existing rows convert to the new type"),
                                );
                                continue;
                            }
                        }
                    };

                    let tbl_mut = state.tables.get_mut(&table.name).unwrap();
                    tbl_mut.columns[pos].ty = resolved_new_ty;
                    tbl_mut.columns[pos].default_expr = default.clone();
                    let post_tbl = tbl_mut.clone();
                    let mut col_exprs = BTreeMap::new();
                    col_exprs.insert(col.name.clone(), (using_sql.clone(), Vec::new(), using_sql));
                    steps_out.push(build_table_rebuild_step(
                        &state,
                        &post_tbl,
                        &col_exprs,
                        using_guard,
                    ));
                    rebuild_tables.insert(post_tbl.sql_name());
                    has_rebuild = true;
                }
                MigrationStepKind::ChangeColumnModifier { table, col, to } => {
                    risk = risk.max(RiskClass::Risky);
                    let Some(tbl) = state.tables.get_mut(&table.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `change_column_modifier`", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    if tbl.kind == TableKind::SyncedTag || tbl.tier == StorageTier::Server {
                        errors.push(Diagnostic::new(
                            format!(
                                "cannot change column modifiers on `server` or `tag` table `{}`",
                                table.name
                            ),
                            step.span,
                        ));
                        continue;
                    }
                    let Some(c) = tbl.columns.iter_mut().find(|c| c.name == col.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown column `{}.{}`", table.name, col.name),
                            col.span,
                        ));
                        continue;
                    };
                    if *to == ColumnModifier::Stamped
                        && (c.ty != ColTy::Instant || c.default_expr.is_some())
                    {
                        errors.push(Diagnostic::new(
                            format!(
                                "`stamped` modifier on `{}.{}` requires non-`Option` `Instant` with no default",
                                table.name, col.name
                            ),
                            step.span,
                        ));
                        continue;
                    }
                    if c.modifier == ColumnModifier::Server && *to == ColumnModifier::None {
                        exposes_server_data = true;
                    }
                    c.modifier = *to;
                }
                MigrationStepKind::AddIndex {
                    table,
                    unique,
                    name,
                    columns,
                } => {
                    if *unique {
                        risk = risk.max(RiskClass::Risky);
                    }
                    let Some(tbl) = state.tables.get_mut(&table.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in index step", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    if tbl.kind == TableKind::SyncedTag {
                        errors.push(Diagnostic::new(
                            format!("cannot add index to `synced tag {}`", table.name),
                            step.span,
                        ));
                        continue;
                    }
                    let derived_name = ast::derive_index_name(columns);
                    let cols_display = columns
                        .iter()
                        .map(|c| c.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ");
                    if tbl.indexes.iter().any(|i| {
                        i.name == derived_name
                            || i.columns
                                .iter()
                                .map(String::as_str)
                                .eq(columns.iter().map(|c| c.name.as_str()))
                    }) {
                        errors.push(Diagnostic::new(
                            format!(
                                "index `[{cols_display}]` already exists on `{}`",
                                table.name
                            ),
                            name.span,
                        ));
                        continue;
                    }
                    let is_scoped = tbl.is_scoped_entity();
                    let mut ok = true;
                    let mut col_names = Vec::new();
                    if columns.is_empty() {
                        errors.push(Diagnostic::new(
                            format!("index on `{}` must list at least one column", table.name),
                            name.span,
                        ));
                        ok = false;
                    }
                    for c in columns {
                        let valid = c.name == "id"
                            || (is_scoped && (c.name == "scope" || c.name == "_scope"))
                            || tbl.columns.iter().any(|tc| tc.name == c.name);
                        if !valid {
                            errors.push(Diagnostic::new(
                                format!(
                                    "unknown column `{}` in index `[{cols_display}]` on `{}`",
                                    c.name, table.name
                                ),
                                c.span,
                            ));
                            ok = false;
                        } else {
                            col_names.push(c.name.clone());
                        }
                    }
                    if !ok {
                        continue;
                    }
                    let idx = IdxSchema {
                        name: derived_name,
                        unique: *unique,
                        columns: col_names,
                    };
                    let sql_tbl = tbl.sql_name();
                    let u_kw = if idx.unique { "UNIQUE " } else { "" };
                    let sql_cols: Vec<String> = idx
                        .resolved_sql_columns(is_scoped)
                        .into_iter()
                        .map(|c| q_ident(&c))
                        .collect();
                    let create_sql = format!(
                        "CREATE {u_kw}INDEX IF NOT EXISTS {} ON {}({});",
                        q_ident(&format!("idx_{sql_tbl}_{}", idx.name)),
                        q_ident(&sql_tbl),
                        sql_cols.join(", ")
                    );
                    tbl.indexes.push(idx);
                    steps_out.push(CompiledStep::Sql(vec![plain_sql(create_sql)]));
                }
                MigrationStepKind::DropIndex {
                    table,
                    name,
                    columns,
                } => {
                    let Some(tbl) = state.tables.get_mut(&table.name) else {
                        errors.push(Diagnostic::new(
                            format!("unknown table `{}` in `drop_index`", table.name),
                            table.span,
                        ));
                        continue;
                    };
                    let derived_name = ast::derive_index_name(columns);
                    let cols_display = columns
                        .iter()
                        .map(|c| c.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ");
                    let Some(pos) = tbl.indexes.iter().position(|i| {
                        i.columns
                            .iter()
                            .map(String::as_str)
                            .eq(columns.iter().map(|c| c.name.as_str()))
                            || i.name == derived_name
                    }) else {
                        errors.push(Diagnostic::new(
                            format!(
                                "unknown index `[{cols_display}]` on `{}` in `drop_index`",
                                table.name
                            ),
                            name.span,
                        ));
                        continue;
                    };
                    let sql_tbl = tbl.sql_name();
                    let removed = tbl.indexes.remove(pos);
                    steps_out.push(CompiledStep::Sql(vec![plain_sql(format!(
                        "DROP INDEX IF EXISTS {};",
                        q_ident(&format!("idx_{sql_tbl}_{}", removed.name))
                    ))]));
                }
                MigrationStepKind::SetAuth(ent) => {
                    if state.auth_user.is_some() {
                        errors.push(Diagnostic::new(
                            "`set_auth` failed: `auth` is already configured",
                            ent.span,
                        ));
                        continue;
                    }
                    match state.tables.get(&ent.name) {
                        Some(t)
                            if t.kind == TableKind::Entity
                                && t.tier == StorageTier::Synced
                                && t.parent.is_none() =>
                        {
                            let u_sql = t.sql_name();
                            state.auth_user = Some(ent.name.clone());
                            steps_out.push(CompiledStep::Sql(vec![
                                plain_sql(format!(
                                    "CREATE TABLE IF NOT EXISTS noon_sessions (\n  token_hash TEXT PRIMARY KEY,\n  user_id TEXT NOT NULL REFERENCES {}(\"id\") ON DELETE CASCADE,\n  created_at INTEGER NOT NULL CHECK (created_at BETWEEN -9007199254740991 AND 9007199254740991),\n  expires_at INTEGER NOT NULL CHECK (expires_at BETWEEN -9007199254740991 AND 9007199254740991)\n) STRICT;",
                                    q_ident(&u_sql)
                                )),
                                plain_sql("CREATE INDEX IF NOT EXISTS idx_noon_sessions_user_id ON noon_sessions (user_id);".into()),
                                plain_sql("CREATE INDEX IF NOT EXISTS idx_noon_sessions_expires_at ON noon_sessions (expires_at);".into()),
                            ]));
                        }
                        _ => {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "`set_auth {}` requires an existing global `synced entity`",
                                        ent.name
                                    ),
                                    ent.span,
                                )
                                .label("create the global `synced entity` before `set_auth`"),
                            );
                        }
                    }
                }
                MigrationStepKind::DropAuth => {
                    risk = risk.max(RiskClass::Destructive);
                    if state.auth_user.is_none() {
                        errors.push(Diagnostic::new(
                            "`drop_auth` failed: no `auth` entity is active",
                            step.span,
                        ));
                        continue;
                    }
                    state.auth_user = None;
                    steps_out.push(CompiledStep::Sql(vec![plain_sql(
                        "DROP TABLE IF EXISTS noon_sessions;".into(),
                    )]));
                }
                MigrationStepKind::Backfill { body } => {
                    risk = risk.max(RiskClass::Risky);
                    let mut synth_tir =
                        build_intermediate_tir(&state, app_tir, &indep_consts, &indep_defs);
                    let errors_before = errors.len();
                    let bf_res = crate::check::check_backfill_block(
                        &mut synth_tir,
                        body,
                        schema_dep_names.clone(),
                        &mut errors,
                    );
                    if bf_res.uses_despawn {
                        backfill_despawn_spans.push(step.span);
                    }
                    if bf_res.uses_password {
                        backfill_pw_spans.push(step.span);
                    }
                    backfill_counter += 1;
                    let fn_name = format!("__mig_{}_backfill_{}", entry.version, backfill_counter);
                    let js_code = if errors.len() > errors_before {
                        String::new()
                    } else {
                        crate::emit::emit_backfill_js(&synth_tir, body, &fn_name)
                    };
                    steps_out.push(CompiledStep::Backfill {
                        fn_name,
                        js_code,
                        uses_password: bf_res.uses_password,
                    });
                }
            }
        }

        // Enforce no `.despawn!()` inside `backfill` in a migration that rebuilds tables.
        if has_rebuild {
            for sp in backfill_despawn_spans {
                errors.push(
                    Diagnostic::new(
                        "cannot call `.despawn!()` inside `backfill` in a migration that rebuilds tables",
                        sp,
                    )
                    .label("move the `backfill` into a separate migration where `PRAGMA foreign_keys = ON`"),
                );
            }
        }

        // Enforce sole-step rule for `Password.hash`-calling `backfill`.
        let has_password_backfill = !backfill_pw_spans.is_empty();
        if has_password_backfill && decl.steps.len() > 1 {
            for sp in backfill_pw_spans {
                errors.push(
                    Diagnostic::new(
                        "`backfill` calling `Password.hash` must be the only step in its migration",
                        sp,
                    )
                    .label(
                        "split schema DDL and password-hashing backfill into sequential migrations",
                    ),
                );
            }
        }

        let target_schema_version = state.schema_version();
        let target_catalog = state.to_catalog_snapshot();
        compiled.push(CompiledMigration {
            version: entry.version.clone(),
            version_num: entry.version_num,
            name: entry.name.clone(),
            checksum: entry.checksum.clone(),
            target_schema_version,
            risk,
            step_count: decl.steps.len(),
            rebuild_tables,
            has_rebuild,
            has_password_backfill,
            exposes_server_data,
            uses_case_table,
            steps: steps_out,
            target_catalog,
        });
    }

    (compiled, state, errors)
}

fn plain_sql(sql: String) -> SqlStatementPlan {
    SqlStatementPlan {
        display_sql: sql.clone(),
        sql,
        params: Vec::new(),
        guard: None,
    }
}

fn emit_enum_table_rebuilds(
    state: &SchemaState,
    enum_name: &str,
    variant_map: Option<(&str, &str)>,
    steps_out: &mut Vec<CompiledStep>,
    rebuild_tables: &mut BTreeSet<String>,
    has_rebuild: &mut bool,
) {
    let mut affected: Vec<(String, &TableSchema)> = state
        .tables
        .values()
        .filter(|t| t.columns.iter().any(|c| c.ty.references_enum(enum_name)))
        .map(|t| (t.sql_name(), t))
        .collect();
    affected.sort_by(|a, b| a.0.cmp(&b.0));

    for (sql_tbl, tbl) in affected {
        let mut overrides = BTreeMap::new();
        if let Some((old_v, new_v)) = variant_map {
            for col in &tbl.columns {
                if col.ty.references_enum(enum_name) {
                    let expr = format!(
                        "CASE WHEN {} = '{}' THEN '{}' ELSE {} END",
                        col.name, old_v, new_v, col.name
                    );
                    overrides.insert(col.name.clone(), (expr.clone(), Vec::new(), expr));
                }
            }
        }
        steps_out.push(build_table_rebuild_step(state, tbl, &overrides, None));
        rebuild_tables.insert(sql_tbl);
        *has_rebuild = true;
    }
}

fn build_table_rebuild_step(
    state: &SchemaState,
    post_tbl: &TableSchema,
    col_expr_overrides: &BTreeMap<String, (String, Vec<SqlParamKind>, String)>,
    guard: Option<Box<TrapGuardPlan>>,
) -> CompiledStep {
    let sql_tbl = post_tbl.sql_name();
    let new_tbl = format!("__noon_new_{sql_tbl}");
    let create_new_sql = state.emit_create_table_sql(post_tbl, Some(&new_tbl), false);

    let mut target_cols = Vec::new();
    let mut select_exprs = Vec::new();
    let mut display_exprs = Vec::new();
    let mut params = Vec::new();

    match post_tbl.kind {
        TableKind::Scope => {
            target_cols.push(q_ident("id"));
            select_exprs.push(q_ident("id"));
            display_exprs.push(q_ident("id"));
        }
        TableKind::Entity => {
            target_cols.push(q_ident("id"));
            select_exprs.push(q_ident("id"));
            display_exprs.push(q_ident("id"));
            if post_tbl.parent.is_some() {
                target_cols.push(q_ident("_scope"));
                select_exprs.push(q_ident("_scope"));
                display_exprs.push(q_ident("_scope"));
            }
        }
        TableKind::Component | TableKind::SyncedTag => {
            target_cols.push(q_ident("entity_id"));
            select_exprs.push(q_ident("entity_id"));
            display_exprs.push(q_ident("entity_id"));
        }
    }

    for col in &post_tbl.columns {
        let qc = q_ident(&col.name);
        target_cols.push(qc.clone());
        if let Some((sql, ps, disp)) = col_expr_overrides.get(&col.name) {
            select_exprs.push(sql.clone());
            display_exprs.push(disp.clone());
            params.extend(ps.iter().cloned());
        } else {
            select_exprs.push(qc.clone());
            display_exprs.push(qc);
        }
    }

    let cols_joined = target_cols.join(", ");
    let q_new = q_ident(&new_tbl);
    let q_old = q_ident(&sql_tbl);
    let insert_sql = format!(
        "INSERT INTO {q_new} ({cols_joined}) SELECT {} FROM {q_old};",
        select_exprs.join(", ")
    );
    let insert_disp = format!(
        "INSERT INTO {q_new} ({cols_joined}) SELECT {} FROM {q_old};",
        display_exprs.join(", ")
    );

    CompiledStep::Rebuild {
        sql_table: sql_tbl.clone(),
        create_new_sql,
        insert_select: SqlStatementPlan {
            sql: insert_sql,
            params,
            display_sql: insert_disp,
            guard,
        },
        drop_old_sql: format!("DROP TABLE {q_old};"),
        rename_new_sql: format!("ALTER TABLE {q_new} RENAME TO {q_old};"),
        recreate_indexes_sql: state.emit_table_indexes_sql(post_tbl),
    }
}

fn check_new_table_name(
    state: &SchemaState,
    ident: &ast::Ident,
    errors: &mut Vec<Diagnostic>,
) -> bool {
    if is_reserved_table_name(&sql_table_name(&ident.name)) {
        errors.push(
            Diagnostic::new(
                format!("table name `{}` is reserved for system tables", ident.name),
                ident.span,
            )
            .label("names mapping to `noon*` or `sqlite*` are reserved"),
        );
        return false;
    }
    if state.tables.contains_key(&ident.name) || state.enums.contains_key(&ident.name) {
        errors.push(Diagnostic::new(
            format!("duplicate schema type `{}`", ident.name),
            ident.span,
        ));
        return false;
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn resolve_migration_columns(
    state: &SchemaState,
    table_name: &str,
    kind: TableKind,
    tier: StorageTier,
    decls: &[ColumnDecl],
    app_tir: &TirProgram,
    indep_consts: &HashMap<String, (ColTy, Expr)>,
    errors: &mut Vec<Diagnostic>,
) -> Vec<ColSchema> {
    let mut seen = HashSet::new();
    let mut cols = Vec::new();
    for c in decls {
        if !seen.insert(c.name.name.clone()) {
            errors.push(Diagnostic::new(
                format!("duplicate column `{}` on `{table_name}`", c.name.name),
                c.name.span,
            ));
            continue;
        }
        if let Some(col) = resolve_single_column(
            state,
            table_name,
            kind,
            tier,
            c,
            app_tir,
            indep_consts,
            errors,
        ) {
            cols.push(col);
        }
    }
    cols
}

#[allow(clippy::too_many_arguments)]
fn resolve_single_column(
    state: &SchemaState,
    table_name: &str,
    kind: TableKind,
    tier: StorageTier,
    decl: &ColumnDecl,
    app_tir: &TirProgram,
    indep_consts: &HashMap<String, (ColTy, Expr)>,
    errors: &mut Vec<Diagnostic>,
) -> Option<ColSchema> {
    let reserved = matches!(decl.name.name.as_str(), "id" | "scope" | "_scope")
        || (kind == TableKind::Component && decl.name.name == "entity_id");
    if reserved {
        errors.push(Diagnostic::new(
            format!(
                "column name `{}` is reserved on `{table_name}`",
                decl.name.name
            ),
            decl.name.span,
        ));
        return None;
    }
    if tier == StorageTier::Server && decl.modifier != ColumnModifier::None {
        errors.push(Diagnostic::new(
            format!(
                "`server` or `stamped` modifier on `{table_name}.{}` is not allowed on `server` tables",
                decl.name.name
            ),
            decl.span,
        ));
        return None;
    }
    let ty = resolve_migration_type(state, &decl.ty, errors)?;
    if decl.modifier == ColumnModifier::Stamped {
        if ty != ColTy::Instant {
            errors.push(Diagnostic::new(
                format!(
                    "`stamped` column `{table_name}.{}` must have type `Instant`",
                    decl.name.name
                ),
                decl.ty.span,
            ));
            return None;
        }
        if decl.default.is_some() {
            errors.push(Diagnostic::new(
                format!(
                    "`stamped` column `{table_name}.{}` cannot have a default",
                    decl.name.name
                ),
                decl.span,
            ));
            return None;
        }
    }
    if let Some(def_e) = &decl.default {
        validate_migration_const_default(state, def_e, &ty, app_tir, indep_consts, errors);
    }
    Some(ColSchema {
        name: decl.name.name.clone(),
        ty,
        modifier: decl.modifier,
        default_expr: decl.default.clone(),
    })
}

fn resolve_migration_type(
    state: &SchemaState,
    ty: &TypeExpr,
    errors: &mut Vec<Diagnostic>,
) -> Option<ColTy> {
    match &ty.kind {
        ast::TypeKind::Named(name) => match name.as_str() {
            "Int" => Some(ColTy::Int),
            "Float" => Some(ColTy::Float),
            "Bool" => Some(ColTy::Bool),
            "String" => Some(ColTy::String),
            "Instant" => Some(ColTy::Instant),
            "OrderKey" => Some(ColTy::OrderKey),
            other => {
                if state.enums.contains_key(other) {
                    return Some(ColTy::Enum(other.to_string()));
                }
                if let Some(tbl) = state.tables.get(other) {
                    match tbl.kind {
                        TableKind::Scope | TableKind::Entity => {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "bare table type `{other}` cannot be used as a column type"
                                    ),
                                    ty.span,
                                )
                                .label(format!("use `Id<{other}>` for a foreign-key column")),
                            );
                        }
                        _ => {
                            errors.push(Diagnostic::new(
                                format!("cannot use `{other}` as a column type"),
                                ty.span,
                            ));
                        }
                    }
                    return None;
                }
                errors.push(Diagnostic::new(
                    format!("unknown column type `{other}` in migration"),
                    ty.span,
                ));
                None
            }
        },
        ast::TypeKind::Generic { name, args } => match name.as_str() {
            "Option" if args.len() == 1 => {
                let inner = resolve_migration_type(state, &args[0], errors)?;
                if inner.is_option() {
                    errors.push(Diagnostic::new(
                        "nested `Option<Option<T>>` is not allowed in columns",
                        ty.span,
                    ));
                    return None;
                }
                Some(ColTy::Option(Box::new(inner)))
            }
            "Id" if args.len() == 1 => {
                if let ast::TypeKind::Named(tn) = &args[0].kind
                    && let Some(tbl) = state.tables.get(tn)
                {
                    if matches!(tbl.kind, TableKind::Scope | TableKind::Entity) {
                        return Some(ColTy::Id(tn.clone()));
                    }
                    errors.push(Diagnostic::new(
                        format!("`Id<{tn}>` requires a `scope` or `entity` table"),
                        args[0].span,
                    ));
                    return None;
                }
                errors.push(Diagnostic::new(
                    "unknown table in `Id<...>` column type",
                    args[0].span,
                ));
                None
            }
            other => {
                errors.push(Diagnostic::new(
                    format!("unsupported column type `{other}` in migration"),
                    ty.span,
                ));
                None
            }
        },
        _ => {
            errors.push(Diagnostic::new(
                "unsupported column type in migration",
                ty.span,
            ));
            None
        }
    }
}

fn resolve_migration_indexes(
    table_name: &str,
    decls: &[ast::IndexDecl],
    cols: &[ColSchema],
    is_scoped: bool,
    errors: &mut Vec<Diagnostic>,
) -> Vec<IdxSchema> {
    let mut seen_names = HashSet::new();
    let mut seen_cols: HashSet<Vec<String>> = HashSet::new();
    let mut out = Vec::new();
    for idx in decls {
        let derived_name = ast::derive_index_name(&idx.columns);
        let raw_cols: Vec<String> = idx.columns.iter().map(|c| c.name.clone()).collect();
        let cols_display = raw_cols.join(", ");
        if !seen_names.insert(derived_name.clone()) || !seen_cols.insert(raw_cols) {
            errors.push(Diagnostic::new(
                format!("duplicate index `[{cols_display}]` on `{table_name}`"),
                idx.name.span,
            ));
            continue;
        }
        let mut ok = true;
        let mut cnames = Vec::new();
        for c in &idx.columns {
            let valid = c.name == "id"
                || (is_scoped && (c.name == "scope" || c.name == "_scope"))
                || cols.iter().any(|tc| tc.name == c.name);
            if !valid {
                errors.push(Diagnostic::new(
                    format!(
                        "unknown column `{}` in index `[{cols_display}]` on `{table_name}`",
                        c.name
                    ),
                    c.span,
                ));
                ok = false;
            } else {
                cnames.push(c.name.clone());
            }
        }
        if ok {
            out.push(IdxSchema {
                name: derived_name,
                unique: idx.unique,
                columns: cnames,
            });
        }
    }
    out
}

fn validate_migration_const_default(
    state: &SchemaState,
    def_expr: &Expr,
    col_ty: &ColTy,
    app_tir: &TirProgram,
    indep_consts: &HashMap<String, (ColTy, Expr)>,
    errors: &mut Vec<Diagnostic>,
) {
    let mut synth = build_intermediate_tir(state, app_tir, indep_consts, &HashSet::new());
    let expected = col_ty_to_tir_ty(&synth, col_ty);
    let got = crate::check::check_const_expr_in_tir(&mut synth, def_expr, &expected, errors);
    if !got.is_error() && !expected.is_error() && got != expected {
        errors.push(Diagnostic::new(
            format!(
                "column default has type `{}`, expected `{}`",
                got.display(&synth),
                expected.display(&synth)
            ),
            def_expr.span,
        ));
    }
}

/// Trap conditions collected while lowering a `fill` or `using` expression, in Noon
/// evaluation order (operands left to right, inner before outer). Each condition is
/// conjoined with the branch conditions under which its operation is evaluated.
/// `uses_case_table` records whether the lowered SQL calls `noon_lower` or `noon_upper`.
#[derive(Default)]
struct TrapGuards {
    conds: Vec<(String, &'static str)>,
    path: Vec<String>,
    uses_case_table: bool,
}

impl TrapGuards {
    fn push(&mut self, cond: String, trap: &'static str) {
        if self.path.is_empty() {
            self.conds.push((cond, trap));
        } else {
            self.conds
                .push((format!("({} AND {cond})", self.path.join(" AND ")), trap));
        }
    }

    fn div_by_zero(&mut self, divisor: &str) {
        self.push(format!("({divisor} = 0)"), "DivByZero");
    }

    fn int_overflow(&mut self, x: &str) {
        self.push(
            format!("({x} > 9007199254740991 OR {x} < -9007199254740991)"),
            "IntOverflow",
        );
    }

    fn non_finite(&mut self, x: &str) {
        self.push(
            format!(
                "({x} IS NULL OR {x} > 1.7976931348623157e308 OR {x} < -1.7976931348623157e308)"
            ),
            "NonFiniteFloat",
        );
    }

    /// Builds the guard query over `tbl`, or `None` when the expression cannot trap.
    fn query(&self, tbl: &TableSchema) -> Option<String> {
        if self.conds.is_empty() {
            return None;
        }
        let id = q_ident(tbl.pk_col_name());
        let whens: Vec<String> = self
            .conds
            .iter()
            .map(|(c, trap)| format!("WHEN {c} THEN '{trap}'"))
            .collect();
        let any: Vec<&str> = self.conds.iter().map(|(c, _)| c.as_str()).collect();
        Some(format!(
            "SELECT t.{id}, CASE {} END AS trap FROM {} AS t WHERE {} ORDER BY t.{id} COLLATE BINARY ASC LIMIT 1;",
            whens.join(" "),
            q_ident(&tbl.sql_name()),
            any.join(" OR ")
        ))
    }
}

/// Lowers an inline `fill` or `using` expression to a dialect-free SQL expression (§2.3),
/// with the guard query that reproduces its traps over the existing rows of `pre_tbl`.
/// Sets `uses_case_table` when the SQL calls `noon_lower` or `noon_upper`.
#[allow(clippy::too_many_arguments)]
fn lower_sql_fill(
    state: &SchemaState,
    pre_tbl: &TableSchema,
    target_col: &str,
    fill: &FillExpr,
    expected_ty: &ColTy,
    clause: &'static str,
    indep_consts: &HashMap<String, (ColTy, Expr)>,
    uses_case_table: &mut bool,
    errors: &mut Vec<Diagnostic>,
) -> Option<(String, Option<Box<TrapGuardPlan>>)> {
    let (row_param, expr) = match fill {
        FillExpr::Pure(e) => (None, e),
        FillExpr::RowLambda { param, body, .. } => (Some(param.name.as_str()), body),
    };
    let mut env: HashMap<String, (ColTy, String)> = HashMap::new();
    let mut guards = TrapGuards::default();
    let (got_ty, sql) = lower_sql_expr(
        state,
        pre_tbl,
        row_param,
        expr,
        Some(expected_ty),
        clause,
        indep_consts,
        &mut env,
        &mut guards,
        errors,
    )?;
    if !sql_ty_compatible(&got_ty, expected_ty) {
        errors.push(Diagnostic::new(
            format!(
                "`{clause}` expression has type `{}`, expected `{}`",
                got_ty.display(),
                expected_ty.display()
            ),
            expr.span,
        ));
        return None;
    }
    *uses_case_table |= guards.uses_case_table;
    let guard = guards.query(pre_tbl).map(|sql| {
        Box::new(TrapGuardPlan {
            sql,
            clause,
            table: pre_tbl.name.clone(),
            column: target_col.to_string(),
        })
    });
    Some((sql, guard))
}

fn sql_ty_compatible(got: &ColTy, expected: &ColTy) -> bool {
    if got == expected {
        return true;
    }
    // `Id<T>` and `Scope(T)`/`Entity(T)` are FK-compatible in Noon.
    match (got, expected) {
        (ColTy::Id(a), ColTy::Scope(b) | ColTy::Entity(b))
        | (ColTy::Scope(a) | ColTy::Entity(a), ColTy::Id(b)) => a == b,
        (ColTy::Option(a), ColTy::Option(b)) => sql_ty_compatible(a, b),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_sql_expr(
    state: &SchemaState,
    pre_tbl: &TableSchema,
    row_param: Option<&str>,
    expr: &Expr,
    expected: Option<&ColTy>,
    clause: &str,
    indep_consts: &HashMap<String, (ColTy, Expr)>,
    env: &mut HashMap<String, (ColTy, String)>,
    g: &mut TrapGuards,
    errors: &mut Vec<Diagnostic>,
) -> Option<(ColTy, String)> {
    let cannot_lower = |errors: &mut Vec<Diagnostic>, span: Span| -> Option<(ColTy, String)> {
        errors.push(
            Diagnostic::new(format!("expression in `{clause}` cannot lower to SQL"), span)
                .label("add the column as `Option<T>`, populate it in a `backfill { ... }` block, then narrow with `alter_column`"),
        );
        None
    };

    match &expr.kind {
        ExprKind::Int(n) => Some((ColTy::Int, n.to_string())),
        ExprKind::Float(f) => Some((ColTy::Float, format!("{f:?}"))),
        ExprKind::Bool(b) => Some((ColTy::Bool, if *b { "1".into() } else { "0".into() })),
        ExprKind::Str(parts) => {
            if parts.is_empty() {
                return Some((ColTy::String, "''".into()));
            }
            let mut pieces = Vec::new();
            for p in parts {
                match p {
                    StrPart::Lit(s) => pieces.push(sql_quote_str(s)),
                    StrPart::Expr(e, interp_span) => {
                        let (ty, sub_sql) = lower_sql_expr(
                            state,
                            pre_tbl,
                            row_param,
                            e,
                            None,
                            clause,
                            indep_consts,
                            env,
                            g,
                            errors,
                        )?;
                        let piece = match ty {
                            ColTy::String | ColTy::OrderKey | ColTy::Id(_) | ColTy::Enum(_) => {
                                sub_sql
                            }
                            ColTy::Int | ColTy::Instant => format!("CAST({sub_sql} AS TEXT)"),
                            ColTy::Float => {
                                errors.push(
                                    Diagnostic::new(
                                        format!("expression in `{clause}` cannot lower to SQL"),
                                        *interp_span,
                                    )
                                    .label("`Float` text differs in SQL; compute it in a `backfill { ... }` block"),
                                );
                                return None;
                            }
                            ColTy::Bool => {
                                format!("(CASE WHEN {sub_sql} THEN 'true' ELSE 'false' END)")
                            }
                            _ => return cannot_lower(errors, e.span),
                        };
                        pieces.push(piece);
                    }
                }
            }
            if pieces.len() == 1 {
                Some((ColTy::String, pieces.pop().unwrap()))
            } else {
                Some((ColTy::String, format!("({})", pieces.join(" || "))))
            }
        }
        ExprKind::TypeRef(name) if name == "None" => match expected {
            Some(ColTy::Option(inner)) => Some((ColTy::Option(inner.clone()), "NULL".into())),
            _ => {
                errors.push(Diagnostic::new(
                    "cannot infer type of `None` in SQL expression",
                    expr.span,
                ));
                None
            }
        },
        ExprKind::Call {
            callee,
            args,
            empty_parens,
        } => {
            if let ExprKind::TypeRef(name) = &callee.kind {
                if name == "None" && args.is_empty() {
                    let sp = empty_parens.unwrap_or(expr.span);
                    errors.push(
                        Diagnostic::new("unexpected `()` on `None`", sp)
                            .label("write `None` without `()`"),
                    );
                    return None;
                }
                if name == "Some" && args.len() == 1 && args[0].name.is_none() {
                    let inner_exp = match expected {
                        Some(ColTy::Option(i)) => Some(i.as_ref()),
                        _ => None,
                    };
                    let (inner_ty, sql) = lower_sql_expr(
                        state,
                        pre_tbl,
                        row_param,
                        &args[0].value,
                        inner_exp,
                        clause,
                        indep_consts,
                        env,
                        g,
                        errors,
                    )?;
                    return Some((ColTy::Option(Box::new(inner_ty)), sql));
                }
            }
            cannot_lower(errors, expr.span)
        }
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if args.is_empty() => {
            let Some(vars) = state.enums.get(&enum_name.name) else {
                return cannot_lower(errors, expr.span);
            };
            if !vars.iter().any(|v| v == &variant.name) {
                errors.push(Diagnostic::new(
                    format!("unknown variant `{}::{}`", enum_name.name, variant.name),
                    variant.span,
                ));
                return None;
            }
            if let Some(ep) = empty_parens {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "unexpected `()` on unit variant `{}::{}`",
                            enum_name.name, variant.name
                        ),
                        *ep,
                    )
                    .label(format!(
                        "write `{}::{}` without `()`",
                        enum_name.name, variant.name
                    )),
                );
                return None;
            }
            Some((
                ColTy::Enum(enum_name.name.clone()),
                sql_quote_str(&variant.name),
            ))
        }
        ExprKind::Const(name) => {
            let Some((cty, cexpr)) = indep_consts.get(name) else {
                return cannot_lower(errors, expr.span);
            };
            let (got_ty, sql) = lower_sql_expr(
                state,
                pre_tbl,
                None,
                cexpr,
                Some(cty),
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            Some((got_ty, sql))
        }
        ExprKind::Var(name) => {
            if let Some((ty, sql)) = env.get(name) {
                return Some((ty.clone(), sql.clone()));
            }
            cannot_lower(errors, expr.span)
        }
        ExprKind::Field { target, field } => {
            // Row read: `r.col`, `r.id`, `r.scope`
            if let ExprKind::Var(v) = &target.kind
                && row_param == Some(v.as_str())
            {
                if field.name == "id" {
                    return match pre_tbl.kind {
                        TableKind::Scope | TableKind::Entity => {
                            Some((ColTy::Id(pre_tbl.name.clone()), q_ident("id")))
                        }
                        _ => cannot_lower(errors, field.span),
                    };
                }
                if field.name == "scope" {
                    if let Some(sc) = &pre_tbl.parent
                        && pre_tbl.kind == TableKind::Entity
                    {
                        return Some((ColTy::Id(sc.clone()), q_ident("_scope")));
                    }
                    errors.push(Diagnostic::new(
                        format!("`{}` is not a scoped entity", pre_tbl.name),
                        field.span,
                    ));
                    return None;
                }
                if let Some(col) = pre_tbl.columns.iter().find(|c| c.name == field.name) {
                    return Some((col.ty.clone(), q_ident(&col.name)));
                }
                errors.push(Diagnostic::new(
                    format!("unknown column `{}.{}`", pre_tbl.name, field.name),
                    field.span,
                ));
                return None;
            }

            // Bare zero-arg method calls without `()` emit a teaching hint.
            let (t_ty, _) = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                target,
                None,
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            if matches!(
                (t_ty, field.name.as_str()),
                (ColTy::Int, "to_f")
                    | (ColTy::Float, "to_i")
                    | (ColTy::String, "trim" | "to_lower" | "to_upper")
            ) {
                errors.push(
                    Diagnostic::new(
                        format!("missing `()` on method call `.{}`", field.name),
                        field.span,
                    )
                    .label(format!("add `()` to call `.{}()`", field.name)),
                );
                return None;
            }
            cannot_lower(errors, expr.span)
        }
        ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } => {
            if !args.is_empty() {
                return cannot_lower(errors, expr.span);
            }
            // Scalar methods: `Int.to_f()`, `Float.to_i()`, `String.trim()`,
            // `String.to_lower()`, `String.to_upper()`; the string methods call
            // the migrator's SQL functions.
            let (t_ty, t_sql) = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                target,
                None,
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            match (t_ty, method.name.as_str()) {
                (ColTy::Int, "to_f") => Some((ColTy::Float, format!("CAST({t_sql} AS REAL)"))),
                (ColTy::Float, "to_i") => {
                    let sql = format!("CAST({t_sql} AS INTEGER)");
                    g.int_overflow(&sql);
                    Some((ColTy::Int, sql))
                }
                (ColTy::String, "trim") => Some((ColTy::String, format!("noon_trim({t_sql})"))),
                (ColTy::String, "to_lower") => {
                    g.uses_case_table = true;
                    Some((ColTy::String, format!("noon_lower({t_sql})")))
                }
                (ColTy::String, "to_upper") => {
                    g.uses_case_table = true;
                    Some((ColTy::String, format!("noon_upper({t_sql})")))
                }
                _ => cannot_lower(errors, expr.span),
            }
        }
        ExprKind::Unary { op, expr: inner } => {
            let (ity, isql) = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                inner,
                None,
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            match (op, ity) {
                (UnaryOp::Not, ColTy::Bool) => Some((ColTy::Bool, format!("(NOT ({isql}))"))),
                (UnaryOp::Neg, ColTy::Int) => {
                    let sql = format!("(-({isql}))");
                    g.int_overflow(&sql);
                    Some((ColTy::Int, sql))
                }
                (UnaryOp::Neg, ColTy::Float) => {
                    Some((ColTy::Float, format!("((-({isql})) + 0.0)")))
                }
                _ => cannot_lower(errors, expr.span),
            }
        }
        ExprKind::Binary { op, left, right } => {
            let (lt, ls) = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                left,
                None,
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            // `&&` and `||` evaluate their right operand only when the left one allows it.
            let short_circuit = match op {
                BinaryOp::And => Some(format!("({ls})")),
                BinaryOp::Or => Some(format!("(NOT ({ls}))")),
                _ => None,
            };
            let pushed = short_circuit.is_some();
            if let Some(p) = short_circuit {
                g.path.push(p);
            }
            let right_res = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                right,
                Some(&lt),
                clause,
                indep_consts,
                env,
                g,
                errors,
            );
            if pushed {
                g.path.pop();
            }
            let (rt, rs) = right_res?;
            match op {
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div => {
                    if lt != rt || !matches!(lt, ColTy::Int | ColTy::Float) {
                        return cannot_lower(errors, expr.span);
                    }
                    let sym = match op {
                        BinaryOp::Add => "+",
                        BinaryOp::Sub => "-",
                        BinaryOp::Mul => "*",
                        BinaryOp::Div => "/",
                        _ => unreachable!(),
                    };
                    let raw = format!("(({ls}) {sym} ({rs}))");
                    if lt == ColTy::Int {
                        if *op == BinaryOp::Div {
                            g.div_by_zero(&format!("({rs})"));
                        } else {
                            g.int_overflow(&raw);
                        }
                        Some((lt, raw))
                    } else {
                        g.non_finite(&raw);
                        Some((lt, format!("({raw} + 0.0)")))
                    }
                }
                BinaryOp::Eq | BinaryOp::Ne => {
                    if !sql_ty_compatible(&lt, &rt) {
                        return cannot_lower(errors, expr.span);
                    }
                    let sym = if *op == BinaryOp::Eq { "IS" } else { "IS NOT" };
                    Some((ColTy::Bool, format!("(({ls}) {sym} ({rs}))")))
                }
                BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    if lt != rt
                        || !matches!(
                            lt,
                            ColTy::Int
                                | ColTy::Float
                                | ColTy::Instant
                                | ColTy::String
                                | ColTy::OrderKey
                        )
                    {
                        return cannot_lower(errors, expr.span);
                    }
                    let sym = match op {
                        BinaryOp::Lt => "<",
                        BinaryOp::Le => "<=",
                        BinaryOp::Gt => ">",
                        BinaryOp::Ge => ">=",
                        _ => unreachable!(),
                    };
                    Some((ColTy::Bool, format!("(({ls}) {sym} ({rs}))")))
                }
                BinaryOp::And | BinaryOp::Or => {
                    if lt != ColTy::Bool || rt != ColTy::Bool {
                        return cannot_lower(errors, expr.span);
                    }
                    let sym = if *op == BinaryOp::And { "AND" } else { "OR" };
                    Some((ColTy::Bool, format!("(({ls}) {sym} ({rs}))")))
                }
                BinaryOp::Rem => cannot_lower(errors, expr.span),
            }
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            let (ct, cs) = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                cond,
                Some(&ColTy::Bool),
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            if ct != ColTy::Bool {
                return cannot_lower(errors, cond.span);
            }
            g.path.push(format!("({cs})"));
            let then_res = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                then_expr,
                expected,
                clause,
                indep_consts,
                env,
                g,
                errors,
            );
            g.path.pop();
            let (tt, ts) = then_res?;
            g.path.push(format!("(NOT ({cs}))"));
            let else_res = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                else_expr,
                expected.or(Some(&tt)),
                clause,
                indep_consts,
                env,
                g,
                errors,
            );
            g.path.pop();
            let (et, es) = else_res?;
            if !sql_ty_compatible(&tt, &et) {
                return cannot_lower(errors, expr.span);
            }
            Some((tt, format!("(CASE WHEN {cs} THEN {ts} ELSE {es} END)")))
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            let (ct, cs) = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                cond,
                Some(&ColTy::Bool),
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            if ct != ColTy::Bool {
                return cannot_lower(errors, cond.span);
            }
            let cond_sql = cs;
            let Some(then_e) = single_block_expr(then_block) else {
                return cannot_lower(errors, then_block.span);
            };
            let Some(eb) = else_block else {
                return cannot_lower(errors, expr.span);
            };
            let Some(else_e) = single_block_expr(eb) else {
                return cannot_lower(errors, eb.span);
            };
            g.path.push(format!("({cond_sql})"));
            let then_res = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                then_e,
                expected,
                clause,
                indep_consts,
                env,
                g,
                errors,
            );
            g.path.pop();
            let (tt, ts) = then_res?;
            g.path.push(format!("(NOT ({cond_sql}))"));
            let else_res = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                else_e,
                expected.or(Some(&tt)),
                clause,
                indep_consts,
                env,
                g,
                errors,
            );
            g.path.pop();
            let (et, es) = else_res?;
            if !sql_ty_compatible(&tt, &et) {
                return cannot_lower(errors, expr.span);
            }
            Some((
                tt,
                format!("(CASE WHEN {cond_sql} THEN {ts} ELSE {es} END)"),
            ))
        }
        ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            let (subj_ty, subj_sql) = lower_sql_expr(
                state,
                pre_tbl,
                row_param,
                subject,
                None,
                clause,
                indep_consts,
                env,
                g,
                errors,
            )?;
            let mut out_ty: Option<ColTy> = expected.cloned();
            let mut when_clauses = Vec::new();
            let mut fallback_sql: Option<String> = None;
            type ArmPlan<'e> = (&'e Expr, Vec<String>, bool, Option<(String, ColTy, String)>);
            let mut arm_plans: Vec<ArmPlan<'_>> = Vec::new();

            for arm in arms {
                let Some(body_e) = single_block_expr(&arm.body) else {
                    return cannot_lower(errors, arm.body.span);
                };
                let mut conds = Vec::new();
                let mut is_wildcard = false;
                let mut bound_var: Option<(String, ColTy, String)> = None;

                for pat in &arm.patterns {
                    match &pat.kind {
                        PatternKind::Wildcard => {
                            is_wildcard = true;
                        }
                        PatternKind::Int(n) => {
                            if subj_ty != ColTy::Int {
                                return cannot_lower(errors, pat.span);
                            }
                            conds.push(format!("({subj_sql}) = {n}"));
                        }
                        PatternKind::Bool(b) => {
                            if subj_ty != ColTy::Bool {
                                return cannot_lower(errors, pat.span);
                            }
                            conds.push(format!("({subj_sql}) = {}", if *b { 1 } else { 0 }));
                        }
                        PatternKind::Str(s) => {
                            if subj_ty != ColTy::String {
                                return cannot_lower(errors, pat.span);
                            }
                            conds.push(format!("({subj_sql}) = {}", sql_quote_str(s)));
                        }
                        PatternKind::PreludeUnit { name, empty_parens } if name == "None" => {
                            if !subj_ty.is_option() {
                                return cannot_lower(errors, pat.span);
                            }
                            if let Some(ep) = empty_parens {
                                errors.push(
                                    Diagnostic::new("unexpected `()` on `None`", *ep)
                                        .label("write `None` without `()`"),
                                );
                                return None;
                            }
                            conds.push(format!("({subj_sql}) IS NULL"));
                        }
                        PatternKind::PreludePayload {
                            variant, binding, ..
                        } if variant == "Some" => {
                            let ColTy::Option(inner) = &subj_ty else {
                                return cannot_lower(errors, pat.span);
                            };
                            conds.push(format!("({subj_sql}) IS NOT NULL"));
                            if let ast::PatternBinding::Ident(id) = binding {
                                bound_var =
                                    Some((id.name.clone(), (**inner).clone(), subj_sql.clone()));
                            }
                        }
                        PatternKind::EnumVariant {
                            enum_name,
                            variant,
                            fields,
                            positional,
                            empty_parens,
                        } if fields.is_empty() && positional.is_none() => {
                            if subj_ty != ColTy::Enum(enum_name.name.clone()) {
                                return cannot_lower(errors, pat.span);
                            }
                            if let Some(vars) = state.enums.get(&enum_name.name)
                                && !vars.iter().any(|v| v == &variant.name)
                            {
                                errors.push(Diagnostic::new(
                                    format!(
                                        "unknown variant `{}::{}`",
                                        enum_name.name, variant.name
                                    ),
                                    variant.span,
                                ));
                                return None;
                            }
                            if let Some(ep) = empty_parens {
                                errors.push(
                                    Diagnostic::new(
                                        format!(
                                            "unexpected `()` on unit variant `{}::{}`",
                                            enum_name.name, variant.name
                                        ),
                                        *ep,
                                    )
                                    .label(format!(
                                        "write `{}::{}` without `()`",
                                        enum_name.name, variant.name
                                    )),
                                );
                                return None;
                            }
                            conds.push(format!("({subj_sql}) = {}", sql_quote_str(&variant.name)));
                        }
                        _ => return cannot_lower(errors, pat.span),
                    }
                }
                arm_plans.push((body_e, conds, is_wildcard, bound_var));
            }

            // Arm bodies are guarded by the SQL `CASE` that selects them.
            let when_conds: Vec<String> = arm_plans
                .iter()
                .filter(|(_, _, is_wildcard, _)| !is_wildcard)
                .map(|(_, conds, _, _)| conds.join(" OR "))
                .collect();
            let mut when_idx = 0usize;

            for (body_e, conds, is_wildcard, bound_var) in arm_plans {
                let path = if is_wildcard {
                    case_branch_path(&when_conds, None)
                } else {
                    when_idx += 1;
                    case_branch_path(&when_conds, Some(when_idx - 1))
                };
                let prev = if let Some((k, ty, sql)) = bound_var.as_ref() {
                    env.insert(k.clone(), (ty.clone(), sql.clone()))
                } else {
                    None
                };
                let pushed = path.is_some();
                if let Some(p) = path {
                    g.path.push(p);
                }
                let body_res = lower_sql_expr(
                    state,
                    pre_tbl,
                    row_param,
                    body_e,
                    out_ty.as_ref(),
                    clause,
                    indep_consts,
                    env,
                    g,
                    errors,
                );
                if pushed {
                    g.path.pop();
                }
                if let Some((k, _, _)) = bound_var {
                    if let Some(old_v) = prev {
                        env.insert(k, old_v);
                    } else {
                        env.remove(&k);
                    }
                }
                let (bt, bs) = body_res?;
                if let Some(existing) = &out_ty {
                    if !sql_ty_compatible(&bt, existing) {
                        return cannot_lower(errors, body_e.span);
                    }
                } else {
                    out_ty = Some(bt);
                }

                if is_wildcard {
                    fallback_sql = Some(bs);
                } else {
                    when_clauses.push(format!("WHEN {} THEN {bs}", conds.join(" OR ")));
                }
            }

            if let Some(eb) = else_block {
                let Some(else_e) = single_block_expr(eb) else {
                    return cannot_lower(errors, eb.span);
                };
                let path = case_branch_path(&when_conds, None);
                let pushed = path.is_some();
                if let Some(p) = path {
                    g.path.push(p);
                }
                let else_res = lower_sql_expr(
                    state,
                    pre_tbl,
                    row_param,
                    else_e,
                    out_ty.as_ref(),
                    clause,
                    indep_consts,
                    env,
                    g,
                    errors,
                );
                if pushed {
                    g.path.pop();
                }
                let (et, es) = else_res?;
                if let Some(existing) = &out_ty {
                    if !sql_ty_compatible(&et, existing) {
                        return cannot_lower(errors, else_e.span);
                    }
                } else {
                    out_ty = Some(et);
                }
                fallback_sql = Some(es);
            }

            let final_ty = out_ty?;
            if when_clauses.is_empty() {
                return fallback_sql.map(|s| (final_ty, s));
            }
            let else_part = fallback_sql
                .map(|s| format!(" ELSE {s}"))
                .unwrap_or_default();
            Some((
                final_ty,
                format!("(CASE {}{else_part} END)", when_clauses.join(" ")),
            ))
        }
        _ => cannot_lower(errors, expr.span),
    }
}

/// The SQL condition under which a `match` arm runs: arm `taken` of the non-wildcard arms
/// `when_conds` (first match wins), or the fallback arm when `taken` is `None`.
fn case_branch_path(when_conds: &[String], taken: Option<usize>) -> Option<String> {
    match taken {
        Some(k) => {
            let mut parts: Vec<String> = when_conds[..k]
                .iter()
                .map(|w| format!("WHEN {w} THEN 0"))
                .collect();
            parts.push(format!("WHEN {} THEN 1", when_conds[k]));
            Some(format!("(CASE {} ELSE 0 END)", parts.join(" ")))
        }
        None if when_conds.is_empty() => None,
        None => {
            let parts: Vec<String> = when_conds
                .iter()
                .map(|w| format!("WHEN {w} THEN 0"))
                .collect();
            Some(format!("(CASE {} ELSE 1 END)", parts.join(" ")))
        }
    }
}

fn single_block_expr(block: &ast::Block) -> Option<&Expr> {
    if block.stmts.len() == 1
        && let ast::StmtKind::Expr(e) = &block.stmts[0].kind
    {
        Some(e)
    } else {
        None
    }
}

pub fn sql_quote_str(s: &str) -> String {
    format!("'{}'", s.replace('\'', "''"))
}

struct SchemaIndepPartition {
    indep_consts: HashMap<String, (ColTy, Expr)>,
    indep_defs: HashSet<String>,
    schema_dep_names: HashSet<String>,
}

/// Partitions top-level `UPPER_CASE` constants and pure shared `function`s in `app_tir` into
/// schema-independent (usable in `backfill` and `fill`/`using`) vs schema-dependent.
fn partition_schema_independent(app_tir: &TirProgram) -> SchemaIndepPartition {
    let mut schema_types: HashSet<String> = HashSet::new();
    for s in &app_tir.scopes {
        schema_types.insert(s.name.clone());
    }
    for e in &app_tir.entities {
        schema_types.insert(e.name.clone());
    }
    for c in &app_tir.components {
        schema_types.insert(c.name.clone());
    }
    for t in &app_tir.tags {
        schema_types.insert(t.name.clone());
    }
    // Column-backed unit enums in `app_tir`:
    let mut col_enums: HashSet<usize> = HashSet::new();
    for s in &app_tir.scopes {
        for c in &s.columns {
            collect_col_enum_idx(&c.ty, &mut col_enums);
        }
    }
    for e in &app_tir.entities {
        for c in &e.columns {
            collect_col_enum_idx(&c.ty, &mut col_enums);
        }
    }
    for c in &app_tir.components {
        for col in &c.columns {
            collect_col_enum_idx(&col.ty, &mut col_enums);
        }
    }
    for &idx in &col_enums {
        schema_types.insert(app_tir.enums[idx].name.clone());
    }

    let mut indep_consts: HashMap<String, (ColTy, Expr)> = HashMap::new();
    let mut indep_defs: HashSet<String> = HashSet::new();
    let mut schema_dep_names: HashSet<String> = HashSet::new();

    for item in &app_tir.ast.items {
        match &item.kind {
            ast::ItemKind::Const(c) => {
                if let Some(&idx) = app_tir.const_by_name.get(&c.name.name) {
                    let ty = &app_tir.consts[idx].ty;
                    if ty_is_schema_dep(ty, app_tir, &col_enums)
                        || expr_refs_schema(&c.value, &schema_types)
                    {
                        schema_dep_names.insert(c.name.name.clone());
                    } else if let Some(cty) = tir_scalar_col_ty(ty) {
                        indep_consts.insert(c.name.name.clone(), (cty, c.value.clone()));
                    }
                }
            }
            ast::ItemKind::Def(d) if d.tier == ast::DefTier::Shared => {
                if let Some(&idx) = app_tir.def_by_name.get(&d.name.name) {
                    let info = &app_tir.defs[idx];
                    let sig_dep = info
                        .params
                        .iter()
                        .any(|(_, t)| ty_is_schema_dep(t, app_tir, &col_enums))
                        || ty_is_schema_dep(&info.ret, app_tir, &col_enums);
                    if sig_dep || block_refs_schema(&d.body, &schema_types) {
                        schema_dep_names.insert(d.name.name.clone());
                    } else {
                        indep_defs.insert(d.name.name.clone());
                    }
                }
            }
            _ => {}
        }
    }

    // Transitively mark any `function` whose body calls a schema-dependent `function` or const.
    let mut changed = true;
    while changed {
        changed = false;
        for item in &app_tir.ast.items {
            if let ast::ItemKind::Def(d) = &item.kind
                && d.tier == ast::DefTier::Shared
                && indep_defs.contains(&d.name.name)
                && block_refs_any_name(&d.body, &schema_dep_names)
            {
                indep_defs.remove(&d.name.name);
                schema_dep_names.insert(d.name.name.clone());
                changed = true;
            }
        }
    }

    SchemaIndepPartition {
        indep_consts,
        indep_defs,
        schema_dep_names,
    }
}

fn collect_col_enum_idx(ty: &Ty, out: &mut HashSet<usize>) {
    match ty {
        Ty::Enum(i) => {
            out.insert(*i);
        }
        Ty::Option(inner) => collect_col_enum_idx(inner, out),
        _ => {}
    }
}

fn ty_is_schema_dep(ty: &Ty, tir: &TirProgram, col_enums: &HashSet<usize>) -> bool {
    match ty {
        Ty::Scope(_) | Ty::Entity(_) | Ty::Component(_) | Ty::TagRef(_) | Ty::Id(_) => true,
        Ty::Enum(i) => col_enums.contains(i),
        Ty::Option(i) | Ty::List(i) | Ty::Stamped(i) => ty_is_schema_dep(i, tir, col_enums),
        Ty::Result(a, b) => {
            ty_is_schema_dep(a, tir, col_enums) || ty_is_schema_dep(b, tir, col_enums)
        }
        Ty::NamedTuple(fs) => fs.iter().any(|(_, t)| ty_is_schema_dep(t, tir, col_enums)),
        Ty::Struct(i) => tir.structs[*i]
            .fields
            .iter()
            .any(|(_, t, _)| ty_is_schema_dep(t, tir, col_enums)),
        _ => false,
    }
}

fn tir_scalar_col_ty(ty: &Ty) -> Option<ColTy> {
    match ty {
        Ty::Int => Some(ColTy::Int),
        Ty::Float => Some(ColTy::Float),
        Ty::Bool => Some(ColTy::Bool),
        Ty::String => Some(ColTy::String),
        Ty::Instant => Some(ColTy::Instant),
        Ty::OrderKey => Some(ColTy::OrderKey),
        Ty::Option(i) => Some(ColTy::Option(Box::new(tir_scalar_col_ty(i)?))),
        _ => None,
    }
}

fn block_refs_schema(block: &ast::Block, schema_types: &HashSet<String>) -> bool {
    block
        .stmts
        .iter()
        .any(|s| stmt_refs_schema(s, schema_types))
}

fn stmt_refs_schema(stmt: &ast::Stmt, schema_types: &HashSet<String>) -> bool {
    match &stmt.kind {
        ast::StmtKind::Assign { value, .. } => expr_refs_schema(value, schema_types),
        ast::StmtKind::Return { value: Some(e), .. } | ast::StmtKind::Expr(e) => {
            expr_refs_schema(e, schema_types)
        }
        ast::StmtKind::While { cond, body } => {
            expr_refs_schema(cond, schema_types) || block_refs_schema(body, schema_types)
        }
        ast::StmtKind::Each {
            collection, body, ..
        } => expr_refs_schema(collection, schema_types) || block_refs_schema(body, schema_types),
        ast::StmtKind::Update { .. }
        | ast::StmtKind::Despawn { .. }
        | ast::StmtKind::SetComponent { .. }
        | ast::StmtKind::Remove { .. }
        | ast::StmtKind::AddTag { .. } => true,
        _ => false,
    }
}

fn expr_refs_schema(expr: &Expr, schema_types: &HashSet<String>) -> bool {
    match &expr.kind {
        ExprKind::TypeRef(n) => schema_types.contains(n),
        ExprKind::EnumVariant {
            enum_name, args, ..
        } => {
            schema_types.contains(&enum_name.name)
                || args
                    .iter()
                    .any(|a| expr_refs_schema(&a.value, schema_types))
        }
        ExprKind::Field { target, .. } | ExprKind::Unary { expr: target, .. } => {
            expr_refs_schema(target, schema_types)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_refs_schema(left, schema_types) || expr_refs_schema(right, schema_types)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_refs_schema(cond, schema_types)
                || expr_refs_schema(then_expr, schema_types)
                || expr_refs_schema(else_expr, schema_types)
        }
        ExprKind::MethodCall { target, args, .. } => {
            expr_refs_schema(target, schema_types)
                || args
                    .iter()
                    .any(|a| expr_refs_schema(&a.value, schema_types))
        }
        ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            expr_refs_schema(target, schema_types)
                || args
                    .iter()
                    .any(|a| expr_refs_schema(&a.value, schema_types))
                || expr_refs_schema(body, schema_types)
        }
        ExprKind::Call { callee, args, .. } => {
            expr_refs_schema(callee, schema_types)
                || args
                    .iter()
                    .any(|a| expr_refs_schema(&a.value, schema_types))
        }
        ExprKind::Index { target, index } => {
            expr_refs_schema(target, schema_types) || expr_refs_schema(index, schema_types)
        }
        ExprKind::List(xs) => xs.iter().any(|x| expr_refs_schema(x, schema_types)),
        ExprKind::NamedTuple(fs) => fs.iter().any(|(_, x)| expr_refs_schema(x, schema_types)),
        ExprKind::Str(ps) => ps.iter().any(|p| match p {
            StrPart::Expr(e, _) => expr_refs_schema(e, schema_types),
            StrPart::Lit(_) => false,
        }),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            expr_refs_schema(cond, schema_types)
                || block_refs_schema(then_block, schema_types)
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_refs_schema(eb, schema_types))
        }
        ExprKind::IfLet { value, body, .. } => {
            expr_refs_schema(value, schema_types) || block_refs_schema(body, schema_types)
        }
        ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            expr_refs_schema(subject, schema_types)
                || arms
                    .iter()
                    .any(|a| block_refs_schema(&a.body, schema_types))
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_refs_schema(eb, schema_types))
        }
        ExprKind::Run { args, .. } => args
            .iter()
            .any(|a| expr_refs_schema(&a.value, schema_types)),
        ExprKind::Spawn { .. } | ExprKind::Ensure { .. } => true,
        _ => false,
    }
}

fn block_refs_any_name(block: &ast::Block, names: &HashSet<String>) -> bool {
    block.stmts.iter().any(|s| stmt_refs_any_name(s, names))
}

fn stmt_refs_any_name(stmt: &ast::Stmt, names: &HashSet<String>) -> bool {
    match &stmt.kind {
        ast::StmtKind::Assign { value, .. } => expr_refs_any_name(value, names),
        ast::StmtKind::Return { value: Some(e), .. } | ast::StmtKind::Expr(e) => {
            expr_refs_any_name(e, names)
        }
        ast::StmtKind::While { cond, body } => {
            expr_refs_any_name(cond, names) || block_refs_any_name(body, names)
        }
        ast::StmtKind::Each {
            collection, body, ..
        } => expr_refs_any_name(collection, names) || block_refs_any_name(body, names),
        _ => false,
    }
}

fn expr_refs_any_name(expr: &Expr, names: &HashSet<String>) -> bool {
    match &expr.kind {
        ExprKind::Var(n) | ExprKind::Const(n) => names.contains(n),
        ExprKind::Field { target, .. } | ExprKind::Unary { expr: target, .. } => {
            expr_refs_any_name(target, names)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_refs_any_name(left, names) || expr_refs_any_name(right, names)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_refs_any_name(cond, names)
                || expr_refs_any_name(then_expr, names)
                || expr_refs_any_name(else_expr, names)
        }
        ExprKind::MethodCall { target, args, .. } => {
            expr_refs_any_name(target, names)
                || args.iter().any(|a| expr_refs_any_name(&a.value, names))
        }
        ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            expr_refs_any_name(target, names)
                || args.iter().any(|a| expr_refs_any_name(&a.value, names))
                || expr_refs_any_name(body, names)
        }
        ExprKind::Each {
            collection, body, ..
        } => expr_refs_any_name(collection, names) || block_refs_any_name(body, names),
        ExprKind::EnumVariant { args, .. } => {
            args.iter().any(|a| expr_refs_any_name(&a.value, names))
        }
        ExprKind::Call { callee, args, .. } => {
            expr_refs_any_name(callee, names)
                || args.iter().any(|a| expr_refs_any_name(&a.value, names))
        }
        ExprKind::Index { target, index } => {
            expr_refs_any_name(target, names) || expr_refs_any_name(index, names)
        }
        ExprKind::CallAction { args, .. }
        | ExprKind::Run { args, .. }
        | ExprKind::Spawn { args, .. }
        | ExprKind::Ensure { args, .. } => args.iter().any(|a| expr_refs_any_name(&a.value, names)),
        ExprKind::List(xs) => xs.iter().any(|x| expr_refs_any_name(x, names)),
        ExprKind::NamedTuple(fs) => fs.iter().any(|(_, x)| expr_refs_any_name(x, names)),
        ExprKind::Str(ps) => ps.iter().any(|p| match p {
            StrPart::Expr(e, _) => expr_refs_any_name(e, names),
            StrPart::Lit(_) => false,
        }),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            expr_refs_any_name(cond, names)
                || block_refs_any_name(then_block, names)
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_refs_any_name(eb, names))
        }
        ExprKind::IfLet { value, body, .. } => {
            expr_refs_any_name(value, names) || block_refs_any_name(body, names)
        }
        ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            expr_refs_any_name(subject, names)
                || arms.iter().any(|a| block_refs_any_name(&a.body, names))
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_refs_any_name(eb, names))
        }
        _ => false,
    }
}

/// Builds a synthetic `TirProgram` representing intermediate schema $S_i$ (plus schema-independent
/// constants and pure shared `function`s from `app_tir`) for typechecking and emitting `backfill` blocks.
fn build_intermediate_tir(
    state: &SchemaState,
    app_tir: &TirProgram,
    indep_consts: &HashMap<String, (ColTy, Expr)>,
    indep_defs: &HashSet<String>,
) -> TirProgram {
    let dummy_span = Span::new(crate::source::FileId(0), 0, 0);
    let mut synth_items: Vec<ast::Item> = Vec::new();

    // Populate synthetic AST table declarations so `JsEmitter::find_column_default` finds $S_i$'s defaults!
    for tbl in state.tables.values() {
        let col_decls: Vec<ColumnDecl> = tbl
            .columns
            .iter()
            .map(|c| ColumnDecl {
                modifier: c.modifier,
                name: ast::Ident {
                    name: c.name.clone(),
                    span: dummy_span,
                },
                ty: TypeExpr {
                    kind: ast::TypeKind::Named("String".into()),
                    span: dummy_span,
                },
                default: c.default_expr.clone(),
                span: dummy_span,
            })
            .collect();
        let kind = match tbl.kind {
            TableKind::Scope => ast::ItemKind::Scope(ast::ScopeDecl {
                name: ast::Ident {
                    name: tbl.name.clone(),
                    span: dummy_span,
                },
                columns: col_decls,
                indexes: Vec::new(),
                policy: None,
            }),
            TableKind::Entity => ast::ItemKind::Entity(ast::EntityDecl {
                tier: tbl.tier,
                name: ast::Ident {
                    name: tbl.name.clone(),
                    span: dummy_span,
                },
                scope: tbl.parent.as_ref().map(|p| ast::Ident {
                    name: p.clone(),
                    span: dummy_span,
                }),
                columns: col_decls,
                indexes: Vec::new(),
                policy: None,
            }),
            TableKind::Component => ast::ItemKind::Component(ast::ComponentDecl {
                tier: tbl.tier,
                name: ast::Ident {
                    name: tbl.name.clone(),
                    span: dummy_span,
                },
                target: ast::Ident {
                    name: tbl.parent.clone().unwrap_or_default(),
                    span: dummy_span,
                },
                columns: col_decls,
                indexes: Vec::new(),
                policy: None,
            }),
            TableKind::SyncedTag => continue,
        };
        synth_items.push(ast::Item {
            kind,
            span: dummy_span,
        });
    }

    let mut tir = TirProgram::empty(ast::Program {
        requires: Vec::new(),
        items: synth_items,
    });

    // 1. Enums in S_i
    for (ename, vars) in &state.enums {
        let idx = tir.enums.len();
        tir.enums.push(EnumInfo {
            name: ename.clone(),
            is_unit: true,
            variants: vars
                .iter()
                .map(|v| EnumVariantInfo {
                    name: v.clone(),
                    fields: Vec::new(),
                    span: dummy_span,
                })
                .collect(),
            span: dummy_span,
        });
        tir.enum_by_name.insert(ename.clone(), idx);
    }

    // 2. Register table names first so FK types resolve cleanly.
    for tbl in state.tables.values() {
        match tbl.kind {
            TableKind::Scope => {
                let idx = tir.scopes.len();
                tir.scopes.push(ScopeInfo {
                    name: tbl.name.clone(),
                    columns: Vec::new(),
                    indexes: Vec::new(),
                    has_policy: false,
                    span: dummy_span,
                });
                tir.scope_by_name.insert(tbl.name.clone(), idx);
            }
            TableKind::Entity => {
                let idx = tir.entities.len();
                tir.entities.push(EntityInfo {
                    name: tbl.name.clone(),
                    tier: tbl.tier,
                    scope: None,
                    columns: Vec::new(),
                    indexes: Vec::new(),
                    has_policy: false,
                    span: dummy_span,
                });
                tir.entity_by_name.insert(tbl.name.clone(), idx);
            }
            TableKind::Component => {
                let idx = tir.components.len();
                tir.components.push(ComponentInfo {
                    name: tbl.name.clone(),
                    tier: tbl.tier,
                    target: TableRef::Scope(0),
                    columns: Vec::new(),
                    indexes: Vec::new(),
                    has_policy: false,
                    span: dummy_span,
                });
                tir.component_by_name.insert(tbl.name.clone(), idx);
            }
            TableKind::SyncedTag => {
                let idx = tir.tags.len();
                tir.tags.push(TagInfo {
                    name: tbl.name.clone(),
                    tier: TagTier::Synced,
                    target: TableRef::Scope(0),
                    has_policy: false,
                    span: dummy_span,
                });
                tir.tag_by_name.insert(tbl.name.clone(), idx);
            }
        }
    }

    // 3. Populate columns, indexes, parents, and targets.
    for tbl in state.tables.values() {
        let cols: Vec<ColumnInfo> = tbl
            .columns
            .iter()
            .map(|c| ColumnInfo {
                name: c.name.clone(),
                ty: col_ty_to_tir_ty(&tir, &c.ty),
                modifier: c.modifier,
                has_default: c.default_expr.is_some(),
                span: dummy_span,
            })
            .collect();
        let idxs: Vec<IndexInfo> = tbl
            .indexes
            .iter()
            .map(|i| IndexInfo {
                unique: i.unique,
                name: i.name.clone(),
                columns: i.columns.clone(),
                span: dummy_span,
            })
            .collect();
        match tbl.kind {
            TableKind::Scope => {
                let idx = tir.scope_by_name[&tbl.name];
                tir.scopes[idx].columns = cols;
                tir.scopes[idx].indexes = idxs;
            }
            TableKind::Entity => {
                let idx = tir.entity_by_name[&tbl.name];
                tir.entities[idx].scope = tbl
                    .parent
                    .as_ref()
                    .and_then(|p| tir.scope_by_name.get(p).copied());
                tir.entities[idx].columns = cols;
                tir.entities[idx].indexes = idxs;
            }
            TableKind::Component => {
                let idx = tir.component_by_name[&tbl.name];
                let target = tbl
                    .parent
                    .as_ref()
                    .and_then(|p| {
                        tir.scope_by_name
                            .get(p)
                            .map(|&s| TableRef::Scope(s))
                            .or_else(|| tir.entity_by_name.get(p).map(|&e| TableRef::Entity(e)))
                    })
                    .unwrap_or(TableRef::Scope(0));
                tir.components[idx].target = target;
                tir.components[idx].columns = cols;
                tir.components[idx].indexes = idxs;
            }
            TableKind::SyncedTag => {
                let idx = tir.tag_by_name[&tbl.name];
                let target = tbl
                    .parent
                    .as_ref()
                    .and_then(|p| {
                        tir.scope_by_name
                            .get(p)
                            .map(|&s| TableRef::Scope(s))
                            .or_else(|| tir.entity_by_name.get(p).map(|&e| TableRef::Entity(e)))
                    })
                    .unwrap_or(TableRef::Scope(0));
                tir.tags[idx].target = target;
            }
        }
    }

    tir.auth_user = state
        .auth_user
        .as_ref()
        .and_then(|u| tir.entity_by_name.get(u).copied());

    // 4. Copy schema-independent constants & pure shared `function`s from `app_tir`.
    for (cname, (cty, _)) in indep_consts {
        let idx = tir.consts.len();
        tir.consts.push(ConstInfo {
            name: cname.clone(),
            ty: col_ty_to_tir_ty(&tir, cty),
            span: dummy_span,
        });
        tir.const_by_name.insert(cname.clone(), idx);
    }
    for dname in indep_defs {
        if let Some(&app_idx) = app_tir.def_by_name.get(dname) {
            let info = &app_tir.defs[app_idx];
            let idx = tir.defs.len();
            let mut def = info.clone();
            def.tier = ast::DefTier::Shared;
            tir.defs.push(def);
            tir.def_by_name.insert(info.name.clone(), idx);
        }
    }

    tir
}

fn col_ty_to_tir_ty(tir: &TirProgram, cty: &ColTy) -> Ty {
    match cty {
        ColTy::Int => Ty::Int,
        ColTy::Float => Ty::Float,
        ColTy::Bool => Ty::Bool,
        ColTy::String => Ty::String,
        ColTy::Instant => Ty::Instant,
        ColTy::OrderKey => Ty::OrderKey,
        ColTy::Id(t) => {
            if let Some(&s) = tir.scope_by_name.get(t) {
                Ty::Id(TableRef::Scope(s))
            } else if let Some(&e) = tir.entity_by_name.get(t) {
                Ty::Id(TableRef::Entity(e))
            } else {
                Ty::Error
            }
        }
        ColTy::Scope(s) => tir
            .scope_by_name
            .get(s)
            .map(|&i| Ty::Scope(i))
            .unwrap_or(Ty::Error),
        ColTy::Entity(e) => tir
            .entity_by_name
            .get(e)
            .map(|&i| Ty::Entity(i))
            .unwrap_or(Ty::Error),
        ColTy::Enum(en) => tir
            .enum_by_name
            .get(en)
            .map(|&i| Ty::Enum(i))
            .unwrap_or(Ty::Error),
        ColTy::Option(i) => Ty::Option(Box::new(col_ty_to_tir_ty(tir, i))),
    }
}

/// Compares folded schema $S_k$ structurally against declared schema $S_{\text{program}}$ (§2.4).
/// Returns `None` if identical, or `Some(description)` of the first concrete divergence.
pub fn first_schema_divergence(folded: &SchemaState, target: &SchemaState) -> Option<String> {
    // 1. Enums
    for (ename, tvars) in &target.enums {
        let Some(fvars) = folded.enums.get(ename) else {
            return Some(format!("missing enum `{ename}`"));
        };
        let mut fs = fvars.clone();
        let mut ts = tvars.clone();
        fs.sort();
        ts.sort();
        if fs != ts {
            return Some(format!(
                "enum `{ename}` variants differ (migrated: [{}], declared: [{}])",
                fs.join(", "),
                ts.join(", ")
            ));
        }
    }
    for ename in folded.enums.keys() {
        if !target.enums.contains_key(ename) {
            return Some(format!("extra enum `{ename}` not used by any table column"));
        }
    }

    // 2. Tables
    for (tname, ttbl) in &target.tables {
        let Some(ftbl) = folded.tables.get(tname) else {
            return Some(format!("missing table `{tname}`"));
        };
        if ftbl.kind != ttbl.kind {
            return Some(format!("table `{tname}` kind mismatch"));
        }
        if ftbl.tier != ttbl.tier {
            return Some(format!(
                "table `{tname}` tier mismatch (migrated: {:?}, declared: {:?})",
                ftbl.tier, ttbl.tier
            ));
        }
        if ftbl.parent != ttbl.parent {
            return Some(format!(
                "table `{tname}` parent mismatch (migrated: {:?}, declared: {:?})",
                ftbl.parent, ttbl.parent
            ));
        }

        // Columns (order-independent)
        let fcols: BTreeMap<&str, &ColSchema> =
            ftbl.columns.iter().map(|c| (c.name.as_str(), c)).collect();
        let tcols: BTreeMap<&str, &ColSchema> =
            ttbl.columns.iter().map(|c| (c.name.as_str(), c)).collect();
        for (cname, tcol) in &tcols {
            let Some(fcol) = fcols.get(cname) else {
                return Some(format!("missing column `{tname}.{cname}`"));
            };
            if fcol.ty != tcol.ty {
                return Some(format!(
                    "column `{tname}.{cname}` type mismatch (migrated: `{}`, declared: `{}`)",
                    fcol.ty.display(),
                    tcol.ty.display()
                ));
            }
            if fcol.modifier != tcol.modifier {
                return Some(format!(
                    "column `{tname}.{cname}` modifier mismatch (migrated: {:?}, declared: {:?})",
                    fcol.modifier, tcol.modifier
                ));
            }
        }
        for cname in fcols.keys() {
            if !tcols.contains_key(cname) {
                return Some(format!("extra column `{tname}.{cname}`"));
            }
        }

        // Indexes (order-independent by name, order-preserving on resolved SQL column list)
        let is_scoped = ttbl.is_scoped_entity();
        let fidxs: BTreeMap<&str, &IdxSchema> =
            ftbl.indexes.iter().map(|i| (i.name.as_str(), i)).collect();
        let tidxs: BTreeMap<&str, &IdxSchema> =
            ttbl.indexes.iter().map(|i| (i.name.as_str(), i)).collect();
        for (iname, tidx) in &tidxs {
            let Some(fidx) = fidxs.get(iname) else {
                return Some(format!(
                    "missing index `{tname} [{}]`",
                    tidx.columns.join(", ")
                ));
            };
            if fidx.unique != tidx.unique
                || fidx.resolved_sql_columns(is_scoped) != tidx.resolved_sql_columns(is_scoped)
            {
                return Some(format!(
                    "index `{tname} [{}]` definition mismatch",
                    tidx.columns.join(", ")
                ));
            }
        }
        for (iname, fidx) in &fidxs {
            if !tidxs.contains_key(iname) {
                return Some(format!(
                    "extra index `{tname} [{}]`",
                    fidx.columns.join(", ")
                ));
            }
        }
    }
    for tname in folded.tables.keys() {
        if !target.tables.contains_key(tname) {
            return Some(format!("extra table `{tname}`"));
        }
    }

    // 3. Auth target
    if folded.auth_user != target.auth_user {
        return Some(format!(
            "`auth` target mismatch (migrated: {:?}, declared: {:?})",
            folded.auth_user, target.auth_user
        ));
    }

    None
}
