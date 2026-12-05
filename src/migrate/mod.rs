//! Dialect-free versioned database migrations (`migrations/NNNN_<name>.noon`).
//!
//! Static schema folding ($S_0 \to S_k \equiv S_{\text{program}}$), risk classification,
//! SQLite DDL / 12-step rebuild planning, intermediate-schema `backfill` verification,
//! and ambiguity-refusing `noon migrate create` scaffolding.

#![allow(dead_code)]

pub mod create;
pub mod fold;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::ast::{
    self, ColumnDecl, ColumnModifier, ComponentDecl, EntityDecl, EnumDecl, Ident, ScopeDecl,
    StorageTier, TagDecl, TypeExpr,
};
use crate::diag::Diagnostic;
use crate::sha256;
use crate::source::{FileId, SourceMap, Span};
use crate::tir::TirProgram;

#[derive(Clone, Debug)]
pub struct MigrationDecl {
    pub version_raw: String,
    pub version_num: u16,
    pub version_span: Span,
    pub name: String,
    pub name_span: Span,
    pub steps: Vec<MigrationStep>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MigrationStep {
    pub kind: MigrationStepKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum FillExpr {
    Pure(ast::Expr),
    RowLambda {
        param: Ident,
        body: ast::Expr,
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub enum MigrationStepKind {
    CreateEnum(EnumDecl),
    DropEnum(Ident),
    AddEnumVariant {
        enum_name: Ident,
        variant: Ident,
    },
    RenameEnumVariant {
        enum_name: Ident,
        old_variant: Ident,
        new_variant: Ident,
    },
    DropEnumVariant {
        enum_name: Ident,
        old_variant: Ident,
        map_to: Option<(Ident, Ident)>,
    },
    CreateScope(ScopeDecl),
    CreateEntity(EntityDecl),
    CreateComponent(ComponentDecl),
    CreateTag(TagDecl),
    DropScope(Ident),
    DropEntity(Ident),
    DropComponent(Ident),
    DropTag(Ident),
    RenameTable {
        old: Ident,
        new: Ident,
    },
    ChangeTier {
        table: Ident,
        to: StorageTier,
    },
    AddColumn {
        table: Ident,
        col: ColumnDecl,
        fill: Option<FillExpr>,
    },
    DropColumn {
        table: Ident,
        col: Ident,
    },
    RenameColumn {
        table: Ident,
        old: Ident,
        new: Ident,
    },
    AlterColumn {
        table: Ident,
        col: Ident,
        new_ty: TypeExpr,
        default: Option<ast::Expr>,
        using: Option<FillExpr>,
    },
    ChangeColumnModifier {
        table: Ident,
        col: Ident,
        to: ColumnModifier,
    },
    AddIndex {
        table: Ident,
        unique: bool,
        name: Ident,
        columns: Vec<Ident>,
    },
    DropIndex {
        table: Ident,
        name: Ident,
        columns: Vec<Ident>,
    },
    SetAuth(Ident),
    DropAuth,
    Backfill {
        body: ast::Block,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RiskClass {
    Safe,
    Risky,
    Destructive,
}

impl RiskClass {
    pub fn as_str(self) -> &'static str {
        match self {
            RiskClass::Safe => "safe",
            RiskClass::Risky => "risky",
            RiskClass::Destructive => "destructive",
        }
    }
}

#[derive(Clone, Debug)]
pub enum SqlParamKind {
    ClockNow,
}

#[derive(Clone, Debug)]
pub struct SqlStatementPlan {
    pub sql: String,
    pub params: Vec<SqlParamKind>,
    pub display_sql: String,
    pub guard: Option<Box<TrapGuardPlan>>,
}

/// A query run before a statement that evaluates a `fill:` or `using:` expression over
/// existing rows; a returned row names the first row (by id) whose evaluation traps.
#[derive(Clone, Debug)]
pub struct TrapGuardPlan {
    pub sql: String,
    pub clause: &'static str,
    pub table: String,
    pub column: String,
}

#[derive(Clone, Debug)]
pub enum CompiledStep {
    Sql(Vec<SqlStatementPlan>),
    Rebuild {
        sql_table: String,
        create_new_sql: String,
        insert_select: SqlStatementPlan,
        drop_old_sql: String,
        rename_new_sql: String,
        recreate_indexes_sql: Vec<String>,
    },
    Backfill {
        fn_name: String,
        js_code: String,
        uses_password: bool,
    },
}

#[derive(Clone, Debug)]
pub struct ColCatalogSnapshot {
    pub name: String,
    pub sqlite_type: String,
    pub notnull: bool,
    pub pk: bool,
    pub enum_variants: Option<Vec<String>>,
    pub check_kind: Option<&'static str>,
}

#[derive(Clone, Debug)]
pub struct IndexCatalogSnapshot {
    pub name: String,
    pub unique: bool,
    pub columns: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct FkCatalogSnapshot {
    pub from_col: String,
    pub target_table: String,
    pub to_col: String,
    pub on_delete: String,
}

#[derive(Clone, Debug)]
pub struct TableCatalogSnapshot {
    pub name: String,
    pub columns: BTreeMap<String, ColCatalogSnapshot>,
    pub indexes: BTreeMap<String, IndexCatalogSnapshot>,
    pub fks: Vec<FkCatalogSnapshot>,
}

#[derive(Clone, Debug)]
pub struct CatalogSnapshot {
    pub tables: BTreeMap<String, TableCatalogSnapshot>,
}

#[derive(Clone, Debug)]
pub struct CompiledMigration {
    pub version: String,
    pub version_num: u16,
    pub name: String,
    pub checksum: String,
    pub target_schema_version: String,
    pub risk: RiskClass,
    pub step_count: usize,
    pub rebuild_tables: BTreeSet<String>,
    pub has_rebuild: bool,
    pub has_password_backfill: bool,
    pub exposes_server_data: bool,
    /// Lowered SQL calls `noon_lower` or `noon_upper`, which read the case table.
    pub uses_case_table: bool,
    pub steps: Vec<CompiledStep>,
    pub target_catalog: CatalogSnapshot,
}

#[derive(Clone, Debug)]
pub struct CompiledMigrationSet {
    pub migrations: Vec<CompiledMigration>,
}

impl CompiledMigrationSet {
    pub fn head(&self) -> Option<&CompiledMigration> {
        self.migrations.last()
    }
}

pub struct MigrationFileEntry {
    pub path: PathBuf,
    pub version: String,
    pub version_num: u16,
    pub name: String,
    pub checksum: String,
    pub file_id: FileId,
    pub text: String,
}

/// Discovers the migrations directory:
/// - If `explicit` is `Some(dir)`: requires `dir` to exist as a directory (errors otherwise).
/// - If `explicit` is `None`: returns `Some(<dir_of_app>/migrations)` if that directory exists, else `None`.
pub fn discover_migrations_dir(
    app_file: &Path,
    explicit: Option<&Path>,
) -> Result<Option<PathBuf>, String> {
    if let Some(dir) = explicit {
        if !dir.is_dir() {
            return Err(format!(
                "migrations directory `{}` does not exist",
                dir.display()
            ));
        }
        return Ok(Some(dir.to_path_buf()));
    }
    let parent = match app_file.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let sibling = parent.join("migrations");
    if sibling.is_dir() {
        Ok(Some(sibling))
    } else {
        Ok(None)
    }
}

/// Validates a migration name slug against `^[a-z][a-z0-9_]*$`.
pub fn is_valid_migration_slug(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_lowercase() {
        return false;
    }
    chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

/// Parses a filename matching `^([0-9]{4})_([a-z][a-z0-9_]*)\.noon$` with version in `0001..=9999`.
pub fn parse_migration_filename(fname: &str) -> Option<(String, u16, String)> {
    let stem = fname.strip_suffix(".noon")?;
    if stem.len() < 6 {
        return None;
    }
    let bytes = stem.as_bytes();
    if bytes[4] != b'_' {
        return None;
    }
    let ver_str = &stem[..4];
    if !ver_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let ver_num: u16 = ver_str.parse().ok()?;
    if ver_num == 0 {
        return None;
    }
    let slug = &stem[5..];
    if !is_valid_migration_slug(slug) {
        return None;
    }
    Some((ver_str.to_string(), ver_num, slug.to_string()))
}

pub fn canonical_checksum(text: &str) -> String {
    let norm = text.replace("\r\n", "\n");
    sha256::sha256_hex_prefix(norm.as_bytes(), 64)
}

pub fn load_migration_files(
    sources: &mut SourceMap,
    dir: &Path,
) -> Result<Vec<MigrationFileEntry>, Vec<String>> {
    let read_dir = std::fs::read_dir(dir)
        .map_err(|e| vec![format!("cannot read `{}`: {e}", dir.display())])?;
    let mut raw_paths: Vec<PathBuf> = Vec::new();
    for entry in read_dir {
        let entry = entry.map_err(|e| vec![format!("cannot read `{}`: {e}", dir.display())])?;
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("noon") {
            raw_paths.push(path);
        }
    }
    raw_paths.sort();

    let mut errors = Vec::new();
    let mut seen_versions: BTreeMap<u16, String> = BTreeMap::new();
    let mut entries = Vec::new();

    for path in raw_paths {
        let fname = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or_default()
            .to_string();
        let Some((version, version_num, name)) = parse_migration_filename(&fname) else {
            errors.push(format!(
                "invalid migration filename `{fname}` (expected `NNNN_<snake_name>.noon` with version `0001..=9999`)"
            ));
            continue;
        };
        if let Some(prev) = seen_versions.insert(version_num, fname.clone()) {
            errors.push(format!(
                "duplicate migration version `{version}`: `{prev}` and `{fname}`"
            ));
            continue;
        }
        let text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) => {
                errors.push(format!("cannot read `{}`: {e}", path.display()));
                continue;
            }
        };
        let checksum = canonical_checksum(&text);
        let display_name = path.to_string_lossy().into_owned();
        let file_id = sources.add(display_name, path.clone(), text.clone());
        entries.push(MigrationFileEntry {
            path,
            version,
            version_num,
            name,
            checksum,
            file_id,
            text,
        });
    }

    if !errors.is_empty() {
        return Err(errors);
    }
    entries.sort_by_key(|e| e.version_num);
    Ok(entries)
}

/// Discovers (if present), parses, folds, and verifies all migrations against `tir`.
pub fn load_and_verify_migrations(
    sources: &mut SourceMap,
    app_file: &Path,
    explicit_dir: Option<&Path>,
    tir: &TirProgram,
) -> Result<Option<CompiledMigrationSet>, MigrationLoadError> {
    let dir_opt = if let Some(explicit) = explicit_dir {
        discover_migrations_dir(app_file, Some(explicit)).map_err(MigrationLoadError::Message)?
    } else if !sources.program_dir().as_os_str().is_empty() {
        let sibling = sources.program_dir().join("migrations");
        if sibling.is_dir() {
            Some(sibling)
        } else {
            None
        }
    } else {
        discover_migrations_dir(app_file, None).map_err(MigrationLoadError::Message)?
    };
    let Some(dir) = dir_opt else {
        return Ok(None);
    };
    let entries = load_migration_files(sources, &dir).map_err(MigrationLoadError::Messages)?;
    let mut decls = Vec::new();
    let mut parse_errors = Vec::new();
    for entry in &entries {
        match crate::parser::parse_migration(entry.file_id, &entry.text) {
            Ok(decl) => {
                if decl.version_raw != entry.version {
                    parse_errors.push(
                        Diagnostic::new(
                            format!(
                                "migration version `{}` does not match filename prefix `{}`",
                                decl.version_raw, entry.version
                            ),
                            decl.version_span,
                        )
                        .label(format!("expected `migration {}`", entry.version)),
                    );
                }
                if decl.name != entry.name {
                    parse_errors.push(
                        Diagnostic::new(
                            format!(
                                "migration name `{}` does not match filename slug `{}`",
                                decl.name, entry.name
                            ),
                            decl.name_span,
                        )
                        .label(format!(
                            "expected `migration {} {:?}`",
                            entry.version, entry.name
                        )),
                    );
                }
                decls.push((entry, decl));
            }
            Err(errs) => parse_errors.extend(errs),
        }
    }
    if !parse_errors.is_empty() {
        return Err(MigrationLoadError::Diagnostics(parse_errors));
    }

    let (compiled, final_state, fold_errors) = fold::fold_migrations(&decls, tir);
    if !fold_errors.is_empty() {
        return Err(MigrationLoadError::Diagnostics(fold_errors));
    }

    let target_state = fold::SchemaState::from_tir(tir);
    if let Some(div) = fold::first_schema_divergence(&final_state, &target_state) {
        let app_display = app_file.display();
        return Err(MigrationLoadError::Message(format!(
            "migration schema diverges from `{app_display}`: {div}\n  hint: run `noon migrate create {app_display} --name <name>` to scaffold a migration"
        )));
    }

    Ok(Some(CompiledMigrationSet {
        migrations: compiled,
    }))
}

pub enum MigrationLoadError {
    Message(String),
    Messages(Vec<String>),
    Diagnostics(Vec<Diagnostic>),
}
