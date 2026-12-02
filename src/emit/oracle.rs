//! The policy oracle (test builds only): `oracle.mjs` holds every policy
//! question as row-at-a-time code printed from the NIR rule functions, with
//! no SQL pushdown, and checks each SQL policy decision `server.mjs` makes
//! against it through the same connection and transaction (statement text
//! through `Host.sql.raw`, which no counter sees).

use super::js::{EmitSide, JsEmitter, js_ident};
use super::nir_js::FxCtx;
use crate::ast::{self, PolicyAudience, PolicyEffect, StorageTier, TagTier};
use crate::nir::NirProgram;
use crate::policy_sql::action_name;
use crate::rir::{RirProgram, sql_table_name};
use crate::tir::{PolicyTarget, TableRef, TirProgram};
use crate::vir::VirProgram;

/// The check of a decision on a stored row.
pub fn row_hook(table: &str, action: &str, id_js: &str, ok_js: &str, viewer_js: &str) -> String {
    format!("__ORACLE.row(__host, {viewer_js}, {table:?}, {action:?}, {id_js}, {ok_js});")
}

/// The check of a decision on a row image.
pub fn image_hook(table: &str, action: &str, img_js: &str, ok_js: &str) -> String {
    format!("__ORACLE.image(__host, __viewer, {table:?}, {action:?}, {img_js}, {ok_js});")
}

/// The check of a decision of a table's own rules on a row image.
pub fn own_hook(table: &str, action: &str, img_js: &str, ok_js: &str) -> String {
    format!("__ORACLE.own(__host, __viewer, {table:?}, {action:?}, {img_js}, {ok_js});")
}

/// The check of a point check: every key (`[kind, table, action, row]`,
/// `kind` `"own"` over an image or `"row"` by id) holds exactly when `ok_js`.
pub fn keys_hook(keys_js: &str, id_js: &str, ok_js: &str) -> String {
    format!("__ORACLE.keys(__host, __viewer, [{keys_js}], {id_js}, {ok_js});")
}

/// The check of a slice row's tag or component presence column.
pub fn member_hook(
    name: &str,
    is_tag: bool,
    sql_table: &str,
    table: &str,
    id_js: &str,
    ok_js: &str,
) -> String {
    format!(
        "__ORACLE.member(__host, __viewer, {name:?}, {is_tag}, {sql_table:?}, {table:?}, {id_js}, {ok_js});"
    )
}

/// The check of a policy-filtered slice's rows (ids) or count.
pub fn slice_hook(
    table: &str,
    cand_sql: &str,
    binds_js: &str,
    got_js: &str,
    count: bool,
) -> String {
    let f = if count { "count" } else { "slice" };
    format!("__ORACLE.{f}(__host, __viewer, {table:?}, {cand_sql:?}, [{binds_js}], {got_js});")
}

const RAW_HELPERS_JS: &str = r#"function __normBools(tableName, row) {
  if (!row) return null;
  const cols = __BOOL_COLS[tableName];
  if (cols) { for (const c of cols) { if (row[c] !== null && row[c] !== undefined) row[c] = Boolean(row[c]); } }
  return row;
}
function __srvHasTag(__host, tagTable, entityId) {
  return __host.sql.get(`SELECT 1 AS ok FROM ${tagTable} WHERE entity_id = ?`, [idOf(entityId)]) !== null;
}
function __srvGetComp(__host, compTable, compName, entityId) {
  const row = __host.sql.get(`SELECT * FROM ${compTable} WHERE entity_id = ?`, [idOf(entityId)]);
  return __normBools(compName, row);
}
function __srvGetRow(__host, sqlTable, tableName, id) {
  const row = __host.sql.get(`SELECT * FROM ${sqlTable} WHERE id = ?`, [idOf(id)]);
  if (!row) return null;
  row.__noon_table = tableName;
  return __normBools(tableName, row);
}
function __srvAllRows(__host, sqlTable, tableName) {
  return __host.sql.all(`SELECT * FROM ${sqlTable}`).map((row) => {
    row.__noon_table = tableName;
    return __normBools(tableName, row);
  });
}
function __srvQueryRows(__host, sql, params, tableName) {
  return __host.sql.all(sql, params).map((row) => {
    row.__noon_table = tableName;
    return __normBools(tableName, row);
  });
}
"#;

const HOOKS_JS: &str = r#"function __raw(h) {
  return Object.create(h, { sql: { value: h.sql.raw } });
}
function __fail(question, id, sql, general) {
  process.stderr.write(`noon: oracle: policy \`${question}\` disagrees for row \`${id}\` (sql ${sql}, general ${general})\n`);
  process.exit(1);
}
export function row(host, viewer, table, action, id, sql) {
  const h = __raw(host);
  const r = __GET[table](h, id);
  const general = r !== null && __POLICY[table](h, viewer, action, r);
  if (general !== sql) __fail(`${table}.${action}`, id, sql, general);
}
export function image(host, viewer, table, action, img, sql) {
  const general = __POLICY[table](__raw(host), viewer, action, img);
  if (general !== sql) __fail(`${table}.${action}`, img.id, sql, general);
}
export function own(host, viewer, table, action, img, sql) {
  const general = __OWN[table](__raw(host), viewer, action, img);
  if (general !== sql) __fail(`${table}.${action}`, img.id ?? img.entity_id, sql, general);
}
function keyGeneral(h, viewer, k) {
  const [kind, table, action, x] = k;
  if (kind === "own") return __OWN[table](h, viewer, action, x);
  const r = __GET[table](h, x);
  return r !== null && __POLICY[table](h, viewer, action, r);
}
export function keys(host, viewer, ks, id, sql) {
  const h = __raw(host);
  const general = ks.every((k) => keyGeneral(h, viewer, k));
  if (general !== sql) __fail(ks.map((k) => `${k[1]}.${k[2]}`).join(" + "), id, sql, general);
}
export function member(host, viewer, name, isTag, sqlTable, table, id, sql) {
  const h = __raw(host);
  let general;
  if (isTag) {
    general = __srvHasTag(h, sqlTable, id) && __POLICY[name](h, viewer, "read", __GET[table](h, id));
  } else {
    const c = __srvGetComp(h, sqlTable, name, id);
    general = c !== null && __POLICY[name](h, viewer, "read", c);
  }
  if (general !== sql) __fail(`${name}.read`, id, sql, general);
}
function readable(host, viewer, table, candSql, binds) {
  const h = __raw(host);
  const out = [];
  for (const c of host.sql.raw.all(candSql, binds)) {
    const r = __GET[table](h, c.id);
    if (r !== null && __POLICY[table](h, viewer, "read", r)) out.push(c.id);
  }
  return out;
}
export function slice(host, viewer, table, candSql, binds, ids) {
  const general = readable(host, viewer, table, candSql, binds);
  for (const id of general) if (!ids.includes(id)) __fail(`${table}.read`, id, false, true);
  for (const id of ids) if (!general.includes(id)) __fail(`${table}.read`, id, true, false);
}
export function count(host, viewer, table, candSql, binds, n) {
  const general = readable(host, viewer, table, candSql, binds);
  if (general.length !== n) __fail(`${table}.read`, "(count)", n, general.length);
}
"#;

impl<'a> JsEmitter<'a> {
    /// The general definition of the policy of table `t` from its rule functions.
    fn oracle_policy_fn(&mut self, t: TableRef) -> String {
        let tir = self.tir;
        let name = tir.table_name(t).to_string();
        let (target, member_of) = match t {
            TableRef::Scope(i) => (PolicyTarget::Scope(i), None),
            TableRef::Entity(i) => (PolicyTarget::Entity(i), None),
            TableRef::Component(i) => (PolicyTarget::Component(i), Some(tir.components[i].target)),
            TableRef::Tag(i) => (PolicyTarget::Tag(i), Some(tir.tags[i].target)),
        };
        let mut out = format!("function policy_{name}(__host, __viewer, action, __target) {{\n");
        let parent = |a: &str| format!("({a} === \"read\" ? \"read\" : \"update\")");
        let mut inherited = false;
        if let TableRef::Entity(e) = t
            && let Some(s) = tir.entities[e].scope
        {
            let sname = &tir.scopes[s].name;
            out.push_str(&format!(
                "  const __p = __srvGetRow(__host, {:?}, {sname:?}, __target._scope);\n  if (!__p || !policy_{sname}(__host, __viewer, {}, __p)) return false;\n",
                sql_table_name(sname),
                parent("action")
            ));
            inherited = true;
        }
        if let Some(tt) = member_of {
            let tn = tir.table_name(tt);
            let key = if matches!(t, TableRef::Tag(_)) {
                "__target.id"
            } else {
                "__target.entity_id"
            };
            out.push_str(&format!(
                "  const __p = __srvGetRow(__host, {:?}, {tn:?}, {key});\n  if (!__p || !policy_{tn}(__host, __viewer, {}, __p)) return false;\n",
                sql_table_name(tn),
                parent("action")
            ));
            inherited = true;
        }
        let Some(pol) = tir.policy_for(target).cloned() else {
            out.push_str(if inherited {
                "  return true;\n}\n\n"
            } else {
                "  return false;\n}\n\n"
            });
            out.push_str(&format!(
                "function own_{name}(__host, __viewer, action, __target) {{\n  return false;\n}}\n\n"
            ));
            return out;
        };
        out.push_str(&format!(
            "  return own_{name}(__host, __viewer, action, __target);\n}}\n\nfunction own_{name}(__host, __viewer, action, __target) {{\n"
        ));
        out.push_str("  let __allowed = false;\n  let __forbidden = false;\n");
        for (ri, rule) in pol.rules.iter().enumerate() {
            let acts: Vec<String> = rule
                .actions
                .iter()
                .map(|a| format!("{:?}", action_name(*a)))
                .collect();
            let aud = if rule.audience == PolicyAudience::User {
                "__viewer !== null"
            } else {
                "true"
            };
            let flag = if rule.effect == PolicyEffect::Allow {
                "__allowed = true;"
            } else {
                "__forbidden = true;"
            };
            let cond = match self.nir.rule_fns.get(&(target, ri)) {
                Some(&fid) => {
                    let env = crate::nir_lower::rule_env(tir, target, rule);
                    let args: Vec<String> = env
                        .iter()
                        .map(|(n, ty)| {
                            if *ty == crate::tir::Ty::Viewer {
                                "__viewer".to_string()
                            } else if rule.params.iter().any(|p| &p.name == n) {
                                "__target".to_string()
                            } else {
                                format!("__target[{n:?}]")
                            }
                        })
                        .collect();
                    let fname = js_ident(&self.nir.functions[fid].name);
                    format!(
                        "{fname}(__host{})",
                        args.iter().map(|a| format!(", {a}")).collect::<String>()
                    )
                }
                None => "true".into(),
            };
            out.push_str(&format!(
                "  if ([{}].includes(action) && ({aud}) && {cond}) {{ {flag} }}\n",
                acts.join(", ")
            ));
        }
        out.push_str("  return __allowed && !__forbidden;\n}\n\n");
        out
    }

    /// `oracle.mjs`.
    pub fn emit_oracle_module(&mut self) -> String {
        let tir = self.tir;
        let mut body = String::new();
        body.push_str(&self.emit_regexes());
        body.push_str(&self.emit_consts());
        let mut bool_cols: Vec<(String, Vec<String>)> = Vec::new();
        let mut tables: Vec<TableRef> = Vec::new();
        tables.extend((0..tir.scopes.len()).map(TableRef::Scope));
        tables.extend((0..tir.entities.len()).map(TableRef::Entity));
        tables.extend((0..tir.components.len()).map(TableRef::Component));
        for &t in &tables {
            let cols: Vec<String> = tir
                .table_columns(t)
                .iter()
                .filter(|c| {
                    matches!(&c.ty, crate::tir::Ty::Bool)
                        || matches!(&c.ty, crate::tir::Ty::Option(i) if **i == crate::tir::Ty::Bool)
                })
                .map(|c| format!("{:?}", c.name))
                .collect();
            if !cols.is_empty() {
                bool_cols.push((tir.table_name(t).to_string(), cols));
            }
        }
        body.push_str("const __BOOL_COLS = {\n");
        for (n, cols) in &bool_cols {
            body.push_str(&format!("  {n}: [{}],\n", cols.join(", ")));
        }
        body.push_str("};\n");
        body.push_str(RAW_HELPERS_JS);
        body.push('\n');
        let mut defs: Vec<&ast::DefDecl> = tir
            .ast
            .items
            .iter()
            .filter_map(|it| match &it.kind {
                ast::ItemKind::Def(d) if !d.client => Some(d),
                _ => None,
            })
            .collect();
        defs.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        defs.dedup_by(|a, b| a.name.name == b.name.name);
        for d in defs {
            body.push_str(&self.emit_def(d, true));
            body.push('\n');
        }
        let mut preds: Vec<usize> = (0..tir.predicates.len()).collect();
        preds.sort_by(|a, b| tir.predicates[*a].name.cmp(&tir.predicates[*b].name));
        for p in preds {
            let Some(&fid) = self.nir.predicate_fns.get(&p) else {
                continue;
            };
            let params = tir.predicates[p].params.clone();
            self.push_vars();
            let mut names = vec!["__host".to_string()];
            for (pn, pt) in &params {
                self.bind_var(pn, pt.clone());
                names.push(pn.clone());
            }
            let b = self.nir_body(fid, FxCtx::Host, 2);
            self.pop_vars();
            body.push_str(&format!(
                "function pred_{}({}) {{\n{b}\n}}\n\n",
                js_ident(&tir.predicates[p].name),
                names.join(", ")
            ));
        }
        let mut rules: Vec<(PolicyTarget, usize, usize)> = self
            .nir
            .rule_fns
            .iter()
            .map(|((t, r), f)| (*t, *r, *f))
            .collect();
        rules.sort_by_key(|(_, _, f)| *f);
        for (_, _, fid) in rules {
            let func = self.nir.functions[fid].clone();
            let params: Vec<String> = func
                .params
                .iter()
                .map(|p| func.locals[*p].name.clone())
                .collect();
            let b = self.nir_fn_stmts(&func, FxCtx::Host, 2);
            body.push_str(&format!(
                "function {}(__host{}) {{\n{b}}}\n\n",
                js_ident(&func.name),
                params.iter().map(|p| format!(", {p}")).collect::<String>()
            ));
        }
        let mut pol_tables: Vec<TableRef> = Vec::new();
        pol_tables.extend((0..tir.scopes.len()).map(TableRef::Scope));
        pol_tables.extend(
            (0..tir.entities.len())
                .filter(|&i| tir.entities[i].tier == StorageTier::Synced)
                .map(TableRef::Entity),
        );
        pol_tables.extend(
            (0..tir.components.len())
                .filter(|&i| tir.components[i].tier == StorageTier::Synced)
                .map(TableRef::Component),
        );
        pol_tables.extend(
            (0..tir.tags.len())
                .filter(|&i| tir.tags[i].tier == TagTier::Synced)
                .map(TableRef::Tag),
        );
        for &t in &pol_tables {
            body.push_str(&self.oracle_policy_fn(t));
        }
        body.push_str("const __POLICY = {\n");
        for &t in &pol_tables {
            let n = tir.table_name(t);
            body.push_str(&format!("  {n}: policy_{n},\n"));
        }
        body.push_str("};\nconst __OWN = {\n");
        for &t in &pol_tables {
            let n = tir.table_name(t);
            body.push_str(&format!("  {n}: own_{n},\n"));
        }
        body.push_str("};\nconst __GET = {\n");
        for &t in &tables {
            if matches!(t, TableRef::Component(_)) {
                continue;
            }
            let n = tir.table_name(t);
            body.push_str(&format!(
                "  {n}: (h, id) => __srvGetRow(h, {:?}, {n:?}, id),\n",
                sql_table_name(n)
            ));
        }
        body.push_str("};\n\n");
        body.push_str(HOOKS_JS);
        body.push_str(&self.emit_nir_helpers());
        let mut out = String::new();
        out.push_str(super::CORE_IMPORTS);
        out.push_str(super::TEXT_IMPORTS);
        out.push_str(self.emit_case_table());
        out.push_str(&body);
        out
    }
}

/// `oracle.mjs` of a program.
pub fn build_oracle_mjs(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
) -> String {
    let mut js = JsEmitter::new(tir, rir, vir, nir, EmitSide::Server);
    js.no_pushdown = true;
    js.emit_oracle_module()
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    fn compile(
        path: &Path,
        migrations: Option<&Path>,
    ) -> (
        crate::tir::TirProgram,
        crate::rir::RirProgram,
        crate::vir::VirProgram,
        crate::nir::NirProgram,
        Option<crate::migrate::CompiledMigrationSet>,
    ) {
        let mut sources = crate::source::SourceMap::new();
        let (program, _) = crate::loader::load_program(&mut sources, path, migrations)
            .unwrap_or_else(|_| panic!("load `{}`", path.display()));
        let tir =
            crate::check::check(program).unwrap_or_else(|_| panic!("check `{}`", path.display()));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir)
            .unwrap_or_else(|_| panic!("lower `{}`", path.display()));
        let rir = crate::rir::build(&tir);
        let migs = crate::migrate::load_and_verify_migrations(&mut sources, path, migrations, &tir)
            .unwrap_or_else(|_| panic!("migrations of `{}`", path.display()));
        (tir, rir, vir, nir, migs)
    }

    /// Every drive program and script runs with each SQL policy decision
    /// checked against the general definition; output equals its golden.
    #[test]
    fn v07_oracle_drive_run() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let base = std::env::temp_dir().join(format!("noon_oracle_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        // (program, migrations, script, golden)
        let mut runs: Vec<(PathBuf, Option<PathBuf>, PathBuf, PathBuf)> = Vec::new();
        for dir in ["examples", "tests/drive"] {
            for entry in std::fs::read_dir(root.join(dir)).unwrap() {
                let p = entry.unwrap().path();
                if p.extension().is_none_or(|e| e != "12pm") {
                    continue;
                }
                let script = p.with_extension("drive");
                let golden = p.with_extension("out");
                if !script.exists() || !golden.exists() {
                    continue;
                }
                let mig = p.with_extension("").join("migrations");
                runs.push((p.clone(), mig.is_dir().then_some(mig), script, golden));
            }
        }
        for entry in std::fs::read_dir(root.join("tests/drive/v07")).unwrap() {
            let s = entry.unwrap().path();
            if s.extension().is_some_and(|e| e == "drive") {
                runs.push((
                    root.join("examples/screenplay.12pm"),
                    None,
                    s.clone(),
                    s.with_extension("out"),
                ));
            }
        }
        runs.sort();
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let mut built: Vec<(PathBuf, PathBuf)> = Vec::new();
        for (prog, mig, script, golden) in &runs {
            let dir = match built.iter().find(|(p, _)| p == prog) {
                Some((_, d)) => d.clone(),
                None => {
                    let d = base.join(prog.file_stem().unwrap());
                    let (tir, rir, vir, nir, migs) = compile(prog, mig.as_deref());
                    super::super::emit_oracle_bundle(&tir, &rir, &vir, &nir, migs.as_ref(), &d)
                        .unwrap();
                    built.push((prog.clone(), d.clone()));
                    d
                }
            };
            let out = std::process::Command::new(&node)
                .arg("--disable-warning=ExperimentalWarning")
                .arg(dir.join("drive_entry.mjs"))
                .arg(script)
                .env_remove("LD_LIBRARY_PATH")
                .output()
                .expect("run drive");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success(),
                "`{}` under the oracle failed:\n{stdout}{}",
                script.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            let want = std::fs::read_to_string(golden).unwrap();
            assert_eq!(stdout, want, "`{}` under the oracle", script.display());
        }
        let _ = std::fs::remove_dir_all(&base);
    }

    /// Builds `program` with the oracle, replaces `from` with `to` in
    /// `oracle.mjs` (breaking a general definition), runs `script`, and
    /// returns its stderr; the run must fail.
    fn broken_oracle_run(program: &str, script: &str, from: &str, to: &str, tag: &str) -> String {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let dir = std::env::temp_dir().join(format!("noon_oracle_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (tir, rir, vir, nir, migs) = compile(&root.join(program), None);
        super::super::emit_oracle_bundle(&tir, &rir, &vir, &nir, migs.as_ref(), &dir).unwrap();
        let oracle = std::fs::read_to_string(dir.join("oracle.mjs")).unwrap();
        let broken = oracle.replacen(from, to, 1);
        assert_ne!(oracle, broken, "`{from}` not in oracle.mjs");
        std::fs::write(dir.join("oracle.mjs"), broken).unwrap();
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let out = std::process::Command::new(&node)
            .arg("--disable-warning=ExperimentalWarning")
            .arg(dir.join("drive_entry.mjs"))
            .arg(root.join(script))
            .env_remove("LD_LIBRARY_PATH")
            .output()
            .unwrap();
        assert!(!out.status.success());
        let _ = std::fs::remove_dir_all(&dir);
        String::from_utf8_lossy(&out.stderr).into_owned()
    }

    /// A tag's presence column, decided by the tag's own read rule in the
    /// slice statement, is checked.
    #[test]
    fn v07_oracle_reports_tag_rule_disagreement() {
        let stderr = broken_oracle_run(
            "tests/drive/v07_oracle_members.12pm",
            "tests/drive/v07_oracle_members.drive",
            "function own_Pinned(__host, __viewer, action, __target) {\n",
            "function own_Pinned(__host, __viewer, action, __target) {\n  if (action === \"read\") return true;\n",
            "tag",
        );
        assert!(
            stderr.starts_with("noon: oracle: policy `Pinned.read` disagrees for row `")
                && stderr.contains("(sql false, general true)"),
            "{stderr}"
        );
    }

    /// A component's presence column, decided by the component's own read
    /// rule in the slice statement, is checked.
    #[test]
    fn v07_oracle_reports_component_rule_disagreement() {
        let stderr = broken_oracle_run(
            "tests/drive/v07_oracle_members.12pm",
            "tests/drive/v07_oracle_members.drive",
            "function own_Secret(__host, __viewer, action, __target) {\n",
            "function own_Secret(__host, __viewer, action, __target) {\n  if (action === \"read\") return false;\n",
            "component",
        );
        assert!(
            stderr.starts_with("noon: oracle: policy `Secret.read` disagrees for row `")
                && stderr.contains("(sql true, general false)"),
            "{stderr}"
        );
    }

    /// A tag write's own-rule check on the held row is checked.
    #[test]
    fn v07_oracle_reports_tag_write_disagreement() {
        let stderr = broken_oracle_run(
            "tests/drive/v07_oracle_members.12pm",
            "tests/drive/v07_oracle_members.drive",
            "function own_Pinned(__host, __viewer, action, __target) {\n",
            "function own_Pinned(__host, __viewer, action, __target) {\n  if (action === \"insert\") return false;\n",
            "tag_write",
        );
        assert!(
            stderr.starts_with("noon: oracle: policy `Pinned.insert` disagrees for row `")
                && stderr.contains("(sql true, general false)"),
            "{stderr}"
        );
    }

    /// A slice whose read rule mixes an `EXISTS` atom and a residual is
    /// checked.
    #[test]
    fn v07_oracle_reports_residual_disagreement() {
        let stderr = broken_oracle_run(
            "tests/drive/v07_policy_residual.12pm",
            "tests/drive/v07_policy_residual.drive",
            "function own_Project(__host, __viewer, action, __target) {\n",
            "function own_Project(__host, __viewer, action, __target) {\n  if (action === \"read\") return true;\n",
            "residual",
        );
        assert!(
            stderr.starts_with("noon: oracle: policy `Project.read` disagrees for row `")
                && stderr.contains("(sql false, general true)"),
            "{stderr}"
        );
    }

    /// The oracle reports a SQL decision that disagrees with the general one.
    #[test]
    fn v07_oracle_reports_disagreement() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let dir = std::env::temp_dir().join(format!("noon_oracle_bad_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (tir, rir, vir, nir, migs) = compile(&root.join("examples/screenplay.12pm"), None);
        super::super::emit_oracle_bundle(&tir, &rir, &vir, &nir, migs.as_ref(), &dir).unwrap();
        // Break the general definition of `Screenplay.read`.
        let oracle = std::fs::read_to_string(dir.join("oracle.mjs")).unwrap();
        let broken = oracle.replacen(
            "function policy_Screenplay(__host, __viewer, action, __target) {\n",
            "function policy_Screenplay(__host, __viewer, action, __target) {\n  if (action === \"read\") return false;\n",
            1,
        );
        assert_ne!(oracle, broken);
        std::fs::write(dir.join("oracle.mjs"), broken).unwrap();
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let out = std::process::Command::new(&node)
            .arg("--disable-warning=ExperimentalWarning")
            .arg(dir.join("drive_entry.mjs"))
            .arg(root.join("examples/screenplay.drive"))
            .env_remove("LD_LIBRARY_PATH")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(
            stderr.starts_with("noon: oracle: policy `Screenplay.read` disagrees for row `")
                && stderr.contains("(sql true, general false)"),
            "{stderr}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
