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
  return __host.sql.get(`SELECT 1 AS ok FROM "${tagTable}" WHERE "entity_id" = ?`, [idOf(entityId)]) !== null;
}
function __srvGetComp(__host, compTable, compName, entityId) {
  const row = __host.sql.get(`SELECT * FROM "${compTable}" WHERE "entity_id" = ?`, [idOf(entityId)]);
  return __normBools(compName, row);
}
function __srvGetRow(__host, sqlTable, tableName, id) {
  const row = __host.sql.get(`SELECT * FROM "${sqlTable}" WHERE "id" = ?`, [idOf(id)]);
  if (!row) return null;
  row.__noon_table = tableName;
  return __normBools(tableName, row);
}
function __srvAllRows(__host, sqlTable, tableName) {
  return __host.sql.all(`SELECT * FROM "${sqlTable}"`).map((row) => {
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

/// The general definition of a question by SQL table name, for the meaning
/// differential: `own` asks the table's own rules only. `undefined` when the
/// table has no general definition here (a `server` table).
const MEANING_JS: &str = r#"export function meaning(host, viewer, sqlTable, action, own, row) {
  const name = tableNames[sqlTable];
  const f = (own ? __OWN : __POLICY)[name];
  if (f === undefined) return undefined;
  return f(__raw(host), viewer, action, row);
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
        let consts_js = self.emit_consts();
        // Bind constants with `let` and expose `setConsts` so the meaning
        // differential can drive randomized constant values per database.
        for line in consts_js.lines() {
            if let Some(rest) = line.strip_prefix("export const ") {
                body.push_str("export let ");
                body.push_str(rest);
                body.push('\n');
            } else if let Some(rest) = line.strip_prefix("const ") {
                body.push_str("let ");
                body.push_str(rest);
                body.push('\n');
            } else {
                body.push_str(line);
                body.push('\n');
            }
        }
        body.push_str("export function setConsts(vals) {\n");
        for (i, c) in tir.consts.iter().enumerate() {
            body.push_str(&format!(
                "  if (vals && {i} < vals.length) {} = vals[{i}];\n",
                c.name
            ));
        }
        body.push_str("}\n");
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
                ast::ItemKind::Def(d) if d.tier == ast::DefTier::Shared => Some(d),
                _ => None,
            })
            .collect();
        defs.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        defs.dedup_by(|a, b| a.name.name == b.name.name);
        for d in defs {
            body.push_str(&self.emit_def(d, true));
            body.push('\n');
        }
        let mut predicates: Vec<usize> = (0..tir.predicates.len()).collect();
        predicates.sort_by(|a, b| tir.predicates[*a].name.cmp(&tir.predicates[*b].name));
        for p in predicates {
            let Some(&fid) = self.nir.predicate_fns.get(&p) else {
                continue;
            };
            let params = tir.predicates[p].params.clone();
            self.push_vars();
            let mut names = vec!["__host".to_string()];
            for (pn, pt) in &params {
                self.bind_var(pn, pt.clone());
                names.push(super::js::js_var(pn));
            }
            let b = self.nir_body(fid, FxCtx::Host, 2);
            self.pop_vars();
            body.push_str(&format!(
                "function predicate_{}({}) {{\n{b}\n}}\n\n",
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
                .map(|p| super::js::js_var(&func.locals[*p].name))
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
        body.push_str("};\n");
        body.push_str("export const tableNames = {\n");
        for &t in &tables {
            let n = tir.table_name(t);
            body.push_str(&format!("  {:?}: {n:?},\n", sql_table_name(n)));
        }
        for i in 0..tir.tags.len() {
            let n = &tir.tags[i].name;
            body.push_str(&format!("  {:?}: {n:?},\n", sql_table_name(n)));
        }
        body.push_str("};\n\n");
        body.push_str(MEANING_JS);
        body.push_str(HOOKS_JS);
        body.push_str(DERIVE_STEP_JS);
        body.push_str(&self.emit_nir_helpers());
        let mut out = String::new();
        out.push_str(super::CORE_IMPORTS);
        out.push_str(super::TEXT_IMPORTS);
        out.push_str("import { readSessionCookie } from \"./server_host.mjs\";\n");
        out.push_str(self.emit_case_table());
        out.push_str(&body);
        out
    }
}

/// The drive script loop's end, where the oracle's step check runs.
const DRIVER_LOOP_END: &str = "      throw new Error(`line ${lineNo + 1}: unknown drive command \\`${cmd}\\``);\n    }\n  }\n";

/// `driver.mjs` with the oracle's derive check after every script step.
pub fn driver_with_step_hook(driver: &str) -> String {
    assert!(
        driver.matches(DRIVER_LOOP_END).count() == 1,
        "drive loop end not found in driver.mjs"
    );
    driver.replacen(
        DRIVER_LOOP_END,
        "      throw new Error(`line ${lineNo + 1}: unknown drive command \\`${cmd}\\``);\n    }\n    await app.__oracleStep({ app, host, clients, raw, lineNo });\n  }\n",
        1,
    )
}

/// The relational derive check after each drive step: for every client, each
/// relational derive's incrementally maintained rows equal a full evaluation
/// over the client's rows and, while the client is in sync with the
/// database, the server's derive evaluator over a fresh load of the client's
/// route (statement text and the session row restored, so no counter or
/// later request sees it).
const DERIVE_STEP_JS: &str = r#"
let __lastReader = null;
export function reader(r) {
  __lastReader = r;
}
const __CLIENT_CMDS = new Set(["connect", "click", "input", "focus", "submit", "mutate", "action", "refresh", "hold", "release"]);
const __INSPECT_CMDS = new Set(["stats", "assert", "dom", "tags", "derive_stats", "reply", "path"]);
const __clientState = new Map();
const __checked = { full: new Set(), server: new Set() };
let __fp = null;
process.on("exit", () => {
  const names = (s) => [...s].sort().join(" ");
  process.stderr.write(`oracle: derives full=[${names(__checked.full)}] server=[${names(__checked.server)}]\n`);
});
function canon(v) {
  if (v === undefined) return "undefined";
  if (v === null) return "null";
  if (typeof v === "number") return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v === "bigint") return `${v}n`;
  if (typeof v === "string") return JSON.stringify(v);
  if (typeof v !== "object") return String(v);
  if (Array.isArray(v)) return `[${v.map(canon).join(",")}]`;
  if (v instanceof NoonMap) return `Map{${v.entries().map((e) => `${canon(e.key)}:${canon(e.value)}`).join(",")}}`;
  return `{${Object.keys(v).sort().map((k) => `${JSON.stringify(k)}:${canon(v[k])}`).join(",")}}`;
}
function __deriveFail(name, client, lineNo, what, a, b) {
  const cut = (s) => (s.length > 400 ? `${s.slice(0, 400)}...` : s);
  process.stderr.write(`noon: oracle: derive \`${name}\` disagrees for client \`${client}\` after line ${lineNo + 1} (${what}: ${cut(a)} vs ${cut(b)})\n`);
  process.exit(1);
}
function fingerprint(host) {
  const raw = host.sql.raw;
  const tables = raw.all("SELECT name FROM sqlite_master WHERE type = 'table' AND name NOT LIKE 'noon\\_%' ESCAPE '\\' AND name NOT LIKE 'sqlite\\_%' ESCAPE '\\' ORDER BY name");
  let out = "";
  for (const t of tables) {
    out += `${t.name}:${canon(raw.all(`SELECT * FROM "${t.name}" ORDER BY rowid`))};`;
  }
  return out;
}
function settled(c) {
  const s = c.session;
  return !c.holding && c.heldReplies.length === 0 && c.serving === null &&
    s.queue.length === 0 && s.inFlight === null && s.held.length === 0;
}
// Counts route loads applied to `store`.
function watch(store) {
  if (store.__oracleLoads !== undefined) return;
  store.__oracleLoads = 0;
  const apply = store.applyBatch;
  store.applyBatch = function (items) {
    if (items.some((i) => i.snapshot)) this.__oracleLoads += 1;
    return apply.call(this, items);
  };
}
// The server's render of the client's route: its reader, holding the derive
// values by key and the loaded counts, or null.
function serverDerives(app, host, c) {
  if (!c.path || c.lastStatus !== "ok") return null;
  const raw = host.sql.raw;
  const h = Object.create(host, { instant: { value: host.clock.now() } });
  const cookie = [...c.cookies.entries()].map(([k, v]) => `${k}=${v}`).join("; ");
  const session = readSessionCookie(app, h, cookie);
  const saved = session ? raw.get("SELECT token_hash, expires_at FROM noon_sessions WHERE token_hash = ?", [session.tokenHash]) : null;
  try {
    const viewer = app.resolveViewer(h, session);
    const matched = app.matchRoute(c.path);
    if (!matched || matched.badRequest) return null;
    if (app.checkRouteAuthGate(matched, viewer) !== null) return null;
    const snap = app.loadRouteSnapshot(h, viewer, matched);
    if (snap.status !== "ok" || snap.route !== c.store.route) return null;
    __lastReader = null;
    app.renderRouteSSR(matched, snap);
    return __lastReader;
  } finally {
    if (saved) raw.run("UPDATE noon_sessions SET expires_at = ? WHERE token_hash = ?", [saved.expires_at, saved.token_hash]);
  }
}
export async function step({ app, host, clients, raw, lineNo }) {
  const sp = raw.search(/\s/);
  const cmd = sp < 0 ? raw : raw.slice(0, sp);
  if (__INSPECT_CMDS.has(cmd)) return;
  const actor = __CLIENT_CMDS.has(cmd) ? raw.slice(sp + 1).trim().split(/\s+/)[0] : null;
  const fp = fingerprint(host);
  const unchanged = fp === __fp && cmd !== "clock" && cmd !== "advance";
  __fp = fp;
  for (const c of clients.values()) {
    let st = __clientState.get(c.name);
    // A new store is a page load in this step.
    const fresh = !st || st.store !== c.store;
    const loaded = fresh || c.store.__oracleLoads !== st.loads;
    watch(c.store);
    const ok = settled(c);
    // The acting client's own writes reach it in reply frames; any other
    // client is in sync only while the database is unchanged.
    let synced;
    if (c.name === actor) synced = ok && (loaded || st.synced);
    else synced = ok && !fresh && st.synced && unchanged;
    __clientState.set(c.name, (st = { store: c.store, loads: c.store.__oracleLoads, synced }));

    const nodes = [...c.store.derives.values()].filter((n) => n.kind === "relational" || n.kind === "relational_count");
    for (const node of nodes) {
      const mine = node.kind === "relational" ? node.rows : node.count;
      let full;
      if (node.kind === "relational") {
        full = node.spec.computeFull(c.store);
      } else {
        full = 0;
        for (const r of node.spec.fetchSource(c.store)) if (node.spec.matches(r, c.store)) full += 1;
      }
      if (canon(mine) !== canon(full)) __deriveFail(node.name, c.name, lineNo, "incremental vs full", canon(mine), canon(full));
      __checked.full.add(node.name);
    }
    // A count loaded as a slice is server-computed: its value is compared with
    // the count of a fresh load.
    const aggs = [...c.store.derives.values()].filter((n) => n.kind === "aggregate");
    // A `Query` slice is server-computed: its rows are compared with a fresh
    // load's, never with a local evaluation.
    const queries = [...c.store.derives.values()].filter((n) => n.kind === "query_slice");
    if (!synced || (nodes.length === 0 && aggs.length === 0 && queries.length === 0)) continue;
    const reader = serverDerives(app, host, c);
    if (reader === null) continue;
    const memos = reader.memos;
    for (const node of aggs) {
      if (!reader.hasAggregate(node.key)) continue;
      const theirs = reader.getAggregate(node.key);
      if (canon(node.value) !== canon(theirs)) __deriveFail(node.name, c.name, lineNo, "client vs server", canon(node.value), canon(theirs));
      __checked.full.add(node.name);
      __checked.server.add(node.name);
    }
    for (const node of nodes) {
      if (node.spec.usesLocal || !memos.has(node.key)) continue;
      const mine = node.kind === "relational" ? node.rows : node.count;
      const theirs = memos.get(node.key);
      if (canon(mine) !== canon(theirs)) __deriveFail(node.name, c.name, lineNo, "client vs server", canon(mine), canon(theirs));
      __checked.server.add(node.name);
    }
    for (const node of queries) {
      if (!memos.has(node.key)) continue;
      const mine = node.first ? (node.rows[0] ?? null) : node.rows;
      const theirs = memos.get(node.key);
      if (canon(mine) !== canon(theirs)) __deriveFail(node.name, c.name, lineNo, "client vs server", canon(mine), canon(theirs));
      __checked.server.add(node.name);
    }
  }
}
"#;

/// `oracle.mjs` of a program.
pub fn build_oracle_mjs(tir: &TirProgram, rir: &RirProgram, nir: &NirProgram) -> String {
    let mut js = JsEmitter::new(tir, rir, nir, EmitSide::Server);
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

    /// Reads the JSON Lines of the Lean `meaning-diff` executable and asks
    /// the oracle's general definition every question it answered, on the
    /// same database and viewers: `node SCRIPT BUNDLE_DIR JSONL`.
    const MEANING_DIFF_JS: &str = r#"import { DatabaseSync } from "node:sqlite";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const [bundle, jsonl] = process.argv.slice(2);
const oracle = await import(pathToFileURL(path.resolve(bundle, "oracle.mjs")).href);
const schema = fs.readFileSync(path.join(bundle, "schema.sql"), "utf8");
const lines = fs.readFileSync(jsonl, "utf8").split("\n").filter((l) => l.length > 0);
const head = JSON.parse(lines[0]);
const tables = new Map(head.tables.map((t) => [t.name, t]));
const rowTable = (t) => (tables.get(t).kind === "tag" ? tables.get(t).parent : t);
let databases = 0, decisions = 0, unanswered = 0;
for (const line of lines.slice(1)) {
  const rec = JSON.parse(line);
  if (rec.done) {
    if (rec.databases !== databases) throw new Error(`expected ${rec.databases} databases, read ${databases}`);
    break;
  }
  databases += 1;
  if (Array.isArray(rec.consts) && typeof oracle.setConsts === "function") {
    oracle.setConsts(rec.consts);
  }
  const db = new DatabaseSync(":memory:");
  db.exec(schema);
  db.exec("PRAGMA foreign_keys = OFF");
  for (const t of head.tables) {
    for (const row of rec.db[t.name] ?? []) {
      const cols = Object.keys(row);
      const kinds = new Map(t.cols.map((c) => [c.name, c.kind]));
      const vals = cols.map((c) => {
        const v = row[c];
        if (v === null) return null;
        const k = kinds.get(c);
        if (k === "bool") return v ? 1n : 0n;
        if (k === "int") return BigInt(v);
        return v;
      });
      const qCols = cols.map((c) => `"${c.replaceAll('"', '""')}"`);
      db.prepare(`INSERT INTO "${t.name.replaceAll('"', '""')}"(${qCols.join(", ")}) VALUES (${cols.map(() => "?").join(", ")})`).run(...vals);
    }
  }
  const raw = {
    get(q, p = []) { const r = db.prepare(q).get(...p); return r === undefined ? null : r; },
    all(q, p = []) { return db.prepare(q).all(...p); },
  };
  const host = { sql: { raw } };
  const norm = (t, r) => {
    const out = { ...r, __noon_table: oracle.tableNames[t] };
    for (const c of tables.get(t).cols) {
      if (c.kind === "bool" && out[c.name] !== null && out[c.name] !== undefined) out[c.name] = Boolean(out[c.name]);
    }
    return out;
  };
  const rowsOf = (t) => db.prepare(`SELECT * FROM "${t.replaceAll('"', '""')}" ORDER BY rowid`).all().map((r) => norm(t, r));
  const viewers = rec.viewers.map((id) => {
    if (id === null) return null;
    const u = db.prepare(`SELECT * FROM "${head.auth.replaceAll('"', '""')}" WHERE "id" = ?`).get(id);
    return { id, user: norm(head.auth, u) };
  });
  head.questions.forEach((q, qi) => {
    const ans = rec.answers[qi];
    if (ans === null) return;
    const subjects = rowsOf(rowTable(q.table));
    rec.viewers.forEach((vid, vi) => {
      subjects.forEach((r, ri) => {
        const got = oracle.meaning(host, viewers[vi], q.table, q.action, q.own, r);
        if (got === undefined) { unanswered += 1; return; }
        decisions += 1;
        const want = ans[vi][ri] === "1";
        if (got !== want) {
          process.stderr.write(`meaning: ${q.table}.${q.action}${q.own ? " (own)" : ""} disagrees on database ${databases}, viewer ${vid}, row ${r.id ?? r.entity_id}: lean ${want}, oracle ${got}\n${line}\n`);
          process.exit(1);
        }
      });
    });
  });
  db.close();
}
process.stdout.write(`meaning: ${databases} databases, ${decisions} decisions agree, ${unanswered} without a general definition\n`);
"#;

    /// The meaning differential (Spec 0008 §5.4), oracle side: with
    /// `NOON_MEANING_DIR` holding `NAME.jsonl` from `meaning-diff` for golden
    /// programs, every answer of the Lean `meaning` equals the oracle's.
    /// Without it the test has nothing to compare and passes.
    #[test]
    fn v08_meaning_differential() {
        let Ok(dir) = std::env::var("NOON_MEANING_DIR") else {
            return;
        };
        let dir = PathBuf::from(dir);
        // Relative to the working directory: the crate root under `cargo test`,
        // the source tree in `checks.proofs`.
        let root = Path::new(".");
        let base = std::env::temp_dir().join(format!("noon_meaning_{}", std::process::id()));
        std::fs::create_dir_all(&base).unwrap();
        let script = base.join("meaning.mjs");
        std::fs::write(&script, MEANING_DIFF_JS).unwrap();
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let mut compared = 0;
        for d in ["examples", "tests/drive", "tests/plan"] {
            let mut ps: Vec<PathBuf> = std::fs::read_dir(root.join(d))
                .unwrap()
                .map(|e| e.unwrap().path())
                .filter(|p| p.extension().is_some_and(|e| e == "noon"))
                .collect();
            ps.sort();
            for p in ps {
                let name = p.file_stem().unwrap().to_string_lossy().into_owned();
                let jsonl = dir.join(format!("{name}.jsonl"));
                if !jsonl.exists() {
                    continue;
                }
                let out_dir = base.join(&name);
                let (tir, rir, vir, nir, migs) = compile(&p, None);
                super::super::emit_oracle_bundle(&tir, &rir, &vir, &nir, migs.as_ref(), &out_dir)
                    .unwrap();
                let out = std::process::Command::new(&node)
                    .arg("--disable-warning=ExperimentalWarning")
                    .arg(&script)
                    .arg(&out_dir)
                    .arg(&jsonl)
                    .env_remove("LD_LIBRARY_PATH")
                    .output()
                    .expect("run node");
                assert!(
                    out.status.success(),
                    "`{name}`: {}{}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                );
                eprint!("{name}: {}", String::from_utf8_lossy(&out.stdout));
                compared += 1;
            }
        }
        assert!(
            compared > 0,
            "no meaning-diff output in `{}`",
            dir.display()
        );
        let _ = std::fs::remove_dir_all(&base);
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
                if p.extension().is_none_or(|e| e != "noon") {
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
                    root.join("examples/screenplay.noon"),
                    None,
                    s.clone(),
                    s.with_extension("out"),
                ));
            }
        }
        runs.sort();
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let mut built: Vec<(PathBuf, PathBuf)> = Vec::new();
        let mut full = std::collections::BTreeSet::new();
        let mut server = std::collections::BTreeSet::new();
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
            let stderr = String::from_utf8_lossy(&out.stderr);
            let line = stderr
                .lines()
                .find_map(|l| l.strip_prefix("oracle: derives full=["))
                .unwrap_or_else(|| panic!("`{}`: no derive summary", script.display()));
            let (f, s) = line.split_once("] server=[").unwrap();
            full.extend(f.split_whitespace().map(String::from));
            server.extend(s.trim_end_matches(']').split_whitespace().map(String::from));
        }
        // Every relational derive of the corpus was compared, incremental
        // against full and client against server, in some step.
        // `Query` slice derives are compared client against server only.
        let mut corpus = std::collections::BTreeSet::new();
        let mut queries = std::collections::BTreeSet::new();
        for (_, d) in &built {
            let client = std::fs::read_to_string(d.join("client.mjs")).unwrap();
            for (pat, query) in [
                ("evalRelationalDerive(\"", false),
                ("evalRelationalCountDerive(\"", false),
                ("evalQuerySliceDerive(\"", true),
            ] {
                for (i, _) in client.match_indices(pat) {
                    let rest = &client[i + pat.len()..];
                    let name = rest[..rest.find('"').unwrap()].to_string();
                    if query {
                        queries.insert(name);
                    } else {
                        corpus.insert(name);
                    }
                }
            }
        }
        assert!(corpus.len() >= 20, "{corpus:?}");
        assert_eq!(full, corpus);
        let both: std::collections::BTreeSet<String> = corpus.union(&queries).cloned().collect();
        assert_eq!(server, both);
        let _ = std::fs::remove_dir_all(&base);
    }

    /// Builds `program` with the oracle, replaces `from` with `to` in
    /// `oracle.mjs` (breaking a general definition), runs `script`, and
    /// returns its stderr; the run must fail.
    fn broken_oracle_run(program: &str, script: &str, from: &str, to: &str, tag: &str) -> String {
        broken_bundle_run(program, script, "oracle.mjs", from, to, tag)
    }

    /// Builds `program` with the oracle, replaces `from` with `to` in the
    /// bundle's `file`, runs `script`, and returns its stderr; the run must
    /// fail.
    fn broken_bundle_run(
        program: &str,
        script: &str,
        file: &str,
        from: &str,
        to: &str,
        tag: &str,
    ) -> String {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let dir = std::env::temp_dir().join(format!("noon_oracle_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (tir, rir, vir, nir, migs) = compile(&root.join(program), None);
        super::super::emit_oracle_bundle(&tir, &rir, &vir, &nir, migs.as_ref(), &dir).unwrap();
        let text = std::fs::read_to_string(dir.join(file)).unwrap();
        let broken = text.replacen(from, to, 1);
        assert_ne!(text, broken, "`{from}` not in {file}");
        std::fs::write(dir.join(file), broken).unwrap();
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

    /// A relational derive whose incremental maintenance drops its row
    /// changes disagrees with its full evaluation.
    #[test]
    fn v07_oracle_reports_incremental_derive_disagreement() {
        let stderr = broken_bundle_run(
            "examples/screenplay.noon",
            "examples/screenplay.drive",
            "client.mjs",
            "for (const d of outDeltas) applySorted(node.rows, d, cmp);",
            "",
            "incremental",
        );
        assert!(
            stderr.starts_with("noon: oracle: derive `OrderedBlocks` disagrees for client `")
                && stderr.contains("(incremental vs full: "),
            "{stderr}"
        );
    }

    /// A server derive evaluator that loses its order disagrees with the
    /// client's rows.
    #[test]
    fn v07_oracle_reports_server_derive_disagreement() {
        let stderr = broken_bundle_run(
            "tests/drive/v07_policy_join.noon",
            "tests/drive/v07_policy_join.drive",
            "server.mjs",
            "      const __rows = __store.getRows(\"Project\");\n      return __rows;",
            "      const __rows = __store.getRows(\"Project\");\n      return [...__rows].reverse();",
            "server_derive",
        );
        assert!(
            stderr.starts_with(
                "noon: oracle: derive `AllProjects` disagrees for client `alice` after line 11 (client vs server: "
            ),
            "{stderr}"
        );
    }

    /// A tag's presence column, decided by the tag's own read rule in the
    /// slice statement, is checked.
    #[test]
    fn v07_oracle_reports_tag_rule_disagreement() {
        let stderr = broken_oracle_run(
            "tests/drive/v07_oracle_members.noon",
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
            "tests/drive/v07_oracle_members.noon",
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
            "tests/drive/v07_oracle_members.noon",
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
            "tests/drive/v07_policy_residual.noon",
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
        let (tir, rir, vir, nir, migs) = compile(&root.join("examples/screenplay.noon"), None);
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
