//! `noon plan` human- and agent-readable compilation report.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{self, ColumnModifier, PolicyAudience, PolicyEffect};
use crate::migrate::CompiledMigrationSet;
use crate::nir::{
    CountForm, CountNode, CountPart, Effect, Expr, ExprKind, Function, NirProgram, OwnerKind,
    ServerPlan, Stmt, WriteKind,
};
use crate::nir_interp::json_string;
use crate::rir::{RirProgram, sql_table_name};
use crate::source::SourceMap;
use crate::tir::{PolicyTarget, TableRef, TirProgram, Ty};
use crate::vir::VirProgram;

#[allow(clippy::too_many_arguments)]
pub fn format_plan(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
    server: &ServerPlan,
    migrations: Option<&CompiledMigrationSet>,
    sources: &SourceMap,
) -> String {
    let loaded_files = sources.loaded_rel_paths();
    let has_auth = tir.auth_user.is_some();
    let mut out = String::new();
    out.push_str(&format!("schema_version: {}\n", rir.schema_version));
    if loaded_files.len() > 1 {
        out.push_str(&format!("files: {}\n", loaded_files.join(", ")));
    }
    out.push_str(&format!(
        "tables: {} scopes, {} entities, {} components, {} tags\n",
        tir.scopes.len(),
        tir.entities.len(),
        tir.components.len(),
        tir.tags.len()
    ));
    if let Some(u_idx) = tir.auth_user {
        out.push_str(&format!(
            "auth: {} (noon_sessions)\n",
            tir.entities[u_idx].name
        ));
        out.push_str(&format!(
            "viewer wire: [{}]\n",
            server.viewer_wire.join(", ")
        ));
    }
    out.push_str(&format!(
        "statement table: {} statements\n",
        server.stmts.len()
    ));

    if !tir.server_actions.is_empty() {
        out.push('\n');
        out.push_str(&format!("server actions ({}):\n", tir.server_actions.len()));
        let mut action_idxs: Vec<usize> = (0..tir.server_actions.len()).collect();
        action_idxs.sort_by(|a, b| {
            tir.server_actions[*a]
                .name
                .cmp(&tir.server_actions[*b].name)
        });
        for idx in action_idxs {
            let action = &tir.server_actions[idx];
            let params: Vec<String> = action
                .params
                .iter()
                .map(|(n, ty)| format!("{n}: {}", ty.display(tir)))
                .collect();
            let sig = if params.is_empty() {
                format!("{} -> {}", action.name, action.ret.display(tir))
            } else {
                format!(
                    "{}({}) -> {}",
                    action.name,
                    params.join(", "),
                    action.ret.display(tir)
                )
            };
            let policy_summary = summarize_action_policy(tir, idx);
            let mut caps = Vec::new();
            if action.uses_password {
                caps.push("Password");
            }
            if action.uses_session {
                caps.push("Session");
            }
            let cap_suffix = if caps.is_empty() {
                String::new()
            } else {
                format!(" [{}]", caps.join(", "))
            };
            out.push_str(&format!(
                "  - {sig} (policy: {policy_summary}){cap_suffix}\n"
            ));
            if !action.reveals.is_empty() {
                out.push_str(&format!("    reveals [{}]\n", reveal_list(tir, action)));
            }
            let func = &nir.functions[nir.action_fns[&idx]];
            let part = |p| server.count_part(OwnerKind::ServerAction, &action.name, p);
            let viewer = server.viewer_form(has_auth);
            let total = viewer.clone().then(part(CountPart::Total));
            let parts = [
                ("viewer", viewer),
                ("transaction", part(CountPart::Transaction)),
                ("body", part(CountPart::Body)),
            ];
            write_entry_details(
                &mut out,
                tir,
                nir,
                server,
                &total,
                &parts,
                OwnerKind::ServerAction,
                &action.name,
                &action.params,
                func,
            );
            write_routes(&mut out, tir, rir, nir, func);
        }
    }

    out.push('\n');
    out.push_str(&format_reveal_points(tir));

    if !tir.mutations.is_empty() {
        out.push('\n');
        out.push_str(&format!("mutations ({}):\n", tir.mutations.len()));
        let mut idxs: Vec<usize> = (0..tir.mutations.len()).collect();
        idxs.sort_by(|a, b| tir.mutations[*a].name.cmp(&tir.mutations[*b].name));
        for idx in idxs {
            let m = &tir.mutations[idx];
            let params: Vec<String> = m
                .params
                .iter()
                .map(|(n, ty)| format!("{n}: {}", ty.display(tir)))
                .collect();
            if params.is_empty() {
                out.push_str(&format!("  mutation {}\n", m.name));
            } else {
                out.push_str(&format!("  mutation {}({})\n", m.name, params.join(", ")));
            }
            let mut parts = Vec::new();
            if has_auth {
                parts.push(("viewer", server.viewer_form(true)));
            }
            parts.push(("envelope", CountForm::stmts(6)));
            parts.push(("body", server.count(OwnerKind::Mutation, &m.name)));
            write_entry_details(
                &mut out,
                tir,
                nir,
                server,
                &sum(&parts),
                &parts,
                OwnerKind::Mutation,
                &m.name,
                &m.params,
                &nir.functions[nir.mutation_fns[&idx]],
            );
            write_routes(
                &mut out,
                tir,
                rir,
                nir,
                &nir.functions[nir.mutation_fns[&idx]],
            );
        }
    }

    let mut view_decls: Vec<Option<&ast::ViewDecl>> = vec![None; tir.views.len()];
    for item in &tir.ast.items {
        if let ast::ItemKind::View(v) = &item.kind
            && let Some(&idx) = tir.view_by_name.get(&v.name.name)
        {
            view_decls[idx] = Some(v);
        }
    }

    for (r_idx, route) in rir.routes.iter().enumerate() {
        out.push('\n');
        let template = tir
            .routes
            .get(r_idx)
            .map_or(route.path.as_str(), |r| r.template.as_str());
        out.push_str(&format!("route {template} -> {}\n", route.view_name));
        if let Some(r) = tir.routes.get(r_idx)
            && !r.query.is_empty()
        {
            let qs: Vec<String> = r
                .query
                .iter()
                .map(|q| {
                    format!(
                        "{}: {} = {}",
                        q.name,
                        q.ty.display(tir),
                        query_default_text(tir, &q.ty, &q.default)
                    )
                })
                .collect();
            out.push_str(&format!("  query params: {}\n", qs.join(", ")));
        }

        let tr = tir.routes.get(r_idx);
        for (kind_str, gate) in [
            ("unauthenticated", tr.and_then(|r| r.unauth_gate.as_ref())),
            ("authenticated", tr.and_then(|r| r.auth_gate.as_ref())),
        ] {
            let Some(gate) = gate else {
                continue;
            };
            let cond = match &gate.cond {
                Some(c) => format!(" if {}", guard_noon(tir, c)),
                None => String::new(),
            };
            out.push_str(&format!(
                "  auth gate: {kind_str}{cond} -> {}\n",
                gate.target_url
            ));
        }

        // The route's own statements: one per hoisted guard, then the slices.
        let mut nodes = Vec::new();
        if let Some(t) = server.tree(OwnerKind::Route, &route.path) {
            flatten_seq(t, &mut nodes);
        }
        let n_guards = route.hoisted_guards.len().min(nodes.len());
        let guards_form = server.count_tree(&CountNode::Seq(nodes[..n_guards].to_vec()));
        let slices_form = server.count_tree(&CountNode::Seq(nodes[n_guards..].to_vec()));
        let mut parts = Vec::new();
        if has_auth {
            parts.push(("viewer", server.viewer_form(true)));
        }
        let redirected = has_auth
            && tr
                .and_then(|r| r.auth_gate.as_ref())
                .is_some_and(|g| g.cond.is_none());
        if !redirected {
            let tx = if server.statements(OwnerKind::Route, &route.path).is_empty() {
                0
            } else {
                2
            };
            parts.push(("transaction", CountForm::stmts(tx)));
            parts.push(("guards", guards_form));
            parts.push(("slices", slices_form));
        }
        out.push_str(&format!(
            "  statements: {}\n",
            count_line(&sum(&parts), &parts)
        ));

        out.push_str(&format!(
            "  hoisted guards ({}):\n",
            route.hoisted_guards.len()
        ));
        for (i, g) in route.hoisted_guards.iter().enumerate() {
            let predicates = if g.predicates.is_empty() {
                "inline policy".to_string()
            } else {
                g.predicates.join(", ")
            };
            out.push_str(&format!(
                "    - {}.read ({}) via {}\n",
                g.target_name, g.param_name, predicates
            ));
            if let Some(n) = nodes.get(i) {
                for id in node_statements(server, n) {
                    out.push_str(&format!("      sql: {}\n", server.stmts[id]));
                }
            }
        }

        out.push_str(&format!(
            "  read-revocation deps: {}\n",
            if route.read_revocation_deps.is_empty() {
                "none".to_string()
            } else {
                route.read_revocation_deps.join(", ")
            }
        ));
        out.push_str(&format!(
            "  write-policy deps: {}\n",
            if route.write_policy_deps.is_empty() {
                "none".to_string()
            } else {
                route.write_policy_deps.join(", ")
            }
        ));

        if !route.pruned_components.is_empty() {
            out.push_str(&format!(
                "  pruned unused components: {}\n",
                route.pruned_components.join(", ")
            ));
        }

        out.push_str(&format!("  slices ({}):\n", route.slices.len()));
        for (i, s) in route.slices.iter().enumerate() {
            out.push_str(&format!("    {}. {}\n", i + 1, s.name));
            if let Some(c) = &s.branch {
                out.push_str(&format!("       when: {}\n", branch_noon(tir, c)));
            }
            out.push_str(&format!("       sql: {}\n", s.sql));
            out.push_str(&format!("       wire: [{}]\n", s.wire_tuple.join(", ")));
            out.push_str(&format!("       index: {}\n", s.index_used));
            out.push_str(&format!("       maintenance: {}\n", s.maintenance));
            let per_row = s.row_by_row_policies();
            if !per_row.is_empty() {
                let mut ids: Vec<usize> = Vec::new();
                for name in &per_row {
                    for id in server.statements(OwnerKind::Policy, name) {
                        if !ids.contains(&id) {
                            ids.push(id);
                        }
                    }
                }
                if ids.is_empty() {
                    out.push_str("       policy statements (row by row): none\n");
                } else {
                    out.push_str("       policy statements (row by row):\n");
                    for id in ids {
                        out.push_str(&format!("         sql: {}\n", server.stmts[id]));
                    }
                }
            }
        }

        out.push_str(&format!(
            "  index warnings: {}\n",
            route.index_warnings.len()
        ));
        for w in &route.index_warnings {
            out.push_str(&format!("    - {w}\n"));
        }

        if let Some(&root_view_idx) = tir.view_by_name.get(&route.view_name) {
            let keys = collect_route_keys(tir, &view_decls, sources, root_view_idx);
            write_route_keys(&mut out, &keys);
        }
    }

    if !rir.derives.is_empty() {
        out.push('\n');
        out.push_str(&format!("derives ({}):\n", rir.derives.len()));
        for d in &rir.derives {
            let deps = if d.deps.is_empty() {
                String::new()
            } else {
                format!(" [deps: {}]", d.deps.join(", "))
            };
            out.push_str(&format!("  - {}: {}{deps}\n", d.name, d.mode));
        }
    }

    if let Some(mset) = migrations {
        out.push('\n');
        let head = mset
            .head()
            .map(|m| format!(" (head: {}_{})", m.version, m.name))
            .unwrap_or_default();
        out.push_str(&format!("migrations: {}{head}\n", mset.migrations.len()));
        for m in &mset.migrations {
            let mut tags = vec![m.risk.as_str().to_string()];
            if !m.rebuild_tables.is_empty() {
                let r: Vec<&str> = m.rebuild_tables.iter().map(String::as_str).collect();
                tags.push(format!("rebuild: {}", r.join(", ")));
            }
            if m.exposes_server_data {
                tags.push("exposes server data to clients".to_string());
            }
            let sha_short = &m.checksum[..8.min(m.checksum.len())];
            let step_word = if m.step_count == 1 { "step" } else { "steps" };
            out.push_str(&format!(
                "  {}_{} [{}] (sha256:{sha_short}, {} {step_word})\n",
                m.version,
                m.name,
                tags.join(", "),
                m.step_count
            ));
        }
    }

    if !tir.seeds.is_empty() {
        out.push('\n');
        out.push_str("seeds:\n");
        let mut seed_idxs: Vec<usize> = (0..tir.seeds.len()).collect();
        seed_idxs.sort_by(|a, b| tir.seeds[*a].name.cmp(&tir.seeds[*b].name));
        for s_idx in seed_idxs {
            let seed = &tir.seeds[s_idx];
            let kw = if seed.is_bootstrap {
                "bootstrap seed"
            } else {
                "seed"
            };
            let prof = if seed.is_bootstrap {
                "prod"
            } else {
                "dev/test"
            };
            let params: Vec<String> = seed
                .params
                .iter()
                .map(|(n, ty, _)| format!("{n}: {}", ty.display(tir)))
                .collect();
            let param_part = if params.is_empty() {
                String::new()
            } else {
                format!("({})", params.join(", "))
            };
            let ret_part = if seed.ret == Ty::Unit {
                String::new()
            } else {
                format!(" -> {}", seed.ret.display(tir))
            };
            out.push_str(&format!(
                "  {kw} {}{param_part} [{prof}]{ret_part}\n",
                seed.name
            ));
            if !seed.applies.is_empty() {
                let list: Vec<&str> = seed.applies.iter().map(String::as_str).collect();
                out.push_str(&format!("    applies: {}\n", list.join(", ")));
            }
            if !seed.transitive_writes.is_empty() {
                let writes: BTreeSet<String> = seed
                    .transitive_writes
                    .iter()
                    .map(|&tref| sql_table_name(tir.table_name(tref)))
                    .collect();
                let list: Vec<&str> = writes.iter().map(String::as_str).collect();
                out.push_str(&format!("    writes: {}\n", list.join(", ")));
            }
            if seed.may_hash {
                if seed.uses_password_hash_direct && seed.uses_password_hash_via.is_empty() {
                    out.push_str("    uses: Password.hash\n");
                } else if seed.uses_password_hash_direct {
                    let via: Vec<&str> = seed
                        .uses_password_hash_via
                        .iter()
                        .map(String::as_str)
                        .collect();
                    out.push_str(&format!(
                        "    uses: Password.hash, Password.hash (via {})\n",
                        via.join(", ")
                    ));
                } else {
                    let via: Vec<&str> = seed
                        .uses_password_hash_via
                        .iter()
                        .map(String::as_str)
                        .collect();
                    out.push_str(&format!(
                        "    uses: Password.hash (via {})\n",
                        via.join(", ")
                    ));
                }
            }
        }
    }

    out.push('\n');
    out.push_str(&format!(
        "css: {} atomic rules, {} bytes\n",
        vir.rule_count, vir.byte_count
    ));
    out
}

/// A server action's `reveals` entries in the order written.
/// A route guard condition in Noon syntax, with every compound operand
/// parenthesized as in its JavaScript.
fn guard_noon(tir: &TirProgram, e: &crate::tir::GuardExpr) -> String {
    use crate::tir::{GuardCmp, GuardExpr as G};
    let operand = |x: &G| {
        if matches!(x, G::Not(_) | G::And(..) | G::Or(..) | G::Cmp(..)) {
            format!("({})", guard_noon(tir, x))
        } else {
            guard_noon(tir, x)
        }
    };
    match e {
        G::Int(n) => n.to_string(),
        G::Bool(b) => b.to_string(),
        G::Str(s) => json_string(s),
        G::Variant(ei, vi) => format!(
            "{}::{}",
            tir.enums[*ei].name, tir.enums[*ei].variants[*vi].name
        ),
        G::None => "None".into(),
        G::Param(n) => n.clone(),
        G::Const(i) => tir.consts[*i].name.clone(),
        G::Neg(x) => format!("-{}", operand(x)),
        G::Not(x) => format!("!{}", operand(x)),
        G::And(a, b) => format!("{} && {}", operand(a), operand(b)),
        G::Or(a, b) => format!("{} || {}", operand(a), operand(b)),
        G::Cmp(op, _, a, b) => {
            let op = match op {
                GuardCmp::Eq => "==",
                GuardCmp::Ne => "!=",
                GuardCmp::Lt => "<",
                GuardCmp::Le => "<=",
                GuardCmp::Gt => ">",
                GuardCmp::Ge => ">=",
            };
            format!("{} {op} {}", operand(a), operand(b))
        }
    }
}

/// A slice's branch condition in Noon syntax, with every compound operand
/// parenthesized.
fn branch_noon(tir: &TirProgram, c: &crate::sql_predicate::BranchCond) -> String {
    use crate::sql_predicate::BranchCond as C;
    use crate::tir::GuardExpr as G;
    let operand = |x: &C| {
        let compound = match x {
            C::And(_) | C::Or(_) => true,
            C::Guard(g) => matches!(g, G::And(..) | G::Or(..)),
            _ => false,
        };
        if compound {
            format!("({})", branch_noon(tir, x))
        } else {
            branch_noon(tir, x)
        }
    };
    match c {
        C::Guard(g) => guard_noon(tir, g),
        C::ViewerPresent => "Viewer.current() != None".into(),
        C::ViewerAbsent => "Viewer.current() == None".into(),
        C::And(xs) => xs.iter().map(operand).collect::<Vec<_>>().join(" && "),
        C::Or(xs) => xs.iter().map(operand).collect::<Vec<_>>().join(" || "),
    }
}

/// A query parameter's default in Noon syntax.
fn query_default_text(tir: &TirProgram, ty: &Ty, v: &crate::query_codec::QVal) -> String {
    use crate::query_codec::QVal;
    match (v, ty) {
        (QVal::Str(s), _) => json_string(s),
        (QVal::Int(n), _) => n.to_string(),
        (QVal::Bool(b), _) => b.to_string(),
        (QVal::Enum(i), Ty::Enum(e)) => {
            format!(
                "{}::{}",
                tir.enums[*e].name, tir.enums[*e].variants[*i].name
            )
        }
        _ => "None".into(),
    }
}

fn reveal_list(tir: &TirProgram, action: &crate::tir::ServerActionInfo) -> String {
    let names: Vec<String> = action.reveals.iter().map(|s| s.display(tir)).collect();
    names.join(", ")
}

/// The `reveal points` section: server actions by name (each one's
/// `reveals` entries, then its `Password.verify?` call sites in source
/// order), then the policy questions that read `server` data, by table and
/// action.
fn format_reveal_points(tir: &TirProgram) -> String {
    let mut lines = action_reveal_points(tir);
    for (question, reads) in crate::check::confine::policy_reveal_points(tir) {
        lines.push(format!("policy {question}: reads {}", reads.join(", ")));
    }
    if lines.is_empty() {
        return "reveal points: none\n".into();
    }
    let mut out = format!("reveal points ({}):\n", lines.len());
    for l in lines {
        out.push_str(&format!("  - {l}\n"));
    }
    out
}

/// The server actions' reveal points: each action's `reveals` entry, then
/// its `Password.verify?` call sites, actions by name.
pub(crate) fn action_reveal_points(tir: &TirProgram) -> Vec<String> {
    let mut lines = Vec::new();
    let mut idxs: Vec<usize> = (0..tir.server_actions.len()).collect();
    idxs.sort_by(|a, b| {
        tir.server_actions[*a]
            .name
            .cmp(&tir.server_actions[*b].name)
    });
    for idx in idxs {
        let action = &tir.server_actions[idx];
        if !action.reveals.is_empty() {
            lines.push(format!(
                "server action {}: reveals [{}]",
                action.name,
                reveal_list(tir, action)
            ));
        }
        for site in &action.verify_reveals {
            let mut names: Vec<String> = site.iter().map(|s| s.display(tir)).collect();
            names.sort();
            lines.push(format!(
                "server action {}: Password.verify? hash ({})",
                action.name,
                names.join(", ")
            ));
        }
    }
    lines
}

/// The count of parts that run one after another.
fn sum(parts: &[(&str, CountForm)]) -> CountForm {
    // Folded last part first, so an unbounded body names its own loop.
    parts
        .iter()
        .rev()
        .fold(CountForm::stmts(0), |acc, (_, f)| acc.then(f.clone()))
}

/// A statement count with its breakdown: `9 (viewer 1, envelope 6, body 2)`.
/// Parts that run no statements are left out of the breakdown.
fn count_line(total: &CountForm, parts: &[(&str, CountForm)]) -> String {
    if total.unbounded.is_some() {
        return total.to_string();
    }
    let shown: Vec<String> = parts
        .iter()
        .filter(|(_, f)| *f != CountForm::stmts(0))
        .map(|(n, f)| format!("{n} {f}"))
        .collect();
    if shown.is_empty() {
        total.to_string()
    } else {
        format!("{total} ({})", shown.join(", "))
    }
}

/// The nodes of a sequence, with nested sequences spliced in.
fn flatten_seq(n: &CountNode, out: &mut Vec<CountNode>) {
    match n {
        CountNode::Seq(xs) => {
            for x in xs {
                flatten_seq(x, out);
            }
        }
        other => out.push(other.clone()),
    }
}

/// The statement-table ids a count-tree node runs, in order of first
/// appearance, including the code it calls.
pub(crate) fn node_statements(server: &ServerPlan, n: &CountNode) -> Vec<usize> {
    fn walk(
        server: &ServerPlan,
        n: &CountNode,
        out: &mut Vec<usize>,
        stack: &mut Vec<(OwnerKind, String)>,
    ) {
        match n {
            CountNode::Stmt(i) => {
                if !out.contains(i) {
                    out.push(*i);
                }
            }
            CountNode::Seq(xs) | CountNode::Alt(xs) => {
                for x in xs {
                    walk(server, x, out, stack);
                }
            }
            CountNode::LoopParam(_, b) | CountNode::LoopUnbounded(_, b) | CountNode::Body(b) => {
                walk(server, b, out, stack)
            }
            CountNode::Exit | CountNode::TxOpen | CountNode::Await | CountNode::Session(..) => {}
            CountNode::Call(k, name) => {
                let key = (*k, name.clone());
                if stack.contains(&key) {
                    return;
                }
                if let Some(t) = server.tree(*k, name) {
                    stack.push(key);
                    walk(server, t, out, stack);
                    stack.pop();
                }
            }
        }
    }
    let mut out = Vec::new();
    walk(server, n, &mut out, &mut Vec::new());
    out
}

/// Collects all writes of `func` and, transitively, every NIR function it
/// calls (such as `server function` helpers), guarding against cycles.
fn collect_writes(
    tir: &TirProgram,
    nir: &NirProgram,
    func: &Function,
) -> Vec<crate::routing::Write> {
    let mut writes = crate::routing::writes_of(tir, func);
    let mut visited = BTreeSet::new();
    let mut stack = Vec::new();
    visit_exprs(&func.body, &mut |e| {
        if let ExprKind::Call(fid, _) = &e.kind
            && visited.insert(*fid)
        {
            stack.push(*fid);
        }
    });
    while let Some(fid) = stack.pop() {
        if let Some(callee) = nir.functions.get(fid) {
            writes.extend(crate::routing::writes_of(tir, callee));
            visit_exprs(&callee.body, &mut |e| {
                if let ExprKind::Call(next, _) = &e.kind
                    && visited.insert(*next)
                {
                    stack.push(*next);
                }
            });
        }
    }
    writes
}

/// The `routes:` lines of a mutation or server action: each route slice its
/// writes (including those inside called `server function`s) route to, with
/// the slice's class and the columns its frames carry.
fn write_routes(
    out: &mut String,
    tir: &TirProgram,
    rir: &RirProgram,
    nir: &NirProgram,
    func: &Function,
) {
    let writes = collect_writes(tir, nir, func);
    let routes = crate::routing::planned_routes(tir, &rir.routes, &writes);
    if routes.is_empty() {
        out.push_str("    routes: none\n");
        return;
    }
    out.push_str("    routes:\n");
    for r in routes {
        let extra = if r.requery {
            " (+1 statement on write)"
        } else {
            ""
        };
        out.push_str(&format!(
            "      {} slice {} {}: {}{extra}\n        frame wire: [{}]\n",
            r.path,
            r.slice,
            r.name,
            r.class,
            r.frame_wire.join(", ")
        ));
    }
}

/// The `statements:`, body statements, `args wire:`, and `writes:` lines of
/// a mutation or server action.
#[allow(clippy::too_many_arguments)]
fn write_entry_details(
    out: &mut String,
    tir: &TirProgram,
    nir: &NirProgram,
    server: &ServerPlan,
    total: &CountForm,
    parts: &[(&str, CountForm)],
    kind: OwnerKind,
    name: &str,
    params: &[(String, Ty)],
    func: &Function,
) {
    out.push_str(&format!("    statements: {}\n", count_line(total, parts)));
    let body = server.statements(kind, name);
    if body.is_empty() {
        out.push_str("    body: none\n");
    } else {
        out.push_str("    body:\n");
        for (i, id) in body.iter().enumerate() {
            out.push_str(&format!("      {}. {}\n", i + 1, server.stmts[*id]));
        }
    }
    if let Some(tree) = server.tree(kind, name) {
        let mut policies = Vec::new();
        policy_calls(tree, &mut policies);
        if !policies.is_empty() {
            let mut ids: Vec<usize> = Vec::new();
            for p in &policies {
                for id in node_statements(server, &CountNode::Call(OwnerKind::Policy, p.clone())) {
                    if !ids.contains(&id) {
                        ids.push(id);
                    }
                }
            }
            out.push_str(&format!(
                "    policy statements (row by row): {}\n",
                policies.join(", ")
            ));
            for id in ids {
                out.push_str(&format!("      sql: {}\n", server.stmts[id]));
            }
        }
    }
    let args: Vec<String> = params
        .iter()
        .map(|(n, ty)| format!("{n}: {}", wire_ty(tir, ty)))
        .collect();
    out.push_str(&format!("    args wire: [{}]\n", args.join(", ")));
    out.push_str(&format!("    writes: {}\n", format_writes(tir, nir, func)));
}

/// The type a value of `ty` has on the wire: entity and scope rows travel as
/// their ids.
fn wire_ty(tir: &TirProgram, ty: &Ty) -> String {
    match ty {
        Ty::Scope(i) => format!("Id<{}>", tir.scopes[*i].name),
        Ty::Entity(i) => format!("Id<{}>", tir.entities[*i].name),
        Ty::Option(t) => format!("Option<{}>", wire_ty(tir, t)),
        Ty::List(t) => format!("[{}]", wire_ty(tir, t)),
        Ty::Map(k, v) => format!("Map<{}, {}>", wire_ty(tir, k), wire_ty(tir, v)),
        Ty::Result(a, b) => format!("Result<{}, {}>", wire_ty(tir, a), wire_ty(tir, b)),
        Ty::NamedTuple(fields) => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(n, t)| format!("{n}: {}", wire_ty(tir, t)))
                .collect();
            format!("({})", parts.join(", "))
        }
        other => other.display(tir),
    }
}

/// Calls `fx` on every expression of `stmts`, outermost first.
pub(crate) fn visit_exprs(stmts: &[Stmt], fx: &mut dyn FnMut(&Expr)) {
    fn expr(e: &Expr, fx: &mut dyn FnMut(&Expr)) {
        fx(e);
        match &e.kind {
            ExprKind::Op(_, xs) | ExprKind::Call(_, xs) | ExprKind::Effect(_, xs) => {
                for x in xs {
                    expr(x, fx);
                }
            }
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                expr(a, fx);
                expr(b, fx);
            }
            ExprKind::Cond(a, b, c) => {
                expr(a, fx);
                expr(b, fx);
                expr(c, fx);
            }
            _ => {}
        }
    }
    for s in stmts {
        match s {
            Stmt::Let(_, e)
            | Stmt::Assign(_, e)
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::ReturnCommit(e) => expr(e, fx),
            Stmt::If(c, a, b) => {
                expr(c, fx);
                visit_exprs(a, fx);
                visit_exprs(b, fx);
            }
            Stmt::Switch { arms, default, .. } => {
                for a in arms {
                    visit_exprs(&a.body, fx);
                }
                if let Some(d) = default {
                    visit_exprs(d, fx);
                }
            }
            Stmt::For { list, body, .. } => {
                expr(list, fx);
                visit_exprs(body, fx);
            }
            Stmt::While(c, body, _) => {
                expr(c, fx);
                visit_exprs(body, fx);
            }
            Stmt::ListPush { value, .. } => expr(value, fx),
            Stmt::MapSet { key, value, .. } => {
                expr(key, fx);
                expr(value, fx);
            }
            Stmt::MapRemove { key, .. } => expr(key, fx),
            Stmt::Decl(_) | Stmt::Break | Stmt::Next | Stmt::Return(None) | Stmt::Trap(_) => {}
        }
    }
}

/// Calls `fx` on every expression of `func` and, transitively, every NIR
/// function it calls (such as `server function` helpers), guarding against
/// cycles.
fn visit_transitive_exprs(nir: &NirProgram, func: &Function, fx: &mut dyn FnMut(&Expr)) {
    let mut visited = BTreeSet::new();
    let mut stack: Vec<&[Stmt]> = vec![&func.body];
    while let Some(stmts) = stack.pop() {
        visit_exprs(stmts, &mut |e| {
            fx(e);
            if let ExprKind::Call(fid, _) = &e.kind
                && visited.insert(*fid)
                && let Some(callee) = nir.functions.get(*fid)
            {
                stack.push(&callee.body);
            }
        });
    }
}

/// The tables a body (and any called `server function`s) writes, sorted by
/// name: each operation with the columns it assigns (`stamped` columns
/// included), and the tables a delete cascades to:
/// `Block (insert: order_key, kind, text, updated_at; update: text, updated_at)`.
fn format_writes(tir: &TirProgram, nir: &NirProgram, func: &Function) -> String {
    const OPS: [&str; 6] = [
        "insert",
        "upsert",
        "ensure",
        "update",
        "delete",
        "cascade delete",
    ];
    let mut writes: BTreeMap<String, (TableRef, BTreeMap<usize, BTreeSet<String>>)> =
        BTreeMap::new();
    let mut add = |t: TableRef, op: usize, cols: &[String]| {
        let e = writes
            .entry(tir.table_name(t).to_string())
            .or_insert_with(|| (t, BTreeMap::new()));
        let set = e.1.entry(op).or_default();
        set.extend(cols.iter().cloned());
        if op != 4 && op != 5 {
            for c in tir.table_columns(t) {
                if c.modifier == ColumnModifier::Stamped {
                    set.insert(c.name.clone());
                }
            }
        }
    };
    visit_transitive_exprs(nir, func, &mut |e| match &e.kind {
        ExprKind::Effect(Effect::RowWrite { table, kind, cols }, _) => match kind {
            WriteKind::Insert if matches!(table, TableRef::Component(_)) => add(*table, 1, cols),
            WriteKind::Insert => add(*table, 0, cols),
            WriteKind::Update => add(*table, 3, cols),
            WriteKind::Delete => {
                add(*table, 4, &[]);
                let mut stack = vec![*table];
                let mut visited = BTreeSet::from([*table]);
                while let Some(t) = stack.pop() {
                    for (child, _) in crate::emit::cascade_children(tir, t) {
                        if visited.insert(child) {
                            add(child, 5, &[]);
                            stack.push(child);
                        }
                    }
                }
            }
        },
        ExprKind::Effect(Effect::EnsureRow { table, cols, .. }, _) => add(*table, 2, cols),
        _ => {}
    });
    if writes.is_empty() {
        return "none".into();
    }
    let mut out = Vec::new();
    for (name, (t, ops)) in &writes {
        let decl_cols = tir.table_columns(*t);
        let ops_text: Vec<String> = ops
            .iter()
            .map(|(op, cols)| {
                let ordered: Vec<&str> = decl_cols
                    .iter()
                    .filter(|c| cols.contains(&c.name))
                    .map(|c| c.name.as_str())
                    .collect();
                if ordered.is_empty() {
                    OPS[*op].to_string()
                } else {
                    format!("{}: {}", OPS[*op], ordered.join(", "))
                }
            })
            .collect();
        out.push(format!("{name} ({})", ops_text.join("; ")));
    }
    out.join(", ")
}

fn summarize_action_policy(tir: &TirProgram, action_idx: usize) -> String {
    let Some(pol) = tir.policy_for(PolicyTarget::ServerAction(action_idx)) else {
        return "deny".into();
    };
    let mut parts = Vec::new();
    let mut has_public = false;
    let mut has_viewer = false;
    let mut has_forbid = false;
    for r in &pol.rules {
        match (r.effect, r.audience) {
            (PolicyEffect::Allow, PolicyAudience::Public) => has_public = true,
            (PolicyEffect::Allow, PolicyAudience::User) => has_viewer = true,
            (PolicyEffect::Forbid, _) => has_forbid = true,
            _ => {}
        }
    }
    if has_public {
        parts.push("Public");
    }
    if has_viewer {
        parts.push("Viewer");
    }
    if has_forbid {
        parts.push("forbid");
    }
    if parts.is_empty() {
        "deny".into()
    } else {
        parts.join(", ")
    }
}

/// The policies whose general definition a count tree calls directly, in
/// order of first appearance.
fn policy_calls(n: &CountNode, out: &mut Vec<String>) {
    match n {
        CountNode::Seq(xs) | CountNode::Alt(xs) => {
            for x in xs {
                policy_calls(x, out);
            }
        }
        CountNode::LoopParam(_, b) | CountNode::LoopUnbounded(_, b) | CountNode::Body(b) => {
            policy_calls(b, out)
        }
        CountNode::Call(OwnerKind::Policy, name) if !out.contains(name) => {
            out.push(name.clone());
        }
        _ => {}
    }
}

#[derive(Default)]
struct RouteKeys {
    page: Vec<String>,
    dialogs: Vec<DialogKeys>,
}

struct DialogKeys {
    loc: String,
    label: Option<String>,
    keys: Vec<String>,
}

impl RouteKeys {
    fn is_empty(&self) -> bool {
        self.page.is_empty() && self.dialogs.iter().all(|d| d.keys.is_empty())
    }
}

struct KeyWalker<'a> {
    tir: &'a TirProgram,
    view_decls: &'a [Option<&'a ast::ViewDecl>],
    sources: &'a SourceMap,
    visiting: Vec<usize>,
    keys: RouteKeys,
}

impl KeyWalker<'_> {
    fn walk_view(&mut self, view_idx: usize, in_conditional: bool, current_dialog: Option<usize>) {
        if self.visiting.contains(&view_idx) {
            return;
        }
        let Some(v) = self.view_decls.get(view_idx).copied().flatten() else {
            return;
        };
        self.visiting.push(view_idx);
        self.walk_block(&v.body, in_conditional, current_dialog);
        self.visiting.pop();
    }

    fn walk_block(
        &mut self,
        block: &ast::Block,
        in_conditional: bool,
        current_dialog: Option<usize>,
    ) {
        for stmt in &block.stmts {
            match &stmt.kind {
                ast::StmtKind::OnKey { key, mods, .. } => {
                    if let Some(spec) = ast::parse_key_spec(key, mods.as_deref()) {
                        let mut entry = spec.plan_label();
                        if in_conditional {
                            entry.push_str(" (conditional)");
                        }
                        if let Some(d_idx) = current_dialog {
                            self.keys.dialogs[d_idx].keys.push(entry);
                        } else {
                            self.keys.page.push(entry);
                        }
                    }
                }
                ast::StmtKind::Element {
                    name, args, body, ..
                } => {
                    if name.name == "Dialog" {
                        let file = self.sources.file(stmt.span.file);
                        let line = file.line_of(stmt.span.start);
                        let loc = format!("{}:{line}", file.name);
                        let label = args
                            .iter()
                            .find(|a| a.name.as_ref().is_some_and(|n| n.name == "aria_label"))
                            .and_then(|a| uninterpolated_str_lit(&a.value));
                        let d_idx = self.keys.dialogs.len();
                        self.keys.dialogs.push(DialogKeys {
                            loc,
                            label,
                            keys: Vec::new(),
                        });
                        if let Some(blk) = body {
                            self.walk_block(blk, false, Some(d_idx));
                        }
                    } else if let Some(blk) = body {
                        self.walk_block(blk, in_conditional, current_dialog);
                    }
                }
                ast::StmtKind::Expr(expr) => match &expr.kind {
                    ast::ExprKind::If {
                        then_block,
                        else_block,
                        ..
                    } => {
                        self.walk_block(then_block, true, current_dialog);
                        if let Some(eb) = else_block {
                            self.walk_block(eb, true, current_dialog);
                        }
                    }
                    ast::ExprKind::IfLet { body, .. } => {
                        self.walk_block(body, true, current_dialog);
                    }
                    ast::ExprKind::Case {
                        arms, else_block, ..
                    } => {
                        for arm in arms {
                            self.walk_block(&arm.body, true, current_dialog);
                        }
                        if let Some(eb) = else_block {
                            self.walk_block(eb, true, current_dialog);
                        }
                    }
                    ast::ExprKind::TypeRef(_) => {
                        if let Some(&v_idx) = self.tir.zero_arg_view_calls.get(&expr.span) {
                            self.walk_view(v_idx, in_conditional, current_dialog);
                        }
                    }
                    ast::ExprKind::Call { callee, .. } => {
                        if let ast::ExprKind::TypeRef(vname) = &callee.kind
                            && let Some(&v_idx) = self.tir.view_by_name.get(vname)
                        {
                            self.walk_view(v_idx, in_conditional, current_dialog);
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
}

fn collect_route_keys(
    tir: &TirProgram,
    view_decls: &[Option<&ast::ViewDecl>],
    sources: &SourceMap,
    root_view_idx: usize,
) -> RouteKeys {
    let mut walker = KeyWalker {
        tir,
        view_decls,
        sources,
        visiting: Vec::new(),
        keys: RouteKeys::default(),
    };
    walker.walk_view(root_view_idx, false, None);
    walker.keys
}

fn uninterpolated_str_lit(expr: &ast::Expr) -> Option<String> {
    let ast::ExprKind::Str(parts) = &expr.kind else {
        return None;
    };
    let mut out = String::new();
    for part in parts {
        match part {
            ast::StrPart::Lit(s) => out.push_str(s),
            ast::StrPart::Expr(_, _) => return None,
        }
    }
    Some(out)
}

fn write_route_keys(out: &mut String, keys: &RouteKeys) {
    if keys.is_empty() {
        return;
    }
    out.push_str("  keys:\n");
    if !keys.page.is_empty() {
        out.push_str(&format!("    page: {}\n", keys.page.join(", ")));
    }
    for dialog in &keys.dialogs {
        if dialog.keys.is_empty() {
            continue;
        }
        match &dialog.label {
            Some(label) => out.push_str(&format!(
                "    dialog {} {}: {}\n",
                dialog.loc,
                json_string(label),
                dialog.keys.join(", ")
            )),
            None => out.push_str(&format!(
                "    dialog {}: {}\n",
                dialog.loc,
                dialog.keys.join(", ")
            )),
        }
    }
}
