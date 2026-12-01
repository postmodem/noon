//! `noon plan` human- and agent-readable compilation report.

use std::collections::BTreeSet;

use crate::ast::{PolicyAudience, PolicyEffect, RouteAuthGateKind};
use crate::migrate::CompiledMigrationSet;
use crate::rir::{RirProgram, sql_table_name};
use crate::tir::{PolicyTarget, TirProgram, Ty};
use crate::vir::VirProgram;

pub fn format_plan(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    migrations: Option<&CompiledMigrationSet>,
    loaded_files: &[String],
) -> String {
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
    }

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
        }
    }

    for (r_idx, route) in rir.routes.iter().enumerate() {
        out.push('\n');
        out.push_str(&format!("route {} -> {}\n", route.path, route.view_name));

        if let Some(gate) = tir.routes.get(r_idx).and_then(|r| r.auth_gate) {
            let kind_str = match gate.kind {
                RouteAuthGateKind::Unauthenticated => "unauthenticated",
                RouteAuthGateKind::Authenticated => "authenticated",
            };
            let target_path = &tir.routes[gate.target_route_idx].path;
            out.push_str(&format!("  auth gate: {kind_str} -> {target_path}\n"));
        }

        out.push_str(&format!(
            "  hoisted guards ({}):\n",
            route.hoisted_guards.len()
        ));
        for g in &route.hoisted_guards {
            let preds = if g.predicates.is_empty() {
                "inline policy".to_string()
            } else {
                g.predicates.join(", ")
            };
            out.push_str(&format!(
                "    - {}.read ({}) via {}\n",
                g.target_name, g.param_name, preds
            ));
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
            out.push_str(&format!("       sql: {}\n", s.sql));
            out.push_str(&format!("       wire: [{}]\n", s.wire_tuple.join(", ")));
            out.push_str(&format!("       index: {}\n", s.index_used));
        }

        out.push_str(&format!(
            "  index warnings: {}\n",
            route.index_warnings.len()
        ));
        for w in &route.index_warnings {
            out.push_str(&format!("    - {w}\n"));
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
