//! `noon plan` human- and agent-readable compilation report.

use crate::rir::RirProgram;
use crate::tir::TirProgram;
use crate::vir::VirProgram;

pub fn format_plan(tir: &TirProgram, rir: &RirProgram, vir: &VirProgram) -> String {
    let mut out = String::new();
    out.push_str(&format!("schema_version: {}\n", rir.schema_version));
    out.push_str(&format!(
        "tables: {} scopes, {} entities, {} components, {} tags\n",
        tir.scopes.len(),
        tir.entities.len(),
        tir.components.len(),
        tir.tags.len()
    ));

    for route in &rir.routes {
        out.push('\n');
        out.push_str(&format!("route {} -> {}\n", route.path, route.view_name));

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

    out.push('\n');
    out.push_str(&format!(
        "css: {} atomic rules, {} bytes\n",
        vir.rule_count, vir.byte_count
    ));
    out
}
