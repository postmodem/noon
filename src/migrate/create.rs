//! `noon migrate create` — deterministic, ambiguity-refusing migration scaffolding.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;

use crate::ast::{ColumnModifier, StorageTier};
use crate::source::{FileId, SourceMap};
use crate::tir::TirProgram;

use super::fold::{
    ColSchema, ColTy, IdxSchema, SchemaState, TableKind, TableSchema, first_schema_divergence,
    fold_migrations,
};
use super::{
    MigrationFileEntry, canonical_checksum, is_valid_migration_slug, load_migration_files,
};

#[derive(Default)]
pub struct MigrateCreateOpts {
    pub name: String,
    pub renames: Vec<(String, String, String)>, // (Table, old_col, new_col)
    pub table_renames: Vec<(String, String)>,   // (OldTable, NewTable)
    pub variant_renames: Vec<(String, String, String)>, // (Enum, OldVar, NewVar)
    pub variant_maps: Vec<(String, String, String)>, // (Enum, OldVar, MapToVar)
    pub fills: Vec<(String, String, String)>,   // (Table, col, expr_src)
    pub accept_drops: bool,
    pub json: bool,
}

pub fn run_migrate_create(
    sources: &mut SourceMap,
    app_file: &Path,
    app_file_id: FileId,
    migrations_dir: &Path,
    app_tir: &TirProgram,
    opts: &MigrateCreateOpts,
) -> Result<u8, String> {
    if !is_valid_migration_slug(&opts.name) {
        return Err(format!(
            "invalid migration name `{}` (expected `^[a-z][a-z0-9_]*$`)",
            opts.name
        ));
    }

    // 1. Load & fold existing migrations (if directory exists).
    let existing_entries: Vec<MigrationFileEntry> = if migrations_dir.is_dir() {
        load_migration_files(sources, migrations_dir).map_err(|es| es.join("\n"))?
    } else {
        Vec::new()
    };

    let mut existing_decls = Vec::new();
    for entry in &existing_entries {
        let decl = crate::parser::parse_migration(entry.file_id, &entry.text)
            .map_err(|errs| crate::diag::render(sources, &errs, false))?;
        if decl.version_raw != entry.version || decl.name != entry.name {
            return Err(format!(
                "existing migration `{}` header does not match filename",
                entry.path.display()
            ));
        }
        existing_decls.push((entry, decl));
    }

    let (_, cur_state, fold_errs) = fold_migrations(&existing_decls, app_tir);
    if !fold_errs.is_empty() {
        return Err(crate::diag::render(sources, &fold_errs, false));
    }

    let target_state = SchemaState::from_tir(app_tir);
    if first_schema_divergence(&cur_state, &target_state).is_none() {
        if opts.json {
            println!("{{\"up_to_date\":true}}");
        } else {
            println!("schema is up to date; no migration created");
        }
        return Ok(0);
    }

    let max_ver = existing_entries
        .iter()
        .map(|e| e.version_num)
        .max()
        .unwrap_or(0);
    if max_ver >= 9999 {
        return Err("migration version limit (9999) reached".into());
    }
    let next_ver_num = max_ver + 1;
    let next_ver = format!("{next_ver_num:04}");

    let app_text = sources.file(app_file_id).text.clone();
    let lines = generate_diff_steps(&cur_state, &target_state, &app_text, opts)?;

    let mut content = format!("migration {next_ver}, name: {:?}\n", opts.name);
    for line in &lines {
        content.push_str("  ");
        content.push_str(line);
        content.push('\n');
    }
    content.push_str("end\n");

    // Self-verify by parsing and folding existing + generated migration BEFORE writing to disk!
    let out_filename = format!("{next_ver}_{}.12pm", opts.name);
    let out_path = migrations_dir.join(&out_filename);
    let gen_checksum = canonical_checksum(&content);
    let gen_fid = sources.add(
        out_path.to_string_lossy().into_owned(),
        out_path.clone(),
        content.clone(),
    );
    let gen_decl = crate::parser::parse_migration(gen_fid, &content).map_err(|errs| {
        format!(
            "generated migration failed to parse:\n{}",
            crate::diag::render(sources, &errs, false)
        )
    })?;
    let gen_entry = MigrationFileEntry {
        path: out_path.clone(),
        version: next_ver.clone(),
        version_num: next_ver_num,
        name: opts.name.clone(),
        checksum: gen_checksum,
        file_id: gen_fid,
        text: content.clone(),
    };
    let mut all_decls: Vec<(&MigrationFileEntry, super::MigrationDecl)> = existing_decls;
    all_decls.push((&gen_entry, gen_decl));
    let (compiled, final_state, verify_errs) = fold_migrations(&all_decls, app_tir);
    if !verify_errs.is_empty() {
        return Err(format!(
            "generated migration failed static verification:\n{}",
            crate::diag::render(sources, &verify_errs, false)
        ));
    }
    if let Some(div) = first_schema_divergence(&final_state, &target_state) {
        return Err(format!(
            "generated migration does not converge to `{}`: {div}",
            app_file.display()
        ));
    }

    let risk = compiled.last().map(|m| m.risk.as_str()).unwrap_or("safe");

    std::fs::create_dir_all(migrations_dir)
        .map_err(|e| format!("cannot create `{}`: {e}", migrations_dir.display()))?;
    std::fs::write(&out_path, &content)
        .map_err(|e| format!("cannot write `{}`: {e}", out_path.display()))?;

    if opts.json {
        println!(
            "{{\"created\":{:?},\"version\":{:?},\"name\":{:?},\"risk\":{:?}}}",
            out_path.to_string_lossy(),
            next_ver,
            opts.name,
            risk
        );
    } else {
        println!("created {} [{}]", out_path.display(), risk);
    }
    Ok(0)
}

fn generate_diff_steps(
    cur: &SchemaState,
    target: &SchemaState,
    app_text: &str,
    opts: &MigrateCreateOpts,
) -> Result<Vec<String>, String> {
    let mut steps: Vec<String> = Vec::new();
    let mut sim = cur.clone();

    // Index explicit overrides.
    let mut table_renames: HashMap<String, String> = HashMap::new();
    let mut table_renamed_to: HashMap<String, String> = HashMap::new();
    for (old_t, new_t) in &opts.table_renames {
        if !sim.tables.contains_key(old_t) {
            return Err(format!(
                "`--rename-table {old_t}={new_t}`: `{old_t}` does not exist in current migrated schema"
            ));
        }
        if !target.tables.contains_key(new_t) {
            return Err(format!(
                "`--rename-table {old_t}={new_t}`: `{new_t}` does not exist in declared schema"
            ));
        }
        table_renames.insert(old_t.clone(), new_t.clone());
        table_renamed_to.insert(new_t.clone(), old_t.clone());
    }

    let mut col_renames: HashMap<(String, String), String> = HashMap::new();
    for (tbl, old_c, new_c) in &opts.renames {
        col_renames.insert((tbl.clone(), old_c.clone()), new_c.clone());
    }

    let mut var_renames: HashMap<(String, String), String> = HashMap::new();
    for (en, old_v, new_v) in &opts.variant_renames {
        var_renames.insert((en.clone(), old_v.clone()), new_v.clone());
    }

    let mut var_maps: HashMap<(String, String), String> = HashMap::new();
    for (en, old_v, map_v) in &opts.variant_maps {
        var_maps.insert((en.clone(), old_v.clone()), map_v.clone());
    }

    let mut fills: HashMap<(String, String), String> = HashMap::new();
    for (tbl, col, expr_src) in &opts.fills {
        fills.insert((tbl.clone(), col.clone()), expr_src.clone());
    }

    // 1. Check simultaneous table drop+create of same kind without `--rename-table` or `--accept-drops`.
    let dropped_tables: Vec<&TableSchema> = sim
        .tables
        .values()
        .filter(|t| !target.tables.contains_key(&t.name) && !table_renames.contains_key(&t.name))
        .collect();
    let created_tables: Vec<&TableSchema> = target
        .tables
        .values()
        .filter(|t| !sim.tables.contains_key(&t.name) && !table_renamed_to.contains_key(&t.name))
        .collect();
    if !opts.accept_drops {
        for dt in &dropped_tables {
            for ct in &created_tables {
                if dt.kind == ct.kind {
                    return Err(format!(
                        "ambiguous table change: `{}` removed and `{}` added\n  hint: pass `--rename-table {}={}` to rename, or `--accept-drops` to drop and recreate",
                        dt.name, ct.name, dt.name, ct.name
                    ));
                }
            }
        }
    }

    // 2. Enums: create new enums, evolve existing enums.
    for (ename, tvars) in &target.enums {
        if !sim.enums.contains_key(ename) {
            let mut block = format!("create_enum {ename}\n");
            for v in tvars {
                block.push_str(&format!("    {v}\n"));
            }
            block.push_str("  end");
            steps.push(block);
            sim.enums.insert(ename.clone(), tvars.clone());
        } else {
            let cvars = sim.enums[ename].clone();
            let cset: BTreeSet<&str> = cvars.iter().map(String::as_str).collect();
            let tset: BTreeSet<&str> = tvars.iter().map(String::as_str).collect();

            let mut renamed_old = BTreeSet::new();
            let mut renamed_new = BTreeSet::new();
            for ((e, old_v), new_v) in &var_renames {
                if e == ename {
                    if !cset.contains(old_v.as_str()) {
                        return Err(format!(
                            "`--rename-variant {e}::{old_v}={new_v}`: `{old_v}` does not exist"
                        ));
                    }
                    if !tset.contains(new_v.as_str()) {
                        return Err(format!(
                            "`--rename-variant {e}::{old_v}={new_v}`: `{new_v}` is not in declared enum `{e}`"
                        ));
                    }
                    steps.push(format!("rename_enum_variant {ename}::{old_v}, to: {new_v}"));
                    renamed_old.insert(old_v.clone());
                    renamed_new.insert(new_v.clone());
                }
            }

            let rem_dropped: Vec<&str> = cvars
                .iter()
                .map(String::as_str)
                .filter(|v| !tset.contains(*v) && !renamed_old.contains(*v))
                .collect();
            let rem_added: Vec<&str> = tvars
                .iter()
                .map(String::as_str)
                .filter(|v| !cset.contains(*v) && !renamed_new.contains(*v))
                .collect();

            if !opts.accept_drops && !rem_dropped.is_empty() && !rem_added.is_empty() {
                return Err(format!(
                    "ambiguous enum change on `{ename}`: `{}` removed and `{}` added\n  hint: pass `--rename-variant {ename}::{}={}` to rename, or `--accept-drops --map-variant {ename}::{}=<Existing>` to drop and add",
                    rem_dropped[0], rem_added[0], rem_dropped[0], rem_added[0], rem_dropped[0]
                ));
            }

            for v in &rem_added {
                steps.push(format!("add_enum_variant {ename}::{v}"));
            }
            let enum_in_use = sim
                .tables
                .values()
                .any(|t| t.columns.iter().any(|c| c.ty.references_enum(ename)));
            for v in &rem_dropped {
                if let Some(target_v) = var_maps.get(&(ename.clone(), v.to_string())) {
                    steps.push(format!(
                        "drop_enum_variant {ename}::{v}, map_to: {ename}::{target_v}"
                    ));
                } else if enum_in_use {
                    return Err(format!(
                        "dropping variant `{ename}::{v}` requires a replacement mapping\n  hint: pass `--map-variant {ename}::{v}=<TargetVariant>` (or `--rename-variant {ename}::{v}=<New>`)"
                    ));
                } else {
                    steps.push(format!("drop_enum_variant {ename}::{v}"));
                }
            }
            sim.enums.insert(ename.clone(), tvars.clone());
        }
    }

    // 3. Drop old `auth` early if auth is removed, changed, or its entity changes tier/is dropped.
    let mut auth_needs_set = false;
    if let Some(old_auth) = sim.auth_user.clone() {
        let renamed_old_auth = table_renames
            .get(&old_auth)
            .cloned()
            .unwrap_or_else(|| old_auth.clone());
        let target_matches = target.auth_user.as_deref() == Some(renamed_old_auth.as_str());
        if !target_matches {
            steps.push("drop_auth".into());
            sim.auth_user = None;
            auth_needs_set = target.auth_user.is_some();
        }
    } else if target.auth_user.is_some() {
        auth_needs_set = true;
    }

    // 4. Table renames (deterministic sorted order).
    let mut rename_pairs: Vec<(String, String)> = table_renames
        .iter()
        .map(|(a, b)| (a.clone(), b.clone()))
        .collect();
    rename_pairs.sort();
    for (old_t, new_t) in &rename_pairs {
        steps.push(format!("rename_table {old_t}, to: {new_t}"));
        let mut tbl = sim.tables.remove(old_t).unwrap();
        tbl.name = new_t.clone();
        sim.tables.insert(new_t.clone(), tbl);
        for other in sim.tables.values_mut() {
            if other.parent.as_deref() == Some(old_t.as_str()) {
                other.parent = Some(new_t.clone());
            }
            for col in &mut other.columns {
                col.ty.rename_table_ref(old_t, new_t);
            }
        }
        if sim.auth_user.as_deref() == Some(old_t.as_str()) {
            sim.auth_user = Some(new_t.clone());
        }
    }

    // 5. Create new tables in FK dependency order (scopes -> global entities -> scoped entities -> components -> tags).
    let new_table_names = topo_order_new_tables(&sim, target);
    for tname in &new_table_names {
        let tbl = &target.tables[tname];
        steps.push(format_create_table_step(tbl, app_text));
        sim.tables.insert(tname.clone(), tbl.clone());
    }

    // 6. Evolve existing/renamed tables (columns, modifiers, tier, indexes).
    let common_tables: Vec<String> = target
        .tables
        .keys()
        .filter(|k| sim.tables.contains_key(*k) && !new_table_names.contains(*k))
        .cloned()
        .collect();

    for tname in &common_tables {
        let cur_tbl = sim.tables[tname].clone();
        let tgt_tbl = &target.tables[tname];
        let is_scoped = tgt_tbl.is_scoped_entity();

        if cur_tbl.kind != tgt_tbl.kind || cur_tbl.parent != tgt_tbl.parent {
            return Err(format!(
                "table `{tname}` changed kind or parent scope; write a manual migration for `{tname}`"
            ));
        }

        // Map explicit column renames for this table.
        let mut renamed_c_old: HashMap<String, String> = HashMap::new();
        let mut renamed_c_new: HashSet<String> = HashSet::new();
        for ((tn, oc), nc) in &col_renames {
            if tn == tname {
                if !cur_tbl.columns.iter().any(|c| &c.name == oc) {
                    return Err(format!(
                        "`--rename {tname}.{oc}={nc}`: column `{oc}` does not exist"
                    ));
                }
                if !tgt_tbl.columns.iter().any(|c| &c.name == nc) {
                    return Err(format!(
                        "`--rename {tname}.{oc}={nc}`: column `{nc}` does not exist in declared schema"
                    ));
                }
                renamed_c_old.insert(oc.clone(), nc.clone());
                renamed_c_new.insert(nc.clone());
            }
        }

        // Check ambiguous column drop+add of compatible type.
        let cur_c_map: BTreeMap<&str, &ColSchema> = cur_tbl
            .columns
            .iter()
            .map(|c| (c.name.as_str(), c))
            .collect();
        let tgt_c_map: BTreeMap<&str, &ColSchema> = tgt_tbl
            .columns
            .iter()
            .map(|c| (c.name.as_str(), c))
            .collect();

        let dropped_cols: Vec<&ColSchema> = cur_tbl
            .columns
            .iter()
            .filter(|c| {
                !tgt_c_map.contains_key(c.name.as_str()) && !renamed_c_old.contains_key(&c.name)
            })
            .collect();
        let added_cols: Vec<&ColSchema> = tgt_tbl
            .columns
            .iter()
            .filter(|c| {
                !cur_c_map.contains_key(c.name.as_str()) && !renamed_c_new.contains(&c.name)
            })
            .collect();

        if !opts.accept_drops {
            for dc in &dropped_cols {
                for ac in &added_cols {
                    if dc.ty == ac.ty {
                        return Err(format!(
                            "ambiguous column change on `{tname}`: `{}` removed and `{}` added with type `{}`\n  hint: pass `--rename {tname}.{}={}` to rename, or `--accept-drops` to drop and add",
                            dc.name,
                            ac.name,
                            ac.ty.display(),
                            dc.name,
                            ac.name
                        ));
                    }
                }
            }
        }

        // Drop removed or changed indexes first (so columns referenced by dropped indexes can be dropped).
        let mut effective_cur_idxs: Vec<IdxSchema> = cur_tbl.indexes.clone();
        for idx in &mut effective_cur_idxs {
            for col_name in &mut idx.columns {
                if let Some(nc) = renamed_c_old.get(col_name) {
                    *col_name = nc.clone();
                }
            }
        }
        let tgt_idx_map: BTreeMap<&str, &IdxSchema> = tgt_tbl
            .indexes
            .iter()
            .map(|i| (i.name.as_str(), i))
            .collect();
        let mut dropped_idx_names = BTreeSet::new();
        for cur_i in &effective_cur_idxs {
            let keep = tgt_idx_map.get(cur_i.name.as_str()).is_some_and(|ti| {
                ti.unique == cur_i.unique
                    && ti.resolved_sql_columns(is_scoped) == cur_i.resolved_sql_columns(is_scoped)
            });
            if !keep {
                steps.push(format!("drop_index {tname}.{}", cur_i.name));
                dropped_idx_names.insert(cur_i.name.clone());
            }
        }

        // If moving `server -> synced`, change tier BEFORE adding `server`/`stamped` column modifiers.
        let mut tier_changed = false;
        if cur_tbl.tier == StorageTier::Server && tgt_tbl.tier == StorageTier::Synced {
            steps.push(format!("change_tier {tname}, to: synced"));
            tier_changed = true;
        }

        // Rename columns.
        let mut rename_c_pairs: Vec<(String, String)> = renamed_c_old
            .iter()
            .map(|(a, b)| (a.clone(), b.clone()))
            .collect();
        rename_c_pairs.sort();
        for (oc, nc) in &rename_c_pairs {
            steps.push(format!("rename_column {tname}.{oc}, to: {nc}"));
        }

        // Alter columns & change modifiers on surviving/renamed columns.
        for tcol in &tgt_tbl.columns {
            let old_name = rename_c_pairs
                .iter()
                .find(|(_, nc)| nc == &tcol.name)
                .map(|(oc, _)| oc.as_str())
                .unwrap_or(tcol.name.as_str());
            let Some(ccol) = cur_c_map.get(old_name) else {
                continue;
            };
            if ccol.ty != tcol.ty {
                let is_widening = matches!(&tcol.ty, ColTy::Option(i) if **i == ccol.ty);
                if is_widening {
                    if ccol.modifier == ColumnModifier::Stamped {
                        steps.push(format!(
                            "change_column_modifier {tname}.{}, to: synced",
                            tcol.name
                        ));
                    }
                    let def_part = format_default_clause(tcol, app_text);
                    steps.push(format!(
                        "alter_column {tname}.{}: {}{def_part}",
                        tcol.name,
                        tcol.ty.display()
                    ));
                } else {
                    return Err(format!(
                        "column `{tname}.{}` changed type from `{}` to `{}`\n  hint: write an explicit `alter_column {tname}.{}: {}, using: |r| ...` step manually",
                        tcol.name,
                        ccol.ty.display(),
                        tcol.ty.display(),
                        tcol.name,
                        tcol.ty.display()
                    ));
                }
            }
            if ccol.modifier != tcol.modifier
                && !(ccol.modifier == ColumnModifier::Stamped
                    && ccol.ty != tcol.ty
                    && tcol.modifier == ColumnModifier::None)
            {
                let to_str = match tcol.modifier {
                    ColumnModifier::None => "synced",
                    ColumnModifier::Server => "server",
                    ColumnModifier::Stamped => "stamped",
                };
                steps.push(format!(
                    "change_column_modifier {tname}.{}, to: {to_str}",
                    tcol.name
                ));
            }
        }

        // Add new columns.
        for acol in &added_cols {
            let mod_prefix = match acol.modifier {
                ColumnModifier::None => "",
                ColumnModifier::Server => "server ",
                ColumnModifier::Stamped => "stamped ",
            };
            let def_part = format_default_clause(acol, app_text);
            let fill_part = if let Some(expr_src) = fills.get(&(tname.clone(), acol.name.clone())) {
                format!(", fill: {expr_src}")
            } else if acol.ty.is_option() || acol.modifier == ColumnModifier::Stamped {
                String::new()
            } else if let Some(def_e) = &acol.default_expr {
                let slice = app_text
                    .get(def_e.span.start as usize..def_e.span.end as usize)
                    .unwrap_or("")
                    .trim();
                format!(", fill: {slice}")
            } else {
                return Err(format!(
                    "adding non-`Option` column `{tname}.{}` requires a fill value\n  hint: pass `--fill {tname}.{}=<expr>` or add a `= default` in the `.12pm` file",
                    acol.name, acol.name
                ));
            };
            steps.push(format!(
                "add_column {tname}.{mod_prefix}{}: {}{def_part}{fill_part}",
                acol.name,
                acol.ty.display()
            ));
        }

        // Drop removed columns.
        for dcol in &dropped_cols {
            steps.push(format!("drop_column {tname}.{}", dcol.name));
        }

        // If moving `synced -> server`, change tier AFTER clearing column modifiers.
        if !tier_changed
            && cur_tbl.tier == StorageTier::Synced
            && tgt_tbl.tier == StorageTier::Server
        {
            steps.push(format!("change_tier {tname}, to: server"));
        }

        // Add new or recreated indexes.
        let cur_kept_idxs: BTreeSet<&str> = effective_cur_idxs
            .iter()
            .filter(|i| !dropped_idx_names.contains(&i.name))
            .map(|i| i.name.as_str())
            .collect();
        for tidx in &tgt_tbl.indexes {
            if !cur_kept_idxs.contains(tidx.name.as_str()) {
                let op = if tidx.unique {
                    "add_unique_index"
                } else {
                    "add_index"
                };
                steps.push(format!(
                    "{op} {tname}.{}({})",
                    tidx.name,
                    tidx.columns.join(", ")
                ));
            }
        }
    }

    // 7. Drop removed tables in reverse FK dependency order (tags -> components -> entities -> scopes).
    let drop_order = reverse_topo_drop_tables(&sim, target);
    for tname in &drop_order {
        let tbl = &sim.tables[tname];
        let op = match tbl.kind {
            TableKind::SyncedTag => "drop_tag",
            TableKind::Component => "drop_component",
            TableKind::Entity => "drop_entity",
            TableKind::Scope => "drop_scope",
        };
        steps.push(format!("{op} {tname}"));
    }

    // 8. Drop removed enums (after dropping referencing tables/columns).
    for ename in sim.enums.keys() {
        if !target.enums.contains_key(ename) {
            steps.push(format!("drop_enum {ename}"));
        }
    }

    // 9. `set_auth` if needed.
    if auth_needs_set && let Some(auth_ent) = &target.auth_user {
        steps.push(format!("set_auth {auth_ent}"));
    }

    Ok(steps)
}

fn format_default_clause(col: &ColSchema, app_text: &str) -> String {
    if let Some(def_e) = &col.default_expr {
        let slice = app_text
            .get(def_e.span.start as usize..def_e.span.end as usize)
            .unwrap_or("")
            .trim();
        format!(" = {slice}")
    } else {
        String::new()
    }
}

fn format_create_table_step(tbl: &TableSchema, app_text: &str) -> String {
    let tier_str = match tbl.tier {
        StorageTier::Synced => "synced",
        StorageTier::Server => "server",
    };
    if tbl.kind == TableKind::SyncedTag {
        return format!(
            "create_tag synced {}, on: {}",
            tbl.name,
            tbl.parent.as_deref().unwrap_or("")
        );
    }
    let header = match tbl.kind {
        TableKind::Scope => format!("create_scope {}", tbl.name),
        TableKind::Entity => match &tbl.parent {
            Some(sc) => format!("create_entity {tier_str} {}, in: {sc}", tbl.name),
            None => format!("create_entity {tier_str} {}", tbl.name),
        },
        TableKind::Component => format!(
            "create_component {tier_str} {}, on: {}",
            tbl.name,
            tbl.parent.as_deref().unwrap_or("")
        ),
        TableKind::SyncedTag => unreachable!(),
    };
    let mut out = format!("{header}\n");
    for col in &tbl.columns {
        let mod_prefix = match col.modifier {
            ColumnModifier::None => "",
            ColumnModifier::Server => "server ",
            ColumnModifier::Stamped => "stamped ",
        };
        let def_part = format_default_clause(col, app_text);
        out.push_str(&format!(
            "    {mod_prefix}{}: {}{def_part}\n",
            col.name,
            col.ty.display()
        ));
    }
    for idx in &tbl.indexes {
        let kw = if idx.unique { "unique index" } else { "index" };
        out.push_str(&format!(
            "    {kw} {}({})\n",
            idx.name,
            idx.columns.join(", ")
        ));
    }
    out.push_str("  end");
    out
}

fn topo_order_new_tables(sim: &SchemaState, target: &SchemaState) -> Vec<String> {
    let new_set: BTreeSet<String> = target
        .tables
        .keys()
        .filter(|k| !sim.tables.contains_key(*k))
        .cloned()
        .collect();
    let mut visited = BTreeSet::new();
    let mut out = Vec::new();

    fn visit(
        name: &str,
        new_set: &BTreeSet<String>,
        target: &SchemaState,
        visited: &mut BTreeSet<String>,
        out: &mut Vec<String>,
    ) {
        if !visited.insert(name.to_string()) {
            return;
        }
        if let Some(tbl) = target.tables.get(name) {
            if let Some(p) = &tbl.parent
                && new_set.contains(p)
            {
                visit(p, new_set, target, visited, out);
            }
            for col in &tbl.columns {
                if let Some(dep) = col_ref_table(&col.ty)
                    && new_set.contains(dep)
                    && dep != name
                {
                    visit(dep, new_set, target, visited, out);
                }
            }
        }
        out.push(name.to_string());
    }

    // Visit scopes first, then global entities, scoped entities, components, tags (for clean readable order).
    let mut ordered: Vec<&TableSchema> = new_set.iter().map(|n| &target.tables[n]).collect();
    ordered.sort_by_key(|t| {
        let rank = match (t.kind, t.parent.is_some()) {
            (TableKind::Scope, _) => 0,
            (TableKind::Entity, false) => 1,
            (TableKind::Entity, true) => 2,
            (TableKind::Component, _) => 3,
            (TableKind::SyncedTag, _) => 4,
        };
        (rank, t.name.clone())
    });
    for tbl in ordered {
        visit(&tbl.name, &new_set, target, &mut visited, &mut out);
    }
    out
}

fn reverse_topo_drop_tables(sim: &SchemaState, target: &SchemaState) -> Vec<String> {
    let drop_set: BTreeSet<String> = sim
        .tables
        .keys()
        .filter(|k| !target.tables.contains_key(*k))
        .cloned()
        .collect();
    let mut visited = BTreeSet::new();
    let mut out = Vec::new();

    fn visit_drop(
        name: &str,
        drop_set: &BTreeSet<String>,
        sim: &SchemaState,
        visited: &mut BTreeSet<String>,
        out: &mut Vec<String>,
    ) {
        if !visited.insert(name.to_string()) {
            return;
        }
        // Drop dependents before dropping `name`.
        for other_name in drop_set {
            if other_name == name {
                continue;
            }
            let other = &sim.tables[other_name];
            let depends = other.parent.as_deref() == Some(name)
                || other.columns.iter().any(|c| c.ty.references_table(name));
            if depends {
                visit_drop(other_name, drop_set, sim, visited, out);
            }
        }
        out.push(name.to_string());
    }

    for name in &drop_set {
        visit_drop(name, &drop_set, sim, &mut visited, &mut out);
    }
    out
}

fn col_ref_table(ty: &ColTy) -> Option<&str> {
    match ty.unwrap_option().0 {
        ColTy::Scope(t) | ColTy::Entity(t) | ColTy::Id(t) => Some(t.as_str()),
        _ => None,
    }
}
