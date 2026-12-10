//! Schema tables of the columnar wire: for each route, slice number to the
//! slice's table, `wire:` columns, and row builder (row slices), count key
//! (count slices), or row builder and key (`Query` slices; keys read the
//! route parameters, the decoded rows, and the viewer), plus the viewer
//! tuple's builder. `server.mjs` and
//! `client.mjs` both print them, so server rendering and the client store
//! decode a route load the same way.

use crate::rir::{RouteSlice, RouteSliceKind};
use crate::sql_predicate::SqlVal;
use crate::tir::Ty;

use super::js::JsEmitter;

/// `const __WIRE = { <route>: [<slice>, …], … };` and `__wireViewer(v)`.
pub(super) fn emit_wire_schema(js: &JsEmitter) -> String {
    let mut out = String::from("const __WIRE = {\n");
    for rp in &js.rir.routes {
        let params = &js.tir.routes[rp.route_idx].params;
        out.push_str(&format!("  {}: [\n", js_str(&rp.view_name)));
        for slice in &rp.slices {
            out.push_str(&format!("    {},\n", slice_entry(js, slice, params)));
        }
        out.push_str("  ],\n");
    }
    out.push_str("};\n\n");
    let fields: Vec<String> = js
        .viewer_wire()
        .iter()
        .enumerate()
        .map(|(i, c)| format!("{c}: v[{i}]"))
        .collect();
    out.push_str(&format!(
        "function __wireViewer(v) {{\n  return v === null ? null : {{ {} }};\n}}\n\n",
        fields.join(", ")
    ));
    out
}

fn js_str(s: &str) -> String {
    crate::nir_interp::json_string(s)
}

fn slice_entry(js: &JsEmitter, slice: &RouteSlice, params: &[(String, Ty)]) -> String {
    let cols: Vec<String> = slice.wire_tuple.iter().map(|c| js_str(c)).collect();
    match &slice.kind {
        RouteSliceKind::Rows => format!(
            "{{ table: {}, cols: [{}], row: (c, i) => ({}) }}",
            js_str(&slice.table_name),
            cols.join(", "),
            row_builder(slice)
        ),
        RouteSliceKind::Count {
            derive_name,
            arg_vals,
            ..
        } => format!(
            "{{ table: {}, cols: [{}], count: (params, getRow, viewer) => {} }}",
            js_str(&slice.table_name),
            cols.join(", "),
            key_js(js, derive_name, arg_vals, params)
        ),
        RouteSliceKind::Query {
            derive_name,
            arg_vals,
            first,
            tuple,
        } => {
            let row = if *tuple {
                let fields: Vec<String> = slice
                    .wire_tuple
                    .iter()
                    .enumerate()
                    .map(|(j, f)| format!("{f}: c[{j}][i]"))
                    .collect();
                format!("{{ {} }}", fields.join(", "))
            } else {
                row_builder(slice)
            };
            format!(
                "{{ table: {}, cols: [{}], row: (c, i) => ({row}), query: (params, getRow, viewer) => {}, first: {first}, tuple: {tuple} }}",
                js_str(&slice.table_name),
                cols.join(", "),
                key_js(js, derive_name, arg_vals, params)
            )
        }
    }
}

/// The derive key of a `Count` or `Query` slice's call: the JSON text of
/// the derive name and the arguments' ids, as `derive_<Name>` builds it.
fn key_js(
    js: &JsEmitter,
    derive_name: &str,
    arg_vals: &[SqlVal],
    params: &[(String, Ty)],
) -> String {
    let mut key = vec![js_str(derive_name)];
    for av in arg_vals {
        key.push(format!("idOf({})", arg_js(js, av, params)));
    }
    format!("JSON.stringify([{}])", key.join(", "))
}

/// A store row from column arrays `c` at row `i`: the selected columns, a
/// `has_<Tag>` flag per tag, and `__comp_<Component>` as an object of its
/// columns or `null`.
fn row_builder(slice: &RouteSlice) -> String {
    let mut fields: Vec<String> = Vec::new();
    let mut j = 0usize;
    for c in &slice.projected_columns {
        fields.push(format!("{c}: c[{j}][i]"));
        j += 1;
    }
    for t in &slice.joined_tags {
        fields.push(format!("has_{t}: c[{j}][i]"));
        j += 1;
    }
    let id_idx = slice.projected_columns.iter().position(|c| c == "id");
    for (cname, ccols) in &slice.joined_components {
        let has = j;
        j += 1;
        let mut obj = Vec::new();
        if let Some(ii) = id_idx {
            obj.push(format!("entity_id: c[{ii}][i]"));
        }
        for c in ccols {
            obj.push(format!("{c}: c[{j}][i]"));
            j += 1;
        }
        let obj = if obj.is_empty() {
            "{}".to_string()
        } else {
            format!("{{ {} }}", obj.join(", "))
        };
        fields.push(format!("__comp_{cname}: c[{has}][i] ? {obj} : null"));
    }
    format!("{{ {} }}", fields.join(", "))
}

/// A count slice's key argument, from the route parameters, constants, and
/// the decoded rows.
fn arg_js(js: &JsEmitter, av: &SqlVal, params: &[(String, Ty)]) -> String {
    match av {
        SqlVal::RouteParam {
            param_name, col, ..
        } => {
            let p = format!("params[{}]", js_str(param_name));
            match col {
                None => p,
                Some(c) => {
                    let table = params
                        .iter()
                        .find(|(n, _)| n == param_name)
                        .and_then(|(_, t)| match t {
                            Ty::Entity(i) => Some(js.tir.entities[*i].name.clone()),
                            Ty::Scope(i) => Some(js.tir.scopes[*i].name.clone()),
                            _ => None,
                        });
                    match table {
                        Some(t) => format!("(getRow({}, {p})?.{c} ?? null)", js_str(&t)),
                        None => "null".into(),
                    }
                }
            }
        }
        SqlVal::QueryParam { .. } => "null".into(),
        SqlVal::Computed(e) => super::js::route_bind_js(js.tir, e, "params"),
        SqlVal::ViewerId => "viewer.id".into(),
        SqlVal::ViewerCol { col, .. } => format!("viewer.{col}"),
        other => js.emit_sql_val_raw_js(other),
    }
}
