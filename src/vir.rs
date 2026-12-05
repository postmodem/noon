//! View IR (`VirProgram`) and deterministic `@layer` atomic CSS generation.

use std::collections::BTreeMap;

use crate::ast::{self, Expr, ExprKind, FontItem, StyleEntry, StyleStateKind};
use crate::style::{extract_theme_token, resolve_color_css};
use crate::tir::TirProgram;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CssLayer {
    Layout,
    Base,
    Inline,
    State,
    Print,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct AtomicRuleKey {
    pub layer: CssLayer,
    pub pseudo: String,
    pub decl: String,
}

pub struct VirProgram {
    pub css: String,
    pub rule_count: usize,
    pub byte_count: usize,
    /// Maps canonical atomic rule key -> assigned short deterministic class name (`n0`, `n1`, ...).
    pub rule_classes: BTreeMap<AtomicRuleKey, String>,
}

pub fn style_state_layer_pseudo(kind: StyleStateKind) -> (CssLayer, &'static str) {
    match kind {
        StyleStateKind::Hover => (CssLayer::State, ":hover"),
        StyleStateKind::Focus => (CssLayer::State, ":focus-visible"),
        StyleStateKind::Active => (CssLayer::State, ":active"),
        StyleStateKind::Disabled => (CssLayer::State, ":disabled"),
        StyleStateKind::Print => (CssLayer::Print, ""),
    }
}

pub fn build(tir: &TirProgram) -> VirProgram {
    let mut keys: BTreeMap<AtomicRuleKey, ()> = BTreeMap::new();

    // 1. Collect atomic declarations from every checked `style` (base + canonical overlays).
    for style in &tir.styles.styles {
        collect_style_entries(&style.base_entries, CssLayer::Base, "", &mut keys);
        for overlay in &style.overlays {
            let (layer, pseudo) = style_state_layer_pseudo(overlay.cond);
            collect_style_entries(&overlay.entries, layer, pseudo, &mut keys);
        }
    }

    // 2. Collect atomic declarations from inline layout & style props in all `view`s and `route`s.
    for item in &tir.ast.items {
        match &item.kind {
            ast::ItemKind::View(v) => collect_view_block_css(&v.body, &mut keys),
            ast::ItemKind::Route(r) => {
                if let Some(loading) = &r.loading {
                    collect_view_block_css(loading, &mut keys);
                }
                if let Some(not_found) = &r.not_found {
                    collect_view_block_css(not_found, &mut keys);
                }
            }
            _ => {}
        }
    }

    // Assign deterministic short class names in canonical BTreeMap order.
    let mut rule_classes = BTreeMap::new();
    for (idx, key) in keys.into_keys().enumerate() {
        rule_classes.insert(key, format!("n{idx}"));
    }

    let css = render_css(tir, &rule_classes);
    let rule_count = rule_classes.len();
    let byte_count = css.len();

    VirProgram {
        css,
        rule_count,
        byte_count,
        rule_classes,
    }
}

pub fn class_for<'a>(
    vir: &'a VirProgram,
    layer: CssLayer,
    pseudo: &str,
    decl: &str,
) -> Option<&'a str> {
    let key = AtomicRuleKey {
        layer,
        pseudo: pseudo.to_string(),
        decl: decl.to_string(),
    };
    vir.rule_classes.get(&key).map(String::as_str)
}

fn collect_style_entries(
    entries: &[StyleEntry],
    layer: CssLayer,
    pseudo: &str,
    keys: &mut BTreeMap<AtomicRuleKey, ()>,
) {
    for entry in entries {
        match entry {
            StyleEntry::Prop(p) => {
                collect_prop_rules(&p.name.name, &p.value, layer, pseudo, keys);
            }
            StyleEntry::Overlay { conds, entries, .. } => {
                for cond in conds {
                    let kind = match (cond.enum_name.name.as_str(), cond.variant.name.as_str()) {
                        ("State", "Hover") => Some(StyleStateKind::Hover),
                        ("State", "Focus") => Some(StyleStateKind::Focus),
                        ("State", "Active") => Some(StyleStateKind::Active),
                        ("State", "Disabled") => Some(StyleStateKind::Disabled),
                        ("Media", "Print") => Some(StyleStateKind::Print),
                        _ => None,
                    };
                    if let Some(k) = kind {
                        let (sl, sp) = style_state_layer_pseudo(k);
                        collect_style_entries(entries, sl, sp, keys);
                    }
                }
            }
            StyleEntry::If {
                then_entries,
                else_entries,
                ..
            } => {
                collect_style_entries(then_entries, layer, pseudo, keys);
                if let Some(es) = else_entries {
                    collect_style_entries(es, layer, pseudo, keys);
                }
            }
            StyleEntry::Case {
                arms, else_entries, ..
            } => {
                for arm in arms {
                    collect_style_entries(&arm.entries, layer, pseudo, keys);
                }
                if let Some(es) = else_entries {
                    collect_style_entries(es, layer, pseudo, keys);
                }
            }
        }
    }
}

/// Lifts `cond ? a : b` inside `NamedTuple` fields outward into nested ternaries over whole tuples.
pub fn lift_tuple_ternaries(expr: &Expr) -> Expr {
    match &expr.kind {
        ExprKind::NamedTuple(fields) => {
            for (idx, (_, val)) in fields.iter().enumerate() {
                if let ExprKind::Ternary {
                    cond,
                    then_expr,
                    else_expr,
                } = &val.kind
                {
                    let mut then_fields = fields.clone();
                    then_fields[idx].1 = (**then_expr).clone();
                    let then_tuple = Expr {
                        kind: ExprKind::NamedTuple(then_fields),
                        span: expr.span,
                    };

                    let mut else_fields = fields.clone();
                    else_fields[idx].1 = (**else_expr).clone();
                    let else_tuple = Expr {
                        kind: ExprKind::NamedTuple(else_fields),
                        span: expr.span,
                    };

                    return Expr {
                        kind: ExprKind::Ternary {
                            cond: cond.clone(),
                            then_expr: Box::new(lift_tuple_ternaries(&then_tuple)),
                            else_expr: Box::new(lift_tuple_ternaries(&else_tuple)),
                        },
                        span: expr.span,
                    };
                }
            }
            expr.clone()
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => Expr {
            kind: ExprKind::Ternary {
                cond: cond.clone(),
                then_expr: Box::new(lift_tuple_ternaries(then_expr)),
                else_expr: Box::new(lift_tuple_ternaries(else_expr)),
            },
            span: expr.span,
        },
        _ => expr.clone(),
    }
}

fn collect_prop_rules(
    prop_name: &str,
    value: &Expr,
    layer: CssLayer,
    pseudo: &str,
    keys: &mut BTreeMap<AtomicRuleKey, ()>,
) {
    match &value.kind {
        ExprKind::If {
            then_block,
            else_block,
            ..
        } => {
            if let Some(ast::Stmt {
                kind: ast::StmtKind::Expr(e),
                ..
            }) = then_block.stmts.first()
            {
                collect_prop_rules(prop_name, e, layer, pseudo, keys);
            }
            if let Some(eb) = else_block
                && let Some(ast::Stmt {
                    kind: ast::StmtKind::Expr(e),
                    ..
                }) = eb.stmts.first()
            {
                collect_prop_rules(prop_name, e, layer, pseudo, keys);
            }
        }
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => {
            collect_prop_rules(prop_name, then_expr, layer, pseudo, keys);
            collect_prop_rules(prop_name, else_expr, layer, pseudo, keys);
        }
        ExprKind::NamedTuple(fields)
            if fields
                .iter()
                .any(|(_, v)| matches!(v.kind, ExprKind::Ternary { .. })) =>
        {
            let lifted = lift_tuple_ternaries(value);
            collect_prop_rules(prop_name, &lifted, layer, pseudo, keys);
        }
        _ => match prop_name {
            "uppercase" if !matches!(value.kind, ExprKind::Bool(_)) => {
                insert_rule(keys, layer, pseudo, "text-transform:uppercase".into());
                insert_rule(keys, layer, pseudo, "text-transform:none".into());
            }
            "hide" if !matches!(value.kind, ExprKind::Bool(_)) => {
                insert_rule(keys, layer, pseudo, "display:none".into());
            }
            "keep_with_next" if !matches!(value.kind, ExprKind::Bool(_)) => {
                insert_rule(keys, layer, pseudo, "break-after:avoid".into());
            }
            _ => {
                for decl in prop_to_css_decls(prop_name, value) {
                    insert_rule(keys, layer, pseudo, decl);
                }
            }
        },
    }
}

fn collect_view_block_css(block: &ast::Block, keys: &mut BTreeMap<AtomicRuleKey, ()>) {
    for stmt in &block.stmts {
        collect_view_stmt_css(stmt, keys);
    }
}

fn collect_view_stmt_css(stmt: &ast::Stmt, keys: &mut BTreeMap<AtomicRuleKey, ()>) {
    match &stmt.kind {
        ast::StmtKind::Element {
            name, args, body, ..
        } => {
            for (layer, decl) in element_args_to_layered_css_decls(&name.name, args) {
                insert_rule(keys, layer, "", decl);
            }
            if let Some(b) = body {
                collect_view_block_css(b, keys);
            }
        }
        ast::StmtKind::Each { body, .. } => {
            collect_view_block_css(body, keys);
        }
        ast::StmtKind::OnKey { .. } => {}
        ast::StmtKind::Expr(expr) => match &expr.kind {
            ExprKind::If {
                then_block,
                else_block,
                ..
            } => {
                collect_view_block_css(then_block, keys);
                if let Some(eb) = else_block {
                    collect_view_block_css(eb, keys);
                }
            }
            ExprKind::IfLet { body, .. } => {
                collect_view_block_css(body, keys);
            }
            ExprKind::Case {
                arms, else_block, ..
            } => {
                for arm in arms {
                    collect_view_block_css(&arm.body, keys);
                }
                if let Some(eb) = else_block {
                    collect_view_block_css(eb, keys);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

pub fn element_args_to_layered_css_decls(
    el: &str,
    args: &[ast::CallArg],
) -> Vec<(CssLayer, String)> {
    let mut decls = Vec::new();
    match el {
        "Row" => decls.push((CssLayer::Layout, "display:flex;flex-direction:row".into())),
        "Column" => decls.push((
            CssLayer::Layout,
            "display:flex;flex-direction:column".into(),
        )),
        "Wrap" => decls.push((CssLayer::Layout, "display:flex;flex-wrap:wrap".into())),
        "Grid" => decls.push((CssLayer::Layout, "display:grid".into())),
        "Spacer" => decls.push((CssLayer::Layout, "flex-grow:1".into())),
        _ => {}
    }

    for arg in args {
        if let Some(key) = &arg.name {
            match key.name.as_str() {
                "layout" => {
                    if let ExprKind::EnumVariant {
                        enum_name, variant, ..
                    } = &arg.value.kind
                        && enum_name.name == "Layout"
                    {
                        match variant.name.as_str() {
                            "Row" => decls
                                .push((CssLayer::Layout, "display:flex;flex-direction:row".into())),
                            "Column" => decls.push((
                                CssLayer::Layout,
                                "display:flex;flex-direction:column".into(),
                            )),
                            "Wrap" => {
                                decls.push((CssLayer::Layout, "display:flex;flex-wrap:wrap".into()))
                            }
                            "Grid" => decls.push((CssLayer::Layout, "display:grid".into())),
                            _ => {}
                        }
                    }
                }
                "gap" => {
                    if let Some(v) = expr_to_space_css(&arg.value) {
                        decls.push((CssLayer::Inline, format!("gap:{v}")));
                    }
                }
                "align" => {
                    if let ExprKind::EnumVariant {
                        enum_name, variant, ..
                    } = &arg.value.kind
                        && enum_name.name == "Align"
                    {
                        decls.push((
                            CssLayer::Inline,
                            format!("align-items:{}", flex_align_css(&variant.name)),
                        ));
                    }
                }
                "justify" => {
                    if let ExprKind::EnumVariant {
                        enum_name, variant, ..
                    } = &arg.value.kind
                        && enum_name.name == "Justify"
                    {
                        decls.push((
                            CssLayer::Inline,
                            format!("justify-content:{}", flex_justify_css(&variant.name)),
                        ));
                    }
                }
                "align_self" => {
                    if let ExprKind::EnumVariant {
                        enum_name, variant, ..
                    } = &arg.value.kind
                        && enum_name.name == "Align"
                    {
                        decls.push((
                            CssLayer::Inline,
                            format!("align-self:{}", flex_align_css(&variant.name)),
                        ));
                    }
                }
                "grow" => {
                    if let ExprKind::Int(n) = arg.value.kind {
                        decls.push((CssLayer::Inline, format!("flex-grow:{n}")));
                    }
                }
                "columns" => {
                    if let ExprKind::Int(n) = arg.value.kind {
                        decls.push((
                            CssLayer::Inline,
                            format!("grid-template-columns:repeat({n},minmax(0,1fr))"),
                        ));
                    }
                }
                "width" | "height" | "min_height" | "max_width" | "pad" => {
                    for d in prop_to_css_decls(&key.name, &arg.value) {
                        decls.push((CssLayer::Inline, d));
                    }
                }
                _ => {}
            }
        }
    }
    decls
}

pub fn prop_to_css_decls(name: &str, value: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    match name {
        "bg" => {
            if let Some(c) = resolve_color_css(value) {
                out.push(format!("background-color:{c}"));
            }
        }
        "ink" => {
            if let Some(c) = resolve_color_css(value) {
                out.push(format!("color:{c}"));
            }
        }
        "font" => {
            if let Some(("font", tok)) = extract_theme_token(value) {
                out.push(format!("font-family:var(--f-{})", tok.name));
            } else if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &value.kind
                && enum_name.name == "Font"
                && variant.name == "Inherit"
            {
                out.push("font-family:inherit".into());
            }
        }
        "font_size" => match &value.kind {
            ExprKind::Dim(d) => out.push(format!("font-size:{}", d.raw)),
            ExprKind::EnumVariant {
                enum_name, variant, ..
            } if enum_name.name == "FontSize" && variant.name == "Inherit" => {
                out.push("font-size:inherit".into());
            }
            _ => {}
        },
        "weight" => {
            if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &value.kind
                && enum_name.name == "Weight"
            {
                let css_w = match variant.name.as_str() {
                    "Normal" => "400",
                    "Medium" => "500",
                    "Semibold" => "600",
                    "Bold" => "700",
                    "Inherit" => "inherit",
                    _ => return out,
                };
                out.push(format!("font-weight:{css_w}"));
            }
        }
        "line_height" => match &value.kind {
            ExprKind::Float(f) => out.push(format!("line-height:{f}")),
            ExprKind::Int(i) => out.push(format!("line-height:{i}")),
            _ => {}
        },
        "uppercase" => {
            if let ExprKind::Bool(b) = value.kind {
                out.push(format!(
                    "text-transform:{}",
                    if b { "uppercase" } else { "none" }
                ));
            }
        }
        "text_align" => {
            if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &value.kind
                && enum_name.name == "TextAlign"
            {
                out.push(format!("text-align:{}", variant.name.to_ascii_lowercase()));
            }
        }
        "border" | "border_top" | "border_right" | "border_bottom" | "border_left" | "outline" => {
            let css_prop = name.replace('_', "-");
            if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &value.kind
                && enum_name.name == "Line"
                && variant.name == "None"
            {
                out.push(format!("{css_prop}:none"));
            } else if let ExprKind::NamedTuple(fields) = &value.kind
                && fields.len() == 3
                && let (Some((_, w)), Some((_, l)), Some((_, c))) = (
                    fields.iter().find(|(k, _)| k.name == "width"),
                    fields.iter().find(|(k, _)| k.name == "line"),
                    fields.iter().find(|(k, _)| k.name == "color"),
                )
                && let (
                    ExprKind::Dim(d),
                    ExprKind::EnumVariant {
                        enum_name, variant, ..
                    },
                    Some(col),
                ) = (&w.kind, &l.kind, resolve_color_css(c))
                && enum_name.name == "Line"
            {
                out.push(format!(
                    "{css_prop}:{} {} {col}",
                    d.raw,
                    variant.name.to_ascii_lowercase()
                ));
            }
        }
        "radius" => {
            if let Some(("radius", tok)) = extract_theme_token(value) {
                out.push(format!("border-radius:var(--r-{})", tok.name));
            } else if let ExprKind::Dim(d) = &value.kind {
                out.push(format!("border-radius:{}", d.raw));
            }
        }
        "pad" => {
            if let Some(("space", tok)) = extract_theme_token(value) {
                out.push(format!("padding:var(--s-{})", tok.name));
            } else {
                match &value.kind {
                    ExprKind::Dim(d) => out.push(format!("padding:{}", d.raw)),
                    ExprKind::NamedTuple(fields) => {
                        for (k, v) in fields {
                            if let Some(sv) = expr_to_space_css(v) {
                                match k.name.as_str() {
                                    "all" => out.push(format!("padding:{sv}")),
                                    "x" => {
                                        out.push(format!("padding-left:{sv}"));
                                        out.push(format!("padding-right:{sv}"));
                                    }
                                    "y" => {
                                        out.push(format!("padding-top:{sv}"));
                                        out.push(format!("padding-bottom:{sv}"));
                                    }
                                    side => out.push(format!("padding-{side}:{sv}")),
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        "width" | "height" => {
            if let Some(("space", tok)) = extract_theme_token(value) {
                out.push(format!("{name}:var(--s-{})", tok.name));
            } else {
                match &value.kind {
                    ExprKind::Dim(d) => out.push(format!("{name}:{}", d.raw)),
                    ExprKind::EnumVariant {
                        enum_name, variant, ..
                    } if enum_name.name == "Size" => match variant.name.as_str() {
                        "Fill" => out.push(format!("{name}:100%")),
                        "Hug" => out.push(format!("{name}:fit-content")),
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
        "min_height" | "max_width" => {
            if let Some(("space", tok)) = extract_theme_token(value) {
                out.push(format!("{}:var(--s-{})", name.replace('_', "-"), tok.name));
            } else if let ExprKind::Dim(d) = &value.kind {
                out.push(format!("{}:{}", name.replace('_', "-"), d.raw));
            }
        }
        "opacity" => match &value.kind {
            ExprKind::Float(f) => out.push(format!("opacity:{f}")),
            ExprKind::Int(i) => out.push(format!("opacity:{i}")),
            _ => {}
        },
        "hide" => {
            if let ExprKind::Bool(true) = value.kind {
                out.push("display:none".into());
            }
        }
        "keep_with_next" => {
            if let ExprKind::Bool(true) = value.kind {
                out.push("break-after:avoid".into());
            }
        }
        "object_fit" => {
            if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &value.kind
                && enum_name.name == "ObjectFit"
            {
                let css_v = match variant.name.as_str() {
                    "Cover" => "cover",
                    "Contain" => "contain",
                    "Fill" => "fill",
                    "ScaleDown" => "scale-down",
                    "None" => "none",
                    _ => return out,
                };
                out.push(format!("object-fit:{css_v}"));
            }
        }
        "aspect_ratio" => {
            if let ExprKind::NamedTuple(fields) = &value.kind
                && fields.len() == 2
                && let (Some((_, w)), Some((_, h))) = (
                    fields.iter().find(|(k, _)| k.name == "width"),
                    fields.iter().find(|(k, _)| k.name == "height"),
                )
                && let (ExprKind::Int(wv), ExprKind::Int(hv)) = (&w.kind, &h.kind)
                && *wv > 0
                && *hv > 0
            {
                out.push(format!("aspect-ratio:{wv}/{hv}"));
            }
        }
        "overflow" => {
            if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &value.kind
                && enum_name.name == "Overflow"
            {
                let css_v = match variant.name.as_str() {
                    "Visible" => "visible",
                    "Hidden" => "hidden",
                    "Auto" => "auto",
                    "Scroll" => "scroll",
                    _ => return out,
                };
                out.push(format!("overflow:{css_v}"));
            }
        }
        "white_space" => {
            if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &value.kind
                && enum_name.name == "WhiteSpace"
            {
                let css_v = match variant.name.as_str() {
                    "Normal" => "normal",
                    "NoWrap" => "nowrap",
                    "Pre" => "pre",
                    "PreWrap" => "pre-wrap",
                    _ => return out,
                };
                out.push(format!("white-space:{css_v}"));
            }
        }
        _ => {}
    }
    out
}

fn expr_to_space_css(expr: &Expr) -> Option<String> {
    if let Some(("space", tok)) = extract_theme_token(expr) {
        return Some(format!("var(--s-{})", tok.name));
    }
    match &expr.kind {
        ExprKind::Dim(d) => Some(d.raw.clone()),
        _ => None,
    }
}

fn flex_align_css(v: &str) -> &'static str {
    match v {
        "Start" => "flex-start",
        "Center" => "center",
        "End" => "flex-end",
        "Stretch" => "stretch",
        _ => "stretch",
    }
}

fn flex_justify_css(v: &str) -> &'static str {
    match v {
        "Start" => "flex-start",
        "Center" => "center",
        "End" => "flex-end",
        "Between" => "space-between",
        _ => "flex-start",
    }
}

fn insert_rule(
    keys: &mut BTreeMap<AtomicRuleKey, ()>,
    layer: CssLayer,
    pseudo: &str,
    decl: String,
) {
    keys.insert(
        AtomicRuleKey {
            layer,
            pseudo: pseudo.to_string(),
            decl,
        },
        (),
    );
}

fn render_css(tir: &TirProgram, rules: &BTreeMap<AtomicRuleKey, String>) -> String {
    let mut out = String::new();
    out.push_str("@layer reset, layout, base, inline, state, print;\n");
    out.push_str(
        "@layer reset{\
         *,*::before,*::after{box-sizing:border-box}\
         body{margin:0}\
         button,input,textarea{font:inherit;color:inherit;background:none;border:0}\
         pre{margin:0}\
         table{border-collapse:collapse}\
         select{font:inherit;color:inherit}\
         dialog{border:0;padding:0;color:inherit;background:transparent;max-width:100vw;max-height:100vh}\
         dialog::backdrop{background:rgb(0 0 0 / 0.5)}\
         }\n",
    );

    if let Some(theme) = &tir.styles.theme {
        let mut vars = Vec::new();
        for (k, v) in &theme.colors {
            vars.push(format!("--c-{k}:{v}"));
        }
        for (k, d) in &theme.space {
            vars.push(format!("--s-{k}:{}", d.raw));
        }
        for (k, d) in &theme.radius {
            vars.push(format!("--r-{k}:{}", d.raw));
        }
        for (k, stack) in &theme.fonts {
            let parts: Vec<String> = stack
                .iter()
                .map(|item| match item {
                    FontItem::Family(f, _) => {
                        let mut esc = String::with_capacity(f.len() + 2);
                        esc.push('"');
                        for ch in f.chars() {
                            match ch {
                                '"' => esc.push_str("\\\""),
                                '\\' => esc.push_str("\\\\"),
                                '\n' | '\r' | '\0' => {}
                                _ => esc.push(ch),
                            }
                        }
                        esc.push('"');
                        esc
                    }
                    FontItem::Generic(g) => match g.name.as_str() {
                        "system_sans" => "system-ui,-apple-system,sans-serif".into(),
                        "sans_serif" => "sans-serif".into(),
                        other => other.into(),
                    },
                    FontItem::EnumVariant(ev) => match ev.variant.name.as_str() {
                        "SystemSans" => "system-ui,-apple-system,sans-serif".into(),
                        "SansSerif" => "sans-serif".into(),
                        "Serif" => "serif".into(),
                        "Monospace" => "monospace".into(),
                        other => other.to_ascii_lowercase(),
                    },
                })
                .collect();
            vars.push(format!("--f-{k}:{}", parts.join(",")));
        }
        if !vars.is_empty() {
            out.push_str(&format!(":root{{{}}}\n", vars.join(";")));
        }
        if !theme.dark.is_empty() {
            let dark_vars: Vec<String> = theme
                .dark
                .iter()
                .map(|(k, v)| format!("--c-{k}:{v}"))
                .collect();
            out.push_str(&format!(
                "@media (prefers-color-scheme: dark){{:root{{{}}}}}\n",
                dark_vars.join(";")
            ));
        }
    }

    if let Some(page) = &tir.styles.page {
        out.push_str(&format!(
            "@page{{size:{};margin:{} {} {} {};}}\n",
            page.size, page.pad[0], page.pad[1], page.pad[2], page.pad[3]
        ));
    }

    let mut layout_rules = Vec::new();
    let mut base_rules = Vec::new();
    let mut inline_rules = Vec::new();
    let mut state_rules = Vec::new();
    let mut print_rules = Vec::new();

    for (key, cls) in rules {
        let line = format!(".{cls}{}{{{}}}", key.pseudo, key.decl);
        match key.layer {
            CssLayer::Layout => layout_rules.push(line),
            CssLayer::Base => base_rules.push(line),
            CssLayer::Inline => inline_rules.push(line),
            CssLayer::State => state_rules.push(line),
            CssLayer::Print => print_rules.push(line),
        }
    }

    if !layout_rules.is_empty() {
        out.push_str(&format!("@layer layout{{{}}}\n", layout_rules.join("")));
    }
    if !base_rules.is_empty() {
        out.push_str(&format!("@layer base{{{}}}\n", base_rules.join("")));
    }
    if !inline_rules.is_empty() {
        out.push_str(&format!("@layer inline{{{}}}\n", inline_rules.join("")));
    }
    if !state_rules.is_empty() {
        out.push_str(&format!("@layer state{{{}}}\n", state_rules.join("")));
    }
    if !print_rules.is_empty() {
        out.push_str(&format!(
            "@layer print{{@media print{{{}}}}}\n",
            print_rules.join("")
        ));
    }

    out
}
