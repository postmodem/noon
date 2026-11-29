//! View IR (`VirProgram`) and deterministic `@layer` atomic CSS generation.

#![allow(dead_code)]

use std::collections::BTreeMap;

use crate::ast::{self, Expr, ExprKind, FontItem, StyleEntry, StyleProp, StyleStateKind};
use crate::tir::TirProgram;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CssLayer {
    Base,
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

pub fn build(tir: &TirProgram) -> VirProgram {
    let mut keys: BTreeMap<AtomicRuleKey, ()> = BTreeMap::new();

    // 1. Collect atomic declarations from every `style` declaration.
    for item in &tir.ast.items {
        if let ast::ItemKind::Style(style) = &item.kind {
            collect_style_entries(&style.entries, &mut keys);
        }
    }

    // 2. Collect atomic declarations from inline layout & style props in all `view`s and `route`s.
    for item in &tir.ast.items {
        match &item.kind {
            ast::ItemKind::View(v) => collect_view_block_css(&v.body, false, &mut keys),
            ast::ItemKind::Route(r) => {
                collect_view_block_css(&r.loading, false, &mut keys);
                collect_view_block_css(&r.not_found, false, &mut keys);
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

fn collect_style_entries(entries: &[StyleEntry], keys: &mut BTreeMap<AtomicRuleKey, ()>) {
    for entry in entries {
        match entry {
            StyleEntry::Prop(p) => collect_prop_rules(p, CssLayer::Base, "", keys),
            StyleEntry::State { kind, props, .. } => {
                let (layer, pseudo) = match kind {
                    StyleStateKind::Hover => (CssLayer::State, ":hover"),
                    StyleStateKind::Focus => (CssLayer::State, ":focus-visible"),
                    StyleStateKind::Active => (CssLayer::State, ":active"),
                    StyleStateKind::Disabled => (CssLayer::State, ":disabled"),
                    StyleStateKind::Print => (CssLayer::Print, ""),
                };
                for p in props {
                    collect_prop_rules(p, layer, pseudo, keys);
                }
            }
            StyleEntry::Case {
                arms, else_entries, ..
            } => {
                for arm in arms {
                    collect_style_entries(&arm.entries, keys);
                }
                if let Some(es) = else_entries {
                    collect_style_entries(es, keys);
                }
            }
        }
    }
}

fn collect_prop_rules(
    prop: &StyleProp,
    layer: CssLayer,
    pseudo: &str,
    keys: &mut BTreeMap<AtomicRuleKey, ()>,
) {
    if let ExprKind::If {
        then_block,
        else_block,
        ..
    } = &prop.value.kind
    {
        if let Some(ast::Stmt {
            kind: ast::StmtKind::Expr(e),
            ..
        }) = then_block.stmts.first()
        {
            for decl in prop_to_css_decls(&prop.name.name, e) {
                insert_rule(keys, layer, pseudo, decl);
            }
        }
        if let Some(eb) = else_block
            && let Some(ast::Stmt {
                kind: ast::StmtKind::Expr(e),
                ..
            }) = eb.stmts.first()
        {
            for decl in prop_to_css_decls(&prop.name.name, e) {
                insert_rule(keys, layer, pseudo, decl);
            }
        }
        return;
    }

    for decl in prop_to_css_decls(&prop.name.name, &prop.value) {
        insert_rule(keys, layer, pseudo, decl);
    }
}

fn collect_view_block_css(
    block: &ast::Block,
    in_chrome: bool,
    keys: &mut BTreeMap<AtomicRuleKey, ()>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            ast::StmtKind::Element { name, args, body } => {
                let el = name.name.as_str();
                for decl in element_args_to_css_decls(el, args) {
                    insert_rule(keys, CssLayer::Base, "", decl);
                }
                let child_in_chrome =
                    in_chrome || matches!(el, "aside" | "nav" | "header" | "footer");
                if let Some(b) = body {
                    // Emit `content-visibility: auto` on containers whose sole child is an `each` outside chrome.
                    if !child_in_chrome
                        && b.stmts.len() == 1
                        && matches!(b.stmts[0].kind, ast::StmtKind::Each { .. })
                    {
                        insert_rule(
                            keys,
                            CssLayer::Base,
                            "",
                            "content-visibility:auto;contain-intrinsic-size:auto 48px".into(),
                        );
                    }
                    collect_view_block_css(b, child_in_chrome, keys);
                }
            }
            ast::StmtKind::Each { body, .. } => {
                collect_view_block_css(body, in_chrome, keys);
            }
            ast::StmtKind::Expr(expr) => match &expr.kind {
                ExprKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    collect_view_block_css(then_block, in_chrome, keys);
                    if let Some(eb) = else_block {
                        collect_view_block_css(eb, in_chrome, keys);
                    }
                }
                ExprKind::Case {
                    arms, else_block, ..
                } => {
                    for arm in arms {
                        collect_view_block_css(&arm.body, in_chrome, keys);
                    }
                    if let Some(eb) = else_block {
                        collect_view_block_css(eb, in_chrome, keys);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

pub fn element_args_to_css_decls(el: &str, args: &[ast::CallArg]) -> Vec<String> {
    let mut decls = Vec::new();
    match el {
        "row" => decls.push("display:flex;flex-direction:row".into()),
        "column" => decls.push("display:flex;flex-direction:column".into()),
        "wrap" => decls.push("display:flex;flex-wrap:wrap".into()),
        "grid" => decls.push("display:grid".into()),
        "spacer" => decls.push("flex-grow:1".into()),
        _ => {}
    }

    for arg in args {
        if let Some(key) = &arg.name {
            match key.name.as_str() {
                "gap" => {
                    if let Some(v) = expr_to_space_css(&arg.value) {
                        decls.push(format!("gap:{v}"));
                    }
                }
                "align" => {
                    if let ExprKind::Var(v) = &arg.value.kind {
                        decls.push(format!("align-items:{}", flex_align_css(v)));
                    }
                }
                "justify" => {
                    if let ExprKind::Var(v) = &arg.value.kind {
                        decls.push(format!("justify-content:{}", flex_justify_css(v)));
                    }
                }
                "align_self" => {
                    if let ExprKind::Var(v) = &arg.value.kind {
                        decls.push(format!("align-self:{}", flex_align_css(v)));
                    }
                }
                "grow" => {
                    if let ExprKind::Int(n) = arg.value.kind {
                        decls.push(format!("flex-grow:{n}"));
                    }
                }
                "columns" => {
                    if let ExprKind::Int(n) = arg.value.kind {
                        decls.push(format!("grid-template-columns:repeat({n},minmax(0,1fr))"));
                    }
                }
                "width" | "height" | "min_height" | "max_width" | "pad" | "size" | "weight"
                | "ink" | "align_text" => {
                    decls.extend(prop_to_css_decls(&key.name, &arg.value));
                }
                _ => {}
            }
        } else if let ExprKind::Var(flag) = &arg.value.kind {
            match flag.as_str() {
                "row" => decls.push("display:flex;flex-direction:row".into()),
                "column" => decls.push("display:flex;flex-direction:column".into()),
                "wrap" => decls.push("display:flex;flex-wrap:wrap".into()),
                "grid" => decls.push("display:grid".into()),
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
            if let Some(c) = expr_to_color_css(value) {
                out.push(format!("background-color:{c}"));
            }
        }
        "ink" => {
            if let Some(c) = expr_to_color_css(value) {
                out.push(format!("color:{c}"));
            }
        }
        "font" => match &value.kind {
            ExprKind::Var(v) if v == "inherit" => out.push("font-family:inherit".into()),
            ExprKind::Field { field, .. } => {
                out.push(format!("font-family:var(--f-{})", field.name))
            }
            _ => {}
        },
        "size" => match &value.kind {
            ExprKind::Dim(d) => out.push(format!("font-size:{}", d.raw)),
            ExprKind::Var(v) if v == "inherit" => out.push("font-size:inherit".into()),
            _ => {}
        },
        "weight" => {
            if let ExprKind::Var(v) = &value.kind {
                let css_w = match v.as_str() {
                    "normal" => "400",
                    "medium" => "500",
                    "semibold" => "600",
                    "bold" => "700",
                    "inherit" => "inherit",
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
        "align_text" => {
            if let ExprKind::Var(v) = &value.kind {
                out.push(format!("text-align:{v}"));
            }
        }
        "border" | "border_top" | "border_right" | "border_bottom" | "border_left" | "outline" => {
            let css_prop = name.replace('_', "-");
            if matches!(&value.kind, ExprKind::Var(v) if v == "none") {
                out.push(format!("{css_prop}:none"));
            } else if let ExprKind::Tuple(items) = &value.kind
                && items.len() == 3
                && let (ExprKind::Dim(d), ExprKind::Var(st), Some(col)) =
                    (&items[0].kind, &items[1].kind, expr_to_color_css(&items[2]))
            {
                out.push(format!("{css_prop}:{} {st} {col}", d.raw));
            }
        }
        "radius" => match &value.kind {
            ExprKind::Dim(d) => out.push(format!("border-radius:{}", d.raw)),
            ExprKind::Field { field, .. } => {
                out.push(format!("border-radius:var(--r-{})", field.name))
            }
            _ => {}
        },
        "pad" => match &value.kind {
            ExprKind::Dim(d) => out.push(format!("padding:{}", d.raw)),
            ExprKind::Field { field, .. } => out.push(format!("padding:var(--s-{})", field.name)),
            ExprKind::NamedTuple(fields) => {
                for (k, v) in fields {
                    if let Some(sv) = expr_to_space_css(v) {
                        match k.name.as_str() {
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
        },
        "width" | "height" => match &value.kind {
            ExprKind::Dim(d) => out.push(format!("{name}:{}", d.raw)),
            ExprKind::Var(v) if v == "fill" => out.push(format!("{name}:100%")),
            ExprKind::Var(v) if v == "hug" => out.push(format!("{name}:fit-content")),
            _ => {}
        },
        "min_height" | "max_width" => {
            if let ExprKind::Dim(d) = &value.kind {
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
        _ => {}
    }
    out
}

fn expr_to_color_css(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Color(hex) => Some(hex.clone()),
        ExprKind::Var(v) if matches!(v.as_str(), "transparent" | "inherit") => Some(v.clone()),
        ExprKind::Field { field, .. } => Some(format!("var(--c-{})", field.name)),
        _ => None,
    }
}

fn expr_to_space_css(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Dim(d) => Some(d.raw.clone()),
        ExprKind::Field { field, .. } => Some(format!("var(--s-{})", field.name)),
        _ => None,
    }
}

fn flex_align_css(v: &str) -> &'static str {
    match v {
        "start" => "flex-start",
        "center" => "center",
        "end" => "flex-end",
        "stretch" => "stretch",
        _ => "stretch",
    }
}

fn flex_justify_css(v: &str) -> &'static str {
    match v {
        "start" => "flex-start",
        "center" => "center",
        "end" => "flex-end",
        "between" => "space-between",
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
    out.push_str("@layer reset, base, state, media, print;\n");
    out.push_str("@layer reset{*,*::before,*::after{box-sizing:border-box}body{margin:0}button,input,textarea{font:inherit;color:inherit;background:none;border:0}}\n");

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
                    FontItem::Family(f, _) => format!("\"{f}\""),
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

    let mut base_rules = Vec::new();
    let mut state_rules = Vec::new();
    let mut print_rules = Vec::new();

    for (key, cls) in rules {
        let line = format!(".{cls}{}{{{}}}", key.pseudo, key.decl);
        match key.layer {
            CssLayer::Base => base_rules.push(line),
            CssLayer::State => state_rules.push(line),
            CssLayer::Print => print_rules.push(line),
        }
    }

    if !base_rules.is_empty() {
        out.push_str(&format!("@layer base{{{}}}\n", base_rules.join("")));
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
