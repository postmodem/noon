//! Compiler-owned styling (`theme`, `page`, `style`) validation and canonical CSS helpers.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ast::{
    self, Expr, ExprKind, FontItem, PatternKind, StyleEntry, StyleProp, StyleStateKind, ThemeValue,
};
use crate::diag::{Diagnostic, did_you_mean, empty_parens_decl_diag, empty_parens_variant_diag};
use crate::source::Span;
use crate::tir::{
    CheckedPage, CheckedStyle, CheckedStyleOverlay, CheckedTheme, TirProgram, Ty,
    is_reserved_pascal_name,
};

pub fn style_state_order(kind: StyleStateKind) -> u8 {
    match kind {
        StyleStateKind::Hover => 0,
        StyleStateKind::Focus => 1,
        StyleStateKind::Active => 2,
        StyleStateKind::Disabled => 3,
        StyleStateKind::Print => 4,
    }
}

/// Extracts `(section, token_ident)` from `Theme.<section>.<token>`.
pub fn extract_theme_token(expr: &Expr) -> Option<(&str, &ast::Ident)> {
    if let ExprKind::Field { target, field } = &expr.kind
        && let ExprKind::Field {
            target: root,
            field: section,
        } = &target.kind
        && matches!(&root.kind, ExprKind::TypeRef(n) if n == "Theme")
    {
        return Some((section.name.as_str(), field));
    }
    None
}

/// Detects removed 0.8 bare theme token forms (`color.x`, `space.x`, `radius.x`, `font.x`).
fn extract_legacy_bare_theme_token(expr: &Expr) -> Option<(&str, &ast::Ident)> {
    if let ExprKind::Field { target, field } = &expr.kind
        && let ExprKind::Var(ns) = &target.kind
        && matches!(ns.as_str(), "color" | "space" | "radius" | "font")
    {
        return Some((ns.as_str(), field));
    }
    None
}

/// Returns whether two CSS property names collide (including `padding` shorthand vs `padding-*` sides).
pub fn css_props_overlap(a: &str, b: &str) -> bool {
    a == b
        || (a == "padding" && b.starts_with("padding-"))
        || (b == "padding" && a.starts_with("padding-"))
}

/// Returns every CSS property name that `name: value` may set.
pub fn style_prop_css_names(name: &str, value: &Expr) -> BTreeSet<&'static str> {
    let mut out = BTreeSet::new();
    match name {
        "bg" => {
            out.insert("background-color");
        }
        "ink" => {
            out.insert("color");
        }
        "font" => {
            out.insert("font-family");
        }
        "font_size" => {
            out.insert("font-size");
        }
        "weight" => {
            out.insert("font-weight");
        }
        "line_height" => {
            out.insert("line-height");
        }
        "uppercase" => {
            out.insert("text-transform");
        }
        "text_align" => {
            out.insert("text-align");
        }
        "border" => {
            out.insert("border");
        }
        "border_top" => {
            out.insert("border-top");
        }
        "border_right" => {
            out.insert("border-right");
        }
        "border_bottom" => {
            out.insert("border-bottom");
        }
        "border_left" => {
            out.insert("border-left");
        }
        "outline" => {
            out.insert("outline");
        }
        "radius" => {
            out.insert("border-radius");
        }
        "width" => {
            out.insert("width");
        }
        "height" => {
            out.insert("height");
        }
        "min_height" => {
            out.insert("min-height");
        }
        "max_width" => {
            out.insert("max-width");
        }
        "opacity" => {
            out.insert("opacity");
        }
        "hide" => {
            out.insert("display");
        }
        "keep_with_next" => {
            out.insert("break-after");
        }
        "object_fit" => {
            out.insert("object-fit");
        }
        "aspect_ratio" => {
            out.insert("aspect-ratio");
        }
        "overflow" => {
            out.insert("overflow");
        }
        "white_space" => {
            out.insert("white-space");
        }
        "pad" => match &value.kind {
            ExprKind::Ternary {
                then_expr,
                else_expr,
                ..
            } => {
                out.extend(style_prop_css_names("pad", then_expr));
                out.extend(style_prop_css_names("pad", else_expr));
            }
            ExprKind::NamedTuple(fields) => {
                for (k, _) in fields {
                    match k.name.as_str() {
                        "all" => {
                            out.insert("padding");
                        }
                        "x" => {
                            out.insert("padding-left");
                            out.insert("padding-right");
                        }
                        "y" => {
                            out.insert("padding-top");
                            out.insert("padding-bottom");
                        }
                        "top" => {
                            out.insert("padding-top");
                        }
                        "right" => {
                            out.insert("padding-right");
                        }
                        "bottom" => {
                            out.insert("padding-bottom");
                        }
                        "left" => {
                            out.insert("padding-left");
                        }
                        _ => {}
                    }
                }
            }
            _ => {
                out.insert("padding");
            }
        },
        _ => {}
    }
    out
}

/// Returns CSS property names set unconditionally by a single `StyleProp` (intersection across ternary arms).
fn unconditional_prop_css_names(name: &str, value: &Expr) -> BTreeSet<&'static str> {
    if let ExprKind::Ternary {
        then_expr,
        else_expr,
        ..
    } = &value.kind
    {
        let left = unconditional_prop_css_names(name, then_expr);
        let right = unconditional_prop_css_names(name, else_expr);
        return left.intersection(&right).copied().collect();
    }
    style_prop_css_names(name, value)
}

fn collect_unconditional_css_props(entries: &[StyleEntry]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for entry in entries {
        if let StyleEntry::Prop(prop) = entry {
            for css_prop in unconditional_prop_css_names(&prop.name.name, &prop.value) {
                out.insert(css_prop.to_string());
            }
        }
    }
    out
}

pub fn format_rgba(r: u8, g: u8, b: u8, a: u8) -> String {
    if a == 255 {
        format!("#{r:02x}{g:02x}{b:02x}")
    } else {
        let raw = format!("{:.4}", (a as f64) / 255.0);
        let trimmed = raw.trim_end_matches('0').trim_end_matches('.');
        format!("rgb({r} {g} {b} / {trimmed})")
    }
}

pub fn parse_hex_color(raw: &str) -> Result<String, &'static str> {
    let hex = raw.strip_prefix('#').unwrap_or(raw);
    if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("color hex string must contain only hexadecimal digits (`0`-`9`, `a`-`f`)");
    }
    match hex.len() {
        3 => {
            let lower = hex.to_ascii_lowercase();
            let mut out = String::with_capacity(7);
            out.push('#');
            for ch in lower.chars() {
                out.push(ch);
                out.push(ch);
            }
            Ok(out)
        }
        6 => Ok(format!("#{}", hex.to_ascii_lowercase())),
        8 => {
            let r = u8::from_str_radix(&hex[0..2], 16).unwrap();
            let g = u8::from_str_radix(&hex[2..4], 16).unwrap();
            let b = u8::from_str_radix(&hex[4..6], 16).unwrap();
            let a = u8::from_str_radix(&hex[6..8], 16).unwrap();
            Ok(format_rgba(r, g, b, a))
        }
        _ => Err("use 3, 6, or 8 hex digits such as `\"#fff\"`, `\"#f6f4ef\"`, or `\"#1c191780\"`"),
    }
}

/// Evaluates a validated color expression directly to its canonical CSS representation.
pub fn resolve_color_css(expr: &Expr) -> Option<String> {
    if let Some(("color", tok)) = extract_theme_token(expr) {
        return Some(format!("var(--c-{})", tok.name));
    }
    match &expr.kind {
        ExprKind::Color(c) => Some(c.clone()),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if args.is_empty() && empty_parens.is_none() && enum_name.name == "Color" => {
            match variant.name.as_str() {
                "Transparent" => Some("transparent".into()),
                "Inherit" => Some("inherit".into()),
                _ => None,
            }
        }
        ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } if matches!(&target.kind, ExprKind::TypeRef(n) if n == "Color") => {
            match method.name.as_str() {
                "rgb" if args.len() == 3 && args.iter().all(|a| a.name.is_none()) => {
                    let mut ch = [0u8; 3];
                    for (i, arg) in args.iter().enumerate() {
                        if let ExprKind::Int(v) = arg.value.kind
                            && (0..=255).contains(&v)
                        {
                            ch[i] = v as u8;
                        } else {
                            return None;
                        }
                    }
                    Some(format_rgba(ch[0], ch[1], ch[2], 255))
                }
                "rgba" if args.len() == 4 && args.iter().all(|a| a.name.is_none()) => {
                    let mut ch = [0u8; 4];
                    for (i, arg) in args.iter().enumerate() {
                        if let ExprKind::Int(v) = arg.value.kind
                            && (0..=255).contains(&v)
                        {
                            ch[i] = v as u8;
                        } else {
                            return None;
                        }
                    }
                    Some(format_rgba(ch[0], ch[1], ch[2], ch[3]))
                }
                "hex"
                    if args.len() == 1
                        && args[0].name.is_none()
                        && let ExprKind::Str(parts) = &args[0].value.kind =>
                {
                    let mut s = String::new();
                    for p in parts {
                        match p {
                            ast::StrPart::Lit(l) => s.push_str(l),
                            ast::StrPart::Expr(..) => return None,
                        }
                    }
                    parse_hex_color(&s).ok()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub fn check_styles(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    // 1. Check base `theme` and its nested `when Media::Dark` overlays.
    let mut base_theme: Option<(&ast::ThemeDecl, Span)> = None;
    let mut flat_dark_overlays: Vec<(&ast::ThemeDecl, Span)> = Vec::new();
    for item in items {
        if let ast::ItemKind::Theme(theme) = &item.kind {
            if is_reserved_pascal_name(&theme.name.name) {
                errors.push(
                    Diagnostic::new(
                        format!("cannot redeclare built-in name `{}`", theme.name.name),
                        theme.name.span,
                    )
                    .label("choose a different `PascalCase` theme name"),
                );
            }
            if theme.when.is_empty() {
                if let Some((_, prev_span)) = base_theme {
                    errors.push(
                        Diagnostic::new("duplicate `theme` declaration", item.span)
                            .label("at most one base `theme` declaration is allowed")
                            .note("first `theme` declared here", prev_span),
                    );
                } else {
                    base_theme = Some((theme, item.span));
                }
            } else {
                flat_dark_overlays.push((theme, item.span));
            }
        }
    }

    if let Some((theme, span)) = base_theme {
        let mut checked = check_base_theme(tir, theme, span, errors);
        let base_color_set: HashSet<String> =
            checked.colors.iter().map(|(k, _)| k.clone()).collect();
        let mut seen_dark_overlay: Option<Span> = None;

        for overlay in &theme.overlays {
            if !validate_theme_overlay_conds(&overlay.when, overlay.span, errors) {
                continue;
            }
            if let Some(prev_span) = seen_dark_overlay {
                errors.push(
                    Diagnostic::new(
                        "duplicate `when Media::Dark` overlay in `theme`",
                        overlay.span,
                    )
                    .label("at most one `when Media::Dark` overlay is allowed")
                    .note("first dark overlay declared here", prev_span),
                );
                continue;
            }
            seen_dark_overlay = Some(overlay.span);
            checked.dark =
                check_dark_theme_overlay_sections(tir, &overlay.sections, &base_color_set, errors);
        }

        for (overlay, o_span) in &flat_dark_overlays {
            if overlay.name.name != theme.name.name {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "theme overlay `{}` does not match base theme `{}`",
                            overlay.name.name, theme.name.name
                        ),
                        overlay.name.span,
                    )
                    .label("nest `when Media::Dark { color { ... } }` inside the `theme` block"),
                );
                continue;
            }
            if !validate_theme_overlay_conds(&overlay.when, *o_span, errors) {
                continue;
            }
            if let Some(prev_span) = seen_dark_overlay {
                errors.push(
                    Diagnostic::new("duplicate `when Media::Dark` overlay in `theme`", *o_span)
                        .label("at most one `when Media::Dark` overlay is allowed")
                        .note("first dark overlay declared here", prev_span),
                );
                continue;
            }
            seen_dark_overlay = Some(*o_span);
            checked.dark =
                check_dark_theme_overlay_sections(tir, &overlay.sections, &base_color_set, errors);
        }

        tir.styles.theme = Some(checked);
    } else {
        for (overlay, o_span) in &flat_dark_overlays {
            let _ = validate_theme_overlay_conds(&overlay.when, *o_span, errors);
            errors.push(
                Diagnostic::new(
                    format!(
                        "theme overlay `{}` has no matching base `theme {}`",
                        overlay.name.name, overlay.name.name
                    ),
                    *o_span,
                )
                .label(format!(
                    "declare `theme {} {{ ... }}` first",
                    overlay.name.name
                )),
            );
        }
    }

    // 2. Check `page` (at most one).
    for item in items {
        if let ast::ItemKind::Page(page) = &item.kind {
            if is_reserved_pascal_name(&page.name.name) {
                errors.push(
                    Diagnostic::new(
                        format!("cannot redeclare built-in name `{}`", page.name.name),
                        page.name.span,
                    )
                    .label("choose a different `PascalCase` page name"),
                );
            }
            if let Some(prev) = &tir.styles.page {
                errors.push(
                    Diagnostic::new("duplicate `page` declaration", item.span)
                        .label("at most one `page` declaration is allowed")
                        .note("first `page` declared here", prev.span),
                );
                continue;
            }
            tir.styles.page = Some(check_page(page, item.span, errors));
        }
    }

    // 3. Collect base `style` signatures and separate top-level `when` overlays.
    struct PendingStyleOverlay {
        conds: Vec<ast::EnumVariantRef>,
        entries: Vec<StyleEntry>,
        span: Span,
    }
    let mut nested_style_overlays: Vec<(usize, Vec<PendingStyleOverlay>)> = Vec::new();
    for item in items {
        if let ast::ItemKind::Style(style) = &item.kind
            && style.when.is_empty()
        {
            if let Some(ep) = style.empty_parens {
                errors.push(empty_parens_decl_diag(
                    "zero-parameter `style`",
                    &style.name.name,
                    ep,
                ));
            }
            if is_reserved_pascal_name(&style.name.name) {
                errors.push(
                    Diagnostic::new(
                        format!("cannot redeclare built-in name `{}`", style.name.name),
                        style.name.span,
                    )
                    .label("choose a different `PascalCase` style name"),
                );
            }
            if let Some(&idx) = tir.styles.style_by_name.get(&style.name.name) {
                errors.push(
                    Diagnostic::new(
                        format!("duplicate style `{}`", style.name.name),
                        style.name.span,
                    )
                    .note("first declared here", tir.styles.styles[idx].span),
                );
                continue;
            }
            let mut params = Vec::new();
            let mut seen = HashSet::new();
            for p in &style.params {
                if !seen.insert(p.name.name.clone()) {
                    errors.push(Diagnostic::new(
                        format!("duplicate parameter `{}`", p.name.name),
                        p.name.span,
                    ));
                }
                let ty = resolve_style_param_type(tir, &p.ty, errors);
                params.push((p.name.name.clone(), ty));
            }

            let mut base_entries = Vec::new();
            let mut top_overlays = Vec::new();
            for entry in &style.entries {
                if let StyleEntry::Overlay {
                    conds,
                    entries,
                    span,
                } = entry
                {
                    top_overlays.push(PendingStyleOverlay {
                        conds: conds.clone(),
                        entries: entries.clone(),
                        span: *span,
                    });
                } else {
                    base_entries.push(entry.clone());
                }
            }

            let unconditional_css_props = collect_unconditional_css_props(&base_entries);
            let idx = tir.styles.styles.len();
            tir.styles.styles.push(CheckedStyle {
                name: style.name.name.clone(),
                params,
                base_entries,
                overlays: Vec::new(),
                unconditional_css_props,
                span: item.span,
            });
            tir.styles
                .style_by_name
                .insert(style.name.name.clone(), idx);
            nested_style_overlays.push((idx, top_overlays));
        }
    }

    // 4. Validate base `style` bodies and within-style duplicate property paths.
    for idx in 0..tir.styles.styles.len() {
        let params: HashMap<String, Ty> = tir.styles.styles[idx].params.iter().cloned().collect();
        let entries = tir.styles.styles[idx].base_entries.clone();
        check_style_entries(tir, &params, &entries, errors);
        check_style_dup_paths(&entries, &HashMap::new(), errors);
    }

    // 5. Validate nested `when State::*` / `when Media::Print` overlays (and any legacy flat overlays).
    let mut seen_overlay_conds: HashMap<(usize, u8), Span> = HashMap::new();
    for (idx, top_overlays) in nested_style_overlays {
        let style_name = tir.styles.styles[idx].name.clone();
        let params: HashMap<String, Ty> = tir.styles.styles[idx].params.iter().cloned().collect();
        for PendingStyleOverlay {
            conds,
            entries,
            span: o_span,
        } in top_overlays
        {
            let mut resolved_conds = Vec::new();
            for cond in &conds {
                if let Some(kind) = resolve_style_overlay_cond(cond, errors) {
                    let key = (idx, style_state_order(kind));
                    if let Some(&prev_span) = seen_overlay_conds.get(&key) {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "duplicate overlay condition `{}::{}` on style `{style_name}`",
                                    cond.enum_name.name, cond.variant.name
                                ),
                                cond.span,
                            )
                            .note("first declared here", prev_span),
                        );
                    } else {
                        seen_overlay_conds.insert(key, cond.span);
                        resolved_conds.push(kind);
                    }
                }
            }
            check_style_entries(tir, &params, &entries, errors);
            check_style_dup_paths(&entries, &HashMap::new(), errors);
            for kind in resolved_conds {
                tir.styles.styles[idx].overlays.push(CheckedStyleOverlay {
                    cond: kind,
                    entries: entries.clone(),
                    span: o_span,
                });
            }
        }
    }

    for item in items {
        if let ast::ItemKind::Style(style) = &item.kind
            && !style.when.is_empty()
        {
            if let Some(ep) = style.empty_parens {
                errors.push(empty_parens_decl_diag(
                    "`style` overlay",
                    &style.name.name,
                    ep,
                ));
            }
            if !style.params.is_empty() {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "style overlay `{}` cannot declare parameters",
                            style.name.name
                        ),
                        style.name.span,
                    )
                    .label(format!(
                        "declare parameters only on the base `style {}`",
                        style.name.name
                    )),
                );
            }
            let Some(&idx) = tir.styles.style_by_name.get(&style.name.name) else {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "style overlay `{}` has no base `style {}` declaration",
                            style.name.name, style.name.name
                        ),
                        style.name.span,
                    )
                    .label(format!(
                        "declare `style {} {{ ... }}` first",
                        style.name.name
                    )),
                );
                continue;
            };

            let mut resolved_conds = Vec::new();
            for cond in &style.when {
                if let Some(kind) = resolve_style_overlay_cond(cond, errors) {
                    let key = (idx, style_state_order(kind));
                    if let Some(&prev_span) = seen_overlay_conds.get(&key) {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "duplicate overlay condition `{}::{}` on style `{}`",
                                    cond.enum_name.name, cond.variant.name, style.name.name
                                ),
                                cond.span,
                            )
                            .note("first declared here", prev_span),
                        );
                    } else {
                        seen_overlay_conds.insert(key, cond.span);
                        resolved_conds.push(kind);
                    }
                }
            }

            let params: HashMap<String, Ty> =
                tir.styles.styles[idx].params.iter().cloned().collect();
            check_style_entries(tir, &params, &style.entries, errors);
            check_style_dup_paths(&style.entries, &HashMap::new(), errors);

            for kind in resolved_conds {
                tir.styles.styles[idx].overlays.push(CheckedStyleOverlay {
                    cond: kind,
                    entries: style.entries.clone(),
                    span: item.span,
                });
            }
        }
    }

    for st in &mut tir.styles.styles {
        st.overlays.sort_by_key(|o| style_state_order(o.cond));
    }
}

fn validate_theme_overlay_conds(
    conds: &[ast::EnumVariantRef],
    fallback_span: Span,
    errors: &mut Vec<Diagnostic>,
) -> bool {
    if conds.len() != 1 {
        errors.push(
            Diagnostic::new(
                "`theme` overlay accepts only a single `Media::Dark` condition",
                conds.first().map(|c| c.span).unwrap_or(fallback_span),
            )
            .label("write `when Media::Dark { color { ... } }`"),
        );
        return false;
    }
    let c = &conds[0];
    if c.enum_name.name == "Media" && c.variant.name == "Dark" {
        if let Some(ep) = c.empty_parens {
            errors.push(empty_parens_variant_diag("Media::Dark", ep));
        }
        true
    } else {
        errors.push(
            Diagnostic::new(
                format!(
                    "invalid `theme` overlay condition `{}::{}`",
                    c.enum_name.name, c.variant.name
                ),
                c.span,
            )
            .label("only `Media::Dark` is valid in a `theme` `when` overlay"),
        );
        false
    }
}

fn resolve_style_overlay_cond(
    cond: &ast::EnumVariantRef,
    errors: &mut Vec<Diagnostic>,
) -> Option<StyleStateKind> {
    let kind = match (cond.enum_name.name.as_str(), cond.variant.name.as_str()) {
        ("State", "Hover") => Some(StyleStateKind::Hover),
        ("State", "Focus") => Some(StyleStateKind::Focus),
        ("State", "Active") => Some(StyleStateKind::Active),
        ("State", "Disabled") => Some(StyleStateKind::Disabled),
        ("Media", "Print") => Some(StyleStateKind::Print),
        ("Media", "Dark") => {
            errors.push(
                Diagnostic::new("`Media::Dark` is not valid on `style`", cond.span)
                    .label("use `when Media::Dark { color { ... } }` inside `theme` to override dark mode colors"),
            );
            None
        }
        (en, var) => {
            errors.push(
                Diagnostic::new(
                    format!("invalid `style` overlay condition `{en}::{var}`"),
                    cond.span,
                )
                .label(
                    "valid conditions are `State::Hover`, `State::Focus`, `State::Active`, `State::Disabled`, and `Media::Print`",
                ),
            );
            None
        }
    };
    if kind.is_some()
        && let Some(ep) = cond.empty_parens
    {
        errors.push(empty_parens_variant_diag(
            &format!("{}::{}", cond.enum_name.name, cond.variant.name),
            ep,
        ));
    }
    kind
}

fn check_base_theme(
    tir: &TirProgram,
    theme: &ast::ThemeDecl,
    span: Span,
    errors: &mut Vec<Diagnostic>,
) -> CheckedTheme {
    let mut colors = Vec::new();
    let mut color_set = HashSet::new();
    let mut space = Vec::new();
    let mut space_set = HashSet::new();
    let mut radius = Vec::new();
    let mut radius_set = HashSet::new();
    let mut fonts = Vec::new();
    let mut font_set = HashSet::new();
    let mut seen_sections = HashSet::new();

    for section in &theme.sections {
        let sec_key = section.kind as u8;
        if !seen_sections.insert(sec_key) {
            errors.push(Diagnostic::new(
                "duplicate section in `theme`",
                section.span,
            ));
        }
        for entry in &section.entries {
            crate::check::reject_effect_suffix(&entry.name, "theme token", errors);
            match section.kind {
                ast::ThemeSectionKind::Color => {
                    if !color_set.insert(entry.name.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!("duplicate color token `{}`", entry.name.name),
                            entry.name.span,
                        ));
                    }
                    if let ThemeValue::ColorExpr(expr) = &entry.value
                        && let Some(css) = eval_color_expr(tir, expr, false, false, errors)
                    {
                        colors.push((entry.name.name.clone(), css));
                    }
                }
                ast::ThemeSectionKind::Dark => {}
                ast::ThemeSectionKind::Space => {
                    if !space_set.insert(entry.name.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!("duplicate space token `{}`", entry.name.name),
                            entry.name.span,
                        ));
                    }
                    if let ThemeValue::Dim(dim, _) = &entry.value {
                        space.push((entry.name.name.clone(), dim.clone()));
                    }
                }
                ast::ThemeSectionKind::Radius => {
                    if !radius_set.insert(entry.name.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!("duplicate radius token `{}`", entry.name.name),
                            entry.name.span,
                        ));
                    }
                    if let ThemeValue::Dim(dim, _) = &entry.value {
                        radius.push((entry.name.name.clone(), dim.clone()));
                    }
                }
                ast::ThemeSectionKind::Font => {
                    if !font_set.insert(entry.name.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!("duplicate font token `{}`", entry.name.name),
                            entry.name.span,
                        ));
                    }
                    if let ThemeValue::FontStack(stack) = &entry.value {
                        for item in stack {
                            match item {
                                FontItem::Family(name, span) => {
                                    if name.trim().is_empty()
                                        || name.chars().any(|c| {
                                            c.is_control()
                                                || matches!(c, '"' | '\\' | ';' | '{' | '}')
                                        })
                                    {
                                        errors.push(
                                            Diagnostic::new(
                                                format!(
                                                    "invalid font family name `{name}` in `theme` `font` stack"
                                                ),
                                                *span,
                                            )
                                            .label("font family names must be non-empty and cannot contain control characters or CSS syntax characters (`\"`, `\\`, `;`, `{`, `}`)"),
                                        );
                                    }
                                }
                                FontItem::EnumVariant(ev) => {
                                    if ev.enum_name.name != "Font"
                                        || !matches!(
                                            ev.variant.name.as_str(),
                                            "SystemSans" | "SansSerif" | "Serif" | "Monospace"
                                        )
                                    {
                                        errors.push(
                                            Diagnostic::new(
                                                format!(
                                                    "invalid generic font `{}::{}` in `theme` `font` stack",
                                                    ev.enum_name.name, ev.variant.name
                                                ),
                                                ev.span,
                                            )
                                            .label(
                                                "use `Font::SystemSans`, `Font::SansSerif`, `Font::Serif`, or `Font::Monospace`",
                                            ),
                                        );
                                    } else if let Some(ep) = ev.empty_parens {
                                        errors.push(empty_parens_variant_diag(
                                            &format!("Font::{}", ev.variant.name),
                                            ep,
                                        ));
                                    }
                                }
                                FontItem::Generic(ident) => {
                                    let hint = match ident.name.as_str() {
                                        "system_sans" => {
                                            "use `Font::SystemSans` instead of `system_sans`"
                                        }
                                        "sans_serif" => {
                                            "use `Font::SansSerif` instead of `sans_serif`"
                                        }
                                        "serif" => "use `Font::Serif` instead of `serif`",
                                        "monospace" => {
                                            "use `Font::Monospace` instead of `monospace`"
                                        }
                                        _ => {
                                            "use `Font::SystemSans`, `Font::SansSerif`, `Font::Serif`, or `Font::Monospace`"
                                        }
                                    };
                                    errors.push(
                                        Diagnostic::new(
                                            format!(
                                                "bare generic font `{}` is not supported",
                                                ident.name
                                            ),
                                            ident.span,
                                        )
                                        .label(hint),
                                    );
                                }
                            }
                        }
                        fonts.push((entry.name.name.clone(), stack.clone()));
                    }
                }
            }
        }
    }

    CheckedTheme {
        name: theme.name.name.clone(),
        colors,
        dark: Vec::new(),
        space,
        radius,
        fonts,
        span,
    }
}

fn check_dark_theme_overlay_sections(
    tir: &TirProgram,
    sections: &[ast::ThemeSection],
    base_colors: &HashSet<String>,
    errors: &mut Vec<Diagnostic>,
) -> Vec<(String, String)> {
    let mut dark = Vec::new();
    let mut dark_set = HashSet::new();
    let mut seen_color = false;

    for section in sections {
        if section.kind != ast::ThemeSectionKind::Color {
            errors.push(
                Diagnostic::new(
                    "dark `theme` overlay may only contain a `color` section",
                    section.span,
                )
                .label("define `space`, `radius`, and `font` in the base `theme`"),
            );
            continue;
        }
        if seen_color {
            errors.push(Diagnostic::new(
                "duplicate `color` section in dark `theme` overlay",
                section.span,
            ));
        }
        seen_color = true;
        for entry in &section.entries {
            crate::check::reject_effect_suffix(&entry.name, "theme token", errors);
            if !dark_set.insert(entry.name.name.clone()) {
                errors.push(Diagnostic::new(
                    format!("duplicate dark color token `{}`", entry.name.name),
                    entry.name.span,
                ));
            }
            if !base_colors.contains(&entry.name.name) {
                let mut d = Diagnostic::new(
                    format!("unknown dark color token `{}`", entry.name.name),
                    entry.name.span,
                );
                if let Some(sugg) =
                    did_you_mean(&entry.name.name, base_colors.iter().map(String::as_str), 2)
                {
                    d = d.label(format!("did you mean `{sugg}`?"));
                } else {
                    d = d.label("every key in dark `color` must be declared in the base `theme`'s `color` section");
                }
                errors.push(d);
            }
            if let ThemeValue::ColorExpr(expr) = &entry.value
                && let Some(css) = eval_color_expr(tir, expr, false, false, errors)
            {
                dark.push((entry.name.name.clone(), css));
            }
        }
    }

    dark
}

fn check_page(page: &ast::PageDecl, span: Span, errors: &mut Vec<Diagnostic>) -> CheckedPage {
    let mut size = "letter".to_string();
    let mut pad = [
        "0px".to_string(),
        "0px".to_string(),
        "0px".to_string(),
        "0px".to_string(),
    ];

    for prop in &page.props {
        match prop.name.name.as_str() {
            "size" => {
                if let Some((sec, tok)) = extract_theme_token(&prop.value) {
                    errors.push(
                        Diagnostic::new(
                            format!("theme token `Theme.{sec}.{}` is not allowed in `page`", tok.name),
                            prop.value.span,
                        )
                        .label("CSS `@page` cannot resolve `:root` custom properties; use `Paper::Letter` or `Paper::A4`"),
                    );
                    continue;
                }
                match &prop.value.kind {
                    ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        args,
                        empty_parens,
                    } if enum_name.name == "Paper" => match variant.name.as_str() {
                        "Letter" | "A4" => {
                            if let Some(ep) = empty_parens {
                                errors.push(empty_parens_variant_diag(
                                    &format!("Paper::{}", variant.name),
                                    *ep,
                                ));
                            } else if !args.is_empty() {
                                errors.push(Diagnostic::new(
                                    format!("`Paper::{}` takes no arguments", variant.name),
                                    prop.value.span,
                                ));
                            }
                            size = if variant.name == "Letter" {
                                "letter".into()
                            } else {
                                "A4".into()
                            };
                        }
                        other => {
                            errors.push(
                                Diagnostic::new(
                                    format!("unknown paper size `Paper::{other}`"),
                                    prop.value.span,
                                )
                                .label("use `Paper::Letter` or `Paper::A4`"),
                            );
                        }
                    },
                    ExprKind::Var(v) if v == "letter" => {
                        errors.push(
                            Diagnostic::new("bare `letter` is not supported", prop.value.span)
                                .label("use `Paper::Letter` instead"),
                        );
                    }
                    ExprKind::Var(v) if v == "a4" => {
                        errors.push(
                            Diagnostic::new("bare `a4` is not supported", prop.value.span)
                                .label("use `Paper::A4` instead"),
                        );
                    }
                    _ => {
                        errors.push(
                            Diagnostic::new("invalid `page` size", prop.value.span)
                                .label("use `Paper::Letter` or `Paper::A4`"),
                        );
                    }
                }
            }
            "pad" => {
                if let Some(p) = parse_page_pad(&prop.value, errors) {
                    pad = p;
                }
            }
            "margin" => {
                errors.push(
                    Diagnostic::new("`margin` is not supported", prop.name.span)
                        .label("use `pad` to set page margins"),
                );
            }
            other => {
                errors.push(
                    Diagnostic::new(format!("unknown `page` property `{other}`"), prop.name.span)
                        .label("valid `page` properties are `size` and `pad`"),
                );
            }
        }
    }

    CheckedPage {
        name: page.name.name.clone(),
        size,
        pad,
        span,
    }
}

fn parse_page_pad(expr: &Expr, errors: &mut Vec<Diagnostic>) -> Option<[String; 4]> {
    if let Some((sec, tok)) = extract_theme_token(expr) {
        errors.push(
            Diagnostic::new(
                format!("theme token `Theme.{sec}.{}` is not allowed in `page`", tok.name),
                expr.span,
            )
            .label("CSS `@page` cannot resolve `:root` custom properties; use a dimension literal such as `1in` or `12pt`"),
        );
        return None;
    }
    match &expr.kind {
        ExprKind::Dim(d) => Some([d.raw.clone(), d.raw.clone(), d.raw.clone(), d.raw.clone()]),
        ExprKind::NamedTuple(fields) => {
            let mut sides = [
                "0px".to_string(),
                "0px".to_string(),
                "0px".to_string(),
                "0px".to_string(),
            ];
            for (k, v) in fields {
                let idx = match k.name.as_str() {
                    "top" => 0,
                    "right" => 1,
                    "bottom" => 2,
                    "left" => 3,
                    other => {
                        errors.push(
                            Diagnostic::new(format!("unknown `page` pad side `{other}`"), k.span)
                                .label("valid sides are `top`, `right`, `bottom`, and `left`"),
                        );
                        continue;
                    }
                };
                if let Some((sec, tok)) = extract_theme_token(v) {
                    errors.push(
                        Diagnostic::new(
                            format!("theme token `Theme.{sec}.{}` is not allowed in `page`", tok.name),
                            v.span,
                        )
                        .label("CSS `@page` cannot resolve `:root` custom properties; use a dimension literal such as `1in` or `12pt`"),
                    );
                } else if let ExprKind::Dim(d) = &v.kind {
                    sides[idx] = d.raw.clone();
                } else {
                    errors.push(
                        Diagnostic::new("expected dimension literal in `page` `pad`", v.span)
                            .label("use a dimension such as `1in` or `12pt`"),
                    );
                }
            }
            Some(sides)
        }
        _ => {
            errors.push(
                Diagnostic::new("invalid `page` `pad` value", expr.span)
                    .label("use a dimension or `(top:, right:, bottom:, left:)`"),
            );
            None
        }
    }
}

fn resolve_style_param_type(
    tir: &TirProgram,
    ty: &ast::TypeExpr,
    errors: &mut Vec<Diagnostic>,
) -> Ty {
    match &ty.kind {
        ast::TypeKind::Named(name) if name == "Bool" => Ty::Bool,
        ast::TypeKind::Named(name) => {
            if let Some(&idx) = tir.enum_by_name.get(name) {
                if tir.enums[idx].is_unit {
                    Ty::Enum(idx)
                } else {
                    errors.push(
                        Diagnostic::new(
                            format!("style parameter enum `{name}` cannot carry payloads"),
                            ty.span,
                        )
                        .label("style parameters accept only `Bool` or unit `enum` types"),
                    );
                    Ty::Error
                }
            } else {
                errors.push(
                    Diagnostic::new(format!("invalid style parameter type `{name}`"), ty.span)
                        .label("style parameters accept only `Bool` or unit `enum` types"),
                );
                Ty::Error
            }
        }
        _ => {
            errors.push(
                Diagnostic::new("invalid style parameter type", ty.span)
                    .label("style parameters accept only `Bool` or unit `enum` types"),
            );
            Ty::Error
        }
    }
}

fn check_style_entries(
    tir: &TirProgram,
    params: &HashMap<String, Ty>,
    entries: &[StyleEntry],
    errors: &mut Vec<Diagnostic>,
) {
    for entry in entries {
        match entry {
            StyleEntry::Prop(prop) => {
                check_style_prop(tir, params, prop, errors);
            }
            StyleEntry::Overlay { span, .. } => {
                errors.push(
                    Diagnostic::new(
                        "`when` overlays are only allowed at the top level of a `style` block",
                        *span,
                    )
                    .label("move `when ... { ... }` out of nested `if`, `match`, or `when` blocks"),
                );
            }
            StyleEntry::If {
                cond,
                then_entries,
                else_entries,
                ..
            } => {
                check_style_bool_cond(tir, params, cond, errors);
                check_style_entries(tir, params, then_entries, errors);
                if let Some(es) = else_entries {
                    check_style_entries(tir, params, es, errors);
                }
            }
            StyleEntry::Case {
                subject,
                arms,
                else_entries,
                span,
            } => {
                check_style_case(tir, params, subject, arms, else_entries, *span, errors);
            }
        }
    }
}

/// Rejects setting the same CSS property (including `padding` shorthand vs `padding-*` sides)
/// more than once along any possible execution path within a `style` base body or `when` overlay.
fn check_style_dup_paths(
    entries: &[StyleEntry],
    prior: &HashMap<&'static str, (Span, String)>,
    errors: &mut Vec<Diagnostic>,
) -> HashMap<&'static str, (Span, String)> {
    let mut may_set = prior.clone();
    for entry in entries {
        match entry {
            StyleEntry::Prop(prop) => {
                let css_props = style_prop_css_names(&prop.name.name, &prop.value);
                let mut reported = false;
                for &p in &css_props {
                    if !reported
                        && let Some((_, (prev_span, prev_name))) =
                            may_set.iter().find(|entry| css_props_overlap(p, entry.0))
                    {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "style property `{}` sets `{p}` more than once along an execution path",
                                    prop.name.name
                                ),
                                prop.name.span,
                            )
                            .label(format!(
                                "use `if cond {{ ... }} else {{ ... }}` or `match` for mutually exclusive values of `{}`",
                                prop.name.name
                            ))
                            .note(format!("previous `{prev_name}` set here"), *prev_span),
                        );
                        reported = true;
                    }
                }
                for p in css_props {
                    may_set
                        .entry(p)
                        .or_insert_with(|| (prop.name.span, prop.name.name.clone()));
                }
            }
            StyleEntry::If {
                then_entries,
                else_entries,
                ..
            } => {
                let then_set = check_style_dup_paths(then_entries, &may_set, errors);
                let else_set = match else_entries {
                    Some(es) => check_style_dup_paths(es, &may_set, errors),
                    None => may_set.clone(),
                };
                let mut merged = then_set;
                for (k, v) in else_set {
                    merged.entry(k).or_insert(v);
                }
                may_set = merged;
            }
            StyleEntry::Case {
                arms, else_entries, ..
            } => {
                let mut merged = may_set.clone();
                for arm in arms {
                    let arm_set = check_style_dup_paths(&arm.entries, &may_set, errors);
                    for (k, v) in arm_set {
                        merged.entry(k).or_insert(v);
                    }
                }
                if let Some(es) = else_entries {
                    let else_set = check_style_dup_paths(es, &may_set, errors);
                    for (k, v) in else_set {
                        merged.entry(k).or_insert(v);
                    }
                }
                may_set = merged;
            }
            StyleEntry::Overlay { .. } => {}
        }
    }
    may_set
}

fn check_style_case(
    tir: &TirProgram,
    params: &HashMap<String, Ty>,
    subject: &Expr,
    arms: &[ast::StyleCaseArm],
    else_entries: &Option<Vec<StyleEntry>>,
    span: Span,
    errors: &mut Vec<Diagnostic>,
) {
    let enum_idx = match &subject.kind {
        ExprKind::Var(name) => match params.get(name) {
            Some(Ty::Enum(idx)) => *idx,
            Some(Ty::Error) => return,
            Some(_) => {
                errors.push(
                    Diagnostic::new(
                        format!("style `match` subject `{name}` must be a unit enum parameter"),
                        subject.span,
                    )
                    .label("use `if cond { ... } else { ... }` or `cond ? a : b` for `Bool` style parameters"),
                );
                return;
            }
            None => {
                errors.push(
                    Diagnostic::new(format!("unknown style parameter `{name}`"), subject.span)
                        .label("declare it in the `style` parameter list"),
                );
                return;
            }
        },
        _ => {
            errors.push(
                Diagnostic::new(
                    "style `match` subject must be a style parameter",
                    subject.span,
                )
                .label("pass a unit `enum` parameter name"),
            );
            return;
        }
    };

    let info = &tir.enums[enum_idx];
    let mut covered = HashSet::new();
    let mut has_wildcard = false;

    for arm in arms {
        for pat in &arm.patterns {
            match &pat.kind {
                PatternKind::Wildcard => {
                    if has_wildcard || covered.len() == info.variants.len() {
                        errors.push(Diagnostic::new(
                            "unreachable `_` arm in style `match`",
                            pat.span,
                        ));
                    }
                    has_wildcard = true;
                }
                PatternKind::EnumVariant {
                    enum_name,
                    variant,
                    fields,
                    positional,
                    empty_parens,
                } => {
                    if enum_name.name != info.name {
                        errors.push(Diagnostic::new(
                            format!(
                                "expected variant of `{}`, found `{}`",
                                info.name, enum_name.name
                            ),
                            enum_name.span,
                        ));
                        continue;
                    }
                    let known = info.variants.iter().any(|v| v.name == variant.name);
                    if let Some(ep) = empty_parens
                        && known
                    {
                        errors.push(empty_parens_variant_diag(
                            &format!("{}::{}", info.name, variant.name),
                            *ep,
                        ));
                    }
                    if !fields.is_empty() || positional.is_some() {
                        errors.push(Diagnostic::new(
                            "unit enum variant does not take payload fields",
                            pat.span,
                        ));
                    }
                    if !known {
                        errors.push(Diagnostic::new(
                            format!("unknown variant `{}::{}`", info.name, variant.name),
                            variant.span,
                        ));
                    } else if has_wildcard || !covered.insert(variant.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!(
                                "duplicate or unreachable variant `{}::{}`",
                                info.name, variant.name
                            ),
                            pat.span,
                        ));
                    }
                }
                _ => {
                    errors.push(
                        Diagnostic::new(
                            "expected qualified enum variant or `_` in style `match`",
                            pat.span,
                        )
                        .label(format!("write `{}::Variant` or `_`", info.name)),
                    );
                }
            }
        }
        check_style_entries(tir, params, &arm.entries, errors);
    }

    if let Some(else_e) = else_entries {
        if has_wildcard || covered.len() == info.variants.len() {
            errors.push(Diagnostic::new(
                "unreachable `else` arm in style `match`",
                span,
            ));
        }
        check_style_entries(tir, params, else_e, errors);
    } else if !has_wildcard {
        let missing: Vec<&str> = info
            .variants
            .iter()
            .filter(|v| !covered.contains(&v.name))
            .map(|v| v.name.as_str())
            .collect();
        if !missing.is_empty() {
            errors.push(
                Diagnostic::new(
                    format!(
                        "non-exhaustive `match` on `{}`: missing {}",
                        info.name,
                        missing
                            .iter()
                            .map(|m| format!("`{}::{m}`", info.name))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    span,
                )
                .label("add the missing arms or a `_ { ... }` arm"),
            );
        }
    }
}

pub fn check_style_prop(
    tir: &TirProgram,
    params: &HashMap<String, Ty>,
    prop: &StyleProp,
    errors: &mut Vec<Diagnostic>,
) {
    let name = prop.name.name.as_str();
    match name {
        "margin" => {
            errors.push(
                Diagnostic::new("`margin` is banned in Noon styles", prop.name.span)
                    .label("use parent `gap:` and container `pad:` instead"),
            );
            return;
        }
        "z_index" => {
            errors.push(
                Diagnostic::new("`z_index` is banned in Noon styles", prop.name.span)
                    .label("use semantic layout structure instead of global z-index"),
            );
            return;
        }
        _ => {}
    }

    // Inline ternary `cond ? a : b` (supports nesting recursively).
    if let ExprKind::Ternary {
        cond,
        then_expr,
        else_expr,
    } = &prop.value.kind
    {
        check_style_bool_cond(tir, params, cond, errors);
        let then_prop = StyleProp {
            name: prop.name.clone(),
            value: (**then_expr).clone(),
            span: prop.span,
        };
        check_style_prop(tir, params, &then_prop, errors);
        let else_prop = StyleProp {
            name: prop.name.clone(),
            value: (**else_expr).clone(),
            span: prop.span,
        };
        check_style_prop(tir, params, &else_prop, errors);
        return;
    }

    if matches!(prop.value.kind, ExprKind::If { .. }) {
        errors.push(
            Diagnostic::new(
                "inline `if` expression is not allowed as a style property value",
                prop.value.span,
            )
            .label("use `cond ? a : b` or block `if cond { ... } else { ... }`"),
        );
        return;
    }

    // Boolean style properties accept any style `Bool` expression (including params, `!`, `&&`, `||`, `==`, `!=`).
    if matches!(name, "uppercase" | "hide" | "keep_with_next") {
        check_style_bool_cond(tir, params, &prop.value, errors);
        return;
    }

    validate_prop_value_inner(tir, Some(params), name, prop.name.span, &prop.value, errors);
}

fn check_style_bool_cond(
    tir: &TirProgram,
    params: &HashMap<String, Ty>,
    cond: &Expr,
    errors: &mut Vec<Diagnostic>,
) {
    match &cond.kind {
        ExprKind::Bool(_) => {}
        ExprKind::Var(name) => {
            match params.get(name) {
                Some(Ty::Bool) | Some(Ty::Error) => {}
                Some(_) => {
                    errors.push(
                    Diagnostic::new(
                        format!("style condition `{name}` must be `Bool`"),
                        cond.span,
                    )
                    .label("use a `Bool` style parameter or compare an enum parameter with `==`/`!=`"),
                );
                }
                None => {
                    errors.push(Diagnostic::new(
                        format!("unknown style parameter `{name}`"),
                        cond.span,
                    ));
                }
            }
        }
        ExprKind::Unary {
            op: ast::UnaryOp::Not,
            expr,
        } => check_style_bool_cond(tir, params, expr, errors),
        ExprKind::Binary {
            op: ast::BinaryOp::And | ast::BinaryOp::Or,
            left,
            right,
        } => {
            check_style_bool_cond(tir, params, left, errors);
            check_style_bool_cond(tir, params, right, errors);
        }
        ExprKind::Binary {
            op: ast::BinaryOp::Eq | ast::BinaryOp::Ne,
            left,
            right,
        } => {
            let lt = infer_style_cond_operand(tir, params, left, errors);
            let rt = infer_style_cond_operand(tir, params, right, errors);
            if let (Some(l), Some(r)) = (lt, rt)
                && !l.is_error()
                && !r.is_error()
                && l != r
            {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "cannot compare `{}` with `{}` in style condition",
                            l.display(tir),
                            r.display(tir)
                        ),
                        cond.span,
                    )
                    .label("both sides of `==`/`!=` must have the same type"),
                );
            }
        }
        _ => {
            errors.push(Diagnostic::new("invalid style condition", cond.span).label(
                "use `Bool` or unit-`enum` style parameters with `&&`, `||`, `!`, `==`, or `!=`",
            ));
        }
    }
}

fn infer_style_cond_operand(
    tir: &TirProgram,
    params: &HashMap<String, Ty>,
    expr: &Expr,
    errors: &mut Vec<Diagnostic>,
) -> Option<Ty> {
    match &expr.kind {
        ExprKind::Bool(_) => Some(Ty::Bool),
        ExprKind::Var(name) => match params.get(name) {
            Some(ty) => Some(ty.clone()),
            None => {
                errors.push(Diagnostic::new(
                    format!("unknown style parameter `{name}`"),
                    expr.span,
                ));
                None
            }
        },
        ExprKind::Unary {
            op: ast::UnaryOp::Not,
            ..
        }
        | ExprKind::Binary {
            op: ast::BinaryOp::And | ast::BinaryOp::Or | ast::BinaryOp::Eq | ast::BinaryOp::Ne,
            ..
        } => {
            check_style_bool_cond(tir, params, expr, errors);
            Some(Ty::Bool)
        }
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } => {
            let Some(&idx) = tir.enum_by_name.get(&enum_name.name) else {
                errors.push(
                    Diagnostic::new(
                        format!("unknown enum `{}` in style condition", enum_name.name),
                        enum_name.span,
                    )
                    .label("use a declared unit `enum` type"),
                );
                return None;
            };
            let info = &tir.enums[idx];
            if !info.is_unit {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "enum `{}` carries payloads and cannot be used in style conditions",
                            info.name
                        ),
                        enum_name.span,
                    )
                    .label("only unit `enum` types are supported in styles"),
                );
                return None;
            }
            let known = info.variants.iter().any(|v| v.name == variant.name);
            if !known {
                errors.push(Diagnostic::new(
                    format!("unknown variant `{}::{}`", info.name, variant.name),
                    variant.span,
                ));
                return Some(Ty::Enum(idx));
            }
            if let Some(ep) = empty_parens {
                errors.push(empty_parens_variant_diag(
                    &format!("{}::{}", info.name, variant.name),
                    *ep,
                ));
            } else if !args.is_empty() {
                errors.push(Diagnostic::new(
                    format!(
                        "unit variant `{}::{}` takes no arguments",
                        info.name, variant.name
                    ),
                    expr.span,
                ));
            }
            Some(Ty::Enum(idx))
        }
        _ => {
            errors.push(
                Diagnostic::new("invalid operand in style condition", expr.span)
                    .label("use a style parameter, `Bool` literal, or unit `Enum::Variant`"),
            );
            None
        }
    }
}

pub fn validate_prop_value(
    tir: &TirProgram,
    name: &str,
    name_span: Span,
    value: &Expr,
    errors: &mut Vec<Diagnostic>,
) {
    validate_prop_value_inner(tir, None, name, name_span, value, errors);
}

fn validate_prop_value_inner(
    tir: &TirProgram,
    params: Option<&HashMap<String, Ty>>,
    name: &str,
    name_span: Span,
    value: &Expr,
    errors: &mut Vec<Diagnostic>,
) {
    let is_size_inherit = matches!(
        &value.kind,
        ExprKind::EnumVariant {
            enum_name,
            variant,
            ..
        } if enum_name.name == "Size" && variant.name == "Inherit"
    );
    if name == "size" {
        errors.push(
            Diagnostic::new("`size` is not supported", name_span).label("use `font_size` instead"),
        );
        if is_size_inherit {
            errors.push(
                Diagnostic::new("`Size::Inherit` is not supported", value.span)
                    .label("use `FontSize::Inherit` on `font_size:` instead"),
            );
        }
        return;
    }
    if name == "align_text" {
        errors.push(
            Diagnostic::new("`align_text` is not supported", name_span)
                .label("use `text_align` instead"),
        );
        return;
    }
    if is_size_inherit {
        errors.push(
            Diagnostic::new("`Size::Inherit` is not supported", value.span)
                .label("use `FontSize::Inherit` on `font_size:` instead"),
        );
        return;
    }

    match name {
        "bg" | "ink" => {
            let _ = eval_color_expr(tir, value, true, true, errors);
        }
        "font" => validate_font_value(tir, value, errors),
        "font_size" => match &value.kind {
            ExprKind::Dim(_) => {}
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } if enum_name.name == "FontSize" && variant.name == "Inherit" => {
                if let Some(ep) = empty_parens {
                    errors.push(empty_parens_variant_diag("FontSize::Inherit", *ep));
                } else if !args.is_empty() {
                    errors.push(Diagnostic::new(
                        "`FontSize::Inherit` takes no arguments",
                        value.span,
                    ));
                }
            }
            ExprKind::Var(v) if v == "inherit" => errors.push(
                Diagnostic::new("bare `inherit` is not supported", value.span)
                    .label("use `FontSize::Inherit` instead"),
            ),
            _ => errors.push(
                Diagnostic::new("invalid `font_size` value", value.span)
                    .label("use a dimension literal such as `14px` or `FontSize::Inherit`"),
            ),
        },
        "weight" => match &value.kind {
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } if enum_name.name == "Weight"
                && matches!(
                    variant.name.as_str(),
                    "Normal" | "Medium" | "Semibold" | "Bold" | "Inherit"
                ) =>
            {
                if let Some(ep) = empty_parens {
                    errors.push(empty_parens_variant_diag(
                        &format!("Weight::{}", variant.name),
                        *ep,
                    ));
                } else if !args.is_empty() {
                    errors.push(Diagnostic::new(
                        format!("`Weight::{}` takes no arguments", variant.name),
                        value.span,
                    ));
                }
            }
            ExprKind::Var(v) => {
                let hint = match v.as_str() {
                    "normal" => "use `Weight::Normal` instead",
                    "medium" => "use `Weight::Medium` instead",
                    "semibold" => "use `Weight::Semibold` instead",
                    "bold" => "use `Weight::Bold` instead",
                    "inherit" => "use `Weight::Inherit` instead",
                    _ => "use `Weight::Normal`, `Weight::Medium`, `Weight::Semibold`, `Weight::Bold`, or `Weight::Inherit`",
                };
                errors.push(Diagnostic::new("invalid `weight` value", value.span).label(hint));
            }
            _ => errors.push(
                Diagnostic::new("invalid `weight` value", value.span).label(
                    "use `Weight::Normal`, `Weight::Medium`, `Weight::Semibold`, `Weight::Bold`, or `Weight::Inherit`",
                ),
            ),
        },
        "line_height" => match &value.kind {
            ExprKind::Float(f) if *f > 0.0 => {}
            ExprKind::Int(i) if *i > 0 => {}
            _ => errors.push(
                Diagnostic::new("invalid `line_height` value", value.span)
                    .label("use a positive number such as `1.2` or `1`"),
            ),
        },
        "uppercase" | "hide" | "keep_with_next" => {
            if !matches!(value.kind, ExprKind::Bool(_)) {
                errors.push(
                    Diagnostic::new(format!("`{name}` requires a `Bool` literal"), value.span)
                        .label("use `true` or `false`"),
                );
            }
        }
        "text_align" => match &value.kind {
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } if enum_name.name == "TextAlign"
                && matches!(variant.name.as_str(), "Left" | "Center" | "Right") =>
            {
                if let Some(ep) = empty_parens {
                    errors.push(empty_parens_variant_diag(
                        &format!("TextAlign::{}", variant.name),
                        *ep,
                    ));
                } else if !args.is_empty() {
                    errors.push(Diagnostic::new(
                        format!("`TextAlign::{}` takes no arguments", variant.name),
                        value.span,
                    ));
                }
            }
            ExprKind::Var(v) => {
                let hint = match v.as_str() {
                    "left" => "use `TextAlign::Left` instead",
                    "center" => "use `TextAlign::Center` instead",
                    "right" => "use `TextAlign::Right` instead",
                    _ => "use `TextAlign::Left`, `TextAlign::Center`, or `TextAlign::Right`",
                };
                errors.push(Diagnostic::new("invalid `text_align` value", value.span).label(hint));
            }
            _ => errors.push(
                Diagnostic::new("invalid `text_align` value", value.span)
                    .label("use `TextAlign::Left`, `TextAlign::Center`, or `TextAlign::Right`"),
            ),
        },
        "border" | "border_top" | "border_right" | "border_bottom" | "border_left" | "outline" => {
            validate_border_value(tir, params, name, value, errors);
        }
        "radius" => validate_radius_value(tir, value, errors),
        "pad" => validate_pad_value(tir, params, value, errors),
        "width" | "height" => {
            if let Some((sec, tok)) = extract_theme_token(value) {
                if sec == "space" {
                    check_theme_token(tir, "space", &tok.name, tok.span, errors);
                } else {
                    errors.push(
                        Diagnostic::new(
                            format!("theme token `Theme.{sec}.{}` is not valid on `{name}`", tok.name),
                            value.span,
                        )
                        .label("use `Size::Fill`, `Size::Hug`, a dimension literal, or `Theme.space.<token>`"),
                    );
                }
                return;
            }
            if let Some((ns, tok)) = extract_legacy_bare_theme_token(value) {
                errors.push(
                    Diagnostic::new(
                        format!("bare theme token `{ns}.{}` is not supported", tok.name),
                        value.span,
                    )
                    .label(format!("use `Theme.{ns}.{}`", tok.name)),
                );
                return;
            }
            match &value.kind {
                ExprKind::Dim(_) => {}
                ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    args,
                    empty_parens,
                } if enum_name.name == "Size" && matches!(variant.name.as_str(), "Fill" | "Hug") => {
                    if let Some(ep) = empty_parens {
                        errors.push(empty_parens_variant_diag(
                            &format!("Size::{}", variant.name),
                            *ep,
                        ));
                    } else if !args.is_empty() {
                        errors.push(Diagnostic::new(
                            format!("`Size::{}` takes no arguments", variant.name),
                            value.span,
                        ));
                    }
                }
                ExprKind::Var(v) if v == "fill" => errors.push(
                    Diagnostic::new(format!("bare `fill` is not supported on `{name}`"), value.span)
                        .label("use `Size::Fill` instead"),
                ),
                ExprKind::Var(v) if v == "hug" => errors.push(
                    Diagnostic::new(format!("bare `hug` is not supported on `{name}`"), value.span)
                        .label("use `Size::Hug` instead"),
                ),
                _ => errors.push(
                    Diagnostic::new(format!("invalid `{name}` value"), value.span)
                        .label("use `Size::Fill`, `Size::Hug`, a dimension literal, or `Theme.space.<token>`"),
                ),
            }
        }
        "min_height" | "max_width" => {
            if let Some((sec, tok)) = extract_theme_token(value) {
                if sec == "space" {
                    check_theme_token(tir, "space", &tok.name, tok.span, errors);
                } else {
                    errors.push(
                        Diagnostic::new(
                            format!("theme token `Theme.{sec}.{}` is not valid on `{name}`", tok.name),
                            value.span,
                        )
                        .label("use a dimension literal or `Theme.space.<token>`"),
                    );
                }
                return;
            }
            if let Some((ns, tok)) = extract_legacy_bare_theme_token(value) {
                errors.push(
                    Diagnostic::new(
                        format!("bare theme token `{ns}.{}` is not supported", tok.name),
                        value.span,
                    )
                    .label(format!("use `Theme.{ns}.{}`", tok.name)),
                );
                return;
            }
            if !matches!(value.kind, ExprKind::Dim(_)) {
                errors.push(
                    Diagnostic::new(format!("`{name}` requires a dimension literal"), value.span)
                        .label("use a dimension such as `100vh`, `4.5in`, or `Theme.space.<token>`"),
                );
            }
        }
        "opacity" => match &value.kind {
            ExprKind::Float(f) if (0.0..=1.0).contains(f) => {}
            ExprKind::Int(i) if *i == 0 || *i == 1 => {}
            _ => errors.push(
                Diagnostic::new("invalid `opacity` value", value.span)
                    .label("use a float between `0.0` and `1.0`"),
            ),
        },
        "object_fit" => match &value.kind {
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } if enum_name.name == "ObjectFit"
                && matches!(
                    variant.name.as_str(),
                    "Cover" | "Contain" | "Fill" | "ScaleDown" | "None"
                ) =>
            {
                if let Some(ep) = empty_parens {
                    errors.push(empty_parens_variant_diag(
                        &format!("ObjectFit::{}", variant.name),
                        *ep,
                    ));
                } else if !args.is_empty() {
                    errors.push(Diagnostic::new(
                        format!("`ObjectFit::{}` takes no arguments", variant.name),
                        value.span,
                    ));
                }
            }
            ExprKind::Var(v) => {
                let hint = match v.as_str() {
                    "cover" => "use `ObjectFit::Cover` instead",
                    "contain" => "use `ObjectFit::Contain` instead",
                    "fill" => "use `ObjectFit::Fill` instead",
                    "scale_down" => "use `ObjectFit::ScaleDown` instead",
                    "none" => "use `ObjectFit::None` instead",
                    _ => {
                        "use `ObjectFit::Cover`, `ObjectFit::Contain`, `ObjectFit::Fill`, `ObjectFit::ScaleDown`, or `ObjectFit::None`"
                    }
                };
                errors.push(Diagnostic::new("invalid `object_fit` value", value.span).label(hint));
            }
            _ => errors.push(
                Diagnostic::new("invalid `object_fit` value", value.span).label(
                    "use `ObjectFit::Cover`, `ObjectFit::Contain`, `ObjectFit::Fill`, `ObjectFit::ScaleDown`, or `ObjectFit::None`",
                ),
            ),
        },
        "aspect_ratio" => {
            let valid = matches!(
                &value.kind,
                ExprKind::NamedTuple(fields)
                    if fields.len() == 2
                        && matches!(
                            (
                                fields.iter().find(|(k, _)| k.name == "width"),
                                fields.iter().find(|(k, _)| k.name == "height"),
                            ),
                            (Some((_, w)), Some((_, h)))
                                if matches!(w.kind, ExprKind::Int(wn) if wn > 0)
                                    && matches!(h.kind, ExprKind::Int(hn) if hn > 0)
                        )
            );
            if !valid {
                errors.push(
                    Diagnostic::new(
                        "`aspect_ratio` must be `(width: <Int>, height: <Int>)` with positive `Int` literals",
                        value.span,
                    )
                    .label("e.g. `aspect_ratio: (width: 16, height: 9)`"),
                );
            }
        }
        "overflow" => match &value.kind {
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } if enum_name.name == "Overflow"
                && matches!(
                    variant.name.as_str(),
                    "Visible" | "Hidden" | "Auto" | "Scroll"
                ) =>
            {
                if let Some(ep) = empty_parens {
                    errors.push(empty_parens_variant_diag(
                        &format!("Overflow::{}", variant.name),
                        *ep,
                    ));
                } else if !args.is_empty() {
                    errors.push(Diagnostic::new(
                        format!("`Overflow::{}` takes no arguments", variant.name),
                        value.span,
                    ));
                }
            }
            ExprKind::Var(v) => {
                let hint = match v.as_str() {
                    "visible" => "use `Overflow::Visible` instead",
                    "hidden" => "use `Overflow::Hidden` instead",
                    "auto" => "use `Overflow::Auto` instead",
                    "scroll" => "use `Overflow::Scroll` instead",
                    _ => {
                        "use `Overflow::Visible`, `Overflow::Hidden`, `Overflow::Auto`, or `Overflow::Scroll`"
                    }
                };
                errors.push(Diagnostic::new("invalid `overflow` value", value.span).label(hint));
            }
            _ => errors.push(
                Diagnostic::new("invalid `overflow` value", value.span).label(
                    "use `Overflow::Visible`, `Overflow::Hidden`, `Overflow::Auto`, or `Overflow::Scroll`",
                ),
            ),
        },
        "white_space" => match &value.kind {
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } if enum_name.name == "WhiteSpace"
                && matches!(
                    variant.name.as_str(),
                    "Normal" | "NoWrap" | "Pre" | "PreWrap"
                ) =>
            {
                if let Some(ep) = empty_parens {
                    errors.push(empty_parens_variant_diag(
                        &format!("WhiteSpace::{}", variant.name),
                        *ep,
                    ));
                } else if !args.is_empty() {
                    errors.push(Diagnostic::new(
                        format!("`WhiteSpace::{}` takes no arguments", variant.name),
                        value.span,
                    ));
                }
            }
            ExprKind::Var(v) => {
                let hint = match v.as_str() {
                    "normal" => "use `WhiteSpace::Normal` instead",
                    "nowrap" | "no_wrap" => "use `WhiteSpace::NoWrap` instead",
                    "pre" => "use `WhiteSpace::Pre` instead",
                    "pre_wrap" => "use `WhiteSpace::PreWrap` instead",
                    _ => {
                        "use `WhiteSpace::Normal`, `WhiteSpace::NoWrap`, `WhiteSpace::Pre`, or `WhiteSpace::PreWrap`"
                    }
                };
                errors.push(Diagnostic::new("invalid `white_space` value", value.span).label(hint));
            }
            _ => errors.push(
                Diagnostic::new("invalid `white_space` value", value.span).label(
                    "use `WhiteSpace::Normal`, `WhiteSpace::NoWrap`, `WhiteSpace::Pre`, or `WhiteSpace::PreWrap`",
                ),
            ),
        },
        other => {
            errors.push(
                Diagnostic::new(format!("unknown style property `{other}`"), name_span)
                    .label("check the supported style property set in `docs/language.md`"),
            );
        }
    }
}

pub fn eval_color_expr(
    tir: &TirProgram,
    value: &Expr,
    allow_keywords: bool,
    allow_tokens: bool,
    errors: &mut Vec<Diagnostic>,
) -> Option<String> {
    if let Some((sec, tok)) = extract_theme_token(value) {
        if !allow_tokens {
            errors.push(
                Diagnostic::new(
                    format!(
                        "theme token `Theme.{sec}.{}` is not allowed inside `theme`",
                        tok.name
                    ),
                    value.span,
                )
                .label("use `Color.rgb(r, g, b)`, `Color.rgba(r, g, b, a)`, or `Color.hex(\"#rrggbb\")`"),
            );
            return None;
        }
        if sec != "color" {
            errors.push(
                Diagnostic::new(
                    format!(
                        "theme token `Theme.{sec}.{}` is not a color token",
                        tok.name
                    ),
                    value.span,
                )
                .label("use `Theme.color.<token>`"),
            );
            return None;
        }
        check_theme_token(tir, "color", &tok.name, tok.span, errors);
        return Some(format!("var(--c-{})", tok.name));
    }
    if let Some((ns, tok)) = extract_legacy_bare_theme_token(value) {
        errors.push(
            Diagnostic::new(
                format!("bare theme token `{ns}.{}` is not supported", tok.name),
                value.span,
            )
            .label(format!("use `Theme.{ns}.{}`", tok.name)),
        );
        return None;
    }

    match &value.kind {
        ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::TypeRef(n) if n == "Color") =>
        {
            errors.push(
                Diagnostic::new("positional `Color(...)` is not supported", value.span)
                    .label("use `Color.rgb(r, g, b)` or `Color.rgba(r, g, b, a)`"),
            );
            None
        }
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if enum_name.name == "Color" => match variant.name.as_str() {
            "Transparent" | "Inherit" => {
                if let Some(ep) = empty_parens {
                    errors.push(empty_parens_variant_diag(
                        &format!("Color::{}", variant.name),
                        *ep,
                    ));
                } else if !args.is_empty() {
                    errors.push(Diagnostic::new(
                        format!("`Color::{}` takes no arguments", variant.name),
                        value.span,
                    ));
                }
                if allow_keywords {
                    Some(variant.name.to_ascii_lowercase())
                } else {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`Color::{}` is not valid in a `theme` `color` section",
                                variant.name
                            ),
                            value.span,
                        )
                        .label("use `Color.rgb(r, g, b)`, `Color.rgba(r, g, b, a)`, or `Color.hex(\"#rrggbb\")` in `theme`"),
                    );
                    None
                }
            }
            other => {
                errors.push(
                    Diagnostic::new(
                        format!("unknown `Color` variant `Color::{other}`"),
                        value.span,
                    )
                    .label("use `Color::Transparent` or `Color::Inherit`"),
                );
                None
            }
        },
        ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } if matches!(&target.kind, ExprKind::TypeRef(n) if n == "Color") => {
            match method.name.as_str() {
                "rgb" | "rgba" => {
                    let expected = if method.name == "rgb" { 3 } else { 4 };
                    let mut ok = true;
                    for arg in args {
                        if arg.name.is_some() {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "`Color.{}(...)` takes positional arguments",
                                        method.name
                                    ),
                                    arg.span,
                                )
                                .label("pass arguments positionally"),
                            );
                            ok = false;
                        }
                    }
                    if args.len() != expected {
                        let sig = if expected == 3 {
                            "Color.rgb(r, g, b)"
                        } else {
                            "Color.rgba(r, g, b, a)"
                        };
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "`Color.{}(...)` expects {expected} integer channel arguments",
                                    method.name
                                ),
                                value.span,
                            )
                            .label(format!("use `{sig}` with integers in `0..=255`")),
                        );
                        return None;
                    }
                    let mut ch = [255u8; 4];
                    for (i, arg) in args.iter().enumerate() {
                        match arg.value.kind {
                            ExprKind::Int(v) if (0..=255).contains(&v) => ch[i] = v as u8,
                            _ => {
                                errors.push(
                                    Diagnostic::new(
                                        "color channel must be an integer literal in `0..=255`",
                                        arg.value.span,
                                    )
                                    .label("valid channel values are integers `0` through `255`"),
                                );
                                ok = false;
                            }
                        }
                    }
                    if ok {
                        Some(format_rgba(ch[0], ch[1], ch[2], ch[3]))
                    } else {
                        None
                    }
                }
                "hex" => {
                    if let Some(named) = args.iter().find(|a| a.name.is_some()) {
                        errors.push(
                            Diagnostic::new(
                                "`Color.hex(...)` takes a positional string argument",
                                named.span,
                            )
                            .label("pass arguments positionally"),
                        );
                        return None;
                    }
                    if args.len() != 1 {
                        errors.push(
                            Diagnostic::new(
                                "`Color.hex(...)` expects 1 positional string literal",
                                value.span,
                            )
                            .label("write `Color.hex(\"#f6f4ef\")`"),
                        );
                        return None;
                    }
                    let ExprKind::Str(parts) = &args[0].value.kind else {
                        errors.push(
                            Diagnostic::new(
                                "`Color.hex(...)` requires a static string literal",
                                args[0].value.span,
                            )
                            .label("write `Color.hex(\"#rrggbb\")`"),
                        );
                        return None;
                    };
                    let mut raw = String::new();
                    for p in parts {
                        match p {
                            ast::StrPart::Lit(s) => raw.push_str(s),
                            ast::StrPart::Expr(..) => {
                                errors.push(
                                    Diagnostic::new(
                                        "interpolation is not allowed inside `Color.hex(...)`",
                                        args[0].value.span,
                                    )
                                    .label("use a static hex string literal"),
                                );
                                return None;
                            }
                        }
                    }
                    match parse_hex_color(&raw) {
                        Ok(css) => Some(css),
                        Err(hint) => {
                            errors.push(
                                Diagnostic::new(
                                    format!("invalid hex color `{raw}`"),
                                    args[0].value.span,
                                )
                                .label(hint),
                            );
                            None
                        }
                    }
                }
                "transparent" | "inherit" => {
                    let replacement = if method.name == "transparent" {
                        "Color::Transparent"
                    } else {
                        "Color::Inherit"
                    };
                    let label = if allow_keywords {
                        format!("use `{replacement}` instead")
                    } else {
                        format!(
                            "`{replacement}` is not valid in `theme`; use `Color.rgb(r, g, b)` or `Color.hex(\"#rrggbb\")`"
                        )
                    };
                    errors.push(
                        Diagnostic::new(
                            format!("`Color.{}` is not supported", method.name),
                            value.span,
                        )
                        .label(label),
                    );
                    None
                }
                other => {
                    errors.push(
                        Diagnostic::new(format!("unknown `Color` method `{other}`"), method.span)
                            .label("use `Color.rgb(r, g, b)`, `Color.rgba(r, g, b, a)`, `Color.hex(\"...\")`, `Color::Transparent`, or `Color::Inherit`"),
                    );
                    None
                }
            }
        }
        ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::TypeRef(n) if n == "Color") => {
            match field.name.as_str() {
                "transparent" | "inherit" => {
                    let replacement = if field.name == "transparent" {
                        "Color::Transparent"
                    } else {
                        "Color::Inherit"
                    };
                    let label = if allow_keywords {
                        format!("use `{replacement}` instead")
                    } else {
                        format!(
                            "`{replacement}` is not valid in `theme`; use `Color.rgb(r, g, b)` or `Color.hex(\"#rrggbb\")`"
                        )
                    };
                    errors.push(
                        Diagnostic::new(
                            format!("`Color.{}` is not supported", field.name),
                            value.span,
                        )
                        .label(label),
                    );
                    None
                }
                other => {
                    errors.push(
                        Diagnostic::new(format!("unknown `Color` member `{other}`"), field.span)
                            .label("use `Color.rgb(r, g, b)`, `Color.rgba(r, g, b, a)`, `Color.hex(\"...\")`, `Color::Transparent`, or `Color::Inherit`"),
                    );
                    None
                }
            }
        }
        ExprKind::Var(v) if v == "transparent" => {
            errors.push(
                Diagnostic::new("bare `transparent` is not supported", value.span)
                    .label("use `Color::Transparent` instead"),
            );
            None
        }
        ExprKind::Var(v) if v == "inherit" => {
            errors.push(
                Diagnostic::new("bare `inherit` is not supported", value.span)
                    .label("use `Color::Inherit` instead"),
            );
            None
        }
        _ => {
            let label = if allow_tokens {
                "use `Color.rgb(r, g, b)`, `Color.rgba(r, g, b, a)`, `Color.hex(\"...\")`, `Theme.color.<token>`, `Color::Transparent`, or `Color::Inherit`"
            } else {
                "use `Color.rgb(r, g, b)`, `Color.rgba(r, g, b, a)`, or `Color.hex(\"#rrggbb\")`"
            };
            errors.push(Diagnostic::new("invalid color value", value.span).label(label));
            None
        }
    }
}

fn validate_font_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
    if let Some((sec, tok)) = extract_theme_token(value) {
        if sec == "font" {
            check_theme_token(tir, "font", &tok.name, tok.span, errors);
        } else {
            errors.push(
                Diagnostic::new(
                    format!("theme token `Theme.{sec}.{}` is not a font token", tok.name),
                    value.span,
                )
                .label("use `Theme.font.<token>` or `Font::Inherit`"),
            );
        }
        return;
    }
    if let Some((ns, tok)) = extract_legacy_bare_theme_token(value) {
        errors.push(
            Diagnostic::new(
                format!("bare theme token `{ns}.{}` is not supported", tok.name),
                value.span,
            )
            .label(format!("use `Theme.{ns}.{}`", tok.name)),
        );
        return;
    }
    match &value.kind {
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if enum_name.name == "Font" && variant.name == "Inherit" => {
            if let Some(ep) = empty_parens {
                errors.push(empty_parens_variant_diag("Font::Inherit", *ep));
            } else if !args.is_empty() {
                errors.push(Diagnostic::new(
                    "`Font::Inherit` takes no arguments",
                    value.span,
                ));
            }
        }
        ExprKind::Var(v) if v == "inherit" => {
            errors.push(
                Diagnostic::new("bare `inherit` is not supported", value.span)
                    .label("use `Font::Inherit` instead"),
            );
        }
        _ => errors.push(
            Diagnostic::new("invalid `font` value", value.span)
                .label("use `Theme.font.<token>` or `Font::Inherit`"),
        ),
    }
}

fn check_style_field_expr(
    tir: &TirProgram,
    params: Option<&HashMap<String, Ty>>,
    expr: &Expr,
    errors: &mut Vec<Diagnostic>,
    validate_leaf: &impl Fn(&Expr, &mut Vec<Diagnostic>),
) {
    if let Some(params) = params {
        if let ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } = &expr.kind
        {
            check_style_bool_cond(tir, params, cond, errors);
            check_style_field_expr(tir, Some(params), then_expr, errors, validate_leaf);
            check_style_field_expr(tir, Some(params), else_expr, errors, validate_leaf);
            return;
        }
        if matches!(expr.kind, ExprKind::If { .. }) {
            errors.push(
                Diagnostic::new(
                    "inline `if` expression is not allowed as a style property value",
                    expr.span,
                )
                .label("use `cond ? a : b` or block `if cond { ... } else { ... }`"),
            );
            return;
        }
    }
    validate_leaf(expr, errors);
}

fn validate_border_value(
    tir: &TirProgram,
    params: Option<&HashMap<String, Ty>>,
    name: &str,
    value: &Expr,
    errors: &mut Vec<Diagnostic>,
) {
    if let ExprKind::EnumVariant {
        enum_name,
        variant,
        args,
        empty_parens,
    } = &value.kind
        && enum_name.name == "Line"
        && variant.name == "None"
    {
        if let Some(ep) = empty_parens {
            errors.push(empty_parens_variant_diag("Line::None", *ep));
        } else if !args.is_empty() {
            errors.push(Diagnostic::new(
                "`Line::None` takes no arguments",
                value.span,
            ));
        }
        return;
    }
    if matches!(&value.kind, ExprKind::Var(v) if v == "none") {
        errors.push(
            Diagnostic::new("bare `none` is not supported", value.span)
                .label("use `Line::None` instead"),
        );
        return;
    }
    if let ExprKind::NamedTuple(fields) = &value.kind
        && fields.len() == 3
        && let (Some((_, width)), Some((_, line)), Some((_, color))) = (
            fields.iter().find(|(k, _)| k.name == "width"),
            fields.iter().find(|(k, _)| k.name == "line"),
            fields.iter().find(|(k, _)| k.name == "color"),
        )
    {
        check_style_field_expr(tir, params, width, errors, &|expr, errors| {
            if !matches!(expr.kind, ExprKind::Dim(_)) {
                errors.push(
                    Diagnostic::new(format!("invalid `{name}` width"), expr.span)
                        .label("`width` must be a dimension such as `1px`"),
                );
            }
        });
        check_style_field_expr(
            tir,
            params,
            line,
            errors,
            &|expr, errors| match &expr.kind {
                ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    args,
                    empty_parens,
                } if enum_name.name == "Line"
                    && matches!(variant.name.as_str(), "Solid" | "Dashed" | "Dotted") =>
                {
                    if let Some(ep) = empty_parens {
                        errors.push(empty_parens_variant_diag(
                            &format!("Line::{}", variant.name),
                            *ep,
                        ));
                    } else if !args.is_empty() {
                        errors.push(Diagnostic::new(
                            format!("`Line::{}` takes no arguments", variant.name),
                            expr.span,
                        ));
                    }
                }
                ExprKind::Var(s) if matches!(s.as_str(), "solid" | "dashed" | "dotted") => {
                    let v = match s.as_str() {
                        "solid" => "Line::Solid",
                        "dashed" => "Line::Dashed",
                        _ => "Line::Dotted",
                    };
                    errors.push(
                        Diagnostic::new(format!("bare `{s}` is not supported"), expr.span)
                            .label(format!("use `{v}` instead")),
                    );
                }
                _ => {
                    errors.push(
                        Diagnostic::new(format!("invalid `{name}` line style"), expr.span)
                            .label("use `Line::Solid`, `Line::Dashed`, or `Line::Dotted`"),
                    );
                }
            },
        );
        check_style_field_expr(tir, params, color, errors, &|expr, errors| {
            let _ = eval_color_expr(tir, expr, true, true, errors);
        });
        return;
    }
    errors.push(
        Diagnostic::new(format!("invalid `{name}` value"), value.span).label(
            "use `Line::None` or `(width: <dim>, line: Line::Solid | Line::Dashed | Line::Dotted, color: <color>)`",
        ),
    );
}

fn validate_radius_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
    if let Some((sec, tok)) = extract_theme_token(value) {
        if sec == "radius" {
            check_theme_token(tir, "radius", &tok.name, tok.span, errors);
        } else {
            errors.push(
                Diagnostic::new(
                    format!(
                        "theme token `Theme.{sec}.{}` is not a radius token",
                        tok.name
                    ),
                    value.span,
                )
                .label("use a dimension literal or `Theme.radius.<token>`"),
            );
        }
        return;
    }
    if let Some((ns, tok)) = extract_legacy_bare_theme_token(value) {
        errors.push(
            Diagnostic::new(
                format!("bare theme token `{ns}.{}` is not supported", tok.name),
                value.span,
            )
            .label(format!("use `Theme.{ns}.{}`", tok.name)),
        );
        return;
    }
    match &value.kind {
        ExprKind::Dim(_) => {}
        _ => errors.push(
            Diagnostic::new("invalid `radius` value", value.span)
                .label("use a dimension literal or `Theme.radius.<token>`"),
        ),
    }
}

pub fn validate_space_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
    if let Some((sec, tok)) = extract_theme_token(value) {
        if sec == "space" {
            check_theme_token(tir, "space", &tok.name, tok.span, errors);
        } else {
            errors.push(
                Diagnostic::new(
                    format!(
                        "theme token `Theme.{sec}.{}` is not a space token",
                        tok.name
                    ),
                    value.span,
                )
                .label("use a dimension literal or `Theme.space.<token>`"),
            );
        }
        return;
    }
    if let Some((ns, tok)) = extract_legacy_bare_theme_token(value) {
        errors.push(
            Diagnostic::new(
                format!("bare theme token `{ns}.{}` is not supported", tok.name),
                value.span,
            )
            .label(format!("use `Theme.{ns}.{}`", tok.name)),
        );
        return;
    }
    match &value.kind {
        ExprKind::Dim(_) => {}
        _ => errors.push(
            Diagnostic::new("invalid spacing value", value.span)
                .label("use a dimension literal or `Theme.space.<token>`"),
        ),
    }
}

fn validate_pad_value(
    tir: &TirProgram,
    params: Option<&HashMap<String, Ty>>,
    value: &Expr,
    errors: &mut Vec<Diagnostic>,
) {
    if let Some((sec, tok)) = extract_theme_token(value) {
        if sec == "space" {
            check_theme_token(tir, "space", &tok.name, tok.span, errors);
        } else {
            errors.push(
                Diagnostic::new(
                    format!("theme token `Theme.{sec}.{}` is not a space token", tok.name),
                    value.span,
                )
                .label("use a dimension, `Theme.space.<token>`, `(all:)`, `(x:, y:)`, or `(top:, right:, bottom:, left:)`"),
            );
        }
        return;
    }
    if let Some((ns, tok)) = extract_legacy_bare_theme_token(value) {
        errors.push(
            Diagnostic::new(
                format!("bare theme token `{ns}.{}` is not supported", tok.name),
                value.span,
            )
            .label(format!("use `Theme.{ns}.{}`", tok.name)),
        );
        return;
    }
    match &value.kind {
        ExprKind::Dim(_) => {}
        ExprKind::NamedTuple(fields) if !fields.is_empty() => {
            let mut has_all = false;
            let mut has_xy = false;
            let mut has_trbl = false;
            let mut seen = HashSet::new();
            for (k, v) in fields {
                if !seen.insert(k.name.as_str()) {
                    errors.push(Diagnostic::new(
                        format!("duplicate `pad` side `{}`", k.name),
                        k.span,
                    ));
                }
                match k.name.as_str() {
                    "all" => has_all = true,
                    "x" | "y" => has_xy = true,
                    "top" | "right" | "bottom" | "left" => has_trbl = true,
                    other => {
                        errors.push(
                            Diagnostic::new(format!("unknown `pad` side `{other}`"), k.span)
                                .label("use `all`, `x`/`y`, or `top`/`right`/`bottom`/`left`"),
                        );
                        continue;
                    }
                }
                check_style_field_expr(tir, params, v, errors, &|expr, errors| {
                    validate_space_value(tir, expr, errors);
                });
            }
            let modes = usize::from(has_all) + usize::from(has_xy) + usize::from(has_trbl);
            if modes > 1 {
                errors.push(
                    Diagnostic::new(
                        "cannot mix `all`, `x`/`y`, and `top`/`right`/`bottom`/`left` in `pad`",
                        value.span,
                    )
                    .label("use `(all:)`, `(x:, y:)`, or `(top:, right:, bottom:, left:)`"),
                );
            }
        }
        _ => errors.push(Diagnostic::new("invalid `pad` value", value.span).label(
            "use a dimension, `Theme.space.<token>`, `(all:)`, `(x:, y:)`, or `(top:, right:, bottom:, left:)`",
        )),
    }
}

pub fn check_theme_token(
    tir: &TirProgram,
    namespace: &str,
    token: &str,
    span: Span,
    errors: &mut Vec<Diagnostic>,
) {
    let Some(theme) = &tir.styles.theme else {
        errors.push(
            Diagnostic::new(
                format!(
                    "theme token `Theme.{namespace}.{token}` used without a `theme` declaration"
                ),
                span,
            )
            .label("declare `theme Name { ... }` to define design tokens"),
        );
        return;
    };
    let names: Vec<&str> = match namespace {
        "color" => theme.colors.iter().map(|(k, _)| k.as_str()).collect(),
        "space" => theme.space.iter().map(|(k, _)| k.as_str()).collect(),
        "radius" => theme.radius.iter().map(|(k, _)| k.as_str()).collect(),
        "font" => theme.fonts.iter().map(|(k, _)| k.as_str()).collect(),
        _ => Vec::new(),
    };
    if !names.contains(&token) {
        let mut d = Diagnostic::new(
            format!("unknown theme token `Theme.{namespace}.{token}`"),
            span,
        );
        if let Some(sugg) = did_you_mean(token, names, 2) {
            d = d.label(format!("did you mean `Theme.{namespace}.{sugg}`?"));
        } else {
            d = d.label(format!(
                "define `{token}` in `theme {}`'s `{namespace}` section",
                theme.name
            ));
        }
        errors.push(d);
    }
}

#[cfg(test)]
mod tests {
    use crate::nir::StyleClasses;
    use crate::source::FileId;
    use crate::vir::{CssLayer, class_for};

    fn compile_styles(
        src: &str,
    ) -> Result<(crate::vir::VirProgram, crate::nir::NirProgram), Vec<crate::diag::Diagnostic>>
    {
        let prog = crate::parser::parse(FileId(0), src).expect("parse");
        let tir = crate::check::check(prog)?;
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir)?;
        Ok((vir, nir))
    }

    #[test]
    fn v10_style_additions_and_reset() {
        let src = r#"
style Photo {
  object_fit: ObjectFit::ScaleDown
  aspect_ratio: (width: 16, height: 9)
  overflow: Overflow::Hidden
  white_space: WhiteSpace::NoWrap
}

style Other(wide: Bool) {
  object_fit: wide ? ObjectFit::Cover : ObjectFit::None
  aspect_ratio: wide ? (height: 9, width: 16) : (width: 4, height: 3)
  overflow: wide ? Overflow::Auto : Overflow::Scroll
  white_space: wide ? WhiteSpace::PreWrap : WhiteSpace::Pre
}
"#;
        let (vir, nir) = compile_styles(src).expect("should compile");
        assert!(vir.css.contains("object-fit:scale-down"));
        assert!(vir.css.contains("object-fit:cover"));
        assert!(vir.css.contains("object-fit:none"));
        assert!(vir.css.contains("aspect-ratio:16/9"));
        assert!(vir.css.contains("aspect-ratio:4/3"));
        assert!(vir.css.contains("overflow:hidden"));
        assert!(vir.css.contains("overflow:auto"));
        assert!(vir.css.contains("overflow:scroll"));
        assert!(vir.css.contains("white-space:nowrap"));
        assert!(vir.css.contains("white-space:pre-wrap"));
        assert!(vir.css.contains("white-space:pre"));

        // Verify @layer reset additions alongside existing reset rules.
        assert!(vir.css.contains(
            "@layer reset{\
             *,*::before,*::after{box-sizing:border-box}\
             body{margin:0}\
             button,input,textarea{font:inherit;color:inherit;background:none;border:0}\
             pre{margin:0}\
             table{border-collapse:collapse}\
             select{font:inherit;color:inherit}\
             dialog{border:0;padding:0;color:inherit;background:transparent;max-width:100vw;max-height:100vh}\
             dialog::backdrop{background:rgb(0 0 0 / 0.5)}\
             }"
        ));

        let other = &nir.styles[nir.style_by_name["Other"]];
        let StyleClasses::Table(table) = &other.classes else {
            panic!("expected folded style table for Other");
        };
        assert_eq!(table.len(), 2);
        let c_false: Vec<&str> = table[0].split_whitespace().collect();
        let c_true: Vec<&str> = table[1].split_whitespace().collect();
        assert!(c_false.contains(&class_for(&vir, CssLayer::Base, "", "object-fit:none").unwrap()));
        assert!(
            c_false.contains(&class_for(&vir, CssLayer::Base, "", "aspect-ratio:4/3").unwrap())
        );
        assert!(c_false.contains(&class_for(&vir, CssLayer::Base, "", "overflow:scroll").unwrap()));
        assert!(c_false.contains(&class_for(&vir, CssLayer::Base, "", "white-space:pre").unwrap()));
        assert!(c_true.contains(&class_for(&vir, CssLayer::Base, "", "object-fit:cover").unwrap()));
        assert!(
            c_true.contains(&class_for(&vir, CssLayer::Base, "", "aspect-ratio:16/9").unwrap())
        );
        assert!(c_true.contains(&class_for(&vir, CssLayer::Base, "", "overflow:auto").unwrap()));
        assert!(
            c_true.contains(&class_for(&vir, CssLayer::Base, "", "white-space:pre-wrap").unwrap())
        );
    }

    #[test]
    fn v10_style_additions_diagnostics() {
        for bad_ratio in [
            "(width: 0, height: 1)",
            "(width: 4.0, height: 3)",
            "(width: -4, height: 3)",
            "(width: 16)",
        ] {
            let src = format!("style S {{\n  aspect_ratio: {bad_ratio}\n}}\n");
            let errs = compile_styles(&src).err().expect("should fail");
            assert_eq!(errs.len(), 1, "expected 1 error for {bad_ratio}: {errs:?}");
            assert_eq!(
                errs[0].message,
                "`aspect_ratio` must be `(width: <Int>, height: <Int>)` with positive `Int` literals"
            );
            assert_eq!(
                errs[0].label.as_deref(),
                Some("e.g. `aspect_ratio: (width: 16, height: 9)`")
            );
        }

        // Invalid enum values for object_fit, overflow, white_space.
        let bad_enums = r#"
style BadEnums {
  object_fit: ObjectFit::Bogus
  overflow: Overflow::Clip
  white_space: WhiteSpace::Nowrap
}
"#;
        let errs = compile_styles(bad_enums).err().expect("should fail");
        assert_eq!(errs.len(), 3, "expected 3 enum errors: {errs:?}");
        assert_eq!(errs[0].message, "invalid `object_fit` value");
        assert_eq!(errs[1].message, "invalid `overflow` value");
        assert_eq!(errs[2].message, "invalid `white_space` value");

        // Duplicate-path check covers all 4 new properties.
        let dup_src = r#"
style Dup {
  object_fit: ObjectFit::Cover
  object_fit: ObjectFit::Contain
  aspect_ratio: (width: 16, height: 9)
  aspect_ratio: (width: 4, height: 3)
  overflow: Overflow::Hidden
  overflow: Overflow::Auto
  white_space: WhiteSpace::Normal
  white_space: WhiteSpace::NoWrap
}
"#;
        let errs = compile_styles(dup_src).err().expect("should fail");
        assert_eq!(errs.len(), 4, "expected 4 duplicate errors: {errs:?}");
    }

    #[test]
    fn v10_tuple_ternary_lifting_and_single_diagnostic() {
        let src = r##"
theme T {
  color {
    accent: Color.hex("#112233")
    border: Color.hex("#445566")
  }
  space {
    xs: 4px
    sm: 8px
    md: 16px
  }
}

style Card(f: Bool, g: Bool) {
  border: (width: f ? 2px : 1px, line: g ? Line::Solid : Line::Dashed, color: f ? Theme.color.accent : Theme.color.border)
  pad: (x: f ? Theme.space.xs : Theme.space.md, y: Theme.space.sm)
  when State::Hover {
    outline: (width: f ? (g ? 3px : 2px) : 1px, line: Line::Solid, color: Theme.color.accent)
  }
}
"##;
        let (vir, nir) = compile_styles(src).expect("should compile");
        for decl in [
            "border:2px solid var(--c-accent)",
            "border:2px dashed var(--c-accent)",
            "border:1px solid var(--c-border)",
            "border:1px dashed var(--c-border)",
            "padding-left:var(--s-xs)",
            "padding-right:var(--s-xs)",
            "padding-left:var(--s-md)",
            "padding-right:var(--s-md)",
            "padding-top:var(--s-sm)",
            "padding-bottom:var(--s-sm)",
        ] {
            assert!(
                class_for(&vir, CssLayer::Base, "", decl).is_some(),
                "missing base rule {decl}"
            );
        }
        for decl in [
            "outline:3px solid var(--c-accent)",
            "outline:2px solid var(--c-accent)",
            "outline:1px solid var(--c-accent)",
        ] {
            assert!(
                class_for(&vir, CssLayer::State, ":hover", decl).is_some(),
                "missing hover rule {decl}"
            );
        }

        let card = &nir.styles[nir.style_by_name["Card"]];
        let StyleClasses::Table(table) = &card.classes else {
            panic!("expected folded style table for Card");
        };
        assert_eq!(table.len(), 4);
        // (f=false, g=false) -> idx 0
        let ff: Vec<&str> = table[0].split_whitespace().collect();
        assert!(
            ff.contains(
                &class_for(
                    &vir,
                    CssLayer::Base,
                    "",
                    "border:1px dashed var(--c-border)"
                )
                .unwrap()
            )
        );
        assert!(
            ff.contains(&class_for(&vir, CssLayer::Base, "", "padding-left:var(--s-md)").unwrap())
        );
        assert!(
            ff.contains(
                &class_for(
                    &vir,
                    CssLayer::State,
                    ":hover",
                    "outline:1px solid var(--c-accent)"
                )
                .unwrap()
            )
        );
        // (f=true, g=true) -> idx 3
        let tt: Vec<&str> = table[3].split_whitespace().collect();
        assert!(tt.contains(
            &class_for(&vir, CssLayer::Base, "", "border:2px solid var(--c-accent)").unwrap()
        ));
        assert!(
            tt.contains(&class_for(&vir, CssLayer::Base, "", "padding-left:var(--s-xs)").unwrap())
        );
        assert!(
            tt.contains(
                &class_for(
                    &vir,
                    CssLayer::State,
                    ":hover",
                    "outline:3px solid var(--c-accent)"
                )
                .unwrap()
            )
        );

        // Invalid sibling field must emit exactly ONE diagnostic, not duplicated across ternary branches.
        let bad_border = r#"
style Bad(a: Bool, b: Bool) {
  border: (width: a ? (b ? 3px : 2px) : 1px, line: Line::Solid, color: bogus)
}
"#;
        let errs = compile_styles(bad_border).err().expect("should fail");
        assert_eq!(errs.len(), 1, "expected exactly 1 diagnostic: {errs:?}");
        assert_eq!(errs[0].message, "invalid color value");

        let bad_pad = r#"
style BadPad(a: Bool) {
  pad: (x: a ? 4px : 8px, y: bogus)
}
"#;
        let errs = compile_styles(bad_pad).err().expect("should fail");
        assert_eq!(errs.len(), 1, "expected exactly 1 diagnostic: {errs:?}");
        assert_eq!(errs[0].message, "invalid spacing value");
    }
}
