//! Compiler-owned styling (`theme`, `page`, `style`) validation and canonical CSS helpers.

use std::collections::{HashMap, HashSet};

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
        ExprKind::Field { target, field } => match &target.kind {
            ExprKind::Var(ns) if ns == "color" => Some(format!("var(--c-{})", field.name)),
            _ => None,
        },
        ExprKind::Call { callee, args, .. } if matches!(&callee.kind, ExprKind::TypeRef(n) if n == "Color") =>
        {
            if (args.len() == 3 || args.len() == 4) && args.iter().all(|a| a.name.is_none()) {
                let mut ch = [255u8; 4];
                for (i, arg) in args.iter().enumerate() {
                    if let ExprKind::Int(v) = arg.value.kind
                        && (0..=255).contains(&v)
                    {
                        ch[i] = v as u8;
                    } else {
                        return None;
                    }
                }
                return Some(format_rgba(ch[0], ch[1], ch[2], ch[3]));
            }
            None
        }
        ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } if matches!(&target.kind, ExprKind::TypeRef(n) if n == "Color")
            && method.name == "hex" =>
        {
            if args.len() == 1
                && args[0].name.is_none()
                && let ExprKind::Str(parts) = &args[0].value.kind
            {
                let mut s = String::new();
                for p in parts {
                    match p {
                        ast::StrPart::Lit(l) => s.push_str(l),
                        ast::StrPart::Expr(..) => return None,
                    }
                }
                return parse_hex_color(&s).ok();
            }
            None
        }
        _ => None,
    }
}

pub fn check_styles(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    // 1. Check base `theme` and `theme Name, when: Media::Dark` overlay (order-independent).
    let mut base_theme: Option<(&ast::ThemeDecl, Span)> = None;
    let mut dark_overlays: Vec<(&ast::ThemeDecl, Span)> = Vec::new();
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
                dark_overlays.push((theme, item.span));
            }
        }
    }

    if let Some((theme, span)) = base_theme {
        let mut checked = check_base_theme(tir, theme, span, errors);
        let base_color_set: HashSet<String> =
            checked.colors.iter().map(|(k, _)| k.clone()).collect();
        let mut seen_dark_overlay: Option<Span> = None;

        for (overlay, o_span) in &dark_overlays {
            if overlay.name.name != theme.name.name {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "theme overlay `{}` does not match base theme `{}`",
                            overlay.name.name, theme.name.name
                        ),
                        overlay.name.span,
                    )
                    .label(format!(
                        "write `theme {}, when: Media::Dark`",
                        theme.name.name
                    )),
                );
                continue;
            }
            if !validate_theme_overlay_conds(&overlay.when, *o_span, errors) {
                continue;
            }
            if let Some(prev_span) = seen_dark_overlay {
                errors.push(
                    Diagnostic::new("duplicate dark `theme` overlay", *o_span)
                        .label("at most one `theme Name, when: Media::Dark` is allowed")
                        .note("first dark overlay declared here", prev_span),
                );
                continue;
            }
            seen_dark_overlay = Some(*o_span);
            checked.dark = check_dark_theme_overlay(tir, overlay, &base_color_set, errors);
        }

        tir.styles.theme = Some(checked);
    } else {
        for (overlay, o_span) in &dark_overlays {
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
                    "declare `theme {} ... end` first",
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

    // 3. Collect base `style` signatures first (order-independent from overlays).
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
            let idx = tir.styles.styles.len();
            tir.styles.styles.push(CheckedStyle {
                name: style.name.name.clone(),
                params,
                base_entries: style.entries.clone(),
                overlays: Vec::new(),
                span: item.span,
            });
            tir.styles
                .style_by_name
                .insert(style.name.name.clone(), idx);
        }
    }

    // 4. Validate base `style` bodies.
    for idx in 0..tir.styles.styles.len() {
        let params: HashMap<String, Ty> = tir.styles.styles[idx].params.iter().cloned().collect();
        let entries = tir.styles.styles[idx].base_entries.clone();
        check_style_entries(tir, &params, &entries, errors);
    }

    // 5. Validate `style Name, when: ...` overlays and attach in canonical order.
    let mut seen_overlay_conds: HashMap<(usize, u8), Span> = HashMap::new();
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
                    .label(format!("declare `style {} ... end` first", style.name.name)),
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
                "`theme ... when:` accepts only a single `Media::Dark` condition",
                conds.first().map(|c| c.span).unwrap_or(fallback_span),
            )
            .label("write `theme Name, when: Media::Dark`"),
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
            .label("only `Media::Dark` is valid on `theme Name, when: ...`"),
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
                    .label("use `theme Name, when: Media::Dark` to override dark mode colors"),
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

fn check_dark_theme_overlay(
    tir: &TirProgram,
    overlay: &ast::ThemeDecl,
    base_colors: &HashSet<String>,
    errors: &mut Vec<Diagnostic>,
) -> Vec<(String, String)> {
    let mut dark = Vec::new();
    let mut dark_set = HashSet::new();
    let mut seen_color = false;

    for section in &overlay.sections {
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
            "size" => match &prop.value.kind {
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
            },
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
                if let ExprKind::Dim(d) = &v.kind {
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
            StyleEntry::Overlay { entries, .. } => {
                check_style_entries(tir, params, entries, errors);
            }
            StyleEntry::If {
                cond,
                then_entries,
                else_entries,
                ..
            } => {
                check_style_bool_cond(params, cond, errors);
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
                        format!("style `case` subject `{name}` must be a unit enum parameter"),
                        subject.span,
                    )
                    .label("use `cond ? a : b` or `if cond then a else b end` for `Bool` style parameters"),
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
                    "style `case` subject must be a style parameter",
                    subject.span,
                )
                .label("pass a unit `enum` parameter name"),
            );
            return;
        }
    };

    let info = &tir.enums[enum_idx];
    let mut covered = HashSet::new();

    for arm in arms {
        for pat in &arm.patterns {
            match &pat.kind {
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
                    } else if !covered.insert(variant.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!("duplicate `when` variant `{}::{}`", info.name, variant.name),
                            pat.span,
                        ));
                    }
                }
                _ => {
                    errors.push(
                        Diagnostic::new(
                            "expected qualified enum variant in style `case`",
                            pat.span,
                        )
                        .label(format!("write `{}::Variant`", info.name)),
                    );
                }
            }
        }
        check_style_entries(tir, params, &arm.entries, errors);
    }

    if let Some(else_e) = else_entries {
        if covered.len() == info.variants.len() {
            errors.push(Diagnostic::new(
                "unreachable `else` arm in style `case`",
                span,
            ));
        }
        check_style_entries(tir, params, else_e, errors);
    } else {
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
                        "non-exhaustive `case` on `{}`: missing {}",
                        info.name,
                        missing
                            .iter()
                            .map(|m| format!("`{}::{m}`", info.name))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    span,
                )
                .label("add the missing `when` arms or an `else` arm"),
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
        check_style_bool_cond(params, cond, errors);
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

    // Inline `if cond then a else b end` / `unless cond then a else b end`.
    if let ExprKind::If {
        cond,
        then_block,
        else_block,
    } = &prop.value.kind
    {
        check_style_bool_cond(params, cond, errors);
        let Some(else_blk) = else_block else {
            errors.push(
                Diagnostic::new(
                    "conditional style property requires an `else` branch",
                    prop.value.span,
                )
                .label("write `cond ? a : b` or `if cond then a else b end`"),
            );
            return;
        };
        for (branch_name, blk) in [("then", then_block), ("else", else_blk)] {
            if let [
                ast::Stmt {
                    kind: ast::StmtKind::Expr(e),
                    ..
                },
            ] = blk.stmts.as_slice()
            {
                let sub = StyleProp {
                    name: prop.name.clone(),
                    value: e.clone(),
                    span: prop.span,
                };
                check_style_prop(tir, params, &sub, errors);
            } else {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "conditional style property `{branch_name}` branch must be a single value expression"
                        ),
                        blk.span,
                    )
                    .label("provide a single style value in each branch"),
                );
            }
        }
        return;
    }

    validate_prop_value(tir, name, prop.name.span, &prop.value, errors);
}

fn check_style_bool_cond(params: &HashMap<String, Ty>, cond: &Expr, errors: &mut Vec<Diagnostic>) {
    match &cond.kind {
        ExprKind::Var(name) => match params.get(name) {
            Some(Ty::Bool) | Some(Ty::Error) => {}
            Some(_) => {
                errors.push(
                    Diagnostic::new(
                        format!("style condition `{name}` must be `Bool`"),
                        cond.span,
                    )
                    .label("use a `Bool` style parameter"),
                );
            }
            None => {
                errors.push(Diagnostic::new(
                    format!("unknown style parameter `{name}`"),
                    cond.span,
                ));
            }
        },
        ExprKind::Unary {
            op: ast::UnaryOp::Not,
            expr,
        } => check_style_bool_cond(params, expr, errors),
        _ => {
            errors.push(
                Diagnostic::new("style condition must be a `Bool` parameter", cond.span)
                    .label("use a `Bool` parameter name (optionally negated with `!`)"),
            );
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
            validate_border_value(tir, name, value, errors);
        }
        "radius" => validate_radius_value(tir, value, errors),
        "pad" => validate_pad_value(tir, value, errors),
        "width" | "height" => match &value.kind {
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
                    .label("use `Size::Fill`, `Size::Hug`, or a dimension literal"),
            ),
        },
        "min_height" | "max_width" => {
            if !matches!(value.kind, ExprKind::Dim(_)) {
                errors.push(
                    Diagnostic::new(format!("`{name}` requires a dimension literal"), value.span)
                        .label("use a dimension such as `100vh` or `4.5in`"),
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
    match &value.kind {
        ExprKind::Call { callee, args, .. } if matches!(&callee.kind, ExprKind::TypeRef(n) if n == "Color") =>
        {
            if args.len() != 3 && args.len() != 4 {
                errors.push(
                    Diagnostic::new(
                        "`Color(...)` expects 3 or 4 integer channel arguments",
                        value.span,
                    )
                    .label(
                        "use `Color(r, g, b)` or `Color(r, g, b, a)` with integers in `0..=255`",
                    ),
                );
                return None;
            }
            let mut ch = [255u8; 4];
            let mut ok = true;
            for (i, arg) in args.iter().enumerate() {
                if arg.name.is_some() {
                    errors.push(
                        Diagnostic::new(
                            "`Color(...)` takes positional integer arguments",
                            arg.span,
                        )
                        .label("write `Color(r, g, b)` without field names"),
                    );
                    ok = false;
                    continue;
                }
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
                        .label("use `Color(r, g, b)` or `Color.hex(\"#rrggbb\")` in `theme`"),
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
            if matches!(method.name.as_str(), "transparent" | "inherit") {
                let replacement = if method.name == "transparent" {
                    "Color::Transparent"
                } else {
                    "Color::Inherit"
                };
                let label = if allow_keywords {
                    format!("use `{replacement}` instead")
                } else {
                    format!(
                        "`{replacement}` is not valid in `theme`; use `Color(r, g, b)` or `Color.hex(\"#rrggbb\")`"
                    )
                };
                errors.push(
                    Diagnostic::new(
                        format!("`Color.{}` is not supported", method.name),
                        value.span,
                    )
                    .label(label),
                );
                return None;
            }
            if method.name != "hex" {
                errors.push(
                    Diagnostic::new(format!("unknown `Color` method `{}`", method.name), method.span)
                        .label("use `Color(r, g, b[, a])`, `Color.hex(\"...\")`, `Color::Transparent`, or `Color::Inherit`"),
                );
                return None;
            }
            if args.len() != 1 || args[0].name.is_some() {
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
                        Diagnostic::new(format!("invalid hex color `{raw}`"), args[0].value.span)
                            .label(hint),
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
                            "`{replacement}` is not valid in `theme`; use `Color(r, g, b)` or `Color.hex(\"#rrggbb\")`"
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
                            .label("use `Color(r, g, b)`, `Color.hex(\"...\")`, `Color::Transparent`, or `Color::Inherit`"),
                    );
                    None
                }
            }
        }
        ExprKind::Field { target, field }
            if allow_tokens && matches!(&target.kind, ExprKind::Var(ns) if ns == "color") =>
        {
            check_theme_token(tir, "color", &field.name, field.span, errors);
            Some(format!("var(--c-{})", field.name))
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
                "use `Color(r, g, b)`, `Color.hex(\"...\")`, `color.<token>`, `Color::Transparent`, or `Color::Inherit`"
            } else {
                "use `Color(r, g, b[, a])` or `Color.hex(\"#rrggbb\")`"
            };
            errors.push(Diagnostic::new("invalid color value", value.span).label(label));
            None
        }
    }
}

fn validate_font_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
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
        ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Var(ns) if ns == "font") =>
        {
            check_theme_token(tir, "font", &field.name, field.span, errors);
        }
        ExprKind::Var(v) if v == "inherit" => {
            errors.push(
                Diagnostic::new("bare `inherit` is not supported", value.span)
                    .label("use `Font::Inherit` instead"),
            );
        }
        _ => errors.push(
            Diagnostic::new("invalid `font` value", value.span)
                .label("use `font.<token>` or `Font::Inherit`"),
        ),
    }
}

fn validate_border_value(tir: &TirProgram, name: &str, value: &Expr, errors: &mut Vec<Diagnostic>) {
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
        if !matches!(width.kind, ExprKind::Dim(_)) {
            errors.push(
                Diagnostic::new(format!("invalid `{name}` width"), width.span)
                    .label("`width` must be a dimension such as `1px`"),
            );
        }
        match &line.kind {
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
                        line.span,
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
                    Diagnostic::new(format!("bare `{s}` is not supported"), line.span)
                        .label(format!("use `{v}` instead")),
                );
            }
            _ => {
                errors.push(
                    Diagnostic::new(format!("invalid `{name}` line style"), line.span)
                        .label("use `Line::Solid`, `Line::Dashed`, or `Line::Dotted`"),
                );
            }
        }
        let _ = eval_color_expr(tir, color, true, true, errors);
        return;
    }
    errors.push(
        Diagnostic::new(format!("invalid `{name}` value"), value.span).label(
            "use `Line::None` or `(<dim>, Line::Solid | Line::Dashed | Line::Dotted, <color>)`",
        ),
    );
}

fn validate_radius_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
    match &value.kind {
        ExprKind::Dim(_) => {}
        ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Var(ns) if ns == "radius") =>
        {
            check_theme_token(tir, "radius", &field.name, field.span, errors);
        }
        _ => errors.push(
            Diagnostic::new("invalid `radius` value", value.span)
                .label("use a dimension literal or `radius.<token>`"),
        ),
    }
}

pub fn validate_space_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
    match &value.kind {
        ExprKind::Dim(_) => {}
        ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Var(ns) if ns == "space") =>
        {
            check_theme_token(tir, "space", &field.name, field.span, errors);
        }
        _ => errors.push(
            Diagnostic::new("invalid spacing value", value.span)
                .label("use a dimension literal or `space.<token>`"),
        ),
    }
}

pub fn validate_pad_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
    match &value.kind {
        ExprKind::Dim(_) => {}
        ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Var(ns) if ns == "space") =>
        {
            check_theme_token(tir, "space", &field.name, field.span, errors);
        }
        ExprKind::NamedTuple(fields) if !fields.is_empty() => {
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
                    "x" | "y" => has_xy = true,
                    "top" | "right" | "bottom" | "left" => has_trbl = true,
                    other => {
                        errors.push(
                            Diagnostic::new(format!("unknown `pad` side `{other}`"), k.span)
                                .label("use `x`/`y` or `top`/`right`/`bottom`/`left`"),
                        );
                        continue;
                    }
                }
                validate_space_value(tir, v, errors);
            }
            if has_xy && has_trbl {
                errors.push(
                    Diagnostic::new(
                        "cannot mix `x`/`y` and `top`/`right`/`bottom`/`left` in `pad`",
                        value.span,
                    )
                    .label("use either `(x:, y:)` or `(top:, right:, bottom:, left:)`"),
                );
            }
        }
        _ => errors.push(Diagnostic::new("invalid `pad` value", value.span).label(
            "use a dimension, `space.<token>`, `(x:, y:)`, or `(top:, right:, bottom:, left:)`",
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
                format!("theme token `{namespace}.{token}` used without a `theme` declaration"),
                span,
            )
            .label("declare `theme Name ... end` to define design tokens"),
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
        let mut d = Diagnostic::new(format!("unknown theme token `{namespace}.{token}`"), span);
        if let Some(sugg) = did_you_mean(token, names, 2) {
            d = d.label(format!("did you mean `{namespace}.{sugg}`?"));
        } else {
            d = d.label(format!(
                "define `{token}` in `theme {}`'s `{namespace}` section",
                theme.name
            ));
        }
        errors.push(d);
    }
}
