//! Compiler-owned styling (`theme`, `page`, `style`) validation.

use std::collections::{HashMap, HashSet};

use crate::ast::{self, Expr, ExprKind, FontItem, PatternKind, StyleEntry, StyleProp, ThemeValue};
use crate::diag::{Diagnostic, did_you_mean};
use crate::source::Span;
use crate::tir::{CheckedPage, CheckedStyle, CheckedTheme, TirProgram, Ty};

pub fn check_styles(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();

    // 1. Check `theme` (at most one in Spec 0001).
    for item in &items {
        if let ast::ItemKind::Theme(theme) = &item.kind {
            if let Some(prev) = &tir.styles.theme {
                errors.push(
                    Diagnostic::new("duplicate `theme` declaration", item.span)
                        .label("at most one `theme` declaration is allowed")
                        .note("first `theme` declared here", prev.span),
                );
                continue;
            }
            tir.styles.theme = Some(check_theme(theme, item.span, errors));
        }
    }

    // 2. Check `page` (at most one in Spec 0001).
    for item in &items {
        if let ast::ItemKind::Page(page) = &item.kind {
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

    // 3. Collect `style` signatures first.
    for item in &items {
        if let ast::ItemKind::Style(style) = &item.kind {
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
                span: item.span,
            });
            tir.styles
                .style_by_name
                .insert(style.name.name.clone(), idx);
        }
    }

    // 4. Validate `style` bodies.
    for item in &items {
        if let ast::ItemKind::Style(style) = &item.kind
            && let Some(&idx) = tir.styles.style_by_name.get(&style.name.name)
        {
            let params: HashMap<String, Ty> =
                tir.styles.styles[idx].params.iter().cloned().collect();
            check_style_entries(tir, &params, &style.entries, false, errors);
        }
    }
}

fn check_theme(theme: &ast::ThemeDecl, span: Span, errors: &mut Vec<Diagnostic>) -> CheckedTheme {
    let mut colors = Vec::new();
    let mut color_set = HashSet::new();
    let mut dark = Vec::new();
    let mut dark_set = HashSet::new();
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
                    if let ThemeValue::Color(hex, _) = &entry.value {
                        colors.push((entry.name.name.clone(), hex.clone()));
                    }
                }
                ast::ThemeSectionKind::Dark => {
                    if !dark_set.insert(entry.name.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!("duplicate dark color token `{}`", entry.name.name),
                            entry.name.span,
                        ));
                    }
                    if let ThemeValue::Color(hex, _) = &entry.value {
                        dark.push((entry.name.name.clone(), hex.clone()));
                    }
                }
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
                            if let FontItem::Generic(ident) = item
                                && !matches!(
                                    ident.name.as_str(),
                                    "system_sans" | "sans_serif" | "serif" | "monospace"
                                )
                            {
                                errors.push(
                                    Diagnostic::new(
                                        format!("unknown generic font `{}`", ident.name),
                                        ident.span,
                                    )
                                    .label(
                                        "use `system_sans`, `sans_serif`, `serif`, or `monospace`",
                                    ),
                                );
                            }
                        }
                        fonts.push((entry.name.name.clone(), stack.clone()));
                    }
                }
            }
        }
    }

    // Every dark token must exist in `color`.
    for section in &theme.sections {
        if section.kind == ast::ThemeSectionKind::Dark {
            for entry in &section.entries {
                if !color_set.contains(&entry.name.name) {
                    let mut d = Diagnostic::new(
                        format!("unknown dark color token `{}`", entry.name.name),
                        entry.name.span,
                    );
                    if let Some(sugg) =
                        did_you_mean(&entry.name.name, color_set.iter().map(String::as_str), 2)
                    {
                        d = d.label(format!("did you mean `{sugg}`?"));
                    } else {
                        d = d.label("every key in `dark` must be declared in `color`");
                    }
                    errors.push(d);
                }
            }
        }
    }

    CheckedTheme {
        name: theme.name.name.clone(),
        colors,
        dark,
        space,
        radius,
        fonts,
        span,
    }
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
                ExprKind::Var(v) if matches!(v.as_str(), "letter" | "a4") => {
                    size = v.clone();
                }
                _ => {
                    errors.push(
                        Diagnostic::new("invalid `page` size", prop.value.span)
                            .label("use `letter` or `a4`"),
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
    in_state: bool,
    errors: &mut Vec<Diagnostic>,
) {
    for entry in entries {
        match entry {
            StyleEntry::Prop(prop) => {
                check_style_prop(tir, params, prop, errors);
            }
            StyleEntry::State { props, span, .. } => {
                if in_state {
                    errors.push(
                        Diagnostic::new("nested state sub-block in `style`", *span)
                            .label("state blocks (`hover`, `focus`, `active`, `disabled`, `print`) cannot be nested"),
                    );
                }
                for prop in props {
                    check_style_prop(tir, params, prop, errors);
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
                    .label("use `if ... then ... else ... end` for `Bool` style parameters"),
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
                    if !fields.is_empty() {
                        errors.push(Diagnostic::new(
                            "unit enum variant does not take payload fields",
                            pat.span,
                        ));
                    }
                    if !info.variants.iter().any(|v| v.name == variant.name) {
                        errors.push(Diagnostic::new(
                            format!("unknown variant `{}.{}`", info.name, variant.name),
                            variant.span,
                        ));
                    } else if !covered.insert(variant.name.clone()) {
                        errors.push(Diagnostic::new(
                            format!("duplicate `when` variant `{}.{}`", info.name, variant.name),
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
                        .label(format!("write `{}.Variant`", info.name)),
                    );
                }
            }
        }
        check_style_entries(tir, params, &arm.entries, false, errors);
    }

    if let Some(else_e) = else_entries {
        if covered.len() == info.variants.len() {
            errors.push(Diagnostic::new(
                "unreachable `else` arm in style `case`",
                span,
            ));
        }
        check_style_entries(tir, params, else_e, false, errors);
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
                            .map(|m| format!("`{}.{m}`", info.name))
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

    // Inline `if cond then a else b end` / `unless cond then a else b end`.
    if let ExprKind::If {
        cond,
        then_block,
        else_block,
        ..
    } = &prop.value.kind
    {
        check_style_bool_cond(params, cond, errors);
        let Some(else_blk) = else_block else {
            errors.push(
                Diagnostic::new(
                    "conditional style property requires an `else` branch",
                    prop.value.span,
                )
                .label("write `if cond then a else b end`"),
            );
            return;
        };
        if let Some(ast::Stmt {
            kind: ast::StmtKind::Expr(e),
            ..
        }) = then_block.stmts.first()
        {
            let sub = StyleProp {
                name: prop.name.clone(),
                value: e.clone(),
                span: prop.span,
            };
            check_style_prop(tir, params, &sub, errors);
        }
        if let Some(ast::Stmt {
            kind: ast::StmtKind::Expr(e),
            ..
        }) = else_blk.stmts.first()
        {
            let sub = StyleProp {
                name: prop.name.clone(),
                value: e.clone(),
                span: prop.span,
            };
            check_style_prop(tir, params, &sub, errors);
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
    match name {
        "bg" | "ink" => validate_color_value(tir, value, true, errors),
        "font" => validate_font_value(tir, value, errors),
        "size" => match &value.kind {
            ExprKind::Dim(_) => {}
            ExprKind::Var(v) if v == "inherit" => {}
            _ => errors.push(
                Diagnostic::new("invalid `size` value", value.span)
                    .label("use a dimension literal such as `14px` or `inherit`"),
            ),
        },
        "weight" => match &value.kind {
            ExprKind::Var(v)
                if matches!(
                    v.as_str(),
                    "normal" | "medium" | "semibold" | "bold" | "inherit"
                ) => {}
            _ => errors.push(
                Diagnostic::new("invalid `weight` value", value.span)
                    .label("use `normal`, `medium`, `semibold`, `bold`, or `inherit`"),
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
        "align_text" => match &value.kind {
            ExprKind::Var(v) if matches!(v.as_str(), "left" | "center" | "right") => {}
            _ => errors.push(
                Diagnostic::new("invalid `align_text` value", value.span)
                    .label("use `left`, `center`, or `right`"),
            ),
        },
        "border" | "border_top" | "border_right" | "border_bottom" | "border_left" | "outline" => {
            validate_border_value(tir, name, value, errors);
        }
        "radius" => validate_radius_value(tir, value, errors),
        "pad" => validate_pad_value(tir, value, errors),
        "width" | "height" => match &value.kind {
            ExprKind::Dim(_) => {}
            ExprKind::Var(v) if matches!(v.as_str(), "fill" | "hug") => {}
            _ => errors.push(
                Diagnostic::new(format!("invalid `{name}` value"), value.span)
                    .label("use `fill`, `hug`, or a dimension literal"),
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

pub fn validate_color_value(
    tir: &TirProgram,
    value: &Expr,
    allow_keywords: bool,
    errors: &mut Vec<Diagnostic>,
) {
    match &value.kind {
        ExprKind::Color(_) => {}
        ExprKind::Var(v) if allow_keywords && matches!(v.as_str(), "transparent" | "inherit") => {}
        ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Var(ns) if ns == "color") =>
        {
            check_theme_token(tir, "color", &field.name, field.span, errors);
        }
        _ => errors.push(
            Diagnostic::new("invalid color value", value.span)
                .label("use `#rrggbb`, `color.<token>`, `transparent`, or `inherit`"),
        ),
    }
}

fn validate_font_value(tir: &TirProgram, value: &Expr, errors: &mut Vec<Diagnostic>) {
    match &value.kind {
        ExprKind::Var(v) if v == "inherit" => {}
        ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Var(ns) if ns == "font") =>
        {
            check_theme_token(tir, "font", &field.name, field.span, errors);
        }
        _ => errors.push(
            Diagnostic::new("invalid `font` value", value.span)
                .label("use `font.<token>` or `inherit`"),
        ),
    }
}

fn validate_border_value(tir: &TirProgram, name: &str, value: &Expr, errors: &mut Vec<Diagnostic>) {
    if matches!(&value.kind, ExprKind::Var(v) if v == "none") {
        return;
    }
    if let ExprKind::Tuple(items) = &value.kind
        && items.len() == 3
    {
        if !matches!(items[0].kind, ExprKind::Dim(_)) {
            errors.push(
                Diagnostic::new(format!("invalid `{name}` width"), items[0].span)
                    .label("first element must be a dimension such as `1px`"),
            );
        }
        if !matches!(
            &items[1].kind,
            ExprKind::Var(s) if matches!(s.as_str(), "solid" | "dashed" | "dotted")
        ) {
            errors.push(
                Diagnostic::new(format!("invalid `{name}` line style"), items[1].span)
                    .label("use `solid`, `dashed`, or `dotted`"),
            );
        }
        validate_color_value(tir, &items[2], true, errors);
        return;
    }
    errors.push(
        Diagnostic::new(format!("invalid `{name}` value"), value.span)
            .label("use `none` or `(<dim>, solid | dashed | dotted, <color>)`"),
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
