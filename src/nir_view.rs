//! Lowering of views to NIR templates.
//!
//! A view becomes a tree of template nodes: static markup, text and
//! attribute holes, regions, lists, child instances, and view-body bindings.
//! Every dynamic part is a fragment function whose parameters are the names
//! in scope where it appears; each gets a slot recording what it reads.
//! Region markers and text separators are decided here, so the
//! SSR printer and the client printers read the same structure.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ast::{self, AssignTarget, Block, CallArg, ExprKind as AK, StmtKind};
use crate::nir::*;
use crate::nir_lower::{Fragment, case_pattern, lower_fragment, nir_type, ty_of};
use crate::tir::{TableRef, TirProgram, Ty};
use crate::vir::{VirProgram, class_for, element_args_to_layered_css_decls};

/// The empty comment that ends a region or list and separates adjacent text.
pub const MARKER: &str = "<!---->";

/// Lowers every view to a template (in view name order) and every route's
/// `not_found` block to a template keyed by route index.
pub fn lower_views(
    tir: &TirProgram,
    vir: &VirProgram,
    prog: &NirProgram,
) -> (Vec<ViewTemplate>, HashMap<usize, ViewTemplate>) {
    let mut views = Vec::new();
    let mut not_found = HashMap::new();
    for item in &tir.ast.items {
        match &item.kind {
            ast::ItemKind::View(v) => {
                let v_idx = tir.view_by_name[&v.name.name];
                if views.iter().any(|t: &ViewTemplate| t.name == v.name.name) {
                    continue;
                }
                let params = tir.views[v_idx].params.clone();
                views.push(lower_template(
                    tir,
                    vir,
                    prog,
                    &v.name.name,
                    &params,
                    &v.body,
                ));
            }
            ast::ItemKind::Route(r) => {
                if let Some(nf) = &r.not_found {
                    let v_idx = tir.view_by_name[&r.view.name];
                    let r_idx = tir.route_by_view[&v_idx];
                    not_found
                        .entry(r_idx)
                        .or_insert_with(|| lower_template(tir, vir, prog, "", &[], nf));
                }
            }
            _ => {}
        }
    }
    views.sort_by(|a, b| a.name.cmp(&b.name));

    let sums = summarize(&views);
    for t in &mut views {
        finish_nodes(&mut t.nodes, &sums);
    }
    for t in not_found.values_mut() {
        finish_nodes(&mut t.nodes, &sums);
    }
    (views, not_found)
}

fn lower_template(
    tir: &TirProgram,
    vir: &VirProgram,
    prog: &NirProgram,
    name: &str,
    params: &[(String, Ty)],
    body: &Block,
) -> ViewTemplate {
    let mut vl = ViewLower {
        tir,
        vir,
        prog,
        scopes: vec![HashMap::new()],
        slots: Vec::new(),
    };
    for (n, t) in params {
        vl.bind(n, t.clone(), true);
    }
    let nodes = vl.block(&body.stmts);
    ViewTemplate {
        name: name.to_string(),
        params: params
            .iter()
            .map(|(n, t)| (n.clone(), nir_type(t)))
            .collect(),
        nodes,
        slots: vl.slots,
    }
}

struct ViewLower<'a> {
    tir: &'a TirProgram,
    vir: &'a VirProgram,
    prog: &'a NirProgram,
    /// Names in scope: type and whether the name is a view parameter.
    scopes: Vec<HashMap<String, (Ty, bool)>>,
    slots: Vec<Slot>,
}

impl ViewLower<'_> {
    fn bind(&mut self, name: &str, ty: Ty, param: bool) {
        self.scopes
            .last_mut()
            .unwrap()
            .insert(name.to_string(), (ty, param));
    }

    fn push(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop(&mut self) {
        self.scopes.pop();
    }

    /// The names in scope, innermost binding first, sorted by name.
    fn visible(&self) -> BTreeMap<String, (Ty, bool)> {
        let mut out = BTreeMap::new();
        for s in &self.scopes {
            for (n, v) in s {
                out.insert(n.clone(), v.clone());
            }
        }
        out
    }

    fn frag(&self, e: &ast::Expr) -> Function {
        let env: Vec<(String, Ty)> = self
            .visible()
            .into_iter()
            .map(|(n, (t, _))| (n, t))
            .collect();
        lower_fragment(self.tir, self.prog, &env, Fragment::Expr(e))
    }

    fn expr_ty(&self, e: &ast::Expr) -> Ty {
        self.tir
            .expr_types
            .get(&e.span)
            .cloned()
            .unwrap_or(Ty::Error)
    }

    /// Adds a slot reading what `fns` read.
    fn slot(&mut self, kind: SlotKind, fns: &[&Function]) -> SlotId {
        let params: BTreeSet<String> = self
            .visible()
            .into_iter()
            .filter(|(_, (_, p))| *p)
            .map(|(n, _)| n)
            .collect();
        let mut deps = DepSet::default();
        for f in fns {
            deps.function(self.tir, f, &params);
        }
        self.slots.push(Slot {
            kind,
            deps: deps.finish(),
        });
        self.slots.len() - 1
    }

    fn block(&mut self, stmts: &[ast::Stmt]) -> Vec<TNode> {
        let mut out = Vec::new();
        for s in stmts {
            self.stmt(s, &mut out);
        }
        out
    }

    fn scoped_block(&mut self, stmts: &[ast::Stmt]) -> Vec<TNode> {
        self.push();
        let nodes = self.block(stmts);
        self.pop();
        nodes
    }

    fn stmt(&mut self, s: &ast::Stmt, out: &mut Vec<TNode>) {
        match &s.kind {
            StmtKind::Assign {
                target: AssignTarget::Local(id),
                ty: ann,
                value,
                ..
            } if id.name != "_" => {
                let value_fn = self.frag(value);
                let ty = ann
                    .as_ref()
                    .map(|t| {
                        let mut errs = Vec::new();
                        crate::check::resolve_type(self.tir, t, &mut errs)
                    })
                    .filter(|t| !t.is_error())
                    .unwrap_or_else(|| self.expr_ty(value));
                let mutable = *self.tir.local_mutated.get(&id.span).unwrap_or(&false);
                let slot = self.slot(SlotKind::Local, &[&value_fn]);
                self.bind(&id.name, ty, false);
                out.push(TNode::Local {
                    slot,
                    name: id.name.clone(),
                    mutable,
                    value: value_fn,
                });
            }
            StmtKind::Element {
                name, args, body, ..
            } => self.element(&name.name, args, body.as_ref(), out),
            StmtKind::OnKey {
                key, mods, body, ..
            } => {
                if let Some(spec) = ast::parse_key_spec(key, mods.as_deref()) {
                    let handler = THandler {
                        event: "keydown",
                        expr: body.clone(),
                        env: self
                            .visible()
                            .into_iter()
                            .map(|(n, (t, _))| (n, t))
                            .collect(),
                    };
                    out.push(TNode::KeyBind(TKeyBind {
                        key: spec.key,
                        is_char: spec.is_char,
                        ctrl: spec.ctrl,
                        alt: spec.alt,
                        shift: spec.shift,
                        meta: spec.meta,
                        handler,
                    }));
                }
            }
            StmtKind::Each {
                collection,
                key,
                binding,
                body,
                ..
            } => {
                let list = self.frag(collection);
                let elem = match self.expr_ty(collection) {
                    Ty::List(inner) => *inner,
                    _ => Ty::Error,
                };
                self.push();
                let var = if binding.name == "_" {
                    None
                } else {
                    self.bind(&binding.name, elem.clone(), false);
                    Some(binding.name.clone())
                };
                let key = key.as_ref().map(|k| {
                    self.push();
                    self.bind(&k.param.name, elem.clone(), false);
                    let f = self.frag(&k.expr);
                    self.pop();
                    (k.param.name.clone(), f)
                });
                let body = self.block(&body.stmts);
                self.pop();
                let mut fns = vec![&list];
                if let Some((_, k)) = &key {
                    fns.push(k);
                }
                let slot = self.slot(SlotKind::List, &fns);
                out.push(TNode::List {
                    slot,
                    list: Box::new(TList::Each {
                        list,
                        var,
                        key,
                        body,
                    }),
                });
            }
            StmtKind::Expr(e) => self.expr_stmt(e, out),
            _ => {}
        }
    }

    fn expr_stmt(&mut self, e: &ast::Expr, out: &mut Vec<TNode>) {
        match &e.kind {
            AK::If {
                cond,
                then_block,
                else_block,
            } => {
                let cond = self.frag(cond);
                let then_nodes = self.scoped_block(&then_block.stmts);
                let else_nodes = else_block
                    .as_ref()
                    .map(|b| self.scoped_block(&b.stmts))
                    .unwrap_or_default();
                let slot = self.slot(SlotKind::Region, &[&cond]);
                out.push(TNode::Region {
                    slot,
                    region: Region::If {
                        cond,
                        negate: false,
                        then_nodes,
                        else_nodes,
                    },
                    marker: true,
                });
            }
            AK::IfLet {
                pattern,
                value,
                body,
            } => {
                let subject = self.frag(value);
                let sty = subject.ret.clone();
                let (pat, bindings) = case_pattern(self.tir, self.prog, pattern, &sty, true);
                self.push();
                for (n, t, _) in &bindings {
                    self.bind(n, ty_of(t), false);
                }
                let nodes = self.block(&body.stmts);
                self.pop();
                let slot = self.slot(SlotKind::Region, &[&subject]);
                out.push(TNode::Region {
                    slot,
                    region: Region::Case {
                        subject,
                        arms: vec![TArm {
                            pats: vec![pat],
                            bindings,
                            nodes,
                        }],
                        default: None,
                        exhaustive: false,
                    },
                    marker: true,
                });
            }
            AK::Case {
                subject,
                arms,
                else_block,
            } => {
                let subject = self.frag(subject);
                let sty = subject.ret.clone();
                let mut tarms = Vec::new();
                for arm in arms {
                    let bind = arm.patterns.len() == 1;
                    let mut pats = Vec::new();
                    let mut bindings = Vec::new();
                    for p in &arm.patterns {
                        let (pat, bs) = case_pattern(self.tir, self.prog, p, &sty, bind);
                        pats.push(pat);
                        bindings.extend(bs);
                    }
                    self.push();
                    for (n, t, _) in &bindings {
                        self.bind(n, ty_of(t), false);
                    }
                    let nodes = self.block(&arm.body.stmts);
                    self.pop();
                    tarms.push(TArm {
                        pats,
                        bindings,
                        nodes,
                    });
                }
                let default = else_block.as_ref().map(|b| self.scoped_block(&b.stmts));
                let slot = self.slot(SlotKind::Region, &[&subject]);
                let exhaustive = exhaustive(self.tir, &sty, &tarms);
                out.push(TNode::Region {
                    slot,
                    region: Region::Case {
                        subject,
                        arms: tarms,
                        default,
                        exhaustive,
                    },
                    marker: true,
                });
            }
            AK::TypeRef(vname) if self.tir.zero_arg_view_calls.contains_key(&e.span) => {
                let slot = self.slot(SlotKind::Child, &[]);
                out.push(TNode::Child {
                    slot,
                    view: vname.clone(),
                    args: Vec::new(),
                });
            }
            AK::Call { callee, args, .. } if matches!(&callee.kind, AK::TypeRef(v) if self.tir.view_by_name.contains_key(v)) =>
            {
                let AK::TypeRef(vname) = &callee.kind else {
                    unreachable!()
                };
                let v_idx = self.tir.view_by_name[vname];
                let params = self.tir.views[v_idx].params.clone();
                let mut slots: Vec<Option<Function>> = vec![None; params.len()];
                for (i, arg) in args.iter().enumerate() {
                    let f = self.frag(&arg.value);
                    if let Some(k) = &arg.name {
                        if let Some(pos) = params.iter().position(|(n, _)| n == &k.name) {
                            slots[pos] = Some(f);
                        }
                    } else if i < params.len() {
                        slots[i] = Some(f);
                    }
                }
                let fns: Vec<&Function> = slots.iter().flatten().collect();
                let slot = self.slot(SlotKind::Child, &fns);
                out.push(TNode::Child {
                    slot,
                    view: vname.clone(),
                    args: slots,
                });
            }
            _ => {
                let f = self.frag(e);
                out.push(self.text(f));
            }
        }
    }

    /// A text node: static when its value folds to a string.
    fn text(&mut self, f: Function) -> TNode {
        if let Some(s) = folded_str(&f) {
            return TNode::Static(escape_html(s));
        }
        let slot = self.slot(SlotKind::Text, &[&f]);
        TNode::Text { slot, value: f }
    }

    fn element(&mut self, el: &str, args: &[CallArg], body: Option<&Block>, out: &mut Vec<TNode>) {
        out.push(self.element_node(el, args, body));
    }

    fn element_node(&mut self, el: &str, args: &[CallArg], body: Option<&Block>) -> TNode {
        let tag = html_tag_for(el);
        let class = self.class(el, args);

        let mut attrs = Vec::new();
        if el == "Button" {
            let submit = matches!(
                find_named_arg(args, "submit"),
                Some(ast::Expr {
                    kind: AK::Bool(true),
                    ..
                })
            );
            attrs.push(TAttr::Static(
                "type",
                if submit { "submit" } else { "button" }.into(),
            ));
        }
        if el == "Input" {
            attrs.push(TAttr::Static("type", input_kind_type(args).into()));
        }
        if el == "Img" {
            if let Some(src) = find_named_arg(args, "src") {
                let f = self.frag(src);
                if let Some(s) = folded_str(&f) {
                    if crate::safe_url::safe_url(s, crate::safe_url::UrlKind::Image) {
                        attrs.push(TAttr::Static("src", s.to_string()));
                    }
                } else {
                    let slot = self.slot(SlotKind::Attr("src"), &[&f]);
                    attrs.push(TAttr::SafeImgSrc { slot, value: f });
                }
            }
            if let Some(alt) = find_named_arg(args, "alt") {
                attrs.push(self.attr("alt", SlotKind::Attr("alt"), alt));
            }
            if let Some(loading) = img_loading_attr(args) {
                attrs.push(TAttr::Static("loading", loading.into()));
            }
        }
        let mut link_kind = None;
        let mut link_new_tab = false;
        if el == "Link" {
            link_new_tab = matches!(
                find_named_arg(args, "new_tab"),
                Some(ast::Expr {
                    kind: AK::Bool(true),
                    ..
                })
            );
            if let Some(to) = find_named_arg(args, "to") {
                link_kind = Some(if link_new_tab {
                    LinkKind::InternalNewTab
                } else {
                    LinkKind::Internal
                });
                attrs.push(self.attr("href", SlotKind::Attr("href"), to));
                if link_new_tab {
                    attrs.push(TAttr::Static("target", "_blank".into()));
                }
            } else if let Some(href) = find_named_arg(args, "href") {
                link_kind = Some(LinkKind::External);
                let f = self.frag(href);
                if let Some(s) = folded_str(&f) {
                    if crate::safe_url::safe_url(s, crate::safe_url::UrlKind::Link) {
                        attrs.push(TAttr::Static("href", s.to_string()));
                        if link_new_tab {
                            attrs.push(TAttr::Static("target", "_blank".into()));
                        }
                        attrs.push(TAttr::Static("rel", "noopener noreferrer".into()));
                    }
                } else {
                    let slot = self.slot(SlotKind::Attr("href"), &[&f]);
                    attrs.push(TAttr::SafeLinkHref {
                        slot,
                        value: f,
                        new_tab: link_new_tab,
                    });
                }
            }
        }
        if let Some(l) = find_named_arg(args, "aria_label") {
            attrs.push(self.attr("aria-label", SlotKind::Attr("aria-label"), l));
        }
        if let Some(p) = find_named_arg(args, "placeholder") {
            attrs.push(self.attr("placeholder", SlotKind::Attr("placeholder"), p));
        }
        if el == "SelectOption"
            && let Some(v) = find_named_arg(args, "value")
        {
            attrs.push(self.attr("value", SlotKind::Attr("value"), v));
        }
        if let Some(d) = find_named_arg(args, "disabled") {
            let cond = self.frag(d);
            let slot = self.slot(SlotKind::Disabled, &[&cond]);
            attrs.push(TAttr::Disabled { slot, cond });
        }
        if el == "Input"
            && let Some(v) = find_named_arg(args, "value")
        {
            attrs.push(self.attr("value", SlotKind::Value, v));
        }
        let select_value = if el == "Select" {
            find_named_arg(args, "value").map(|v| {
                let f = self.frag(v);
                let slot = self.slot(SlotKind::Value, &[&f]);
                (slot, f)
            })
        } else {
            None
        };

        let mut events = Vec::new();
        let mut handlers = Vec::new();
        for (prop, ev) in [
            ("on_click", "click"),
            ("on_focus", "focus"),
            ("on_submit", "submit"),
            ("on_input", "input"),
            ("on_change", "change"),
        ] {
            if let Some(h) = find_named_arg(args, prop) {
                if el == "Link"
                    && ev == "click"
                    && link_kind == Some(LinkKind::External)
                    && !link_new_tab
                {
                    continue;
                }
                if !events.contains(&ev) {
                    events.push(ev);
                }
                handlers.push(THandler {
                    event: ev,
                    expr: h.clone(),
                    env: self
                        .visible()
                        .into_iter()
                        .map(|(n, (t, _))| (n, t))
                        .collect(),
                });
            }
        }
        if link_kind == Some(LinkKind::Internal) && !events.contains(&"click") {
            events.push("click");
        }
        let dialog_close = if el == "Dialog" {
            find_named_arg(args, "on_close").map(|h| THandler {
                event: "close",
                expr: h.clone(),
                env: self
                    .visible()
                    .into_iter()
                    .map(|(n, (t, _))| (n, t))
                    .collect(),
            })
        } else {
            None
        };

        let content = if is_void_tag(tag) {
            TContent::Void
        } else if tag == "textarea" {
            let value = find_named_arg(args, "value").map(|e| self.frag(e));
            let fns: Vec<&Function> = value.iter().collect();
            let slot = self.slot(SlotKind::Value, &fns);
            TContent::TextArea { slot, value }
        } else if let Some(t) = find_positional_text_arg(el, args) {
            let f = self.frag(t);
            TContent::Children(vec![self.text(f)])
        } else if let Some(b) = body {
            TContent::Children(self.scoped_block(&b.stmts))
        } else {
            TContent::Children(Vec::new())
        };

        TNode::Element(Box::new(TElement {
            tag,
            class,
            attrs,
            events,
            handlers,
            link_kind,
            select_value,
            dialog_close,
            content,
        }))
    }

    fn attr(&mut self, name: &'static str, kind: SlotKind, e: &ast::Expr) -> TAttr {
        let f = self.frag(e);
        if let Some(s) = folded_str(&f) {
            return TAttr::Static(name, s.to_string());
        }
        let slot = self.slot(kind, &[&f]);
        TAttr::Dynamic {
            slot,
            name,
            value: f,
        }
    }

    fn class(&mut self, el: &str, args: &[CallArg]) -> TClass {
        let mut statics: Vec<String> = Vec::new();
        for (layer, decl) in element_args_to_layered_css_decls(el, args) {
            if let Some(c) = class_for(self.vir, layer, "", &decl) {
                statics.push(c.to_string());
            }
        }
        let prefix = statics.join(" ");
        let style = find_named_arg(args, "style").and_then(|e| match &e.kind {
            AK::TypeRef(name) => Some((name.clone(), Vec::new())),
            AK::Call {
                callee,
                args: sargs,
                ..
            } => match &callee.kind {
                AK::TypeRef(name) => Some((name.clone(), sargs.clone())),
                _ => None,
            },
            _ => None,
        });
        let Some((sname, sargs)) = style else {
            return if prefix.is_empty() {
                TClass::None
            } else {
                TClass::Static(prefix)
            };
        };
        let s_idx = self.prog.style_by_name[&sname];
        if let StyleClasses::Fixed(c) = &self.prog.styles[s_idx].classes {
            let joined = join_classes(&prefix, c);
            return if joined.is_empty() {
                TClass::None
            } else {
                TClass::Static(joined)
            };
        }
        let st = self.tir.styles.style_by_name[&sname];
        let params = self.tir.styles.styles[st].params.clone();
        let mut ordered: Vec<Option<Function>> = vec![None; params.len()];
        for (i, a) in sargs.iter().enumerate() {
            let f = self.frag(&a.value);
            if let Some(k) = &a.name {
                if let Some(pos) = params.iter().position(|(n, _)| n == &k.name) {
                    ordered[pos] = Some(f);
                }
            } else if i < params.len() {
                ordered[i] = Some(f);
            }
        }
        let args: Vec<Function> = ordered.into_iter().flatten().collect();
        let fns: Vec<&Function> = args.iter().collect();
        let slot = self.slot(SlotKind::Class, &fns);
        TClass::Style {
            slot,
            prefix,
            style: s_idx,
            args,
        }
    }
}

/// Two class strings joined by a space, either possibly empty.
pub fn join_classes(a: &str, b: &str) -> String {
    match (a.is_empty(), b.is_empty()) {
        (true, _) => b.to_string(),
        (_, true) => a.to_string(),
        _ => format!("{a} {b}"),
    }
}

/// The string a fragment folds to, when it is a string literal.
pub fn folded_str(f: &Function) -> Option<&str> {
    match f.body.as_slice() {
        [Stmt::Return(Some(e))] => match e.as_lit() {
            Some(Value::Str(s)) => Some(s),
            _ => None,
        },
        _ => None,
    }
}

/// HTML text and attribute escaping of `&<>"'`.
pub fn escape_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
    out
}

/// A `textarea` value as markup: escaped, every CR as `&#13;`, and one extra
/// line feed first when the value starts with one, so the HTML parser yields
/// exactly the value.
pub fn escape_textarea(s: &str) -> String {
    let mut out = String::new();
    if s.starts_with('\n') {
        out.push('\n');
    }
    out.push_str(&escape_html(s).replace('\r', "&#13;"));
    out
}

/// `f` as server rendering evaluates it: client tags are empty and no action
/// is pending, so those reads are `false`, and the result is folded again.
pub fn ssr_specialize(tir: &TirProgram, prog: &NirProgram, f: &Function) -> Function {
    fn expr(tir: &TirProgram, e: &mut Expr) -> bool {
        let fixed = match &e.kind {
            ExprKind::Effect(Effect::ActionPending(_), _) => true,
            ExprKind::Effect(Effect::TagHas(t), _) => {
                tir.tags[*t].tier == crate::ast::TagTier::Client
            }
            _ => false,
        };
        if fixed {
            *e = Expr::lit(Type::Bool, Value::Bool(false));
            return true;
        }
        let mut changed = false;
        match &mut e.kind {
            ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::ConstRef(_) => {}
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                changed |= expr(tir, a);
                changed |= expr(tir, b);
            }
            ExprKind::Cond(c, a, b) => {
                changed |= expr(tir, c);
                changed |= expr(tir, a);
                changed |= expr(tir, b);
            }
            ExprKind::Op(_, args) | ExprKind::Call(_, args) | ExprKind::Effect(_, args) => {
                for a in args {
                    changed |= expr(tir, a);
                }
            }
        }
        changed
    }
    fn stmts(tir: &TirProgram, ss: &mut [Stmt]) -> bool {
        let mut changed = false;
        for s in ss {
            changed |= match s {
                Stmt::Decl(_) | Stmt::Break | Stmt::Next | Stmt::Trap(_) | Stmt::Return(None) => {
                    false
                }
                Stmt::Let(_, e)
                | Stmt::Assign(_, e)
                | Stmt::Expr(e)
                | Stmt::Return(Some(e))
                | Stmt::ReturnCommit(e) => expr(tir, e),
                Stmt::If(c, t, e) => expr(tir, c) | stmts(tir, t) | stmts(tir, e),
                Stmt::Switch { arms, default, .. } => {
                    let mut c = false;
                    for a in arms {
                        c |= stmts(tir, &mut a.body);
                    }
                    if let Some(d) = default {
                        c |= stmts(tir, d);
                    }
                    c
                }
                Stmt::For { list, body, .. } => expr(tir, list) | stmts(tir, body),
                Stmt::While(c, b, _) => expr(tir, c) | stmts(tir, b),
                Stmt::ListPush { value, .. } => expr(tir, value),
                Stmt::MapSet { key, value, .. } => expr(tir, key) | expr(tir, value),
                Stmt::MapRemove { key, .. } => expr(tir, key),
            };
        }
        changed
    }
    let mut g = f.clone();
    if stmts(tir, &mut g.body) {
        crate::nir_interp::fold_function(tir, prog, &mut g);
    }
    g
}

// ---- dependency sets ----

/// What `fns` read, with every parameter counted as a view-body name.
pub fn fragment_deps(tir: &TirProgram, fns: &[&Function]) -> Vec<Dep> {
    let mut deps = DepSet::default();
    for f in fns {
        deps.function(tir, f, &BTreeSet::new());
    }
    deps.finish()
}

#[derive(Default)]
struct DepSet {
    deps: BTreeMap<DepSource, (BTreeSet<String>, bool)>,
}

impl DepSet {
    fn add(&mut self, src: DepSource, col: Option<String>) {
        let e = self.deps.entry(src).or_default();
        match col {
            Some(c) => {
                e.0.insert(c);
            }
            None => e.1 = true,
        }
    }

    fn finish(self) -> Vec<Dep> {
        self.deps
            .into_iter()
            .map(|(source, (cols, whole))| Dep {
                source,
                cols: cols.into_iter().collect(),
                whole,
            })
            .collect()
    }

    /// Records what `f` reads; its parameters named in `params` are view
    /// parameters, the others view-body names.
    fn function(&mut self, tir: &TirProgram, f: &Function, params: &BTreeSet<String>) {
        let mut srcs: HashMap<LocalId, DepSource> = HashMap::new();
        for &p in &f.params {
            let n = &f.locals[p].name;
            let src = if params.contains(n) {
                DepSource::Param(n.clone())
            } else {
                DepSource::Local(n.clone())
            };
            srcs.insert(p, src);
        }
        let mut w = DepWalk {
            tir,
            srcs: &srcs,
            set: self,
        };
        w.stmts(&f.body);
    }
}

struct DepWalk<'a> {
    tir: &'a TirProgram,
    srcs: &'a HashMap<LocalId, DepSource>,
    set: &'a mut DepSet,
}

impl DepWalk<'_> {
    fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::Decl(_) | Stmt::Break | Stmt::Next | Stmt::Trap(_) | Stmt::Return(None) => {}
                Stmt::Let(_, e)
                | Stmt::Assign(_, e)
                | Stmt::Expr(e)
                | Stmt::Return(Some(e))
                | Stmt::ReturnCommit(e) => self.expr(e),
                Stmt::If(c, t, e) => {
                    self.expr(c);
                    self.stmts(t);
                    self.stmts(e);
                }
                Stmt::Switch {
                    subject,
                    arms,
                    default,
                } => {
                    self.local(*subject, None);
                    for a in arms {
                        self.stmts(&a.body);
                    }
                    if let Some(d) = default {
                        self.stmts(d);
                    }
                }
                Stmt::For { list, body, .. } => {
                    self.expr(list);
                    self.stmts(body);
                }
                Stmt::While(c, b, _) => {
                    self.expr(c);
                    self.stmts(b);
                }
                Stmt::ListPush { value, .. } => self.expr(value),
                Stmt::MapSet { key, value, .. } => {
                    self.expr(key);
                    self.expr(value);
                }
                Stmt::MapRemove { key, .. } => self.expr(key),
            }
        }
    }

    fn local(&mut self, l: LocalId, col: Option<String>) {
        if let Some(src) = self.srcs.get(&l) {
            self.set.add(src.clone(), col);
        }
    }

    /// A column of the row `e` when `e` is a parameter; otherwise walks `e`.
    fn column(&mut self, e: &Expr, col: String) {
        match &e.kind {
            ExprKind::Local(l) if self.srcs.contains_key(l) => self.local(*l, Some(col)),
            _ => self.expr(e),
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Lit(_) | ExprKind::ConstRef(_) => {}
            ExprKind::Local(l) => self.local(*l, None),
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Cond(c, a, b) => {
                self.expr(c);
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Call(_, args) => args.iter().for_each(|a| self.expr(a)),
            ExprKind::Op(op, args) => match (op, args.as_slice()) {
                (Op::RowField(c) | Op::RowStamped(c), [r]) => self.column(r, c.clone()),
                (Op::RowId, [r]) => self.column(r, "id".into()),
                (Op::RowScope, [r]) => self.column(r, "_scope".into()),
                _ => args.iter().for_each(|a| self.expr(a)),
            },
            ExprKind::Effect(eff, args) => {
                match eff {
                    Effect::StoreGetRow { table, .. } => {
                        self.set.add(DepSource::Table(*table), None)
                    }
                    Effect::CompGet(c) => {
                        self.set
                            .add(DepSource::Table(TableRef::Component(*c)), None);
                        if let Some(r) = args.first() {
                            let name = format!("__comp_{}", self.tir.components[*c].name);
                            self.column(r, name);
                        }
                        return;
                    }
                    Effect::TagHas(t) => {
                        let tag = &self.tir.tags[*t];
                        if tag.tier == crate::ast::TagTier::Client {
                            self.set.add(DepSource::ClientTag(*t), None);
                            if let Some(r) = args.first() {
                                self.column(r, "id".into());
                            }
                        } else if let Some(r) = args.first() {
                            self.column(r, format!("has_{}", tag.name));
                        }
                        return;
                    }
                    Effect::ViewerCurrent => self.set.add(DepSource::Viewer, None),
                    Effect::DeriveCall(d) => self.set.add(DepSource::Derive(*d), None),
                    Effect::QueryCall(q) => self.set.add(DepSource::Query(*q), None),
                    Effect::ResourceRead { resource, field } => self
                        .set
                        .add(DepSource::Resource(*resource), Some(field.clone())),
                    Effect::ActionPending(a) => self.set.add(DepSource::ActionPending(*a), None),
                    Effect::RelQuery { span, env } => {
                        if let Some(rq) = self.tir.relational_queries.get(span) {
                            use crate::tir::{RelSourceKind, RelStage};
                            let src = match &rq.source.kind {
                                RelSourceKind::Entity(i) => DepSource::Table(TableRef::Entity(*i)),
                                RelSourceKind::Scope(i) => DepSource::Table(TableRef::Scope(*i)),
                                RelSourceKind::Derive { idx, .. } => DepSource::Derive(*idx),
                            };
                            self.set.add(src, None);
                            for st in &rq.stages {
                                if let RelStage::Join { target, .. } = st {
                                    self.set.add(DepSource::Table(*target), None);
                                }
                            }
                        }
                        for l in env {
                            self.local(*l, None);
                        }
                    }
                    _ => {}
                }
                args.iter().for_each(|a| self.expr(a));
            }
        }
    }
}

// ---- markers and separators ----

/// What a view renders at its edges: whether it may start or end with text,
/// and whether it always renders exactly one element.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Summary {
    start: bool,
    end: bool,
    one: bool,
}

fn summarize(views: &[ViewTemplate]) -> HashMap<String, Summary> {
    let mut sums: HashMap<String, Summary> = views
        .iter()
        .map(|v| (v.name.clone(), Summary::default()))
        .collect();
    for _ in 0..=views.len() {
        let mut changed = false;
        for v in views {
            let s = Summary {
                start: list_start(&v.nodes, &sums),
                end: list_end(&v.nodes, &sums),
                one: list_one(&v.nodes, &sums),
            };
            if sums.get(&v.name) != Some(&s) {
                sums.insert(v.name.clone(), s);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    sums
}

fn is_text_static(s: &str) -> bool {
    !s.is_empty() && !s.starts_with("<!--")
}

fn rendering(nodes: &[TNode]) -> impl DoubleEndedIterator<Item = &TNode> {
    nodes
        .iter()
        .filter(|n| !matches!(n, TNode::Local { .. } | TNode::KeyBind(_)))
}

fn list_start(nodes: &[TNode], sums: &HashMap<String, Summary>) -> bool {
    rendering(nodes).next().is_some_and(|n| node_start(n, sums))
}

fn list_end(nodes: &[TNode], sums: &HashMap<String, Summary>) -> bool {
    rendering(nodes)
        .next_back()
        .is_some_and(|n| node_end(n, sums))
}

fn list_one(nodes: &[TNode], sums: &HashMap<String, Summary>) -> bool {
    let mut it = rendering(nodes);
    match (it.next(), it.next()) {
        (Some(n), None) => node_one(n, sums),
        _ => false,
    }
}

fn node_start(n: &TNode, sums: &HashMap<String, Summary>) -> bool {
    match n {
        TNode::Static(s) => is_text_static(s),
        TNode::Text { .. } => true,
        TNode::Local { .. } | TNode::KeyBind(_) | TNode::Element(_) => false,
        TNode::Region { region, .. } => region_lists(region).iter().any(|l| list_start(l, sums)),
        TNode::List { list, .. } => list_start(list_body(list), sums),
        TNode::Child { view, .. } => sums.get(view).is_some_and(|s| s.start),
    }
}

fn node_end(n: &TNode, sums: &HashMap<String, Summary>) -> bool {
    match n {
        TNode::Static(s) => is_text_static(s),
        TNode::Text { .. } => true,
        TNode::Child { view, .. } => sums.get(view).is_some_and(|s| s.end),
        _ => false,
    }
}

fn node_one(n: &TNode, sums: &HashMap<String, Summary>) -> bool {
    match n {
        TNode::Element(_) => true,
        TNode::Child { view, .. } => sums.get(view).is_some_and(|s| s.one),
        TNode::Region { region, .. } => region_one(region, sums),
        _ => false,
    }
}

/// Whether a region always renders exactly one element.
fn region_one(r: &Region, sums: &HashMap<String, Summary>) -> bool {
    match r {
        Region::If {
            then_nodes,
            else_nodes,
            ..
        } => list_one(then_nodes, sums) && list_one(else_nodes, sums),
        Region::Case {
            arms,
            default,
            exhaustive,
            ..
        } => {
            arms.iter().all(|a| list_one(&a.nodes, sums))
                && match default {
                    Some(d) => list_one(d, sums),
                    None => *exhaustive,
                }
        }
    }
}

/// Whether the arms' patterns cover every value of `ty`.
fn exhaustive(tir: &TirProgram, ty: &Type, arms: &[TArm]) -> bool {
    let pats: Vec<&Pat> = arms.iter().flat_map(|a| a.pats.iter()).collect();
    let has = |p: &Pat| pats.contains(&p);
    if has(&Pat::Wildcard) {
        return true;
    }
    match ty {
        Type::Option(_) => has(&Pat::Some) && has(&Pat::None),
        Type::Result(_, _) => has(&Pat::Ok) && has(&Pat::Err),
        Type::Stamped(_) => has(&Pat::Pending) && has(&Pat::Confirmed),
        Type::Bool => has(&Pat::Bool(true)) && has(&Pat::Bool(false)),
        Type::Enum(e) => (0..tir.enums[*e].variants.len()).all(|v| has(&Pat::Variant(v))),
        _ => false,
    }
}

fn region_lists(r: &Region) -> Vec<&Vec<TNode>> {
    match r {
        Region::If {
            then_nodes,
            else_nodes,
            ..
        } => vec![then_nodes, else_nodes],
        Region::Case { arms, default, .. } => {
            let mut v: Vec<&Vec<TNode>> = arms.iter().map(|a| &a.nodes).collect();
            if let Some(d) = default {
                v.push(d);
            } else {
                v.push(&EMPTY);
            }
            v
        }
    }
}

static EMPTY: Vec<TNode> = Vec::new();

fn list_body(l: &TList) -> &Vec<TNode> {
    match l {
        TList::Each { body, .. } | TList::Every { body, .. } => body,
    }
}

/// Sets region markers, merges adjacent static text, and separates adjacent
/// text with an empty comment, recursively.
fn finish_nodes(nodes: &mut Vec<TNode>, sums: &HashMap<String, Summary>) {
    for n in nodes.iter_mut() {
        match n {
            TNode::Element(el) => {
                if let TContent::Children(c) = &mut el.content {
                    finish_nodes(c, sums);
                }
            }
            TNode::Region { region, marker, .. } => {
                *marker = !region_one(region, sums);
                match region {
                    Region::If {
                        then_nodes,
                        else_nodes,
                        ..
                    } => {
                        finish_nodes(then_nodes, sums);
                        finish_nodes(else_nodes, sums);
                    }
                    Region::Case { arms, default, .. } => {
                        for a in arms {
                            finish_nodes(&mut a.nodes, sums);
                        }
                        if let Some(d) = default {
                            finish_nodes(d, sums);
                        }
                    }
                }
            }
            TNode::List { list, .. } => {
                let body = match list.as_mut() {
                    TList::Each { body, .. } | TList::Every { body, .. } => body,
                };
                finish_nodes(body, sums);
                if list_start(body, sums) && list_end(body, sums) {
                    body.push(TNode::Static(MARKER.into()));
                }
            }
            _ => {}
        }
    }
    let old = std::mem::take(nodes);
    let mut prev_end = false;
    for n in old {
        if matches!(n, TNode::Local { .. } | TNode::KeyBind(_)) {
            nodes.push(n);
            continue;
        }
        if let TNode::Static(s) = &n
            && is_text_static(s)
            && let Some(TNode::Static(p)) = nodes.last_mut()
            && is_text_static(p)
        {
            p.push_str(s);
            continue;
        }
        if prev_end && node_start(&n, sums) {
            nodes.push(TNode::Static(MARKER.into()));
        }
        prev_end = node_end(&n, sums);
        nodes.push(n);
    }
}

// ---- element helpers shared with the client emitter ----

pub fn is_void_tag(tag: &str) -> bool {
    matches!(tag, "input" | "img")
}

pub fn html_tag_for(el: &str) -> &'static str {
    match el {
        "Column" | "Row" | "Wrap" | "Grid" | "Box" | "Spacer" => "div",
        "Link" => "a",
        "Main" => "main",
        "Header" => "header",
        "Nav" => "nav",
        "Aside" => "aside",
        "Section" => "section",
        "Article" => "article",
        "Footer" => "footer",
        "H1" => "h1",
        "H2" => "h2",
        "H3" => "h3",
        "H4" => "h4",
        "H5" => "h5",
        "H6" => "h6",
        "P" => "p",
        "Span" => "span",
        "Button" => "button",
        "Input" => "input",
        "TextArea" => "textarea",
        "Select" => "select",
        "SelectOption" => "option",
        "Dialog" => "dialog",
        "Form" => "form",
        "Label" => "label",
        "Img" => "img",
        "Table" => "table",
        "Thead" => "thead",
        "Tbody" => "tbody",
        "Tr" => "tr",
        "Th" => "th",
        "Td" => "td",
        "Ul" => "ul",
        "Ol" => "ol",
        "Li" => "li",
        "Pre" => "pre",
        "Kbd" => "kbd",
        "Strong" => "strong",
        "Code" => "code",
        _ => "div",
    }
}

pub fn find_named_arg<'a>(args: &'a [CallArg], name: &str) -> Option<&'a ast::Expr> {
    args.iter()
        .find(|a| a.name.as_ref().is_some_and(|k| k.name == name))
        .map(|a| &a.value)
}

pub fn find_positional_text_arg<'a>(el: &str, args: &'a [CallArg]) -> Option<&'a ast::Expr> {
    if !matches!(
        el,
        "H1" | "H2"
            | "H3"
            | "H4"
            | "H5"
            | "H6"
            | "P"
            | "Span"
            | "Button"
            | "Link"
            | "SelectOption"
            | "Th"
            | "Td"
            | "Li"
            | "Pre"
            | "Kbd"
            | "Strong"
            | "Code"
    ) {
        return None;
    }
    args.iter()
        .find(|a| {
            a.name.is_none()
                && !matches!(
                    &a.value.kind,
                    AK::EnumVariant { enum_name, .. } if enum_name.name == "Layout"
                )
        })
        .map(|a| &a.value)
}

pub fn input_kind_type(args: &[CallArg]) -> &'static str {
    match find_named_arg(args, "kind") {
        Some(ast::Expr {
            kind: AK::EnumVariant {
                enum_name, variant, ..
            },
            ..
        }) if enum_name.name == "InputKind" => match variant.name.as_str() {
            "Email" => "email",
            "Password" => "password",
            _ => "text",
        },
        _ => "text",
    }
}

pub fn img_loading_attr(args: &[CallArg]) -> Option<&'static str> {
    match find_named_arg(args, "loading") {
        Some(ast::Expr {
            kind: AK::EnumVariant {
                enum_name, variant, ..
            },
            ..
        }) if enum_name.name == "ImgLoading" => match variant.name.as_str() {
            "Lazy" => Some("lazy"),
            "Eager" => Some("eager"),
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::FileId;

    const SRC: &str = r##"client resource Ui {
  name: String = "x"
  open: Bool = true
}

route "/" to Home {
  when Route::Loading {
    P("Loading")
  }
  when Route::NotFound {
    P("Missing")
  }
}

view Home {
  Main {
    Span {
      "Name: "
      Ui.name
      Ui.name
    }
    if Ui.open {
      P("open")
    } else {
      P("closed")
    }
    if Ui.open {
      P("shown")
    }
    [1, 2].each(key: { k => k }) { n =>
      P("#{n} of 2")
    }
  }
}
"##;

    fn home() -> ViewTemplate {
        let prog = crate::parser::parse(FileId(0), SRC).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|e| panic!("{e:?}"));
        nir.views
            .into_iter()
            .find(|v| v.name == "Home")
            .expect("Home")
    }

    fn children(n: &TNode) -> &Vec<TNode> {
        match n {
            TNode::Element(el) => match &el.content {
                TContent::Children(c) => c,
                _ => panic!("no children"),
            },
            _ => panic!("not an element"),
        }
    }

    #[test]
    fn separates_adjacent_text_and_marks_regions() {
        let t = home();
        let main = children(&t.nodes[0]);
        let span = children(&main[0]);
        let shape: Vec<String> = span
            .iter()
            .map(|n| match n {
                TNode::Static(s) => s.clone(),
                TNode::Text { .. } => "<hole>".into(),
                _ => "?".into(),
            })
            .collect();
        assert_eq!(shape, ["Name: ", MARKER, "<hole>", MARKER, "<hole>"]);

        let markers: Vec<bool> = main
            .iter()
            .filter_map(|n| match n {
                TNode::Region { marker, .. } => Some(*marker),
                _ => None,
            })
            .collect();
        // `if`/`else` with one element per branch has no marker; one-branch `if` has one.
        assert_eq!(markers, [false, true]);

        let list = main.iter().find_map(|n| match n {
            TNode::List { list, .. } => Some(list),
            _ => None,
        });
        let TList::Each { body, .. } = list.expect("list").as_ref() else {
            panic!("each");
        };
        // The interpolation is one text slot.
        assert_eq!(children(&body[0]).len(), 1);
        assert!(matches!(children(&body[0])[0], TNode::Text { .. }));
    }

    #[test]
    fn slots_record_their_dependencies() {
        let t = home();
        let main = children(&t.nodes[0]);
        let span = children(&main[0]);
        let TNode::Text { slot, .. } = &span[2] else {
            panic!("hole");
        };
        assert_eq!(t.slots[*slot].kind, SlotKind::Text);
        assert_eq!(
            t.slots[*slot].deps,
            [Dep {
                source: DepSource::Resource(0),
                cols: vec!["name".into()],
                whole: false,
            }]
        );
        let TNode::Region { slot, .. } = &main[1] else {
            panic!("region");
        };
        assert_eq!(t.slots[*slot].kind, SlotKind::Region);
        assert_eq!(t.slots[*slot].deps[0].cols, ["open"]);
    }

    #[test]
    fn textarea_markup_keeps_leading_line_feed_and_cr() {
        assert_eq!(escape_textarea("\nA&B"), "\n\nA&amp;B");
        assert_eq!(escape_textarea("a\r\nb"), "a&#13;\nb");
        assert_eq!(escape_textarea("plain"), "plain");
    }

    #[test]
    fn lowers_if_let_layered_classes_aria_label_and_optional_route_blocks() {
        const V09_SRC: &str = r##"client resource Ui {
  note: Option<String> = None
  label_text: String = "Query"
}

route "/" to Home {}

view Home {
  Column(gap: 8px, pad: 4px) {
    if Some(msg) = Ui.note {
      P(msg)
    }
    Input(aria_label: "Static", value: Ui.label_text, on_input: { v => Ui.label_text <- v })
    Input(aria_label: Ui.label_text, value: Ui.label_text, on_input: { v => Ui.label_text <- v })
  }
}
"##;
        let prog = crate::parser::parse(FileId(0), V09_SRC).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|e| panic!("{e:?}"));
        assert!(nir.not_found.is_empty());

        let home = nir
            .views
            .into_iter()
            .find(|v| v.name == "Home")
            .expect("Home");
        let TNode::Element(col) = &home.nodes[0] else {
            panic!("expected Column element");
        };
        let expected_layout = class_for(
            &vir,
            crate::vir::CssLayer::Layout,
            "",
            "display:flex;flex-direction:column",
        )
        .expect("layout class");
        let expected_gap =
            class_for(&vir, crate::vir::CssLayer::Inline, "", "gap:8px").expect("gap class");
        let expected_pad =
            class_for(&vir, crate::vir::CssLayer::Inline, "", "padding:4px").expect("pad class");
        let TClass::Static(cls) = &col.class else {
            panic!("expected static class on Column");
        };
        assert_eq!(
            cls,
            &format!("{expected_layout} {expected_gap} {expected_pad}")
        );

        let TContent::Children(kids) = &col.content else {
            panic!("expected children");
        };
        let TNode::Region {
            region:
                Region::Case {
                    arms,
                    default,
                    exhaustive,
                    ..
                },
            marker,
            ..
        } = &kids[0]
        else {
            panic!("expected Region::Case for if-let");
        };
        assert!(*marker);
        assert!(default.is_none());
        assert!(!*exhaustive);
        assert_eq!(arms.len(), 1);
        assert_eq!(arms[0].pats, vec![Pat::Some]);
        assert_eq!(arms[0].bindings.len(), 1);
        assert_eq!(arms[0].bindings[0].0, "msg");

        let TNode::Element(inp1) = &kids[1] else {
            panic!("expected first Input");
        };
        assert!(inp1.attrs.iter().any(|a| matches!(
            a,
            TAttr::Static("aria-label", v) if v == "Static"
        )));

        let TNode::Element(inp2) = &kids[2] else {
            panic!("expected second Input");
        };
        assert!(inp2.attrs.iter().any(|a| matches!(
            a,
            TAttr::Dynamic {
                name: "aria-label",
                ..
            }
        )));
    }

    #[test]
    fn lowers_link_variants_and_preserves_on_click() {
        const LINK_SRC: &str = r##"BAD_URL = "javascript:alert(1)"

client resource Ui {
  url: String = "https://example.com"
  clicks: Int = 0
}

route "/" to Home {}

view Home {
  Main {
    Link("Internal", to: Routes::Home, on_click: { Ui.clicks <- Ui.clicks + 1 })
    Link("InternalTab", to: Routes::Home, new_tab: true)
    Link("ExtStatic", href: "https://example.com")
    Link("ExtDynamic", href: Ui.url, new_tab: true, on_click: { Ui.clicks <- Ui.clicks + 1 })
    Link("ExtBadConst", href: BAD_URL)
  }
}
"##;
        let prog = crate::parser::parse(FileId(0), LINK_SRC).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|e| panic!("{e:?}"));
        let home = nir
            .views
            .into_iter()
            .find(|v| v.name == "Home")
            .expect("Home");
        let links = children(&home.nodes[0]);
        assert_eq!(links.len(), 5);

        let TNode::Element(l0) = &links[0] else {
            panic!("link 0");
        };
        assert_eq!(l0.link_kind, Some(LinkKind::Internal));
        assert_eq!(l0.events, vec!["click"]);
        assert_eq!(l0.handlers.len(), 1);
        assert_eq!(l0.handlers[0].event, "click");

        let TNode::Element(l1) = &links[1] else {
            panic!("link 1");
        };
        assert_eq!(l1.link_kind, Some(LinkKind::InternalNewTab));
        assert!(l1.events.is_empty());
        assert!(l1.handlers.is_empty());
        assert!(matches!(
            l1.attrs.as_slice(),
            [
                TAttr::Static("href", h),
                TAttr::Static("target", t)
            ] if h == "/" && t == "_blank"
        ));

        let TNode::Element(l2) = &links[2] else {
            panic!("link 2");
        };
        assert_eq!(l2.link_kind, Some(LinkKind::External));
        assert!(l2.events.is_empty());
        assert!(matches!(
            l2.attrs.as_slice(),
            [
                TAttr::Static("href", h),
                TAttr::Static("rel", r)
            ] if h == "https://example.com" && r == "noopener noreferrer"
        ));

        let TNode::Element(l3) = &links[3] else {
            panic!("link 3");
        };
        assert_eq!(l3.link_kind, Some(LinkKind::External));
        assert_eq!(l3.events, vec!["click"]);
        assert_eq!(l3.handlers.len(), 1);
        assert!(matches!(
            l3.attrs.as_slice(),
            [TAttr::SafeLinkHref { new_tab: true, .. }]
        ));

        let TNode::Element(l4) = &links[4] else {
            panic!("link 4");
        };
        assert_eq!(l4.link_kind, Some(LinkKind::External));
        assert!(l4.attrs.is_empty());
    }

    #[test]
    fn slice2_tags_void_loading_and_positional_text() {
        for (el, tag) in [
            ("Img", "img"),
            ("Table", "table"),
            ("Thead", "thead"),
            ("Tbody", "tbody"),
            ("Tr", "tr"),
            ("Th", "th"),
            ("Td", "td"),
            ("Ul", "ul"),
            ("Ol", "ol"),
            ("Li", "li"),
            ("Pre", "pre"),
            ("Kbd", "kbd"),
            ("Strong", "strong"),
            ("Code", "code"),
        ] {
            assert_eq!(html_tag_for(el), tag);
        }

        assert!(is_void_tag("input"));
        assert!(is_void_tag("img"));
        assert!(!is_void_tag("pre"));
        assert!(!is_void_tag("table"));

        let span = crate::source::Span::new(FileId(0), 0, 0);
        let make_loading = |variant: &str| {
            vec![CallArg {
                name: Some(ast::Ident {
                    name: "loading".into(),
                    span,
                }),
                value: ast::Expr {
                    kind: AK::EnumVariant {
                        enum_name: ast::Ident {
                            name: "ImgLoading".into(),
                            span,
                        },
                        variant: ast::Ident {
                            name: variant.into(),
                            span,
                        },
                        args: Vec::new(),
                        empty_parens: None,
                    },
                    span,
                },
                span,
            }]
        };
        assert_eq!(img_loading_attr(&make_loading("Lazy")), Some("lazy"));
        assert_eq!(img_loading_attr(&make_loading("Eager")), Some("eager"));
        assert_eq!(img_loading_attr(&[]), None);

        let pos_arg = vec![CallArg {
            name: None,
            value: ast::Expr {
                kind: AK::Str(vec![ast::StrPart::Lit("x".into())]),
                span,
            },
            span,
        }];
        for el in ["Th", "Td", "Li", "Pre", "Kbd", "Strong", "Code"] {
            assert!(
                find_positional_text_arg(el, &pos_arg).is_some(),
                "{el} should accept positional text"
            );
        }
        for el in ["Table", "Thead", "Tbody", "Tr", "Ul", "Ol", "Img"] {
            assert!(
                find_positional_text_arg(el, &pos_arg).is_none(),
                "{el} should not accept positional text"
            );
        }
    }

    #[test]
    fn lowers_on_key_non_rendering_and_region_marker() {
        const KEY_SRC: &str = r##"client resource Ui {
  open: Bool = true
  n: Int = 0
}

route "/" to Home {}

view Home {
  Main {
    "Left"
    on_key Key::Char("j") { Ui.n <- Ui.n + 1 }
    "Right"
    if Ui.open {
      on_key Key::Char("f") with [KeyMod::Ctrl] { Ui.n <- Ui.n + 1 }
    } else {
      on_key Key::ArrowDown with [KeyMod::Shift] { Ui.n <- Ui.n - 1 }
    }
  }
}
"##;
        let prog = crate::parser::parse(FileId(0), KEY_SRC).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|e| panic!("{e:?}"));
        let home = nir
            .views
            .into_iter()
            .find(|v| v.name == "Home")
            .expect("Home");
        let main = children(&home.nodes[0]);
        assert!(matches!(&main[0], TNode::Static(s) if s == "Left"));
        let TNode::KeyBind(kb) = &main[1] else {
            panic!("expected KeyBind at main[1], got {:?}", main[1]);
        };
        assert_eq!(kb.key, "j");
        assert!(kb.is_char);
        assert!(!kb.ctrl && !kb.alt && !kb.shift && !kb.meta);
        assert_eq!(kb.handler.event, "keydown");
        assert!(matches!(&main[2], TNode::Static(s) if s == MARKER));
        assert!(matches!(&main[3], TNode::Static(s) if s == "Right"));
        let TNode::Region { marker, region, .. } = &main[4] else {
            panic!("expected Region at main[4], got {:?}", main[4]);
        };
        assert!(
            *marker,
            "region whose branches contain only KeyBind must have marker = true"
        );
        let Region::If {
            then_nodes,
            else_nodes,
            ..
        } = region
        else {
            panic!("expected Region::If");
        };
        assert!(matches!(
            &then_nodes[0],
            TNode::KeyBind(k) if k.key == "f" && k.is_char && k.ctrl && !k.shift
        ));
        assert!(matches!(
            &else_nodes[0],
            TNode::KeyBind(k) if k.key == "ArrowDown" && !k.is_char && !k.ctrl && k.shift
        ));
    }
}
