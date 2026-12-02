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
use crate::vir::{CssLayer, VirProgram, class_for, element_args_to_css_decls};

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
                let v_idx = tir.view_by_name[&r.view.name];
                let r_idx = tir.route_by_view[&v_idx];
                not_found
                    .entry(r_idx)
                    .or_insert_with(|| lower_template(tir, vir, prog, "", &[], &r.not_found));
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
    let nodes = vl.block(&body.stmts, false);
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

    fn block(&mut self, stmts: &[ast::Stmt], in_chrome: bool) -> Vec<TNode> {
        let mut out = Vec::new();
        for s in stmts {
            self.stmt(s, in_chrome, &mut out);
        }
        out
    }

    fn scoped_block(&mut self, stmts: &[ast::Stmt], in_chrome: bool) -> Vec<TNode> {
        self.push();
        let nodes = self.block(stmts, in_chrome);
        self.pop();
        nodes
    }

    fn stmt(&mut self, s: &ast::Stmt, in_chrome: bool, out: &mut Vec<TNode>) {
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
            } => self.element(&name.name, args, body.as_ref(), in_chrome, out),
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
                let body = self.block(&body.stmts, in_chrome);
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
            StmtKind::Every {
                entity,
                components,
                scope,
                with_filters,
                without_filters,
                order,
                bindings,
                body,
            } => {
                let e_idx = self.tir.entity_by_name[&entity.name];
                let comps: Vec<usize> = components
                    .iter()
                    .map(|c| self.tir.component_by_name[&c.name])
                    .collect();
                let scope_fn = scope.as_ref().map(|e| self.frag(e));
                let filter = |id: &ast::Ident| -> Option<TableRef> {
                    if let Some(&t) = self.tir.tag_by_name.get(&id.name) {
                        Some(TableRef::Tag(t))
                    } else {
                        self.tir
                            .component_by_name
                            .get(&id.name)
                            .map(|&c| TableRef::Component(c))
                    }
                };
                let with: Vec<TableRef> = with_filters.iter().filter_map(filter).collect();
                let without: Vec<TableRef> = without_filters.iter().filter_map(filter).collect();
                let order = order.as_ref().map(|k| {
                    self.push();
                    self.bind(&k.param.name, Ty::Entity(e_idx), false);
                    let f = self.frag(&k.expr);
                    self.pop();
                    (k.param.name.clone(), f)
                });
                self.push();
                let mut names = Vec::new();
                for (i, b) in bindings.iter().enumerate() {
                    if b.name == "_" {
                        names.push(None);
                        continue;
                    }
                    let ty = if i == 0 {
                        Ty::Entity(e_idx)
                    } else if let Some(&c) = comps.get(i - 1) {
                        Ty::Component(c)
                    } else {
                        names.push(None);
                        continue;
                    };
                    self.bind(&b.name, ty, false);
                    names.push(Some(b.name.clone()));
                }
                let body = self.block(&body.stmts, in_chrome);
                self.pop();
                let mut fns: Vec<&Function> = Vec::new();
                if let Some(f) = &scope_fn {
                    fns.push(f);
                }
                if let Some((_, f)) = &order {
                    fns.push(f);
                }
                let slot = self.slot(SlotKind::List, &fns);
                let dep = &mut self.slots[slot].deps;
                let mut extra = vec![DepSource::Table(TableRef::Entity(e_idx))];
                for t in with.iter().chain(&without).chain(
                    comps
                        .iter()
                        .map(|c| TableRef::Component(*c))
                        .collect::<Vec<_>>()
                        .iter(),
                ) {
                    extra.push(match t {
                        TableRef::Tag(i)
                            if self.tir.tags[*i].tier == crate::ast::TagTier::Client =>
                        {
                            DepSource::ClientTag(*i)
                        }
                        other => DepSource::Table(*other),
                    });
                }
                for src in extra {
                    if !dep.iter().any(|d| d.source == src) {
                        dep.push(Dep {
                            source: src,
                            cols: Vec::new(),
                            whole: true,
                        });
                    }
                }
                dep.sort_by(|a, b| a.source.cmp(&b.source));
                out.push(TNode::List {
                    slot,
                    list: Box::new(TList::Every {
                        entity: e_idx,
                        components: comps,
                        scope: scope_fn,
                        with,
                        without,
                        order,
                        bindings: names,
                        body,
                    }),
                });
            }
            StmtKind::PostfixIf {
                stmt: inner,
                cond,
                negate,
            } => {
                let cond = self.frag(cond);
                let then_nodes = self.scoped_block(std::slice::from_ref(inner.as_ref()), in_chrome);
                let slot = self.slot(SlotKind::Region, &[&cond]);
                out.push(TNode::Region {
                    slot,
                    region: Region::If {
                        cond,
                        negate: *negate,
                        then_nodes,
                        else_nodes: Vec::new(),
                    },
                    marker: true,
                });
            }
            StmtKind::Expr(e) => self.expr_stmt(e, in_chrome, out),
            _ => {}
        }
    }

    fn expr_stmt(&mut self, e: &ast::Expr, in_chrome: bool, out: &mut Vec<TNode>) {
        match &e.kind {
            AK::If {
                cond,
                negate,
                then_block,
                else_block,
            } => {
                let cond = self.frag(cond);
                let then_nodes = self.scoped_block(&then_block.stmts, in_chrome);
                let else_nodes = else_block
                    .as_ref()
                    .map(|b| self.scoped_block(&b.stmts, in_chrome))
                    .unwrap_or_default();
                let slot = self.slot(SlotKind::Region, &[&cond]);
                out.push(TNode::Region {
                    slot,
                    region: Region::If {
                        cond,
                        negate: *negate,
                        then_nodes,
                        else_nodes,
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
                    let nodes = self.block(&arm.body.stmts, in_chrome);
                    self.pop();
                    tarms.push(TArm {
                        pats,
                        bindings,
                        nodes,
                    });
                }
                let default = else_block
                    .as_ref()
                    .map(|b| self.scoped_block(&b.stmts, in_chrome));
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
                let when = find_named_arg(args, "when").map(|w| self.frag(w));
                let params = self.tir.views[v_idx].params.clone();
                let mut slots: Vec<Option<Function>> = vec![None; params.len()];
                for (i, arg) in args.iter().enumerate() {
                    if arg.name.as_ref().is_some_and(|k| k.name == "when") {
                        continue;
                    }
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
                let child = TNode::Child {
                    slot,
                    view: vname.clone(),
                    args: slots,
                };
                match when {
                    Some(cond) => {
                        let rslot = self.slot(SlotKind::Region, &[&cond]);
                        out.push(TNode::Region {
                            slot: rslot,
                            region: Region::If {
                                cond,
                                negate: false,
                                then_nodes: vec![child],
                                else_nodes: Vec::new(),
                            },
                            marker: true,
                        });
                    }
                    None => out.push(child),
                }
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

    fn element(
        &mut self,
        el: &str,
        args: &[CallArg],
        body: Option<&Block>,
        in_chrome: bool,
        out: &mut Vec<TNode>,
    ) {
        let when = find_named_arg(args, "when").map(|e| self.frag(e));
        let node = self.element_node(el, args, body, in_chrome);
        match when {
            Some(cond) => {
                let slot = self.slot(SlotKind::Region, &[&cond]);
                out.push(TNode::Region {
                    slot,
                    region: Region::If {
                        cond,
                        negate: false,
                        then_nodes: vec![node],
                        else_nodes: Vec::new(),
                    },
                    marker: true,
                });
            }
            None => out.push(node),
        }
    }

    fn element_node(
        &mut self,
        el: &str,
        args: &[CallArg],
        body: Option<&Block>,
        in_chrome: bool,
    ) -> TNode {
        let tag = html_tag_for(el);
        let child_in_chrome = in_chrome || matches!(el, "Aside" | "Nav" | "Header" | "Footer");
        let class = self.class(el, args, body, child_in_chrome);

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
        if el == "Link"
            && let Some(to) = find_named_arg(args, "to")
        {
            attrs.push(self.attr("href", SlotKind::Attr("href"), to));
        }
        if let Some(l) = find_named_arg(args, "label") {
            attrs.push(self.attr("aria-label", SlotKind::Attr("aria-label"), l));
        }
        if let Some(p) = find_named_arg(args, "placeholder") {
            attrs.push(self.attr("placeholder", SlotKind::Attr("placeholder"), p));
        }
        if let Some(d) = find_named_arg(args, "disabled") {
            let cond = self.frag(d);
            let slot = self.slot(SlotKind::Disabled, &[&cond]);
            attrs.push(TAttr::Disabled { slot, cond });
        }
        if el == "Input"
            && input_kind_type(args) != "password"
            && let Some(v) = find_named_arg(args, "value")
        {
            attrs.push(self.attr("value", SlotKind::Value, v));
        }

        let mut events = Vec::new();
        if el == "Link" {
            events.push("click");
        }
        for (prop, ev) in [
            ("on_click", "click"),
            ("on_focus", "focus"),
            ("on_submit", "submit"),
            ("on_input", "input"),
        ] {
            if find_named_arg(args, prop).is_some() && !events.contains(&ev) {
                events.push(ev);
            }
        }

        let content = if tag == "input" {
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
            TContent::Children(self.scoped_block(&b.stmts, child_in_chrome))
        } else {
            TContent::Children(Vec::new())
        };

        TNode::Element(Box::new(TElement {
            tag,
            class,
            attrs,
            events,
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

    fn class(
        &mut self,
        el: &str,
        args: &[CallArg],
        body: Option<&Block>,
        child_in_chrome: bool,
    ) -> TClass {
        let mut statics: Vec<String> = Vec::new();
        for decl in element_args_to_css_decls(el, args) {
            if let Some(c) = class_for(self.vir, CssLayer::Base, "", &decl) {
                statics.push(c.to_string());
            }
        }
        if let Some(b) = body
            && !child_in_chrome
            && b.stmts.len() == 1
            && matches!(
                b.stmts[0].kind,
                StmtKind::Each { .. } | StmtKind::Every { .. }
            )
            && let Some(c) = class_for(
                self.vir,
                CssLayer::Base,
                "",
                "content-visibility:auto;contain-intrinsic-size:auto 48px",
            )
        {
            statics.push(c.to_string());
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
                Stmt::Let(_, e) | Stmt::Assign(_, e) | Stmt::Expr(e) | Stmt::Return(Some(e)) => {
                    expr(tir, e)
                }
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
                Stmt::Let(_, e) | Stmt::Assign(_, e) | Stmt::Expr(e) | Stmt::Return(Some(e)) => {
                    self.expr(e)
                }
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
    nodes.iter().filter(|n| !matches!(n, TNode::Local { .. }))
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
        TNode::Local { .. } | TNode::Element(_) => false,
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
        if matches!(n, TNode::Local { .. }) {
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
        "Ul" => "ul",
        "Ol" => "ol",
        "Li" => "li",
        "Button" => "button",
        "Input" => "input",
        "TextArea" => "textarea",
        "Form" => "form",
        "Label" => "label",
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
        "H1" | "H2" | "H3" | "H4" | "H5" | "H6" | "P" | "Span" | "Button" | "Link"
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::FileId;

    const SRC: &str = r##"client resource Ui
  name: String = "x"
  open: Bool = true
end

route "/" -> Home
  loading
    P("Loading")
  end
  not_found
    P("Missing")
  end
end

view Home
  Main do
    Span do
      "Name: "
      Ui.name
      Ui.name
    end
    if Ui.open
      P("open")
    else
      P("closed")
    end
    P("shown", when: Ui.open)
    [1, 2].each(key: |k| k) do |n|
      P("#{n} of 2")
    end
  end
end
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
        // `if`/`else` with one element per branch has no marker; `when:` has one.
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
}
