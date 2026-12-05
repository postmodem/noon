//! Server rendering: prints each view template as string concatenation.
//!
//! Runs of static markup merge into one string literal; holes are escaped at
//! run time only when their type can contain `&`, `<`, `>`, `"`, or `'`.
//! Views read a `SliceReader` over the route load's slice rows.

use super::js::JsEmitter;
use super::nir_js::FxCtx;
use crate::ast;
use crate::nir::*;
use crate::nir_interp::json_string;
use crate::nir_view::{escape_html, escape_textarea, folded_str, join_classes, ssr_specialize};
use crate::tir::Ty;

/// A piece of output: markup known at compile time or a JS expression.
enum Piece {
    Static(String),
    /// `string` when the expression always evaluates to a JS string.
    Js {
        code: String,
        string: bool,
    },
}

struct Ssr<'e, 'a> {
    js: &'e mut JsEmitter<'a>,
    out: String,
    pending: Vec<Piece>,
    ind: usize,
    next_tmp: usize,
    uses_safe_url: bool,
    select_ctx: Option<(String, String)>,
}

pub fn emit_ssr_views(js: &mut JsEmitter<'_>) -> String {
    let prev_vc = js.in_view_or_compute;
    let prev_ssr = js.ssr;
    js.in_view_or_compute = true;
    js.ssr = true;

    let mut uses_safe_url = false;
    let mut out = String::new();
    let views = js.nir.views.clone();
    for v in &views {
        let mut pnames = vec!["__store".to_string()];
        pnames.extend(v.params.iter().map(|(n, _)| super::js::js_var(n)));
        out.push_str(&format!(
            "function ssr_{}({}) {{\n  let __out = \"\";\n",
            v.name,
            pnames.join(", ")
        ));
        let mut s = Ssr::new(js, 2);
        s.nodes(&v.nodes);
        s.flush();
        uses_safe_url |= s.uses_safe_url;
        out.push_str(&s.out);
        out.push_str("  return __out;\n}\n\n");
    }

    out.push_str("export function renderRouteSSR(matched, snap) {\n");
    out.push_str(
        "  const __store = new SliceReader(snap, INITIAL_RESOURCES, __WIRE, __wireViewer);\n",
    );
    #[cfg(test)]
    if js.oracle {
        out.push_str("  __ORACLE.reader(__store);\n");
    }
    let mut routes: Vec<ast::RouteDecl> = js
        .tir
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ast::ItemKind::Route(r) => Some(r.clone()),
            _ => None,
        })
        .collect();
    routes.sort_by_key(|r| crate::check::route_specificity_key(&r.path));
    for r in &routes {
        let vname = &r.view.name;
        let v_idx = js.tir.view_by_name[vname];
        let r_idx = js.tir.route_by_view[&v_idx];
        let params = js.tir.routes[r_idx].params.clone();

        out.push_str(&format!("  if (matched.name === {vname:?}) {{\n"));
        out.push_str("    if (snap.status !== \"ok\") {\n      let __out = \"\";\n");
        if let Some(t) = js.nir.not_found.get(&r_idx).cloned() {
            let mut s = Ssr::new(js, 6);
            s.nodes(&t.nodes);
            s.flush();
            uses_safe_url |= s.uses_safe_url;
            out.push_str(&s.out);
        } else {
            out.push_str("      __out += \"<p>Not Found</p>\";\n");
        }
        out.push_str("      return __out;\n    }\n");

        let mut call_args = vec!["__store".to_string()];
        for (pn, pt) in &params {
            match pt {
                Ty::Scope(i) => {
                    let n = &js.tir.scopes[*i].name;
                    call_args.push(format!("__store.getRow({n:?}, matched.params[{pn:?}])"));
                }
                Ty::Entity(i) => {
                    let n = &js.tir.entities[*i].name;
                    call_args.push(format!("__store.getRow({n:?}, matched.params[{pn:?}])"));
                }
                _ => call_args.push(format!("matched.params[{pn:?}]")),
            }
        }
        out.push_str(&format!(
            "    return ssr_{vname}({});\n  }}\n",
            call_args.join(", ")
        ));
    }
    out.push_str("  return \"\";\n}\n\n");

    js.ssr = prev_ssr;
    js.in_view_or_compute = prev_vc;
    if uses_safe_url {
        format!("import {{ safeUrl as __safeUrl }} from \"./core.mjs\";\n\n{out}")
    } else {
        out
    }
}

/// Whether values of `ty` print as text without escaping.
fn escape_free(tir: &crate::tir::TirProgram, ty: &Type) -> bool {
    match ty {
        Type::Int | Type::Float | Type::Bool | Type::Instant | Type::OrderKey => true,
        Type::Enum(e) => tir.enums[*e].is_unit,
        _ => false,
    }
}

/// Whether values of `ty` are JS strings at run time.
fn is_js_string(tir: &crate::tir::TirProgram, ty: &Type) -> bool {
    match ty {
        Type::String | Type::OrderKey | Type::Id(_) | Type::Route => true,
        Type::Enum(e) => tir.enums[*e].is_unit,
        _ => false,
    }
}

impl<'e, 'a> Ssr<'e, 'a> {
    fn new(js: &'e mut JsEmitter<'a>, ind: usize) -> Self {
        Ssr {
            js,
            out: String::new(),
            pending: Vec::new(),
            ind,
            next_tmp: 0,
            uses_safe_url: false,
            select_ctx: None,
        }
    }

    fn markup(&mut self, s: &str) {
        if let Some(Piece::Static(p)) = self.pending.last_mut() {
            p.push_str(s);
        } else if !s.is_empty() {
            self.pending.push(Piece::Static(s.to_string()));
        }
    }

    /// Appends the pending pieces to `__out` in one statement.
    fn flush(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        let n = self.pending.len();
        let parts: Vec<String> = std::mem::take(&mut self.pending)
            .into_iter()
            .enumerate()
            .map(|(i, p)| match p {
                Piece::Static(s) => json_string(&s),
                Piece::Js { code, string } if i == 0 && n > 1 && !string => {
                    format!("String({code})")
                }
                Piece::Js { code, .. } => code,
            })
            .collect();
        let pad = " ".repeat(self.ind);
        self.out
            .push_str(&format!("{pad}__out += {};\n", parts.join(" + ")));
    }

    fn line(&mut self, s: &str) {
        self.flush();
        let pad = " ".repeat(self.ind);
        self.out.push_str(&format!("{pad}{s}\n"));
    }

    fn tmp(&mut self) -> String {
        self.next_tmp += 1;
        format!("__s{}", self.next_tmp)
    }

    /// A fragment as one JS expression, as server rendering evaluates it.
    fn value(&mut self, f: &Function) -> String {
        let g = ssr_specialize(self.js.tir, self.js.nir, f);
        if let [Stmt::Return(Some(v))] = g.body.as_slice() {
            return self.js.nir_expr(&g, v, FxCtx::Store);
        }
        let body = self.js.nir_fn_stmts(&g, FxCtx::Store, 2);
        format!("(() => {{\n{body}}})()")
    }

    /// The literal a fragment folds to under server rendering.
    fn literal(&self, f: &Function) -> Option<Value> {
        let g = ssr_specialize(self.js.tir, self.js.nir, f);
        match g.body.as_slice() {
            [Stmt::Return(Some(v))] => v.as_lit().cloned(),
            _ => None,
        }
    }

    /// Text pieces of a fragment's value, escaped as its type requires.
    fn text(&mut self, f: &Function) {
        let g = ssr_specialize(self.js.tir, self.js.nir, f);
        if let [Stmt::Return(Some(v))] = g.body.as_slice() {
            let v = v.clone();
            self.text_expr(&g, &v);
            return;
        }
        let code = self.value(f);
        self.text_code(code, &g.ret);
    }

    fn text_code(&mut self, code: String, ty: &Type) {
        let tir = self.js.tir;
        if escape_free(tir, ty) {
            let string = is_js_string(tir, ty);
            self.pending.push(Piece::Js { code, string });
        } else {
            self.pending.push(Piece::Js {
                code: format!("escapeHtml({code})"),
                string: true,
            });
        }
    }

    fn text_expr(&mut self, f: &Function, e: &Expr) {
        match &e.kind {
            ExprKind::Lit(Value::Str(s)) => self.markup(&escape_html(s)),
            ExprKind::Op(Op::StrConcat, parts) => {
                for p in parts {
                    self.text_expr(f, p);
                }
            }
            ExprKind::Op(Op::ToText(k), args) => match k {
                TextKind::Int | TextKind::Float | TextKind::Bool => {
                    let code = self.js.nir_expr(f, &args[0], FxCtx::Store);
                    self.pending.push(Piece::Js {
                        code,
                        string: false,
                    });
                }
                TextKind::UnitEnum(_) => {
                    let code = self.js.nir_expr(f, &args[0], FxCtx::Store);
                    self.pending.push(Piece::Js { code, string: true });
                }
                TextKind::Str => self.text_expr(f, &args[0]),
            },
            _ => {
                let code = self.js.nir_expr(f, e, FxCtx::Store);
                self.text_code(code, &e.ty);
            }
        }
    }

    fn nodes(&mut self, nodes: &[TNode]) {
        for n in nodes {
            self.node(n);
        }
    }

    /// Nodes inside a JS block at one more indent level.
    fn block(&mut self, open: &str, nodes: &[TNode]) {
        self.line(open);
        self.ind += 2;
        self.nodes(nodes);
        self.flush();
        self.ind -= 2;
    }

    fn node(&mut self, n: &TNode) {
        match n {
            TNode::Static(s) => self.markup(s),
            TNode::Text { value, .. } => self.text(value),
            TNode::Local {
                name,
                mutable,
                value,
                ..
            } => {
                let v = self.value(value);
                let kw = if *mutable { "let" } else { "const" };
                self.line(&format!("{kw} {} = {v};", super::js::js_var(name)));
            }
            TNode::Element(el) => self.element(el),
            TNode::Region { region, marker, .. } => {
                self.region(region);
                if *marker {
                    self.markup(crate::nir_view::MARKER);
                }
            }
            TNode::List { list, .. } => {
                self.list(list);
                self.markup(crate::nir_view::MARKER);
            }
            TNode::Child { view, args, .. } => {
                let mut xs = vec!["__store".to_string()];
                for a in args {
                    match a {
                        Some(f) => xs.push(self.value(f)),
                        None => xs.push("null".into()),
                    }
                }
                self.pending.push(Piece::Js {
                    code: format!("ssr_{view}({})", xs.join(", ")),
                    string: true,
                });
            }
            TNode::KeyBind(_) => {}
        }
    }

    fn region(&mut self, r: &Region) {
        match r {
            Region::If {
                cond,
                negate,
                then_nodes,
                else_nodes,
            } => {
                let c = self.value(cond);
                let test = if *negate { format!("!({c})") } else { c };
                self.block(&format!("if ({test}) {{"), then_nodes);
                if else_nodes.is_empty() {
                    self.line("}");
                } else {
                    self.block("} else {", else_nodes);
                    self.line("}");
                }
            }
            Region::Case {
                subject,
                arms,
                default,
                ..
            } => {
                let subj = self.tmp();
                let sty = subject.ret.clone();
                let v = self.value(subject);
                self.line("{");
                self.ind += 2;
                self.line(&format!("const {subj} = {v};"));
                let mut first = true;
                for arm in arms {
                    let conds: Vec<String> = arm
                        .pats
                        .iter()
                        .map(|p| self.js.pat_cond(&subj, &sty, p))
                        .collect();
                    let kw = if first { "if" } else { "} else if" };
                    first = false;
                    self.line(&format!("{kw} ({}) {{", conds.join(" || ")));
                    self.ind += 2;
                    for (name, ty, op) in &arm.bindings {
                        let proj = self.projection(&subj, &sty, ty, op);
                        self.line(&format!("const {} = {proj};", super::js::js_var(name)));
                    }
                    self.nodes(&arm.nodes);
                    self.flush();
                    self.ind -= 2;
                }
                if let Some(d) = default {
                    if first {
                        self.block("{", d);
                    } else {
                        self.block("} else {", d);
                    }
                    self.line("}");
                } else if !first {
                    self.line("}");
                }
                self.ind -= 2;
                self.line("}");
            }
        }
    }

    /// `op` applied to the case subject named `subj`.
    fn projection(&mut self, subj: &str, sty: &Type, ty: &Type, op: &Op) -> String {
        let f = Function {
            name: "__case".into(),
            origin: FnOrigin::Fragment,
            params: vec![0],
            locals: vec![Local {
                name: subj.to_string(),
                ty: sty.clone(),
                mutable: false,
            }],
            ret: ty.clone(),
            body: Vec::new(),
        };
        let e = Expr::op(ty.clone(), op.clone(), vec![Expr::local(sty.clone(), 0)]);
        self.js.nir_expr(&f, &e, FxCtx::Store)
    }

    fn list(&mut self, l: &TList) {
        match l {
            TList::Each {
                list, var, body, ..
            } => {
                let coll = self.value(list);
                let v = var
                    .as_deref()
                    .map(super::js::js_var)
                    .unwrap_or_else(|| "__item".into());
                self.block(&format!("for (const {v} of {coll}) {{"), body);
                self.line("}");
            }
            TList::Every {
                entity,
                components,
                scope,
                with,
                without,
                order,
                bindings,
                body,
            } => {
                let tir = self.js.tir;
                let ename = tir.entities[*entity].name.clone();
                let mut conds = Vec::new();
                if let Some(sc) = scope {
                    let s = self.value(sc);
                    conds.push(format!(
                        "(__row._scope === undefined || __row._scope === idOf({s}))"
                    ));
                }
                for comp in components {
                    conds.push(format!(
                        "__row.__comp_{} != null",
                        tir.components[*comp].name
                    ));
                }
                for (t, negate) in with
                    .iter()
                    .map(|t| (t, false))
                    .chain(without.iter().map(|t| (t, true)))
                {
                    let c = match t {
                        crate::tir::TableRef::Tag(i) => {
                            let tag = &tir.tags[*i];
                            if tag.tier == ast::TagTier::Client {
                                "false".to_string()
                            } else {
                                format!("Boolean(__row.has_{})", tag.name)
                            }
                        }
                        crate::tir::TableRef::Component(i) => {
                            format!("__row.__comp_{} != null", tir.components[*i].name)
                        }
                        _ => continue,
                    };
                    conds.push(if negate { format!("!({c})") } else { c });
                }
                let filter = if conds.is_empty() {
                    "true".to_string()
                } else {
                    conds.join(" && ")
                };
                self.line("{");
                self.ind += 2;
                self.line(&format!(
                    "const __everyRows = __store.getRows({ename:?}).filter((__row) => {filter});"
                ));
                match order {
                    Some((param, key)) => {
                        let k = self.value(key);
                        let jp = super::js::js_var(param);
                        self.line(&format!(
                            "__everyRows.sort((__a, __b) => {{ const __kf = ({jp}) => ({k}); const __va = __kf(__a), __vb = __kf(__b); if (__va !== __vb) {{ if (__va == null && __vb == null) {{}} else if (__va == null) return 1; else if (__vb == null) return -1; else {{ const __c = typeof __va === \"string\" ? strCmp(__va, __vb) : (__va < __vb ? -1 : 1); if (__c !== 0) return __c; }} }} return strCmp(__a.id, __b.id); }});"
                        ));
                    }
                    None => self.line("__everyRows.sort((__a, __b) => strCmp(__a.id, __b.id));"),
                }
                self.line("for (const __row of __everyRows) {");
                self.ind += 2;
                for (i, b) in bindings.iter().enumerate() {
                    let Some(b) = b else { continue };
                    let jb = super::js::js_var(b);
                    if i == 0 {
                        self.line(&format!("const {jb} = __row;"));
                    } else if let Some(c) = components.get(i - 1) {
                        let cname = &self.js.tir.components[*c].name;
                        self.line(&format!("const {jb} = __row.__comp_{cname};"));
                    }
                }
                self.nodes(body);
                self.flush();
                self.ind -= 2;
                self.line("}");
                self.ind -= 2;
                self.line("}");
            }
        }
    }

    fn element(&mut self, el: &TElement) {
        self.markup(&format!("<{}", el.tag));
        self.class(&el.class);
        if el.tag == "dialog" {
            self.markup(" open");
        }
        let is_password_input = el.tag == "input"
            && el
                .attrs
                .iter()
                .any(|a| matches!(a, TAttr::Static("type", v) if v == "password"));
        if el.tag == "option"
            && let Some((sel_val, sel_matched)) = self.select_ctx.clone()
        {
            self.option_attrs(&el.attrs, &sel_val, &sel_matched);
        } else {
            for a in &el.attrs {
                self.attr(a, is_password_input);
            }
        }
        self.markup(">");
        match &el.content {
            TContent::Void => {}
            TContent::TextArea { value, .. } => {
                if let Some(f) = value {
                    match folded_str(&ssr_specialize(self.js.tir, self.js.nir, f)) {
                        Some(s) => {
                            let m = escape_textarea(s);
                            self.markup(&m);
                        }
                        None => {
                            let v = self.value(f);
                            self.pending.push(Piece::Js {
                                code: format!("escapeTextarea({v})"),
                                string: true,
                            });
                        }
                    }
                }
                self.markup("</textarea>");
            }
            TContent::Children(nodes) => {
                if el.tag == "pre" {
                    self.markup("\n");
                }
                if let Some((_, value_fn)) = &el.select_value {
                    let v = self.value(value_fn);
                    let sel_val = self.tmp();
                    let sel_matched = self.tmp();
                    self.line("{");
                    self.ind += 2;
                    self.line(&format!("const {sel_val} = {v};"));
                    self.line(&format!("let {sel_matched} = false;"));
                    let prev = self.select_ctx.replace((sel_val, sel_matched));
                    self.nodes(nodes);
                    self.flush();
                    self.select_ctx = prev;
                    self.ind -= 2;
                    self.line("}");
                } else {
                    self.nodes(nodes);
                }
                self.markup(&format!("</{}>", el.tag));
            }
        }
    }

    fn option_attrs(&mut self, attrs: &[TAttr], sel_val: &str, sel_matched: &str) {
        let mut static_val: Option<String> = None;
        let mut dyn_val: Option<&Function> = None;
        for a in attrs {
            match a {
                TAttr::Static("value", v) => static_val = Some(v.clone()),
                TAttr::Dynamic {
                    name: "value",
                    value,
                    ..
                } => {
                    if let Some(s) = folded_str(&ssr_specialize(self.js.tir, self.js.nir, value)) {
                        static_val = Some(s.to_string());
                    } else {
                        dyn_val = Some(value);
                    }
                }
                _ => {}
            }
        }
        if let Some(f) = dyn_val {
            let v = self.value(f);
            let opt_val = self.tmp();
            self.line("{");
            self.ind += 2;
            self.line(&format!("const {opt_val} = {v};"));
            self.markup(" value=\"");
            self.pending.push(Piece::Js {
                code: format!("escapeHtml({opt_val})"),
                string: true,
            });
            self.markup("\"");
            for a in attrs {
                if !matches!(
                    a,
                    TAttr::Static("value", _) | TAttr::Dynamic { name: "value", .. }
                ) {
                    self.attr(a, false);
                }
            }
            self.line(&format!(
                "if (!{sel_matched} && {opt_val} === {sel_val}) {{ __out += \" selected\"; {sel_matched} = true; }}"
            ));
            self.ind -= 2;
            self.line("}");
        } else {
            for a in attrs {
                self.attr(a, false);
            }
            if let Some(s) = static_val {
                self.line(&format!(
                    "if (!{sel_matched} && {} === {sel_val}) {{ __out += \" selected\"; {sel_matched} = true; }}",
                    json_string(&s)
                ));
            }
        }
    }

    fn attr(&mut self, a: &TAttr, is_password_input: bool) {
        match a {
            TAttr::Static(name, v) => {
                if is_password_input && *name == "value" {
                    return;
                }
                self.markup(&format!(" {name}=\"{}\"", escape_html(v)));
            }
            TAttr::Dynamic { name, value, .. } => {
                if is_password_input && *name == "value" {
                    return;
                }
                self.markup(&format!(" {name}=\""));
                self.text(value);
                self.markup("\"");
            }
            TAttr::Disabled { cond, .. } => match self.literal(cond) {
                Some(Value::Bool(true)) => self.markup(" disabled"),
                Some(Value::Bool(false)) => {}
                _ => {
                    let c = self.value(cond);
                    self.line(&format!("if ({c}) __out += \" disabled\";"));
                }
            },
            TAttr::SafeImgSrc { value, .. } => {
                if let Some(s) = folded_str(&ssr_specialize(self.js.tir, self.js.nir, value)) {
                    if crate::safe_url::safe_url(s, crate::safe_url::UrlKind::Image) {
                        self.markup(&format!(" src=\"{}\"", escape_html(s)));
                    }
                } else {
                    self.uses_safe_url = true;
                    let v = self.value(value);
                    let tmp = self.tmp();
                    self.line(&format!(
                        "{{ const {tmp} = {v}; if (__safeUrl({tmp}, \"image\")) __out += ` src=\"${{escapeHtml({tmp})}}\"`; }}"
                    ));
                }
            }
            TAttr::SafeLinkHref { value, new_tab, .. } => {
                if let Some(s) = folded_str(&ssr_specialize(self.js.tir, self.js.nir, value)) {
                    if crate::safe_url::safe_url(s, crate::safe_url::UrlKind::Link) {
                        self.markup(&format!(" href=\"{}\"", escape_html(s)));
                        if *new_tab {
                            self.markup(" target=\"_blank\"");
                        }
                        self.markup(" rel=\"noopener noreferrer\"");
                    }
                } else {
                    self.uses_safe_url = true;
                    let v = self.value(value);
                    let tmp = self.tmp();
                    let suffix = if *new_tab {
                        " target=\"_blank\" rel=\"noopener noreferrer\""
                    } else {
                        " rel=\"noopener noreferrer\""
                    };
                    self.line(&format!(
                        "{{ const {tmp} = {v}; if (__safeUrl({tmp}, \"link\")) __out += ` href=\"${{escapeHtml({tmp})}}\"{suffix}`; }}"
                    ));
                }
            }
        }
    }

    fn class(&mut self, c: &TClass) {
        let (prefix, style, args) = match c {
            TClass::None => return,
            TClass::Static(s) => {
                self.markup(&format!(" class=\"{}\"", escape_html(s)));
                return;
            }
            TClass::Style {
                prefix,
                style,
                args,
                ..
            } => (prefix, *style, args),
        };
        let entry = self.js.nir.styles[style].clone();
        let StyleClasses::Table(table) = &entry.classes else {
            // A style whose classes are computed at run time.
            let mut xs = Vec::new();
            for a in args {
                xs.push(self.value(a));
            }
            let call = format!("style_{}({})", entry.name, xs.join(", "));
            let joined = if prefix.is_empty() {
                call
            } else {
                format!(
                    "[{}, {call}].filter(Boolean).join(\" \")",
                    json_string(prefix)
                )
            };
            self.line(&format!(
                "{{ const __c = {joined}; if (__c) __out += ` class=\"${{escapeHtml(__c)}}\"`; }}"
            ));
            return;
        };
        let st = self.js.tir.styles.style_by_name[&entry.name];
        let ptys: Vec<Ty> = self.js.tir.styles.styles[st]
            .params
            .iter()
            .map(|(_, t)| t.clone())
            .collect();
        // The table index, folded when every argument is known.
        let mut idx: Option<usize> = Some(0);
        let mut idx_js = String::new();
        for (i, (a, pty)) in args.iter().zip(&ptys).enumerate() {
            let radix = match pty {
                Ty::Enum(e) => self.js.tir.enums[*e].variants.len(),
                _ => 2,
            };
            let lit = self.literal(a);
            let digit = match (&lit, pty) {
                (Some(Value::Bool(b)), _) => Some(usize::from(*b)),
                (Some(Value::Variant(v, _)), _) => Some(*v),
                (Some(Value::Str(s)), Ty::Enum(e)) => self.js.tir.enums[*e]
                    .variants
                    .iter()
                    .position(|v| &v.name == s),
                _ => None,
            };
            idx = match (idx, digit) {
                (Some(acc), Some(d)) => Some(acc * radix + d),
                _ => None,
            };
            let v = self.value(a);
            let d_js = match pty {
                Ty::Enum(e) => {
                    let name = self.enum_index_table(*e);
                    format!("{name}[{v}]")
                }
                _ => format!("({v} ? 1 : 0)"),
            };
            idx_js = if i == 0 {
                d_js
            } else {
                format!("({idx_js}) * {radix} + {d_js}")
            };
        }
        if let Some(i) = idx {
            let joined = join_classes(prefix, &table[i]);
            if !joined.is_empty() {
                self.markup(&format!(" class=\"{}\"", escape_html(&joined)));
            }
            return;
        }
        let lookup = format!("__style_{}[{idx_js}]", entry.name);
        if table.iter().all(|c| !c.is_empty()) {
            let open = if prefix.is_empty() {
                " class=\"".to_string()
            } else {
                format!(" class=\"{} ", escape_html(prefix))
            };
            self.markup(&open);
            self.pending.push(Piece::Js {
                code: lookup,
                string: true,
            });
            self.markup("\"");
        } else {
            let joined = if prefix.is_empty() {
                lookup
            } else {
                format!(
                    "[{}, {lookup}].filter(Boolean).join(\" \")",
                    json_string(prefix)
                )
            };
            self.line(&format!(
                "{{ const __c = {joined}; if (__c) __out += ` class=\"${{__c}}\"`; }}"
            ));
        }
    }

    /// A module constant mapping enum `e`'s variant names to their indices.
    fn enum_index_table(&mut self, e: usize) -> String {
        let info = &self.js.tir.enums[e];
        let name = format!("__ENUM_INDEX_{}", info.name);
        let entries: Vec<String> = info
            .variants
            .iter()
            .enumerate()
            .map(|(i, v)| format!("{}: {i}", json_string(&v.name)))
            .collect();
        self.js.nir_helpers.insert(
            name.clone(),
            format!("const {name} = {{ {} }};\n", entries.join(", ")),
        );
        name
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emit::js::EmitSide;
    use crate::source::FileId;

    #[test]
    fn ssr_emits_void_img_order_and_pre_leading_lf() {
        const SRC: &str = r##"client resource Ui {
  src: String = "/a.png"
  code: String = "\nhello"
}

route "/" to Home {}

view Home {
  P(Ui.src)
}
"##;
        let prog = crate::parser::parse(FileId(0), SRC).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let vir = crate::vir::build(&tir);
        let rir = crate::rir::build(&tir);
        let mut nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|e| panic!("{e:?}"));

        let dyn_src = match &nir.views[0].nodes[0] {
            TNode::Element(p) => match &p.content {
                TContent::Children(kids) => match &kids[0] {
                    TNode::Text { value, .. } => value.clone(),
                    _ => panic!("expected text node"),
                },
                _ => panic!("expected children"),
            },
            _ => panic!("expected P element"),
        };

        nir.views[0].nodes = vec![
            TNode::Element(Box::new(TElement {
                tag: "img",
                class: TClass::Static("c0".into()),
                attrs: vec![
                    TAttr::SafeImgSrc {
                        slot: 0,
                        value: dyn_src,
                    },
                    TAttr::Static("alt", String::new()),
                    TAttr::Static("loading", "eager".into()),
                ],
                events: Vec::new(),
                handlers: Vec::new(),
                link_kind: None,
                select_value: None,
                dialog_close: None,
                content: TContent::Void,
            })),
            TNode::Element(Box::new(TElement {
                tag: "pre",
                class: TClass::None,
                attrs: Vec::new(),
                events: Vec::new(),
                handlers: Vec::new(),
                link_kind: None,
                select_value: None,
                dialog_close: None,
                content: TContent::Children(vec![TNode::Static("\nhello".into())]),
            })),
        ];

        let mut js = JsEmitter::new(&tir, &rir, &nir, EmitSide::Server);
        let out = emit_ssr_views(&mut js);
        assert!(out.contains(r#"import { safeUrl as __safeUrl } from "./core.mjs";"#));
        assert!(out.contains(r#"__out += "<img class=\"c0\"";"#));
        assert!(
            out.contains(r#"if (__safeUrl(__s1, "image")) __out += ` src="${escapeHtml(__s1)}"`;"#)
        );
        assert!(out.contains(r#"__out += " alt=\"\" loading=\"eager\"><pre>\n\nhello</pre>";"#));
        assert!(!out.contains("</img>"));
    }

    #[test]
    fn ssr_emits_select_option_and_dialog_markup() {
        const SRC: &str = r##"client resource Ui {
  choice: String = "b"
  opt_val: String = "b"
}

route "/" to Home {}

view Home {
  P(Ui.choice)
  P(Ui.opt_val)
}
"##;
        let prog = crate::parser::parse(FileId(0), SRC).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let vir = crate::vir::build(&tir);
        let rir = crate::rir::build(&tir);
        let mut nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|e| panic!("{e:?}"));

        let choice_fn = match &nir.views[0].nodes[0] {
            TNode::Element(p) => match &p.content {
                TContent::Children(kids) => match &kids[0] {
                    TNode::Text { value, .. } => value.clone(),
                    _ => panic!("expected text"),
                },
                _ => panic!("expected children"),
            },
            _ => panic!("expected P"),
        };
        let opt_val_fn = match &nir.views[0].nodes[1] {
            TNode::Element(p) => match &p.content {
                TContent::Children(kids) => match &kids[0] {
                    TNode::Text { value, .. } => value.clone(),
                    _ => panic!("expected text"),
                },
                _ => panic!("expected children"),
            },
            _ => panic!("expected P"),
        };
        let true_fn = Function {
            name: "t".into(),
            origin: FnOrigin::Fragment,
            params: Vec::new(),
            locals: Vec::new(),
            ret: Type::Bool,
            body: vec![Stmt::Return(Some(Expr::lit(Type::Bool, Value::Bool(true))))],
        };

        nir.views[0].nodes = vec![
            TNode::Element(Box::new(TElement {
                tag: "select",
                class: TClass::None,
                attrs: vec![TAttr::Static("aria-label", "Pick".into())],
                events: vec!["change"],
                handlers: Vec::new(),
                link_kind: None,
                select_value: Some((0, choice_fn)),
                dialog_close: None,
                content: TContent::Children(vec![
                    TNode::Element(Box::new(TElement {
                        tag: "option",
                        class: TClass::None,
                        attrs: vec![
                            TAttr::Static("value", "a".into()),
                            TAttr::Disabled {
                                slot: 0,
                                cond: true_fn.clone(),
                            },
                        ],
                        events: Vec::new(),
                        handlers: Vec::new(),
                        link_kind: None,
                        select_value: None,
                        dialog_close: None,
                        content: TContent::Children(vec![TNode::Static("A".into())]),
                    })),
                    TNode::Element(Box::new(TElement {
                        tag: "option",
                        class: TClass::None,
                        attrs: vec![
                            TAttr::Dynamic {
                                slot: 1,
                                name: "value",
                                value: opt_val_fn,
                            },
                            TAttr::Disabled {
                                slot: 0,
                                cond: true_fn,
                            },
                        ],
                        events: Vec::new(),
                        handlers: Vec::new(),
                        link_kind: None,
                        select_value: None,
                        dialog_close: None,
                        content: TContent::Children(vec![TNode::Static("B".into())]),
                    })),
                ]),
            })),
            TNode::Element(Box::new(TElement {
                tag: "dialog",
                class: TClass::Static("c0".into()),
                attrs: vec![TAttr::Static("aria-label", "Details".into())],
                events: Vec::new(),
                handlers: Vec::new(),
                link_kind: None,
                select_value: None,
                dialog_close: None,
                content: TContent::Children(vec![TNode::Static("Hi".into())]),
            })),
        ];

        let mut js = JsEmitter::new(&tir, &rir, &nir, EmitSide::Server);
        let out = emit_ssr_views(&mut js);
        assert!(out.contains(r#"<select aria-label=\"Pick\">"#));
        assert!(!out.contains(r#"<select value="#));
        assert!(out.contains(r#"<option value=\"a\" disabled"#));
        assert!(
            out.contains(r#"if (!__s2 && "a" === __s1) { __out += " selected"; __s2 = true; }"#)
        );
        assert!(out.contains(r#"__out += " value=\"" + escapeHtml(__s3) + "\" disabled";"#));
        assert!(
            out.contains(r#"if (!__s2 && __s3 === __s1) { __out += " selected"; __s2 = true; }"#)
        );
        assert!(out.contains(r#"<dialog class=\"c0\" open aria-label=\"Details\">Hi</dialog>"#));
    }
}
