//! Lowering from TIR to NIR for pure code: `def`, `client def`, compute
//! derives, top-level constants, and styles.
//!
//! Every NIR node takes its type from the checker's `tir.expr_types` or from a
//! declared signature. Block arguments to built-in combinators become loops;
//! `if` and `case` used as values become a temporary assigned in each branch.

use std::collections::HashMap;

use crate::ast::{
    self, AssignTarget, BinaryOp, CallArg, ExprKind as AK, PatternBinding, PatternKind, StmtKind,
    StyleEntry as AstStyleEntry, TagTier, UnaryOp,
};
use crate::diag::Diagnostic;
use crate::nir::*;
use crate::query_codec::QVal;

use crate::ast::ColumnModifier;
use crate::tir::{DeriveKind, EntityOp, MapMutOp, PolicyTarget, TableRef, TirProgram, Ty};
use crate::vir::{
    CssLayer, VirProgram, class_for, lift_tuple_ternaries, prop_to_css_decls,
    style_state_layer_pseudo,
};

/// Converts a checked type to its NIR type.
pub fn nir_type(ty: &Ty) -> Type {
    match ty {
        Ty::Int => Type::Int,
        Ty::Float => Type::Float,
        Ty::Bool => Type::Bool,
        Ty::String => Type::String,
        Ty::Instant => Type::Instant,
        Ty::OrderKey => Type::OrderKey,
        Ty::Unit => Type::Unit,
        Ty::Viewer => Type::Viewer,
        Ty::Id(t) => Type::Id(*t),
        Ty::Scope(i) => Type::row(TableRef::Scope(*i)),
        Ty::Entity(i) => Type::row(TableRef::Entity(*i)),
        Ty::Component(i) => Type::row(TableRef::Component(*i)),
        Ty::Enum(i) => Type::Enum(*i),
        Ty::Struct(i) => Type::Struct(*i),
        Ty::Option(t) => Type::Option(Box::new(nir_type(t))),
        Ty::Result(a, b) => Type::Result(Box::new(nir_type(a)), Box::new(nir_type(b))),
        Ty::Stamped(t) => Type::Stamped(Box::new(nir_type(t))),
        Ty::List(t) => Type::List(Box::new(nir_type(t))),
        Ty::Map(k, v) => Type::Map(Box::new(nir_type(k)), Box::new(nir_type(v))),
        Ty::Regex => Type::Regex,
        Ty::RegexMatch => Type::RegexMatch,
        Ty::NamedTuple(fs) => {
            Type::Tuple(fs.iter().map(|(n, t)| (n.clone(), nir_type(t))).collect())
        }
        Ty::RouteTarget => Type::Route,
        Ty::Never => Type::Never,
        Ty::ClientResource(_) | Ty::StyleRef | Ty::TagRef(_) | Ty::ComponentRef(_) | Ty::Error => {
            Type::Never
        }
    }
}

/// The checked type a NIR type came from.
pub fn ty_of(t: &Type) -> Ty {
    match t {
        Type::Unit => Ty::Unit,
        Type::Int => Ty::Int,
        Type::Float => Ty::Float,
        Type::Bool => Ty::Bool,
        Type::String => Ty::String,
        Type::Instant => Ty::Instant,
        Type::OrderKey => Ty::OrderKey,
        Type::Id(t) => Ty::Id(*t),
        Type::Option(i) => Ty::Option(Box::new(ty_of(i))),
        Type::Result(a, b) => Ty::Result(Box::new(ty_of(a)), Box::new(ty_of(b))),
        Type::Stamped(i) => Ty::Stamped(Box::new(ty_of(i))),
        Type::List(i) => Ty::List(Box::new(ty_of(i))),
        Type::Map(k, v) => Ty::Map(Box::new(ty_of(k)), Box::new(ty_of(v))),
        Type::Tuple(fs) => Ty::NamedTuple(fs.iter().map(|(n, t)| (n.clone(), ty_of(t))).collect()),
        Type::Struct(i) => Ty::Struct(*i),
        Type::Enum(i) => Ty::Enum(*i),
        Type::Regex => Ty::Regex,
        Type::RegexMatch => Ty::RegexMatch,
        Type::Row { table, .. } => match table {
            TableRef::Scope(i) => Ty::Scope(*i),
            TableRef::Entity(i) => Ty::Entity(*i),
            TableRef::Component(i) => Ty::Component(*i),
            TableRef::Tag(_) => Ty::Error,
        },
        Type::Viewer => Ty::Viewer,
        Type::Route => Ty::RouteTarget,
        Type::Never => Ty::Never,
    }
}

/// The equality comparator for values of type `ty`.
pub fn eq_kind(tir: &TirProgram, ty: &Type) -> EqKind {
    match ty {
        Type::Unit
        | Type::Int
        | Type::Float
        | Type::Bool
        | Type::String
        | Type::Instant
        | Type::OrderKey
        | Type::Id(_)
        | Type::Route => EqKind::Scalar,
        Type::Enum(i) if tir.enums[*i].is_unit => EqKind::Scalar,
        Type::Enum(i) => EqKind::Enum(*i),
        Type::Struct(i) => EqKind::Struct(*i),
        Type::Row { .. } | Type::Viewer => EqKind::Row,
        Type::List(_) => EqKind::List(ty.clone()),
        Type::Tuple(_) => EqKind::Tuple(ty.clone()),
        Type::Option(_) => EqKind::Option(ty.clone()),
        Type::Result(_, _) => EqKind::Result(ty.clone()),
        Type::Stamped(_) => EqKind::Stamped(ty.clone()),
        Type::Map(_, _) => EqKind::Map(ty.clone()),
        Type::RegexMatch => EqKind::RegexMatch,
        Type::Regex | Type::Never => EqKind::Scalar,
    }
}

/// How a value of type `ty` becomes text in interpolation and `.to_s`.
pub fn text_kind(ty: &Type) -> TextKind {
    match ty {
        Type::Int | Type::Instant => TextKind::Int,
        Type::Float => TextKind::Float,
        Type::Bool => TextKind::Bool,
        Type::Enum(i) => TextKind::UnitEnum(*i),
        _ => TextKind::Str,
    }
}

fn cmp_kind(ty: &Type) -> CmpKind {
    match ty {
        Type::Float => CmpKind::Float,
        Type::String | Type::OrderKey => CmpKind::Str,
        _ => CmpKind::Int,
    }
}

/// Lowers every pure declaration of `tir` to NIR and folds constants,
/// constant expressions, and styles. A constant whose initializer traps is a
/// compile error.
pub fn lower(tir: &TirProgram, vir: &VirProgram) -> Result<NirProgram, Vec<Diagnostic>> {
    let mut prog = NirProgram::default();
    let mut const_decls: HashMap<&str, &ast::ConstDecl> = HashMap::new();
    let mut def_decls: Vec<(usize, &ast::DefDecl)> = Vec::new();
    let mut derive_decls: Vec<(usize, &ast::DeriveDecl)> = Vec::new();
    for item in &tir.ast.items {
        match &item.kind {
            ast::ItemKind::Const(c) => {
                const_decls.entry(c.name.name.as_str()).or_insert(c);
            }
            ast::ItemKind::Def(d) => {
                if let Some(&idx) = tir.def_by_name.get(&d.name.name)
                    && !def_decls.iter().any(|(i, _)| *i == idx)
                {
                    def_decls.push((idx, d));
                }
            }
            ast::ItemKind::Derive(d) => {
                if let Some(&idx) = tir.derive_by_name.get(&d.name.name)
                    && tir.derives[idx].kind == DeriveKind::Compute
                    && !derive_decls.iter().any(|(i, _)| *i == idx)
                {
                    derive_decls.push((idx, d));
                }
            }
            _ => {}
        }
    }

    // Function ids are assigned before bodies so calls can refer to any def.
    let mut next = 0;
    for (idx, _) in &def_decls {
        prog.def_fns.insert(*idx, next);
        next += 1;
    }
    for (idx, _) in &derive_decls {
        prog.derive_fns.insert(*idx, next);
        next += 1;
    }
    let mut functions: Vec<Option<Function>> = (0..next).map(|_| None).collect();

    for (idx, d) in &def_decls {
        let info = &tir.defs[*idx];
        let origin = match info.tier {
            ast::DefTier::Shared => FnOrigin::Def(*idx),
            ast::DefTier::Client => FnOrigin::ClientDef(*idx),
            ast::DefTier::Server => FnOrigin::ServerDef(*idx),
        };
        let f = FnLower::new(tir, &prog).lower_body(
            &info.name,
            origin,
            &info.params,
            &info.ret,
            &d.body,
        );
        functions[prog.def_fns[idx]] = Some(f);
    }
    for (idx, d) in &derive_decls {
        let info = &tir.derives[*idx];
        let f = FnLower::new(tir, &prog).lower_body(
            &info.name,
            FnOrigin::ComputeDerive(*idx),
            &info.params,
            &info.ret,
            &d.body,
        );
        functions[prog.derive_fns[idx]] = Some(f);
    }
    prog.functions = functions.into_iter().map(Option::unwrap).collect();

    // Defs known only by signature (a migration backfill's view of the
    // program's schema-independent defs) are callable but have no body here.
    for (idx, info) in tir.defs.iter().enumerate() {
        if prog.def_fns.contains_key(&idx) {
            continue;
        }
        let mut fl = FnLower::new(tir, &prog);
        let params = info
            .params
            .iter()
            .map(|(n, t)| fl.declare(n, nir_type(t), false))
            .collect();
        let f = Function {
            name: info.name.clone(),
            origin: match info.tier {
                ast::DefTier::Shared => FnOrigin::Def(idx),
                ast::DefTier::Client => FnOrigin::ClientDef(idx),
                ast::DefTier::Server => FnOrigin::ServerDef(idx),
            },
            params,
            locals: fl.locals,
            ret: nir_type(&info.ret),
            body: vec![Stmt::Trap("Unavailable")],
        };
        prog.def_fns.insert(idx, prog.functions.len());
        prog.functions.push(f);
    }

    // Server bodies: mutations, server actions, seeds, queries, predicates,
    // and the server evaluators of relational derives.
    for item in &tir.ast.items {
        let (name, origin, params, ret, body) = match &item.kind {
            ast::ItemKind::Mutation(m) => {
                let i = tir.mutation_by_name[&m.name.name];
                let info = &tir.mutations[i];
                (
                    &info.name,
                    FnOrigin::Mutation(i),
                    info.params.clone(),
                    &info.ret,
                    &m.body,
                )
            }
            ast::ItemKind::ServerAction(a) => {
                let i = tir.server_action_by_name[&a.name.name];
                let info = &tir.server_actions[i];
                (
                    &info.name,
                    FnOrigin::ServerAction(i),
                    info.params.clone(),
                    &info.ret,
                    &a.body,
                )
            }
            ast::ItemKind::Seed(s) => {
                let i = tir.seed_by_name[&s.name.name];
                let info = &tir.seeds[i];
                let params = info
                    .params
                    .iter()
                    .map(|(n, t, _)| (n.clone(), t.clone()))
                    .collect();
                (&info.name, FnOrigin::Seed(i), params, &info.ret, &s.body)
            }
            ast::ItemKind::Query(q) => {
                if let Some(&i) = tir.derive_by_name.get(&q.name.name) {
                    let info = &tir.derives[i];
                    if info.kind != DeriveKind::Relational || info.uses_client {
                        continue;
                    }
                    (
                        &info.name,
                        FnOrigin::RelDerive(i),
                        info.params.clone(),
                        &info.ret,
                        &q.body,
                    )
                } else if let Some(&i) = tir.query_by_name.get(&q.name.name) {
                    let info = &tir.queries[i];
                    (
                        &info.name,
                        FnOrigin::Query(i),
                        info.params.clone(),
                        &info.ret,
                        &q.body,
                    )
                } else {
                    continue;
                }
            }
            ast::ItemKind::Predicate(p) => {
                let i = tir.predicate_by_name[&p.name.name];
                let info = &tir.predicates[i];
                (
                    &info.name,
                    FnOrigin::Predicate(i),
                    info.params.clone(),
                    &Ty::Bool,
                    &p.body,
                )
            }
            ast::ItemKind::Derive(d) => {
                let Some(&i) = tir.derive_by_name.get(&d.name.name) else {
                    continue;
                };
                let info = &tir.derives[i];
                if info.kind != DeriveKind::Relational || info.uses_client {
                    continue;
                }
                (
                    &info.name,
                    FnOrigin::RelDerive(i),
                    info.params.clone(),
                    &info.ret,
                    &d.body,
                )
            }
            _ => continue,
        };
        let map = match origin {
            FnOrigin::Mutation(_) => &prog.mutation_fns,
            FnOrigin::ServerAction(_) => &prog.action_fns,
            FnOrigin::Seed(_) => &prog.seed_fns,
            FnOrigin::Query(_) => &prog.query_fns,
            FnOrigin::Predicate(_) => &prog.predicate_fns,
            _ => &prog.rel_derive_fns,
        };
        let key = match origin {
            FnOrigin::Mutation(i)
            | FnOrigin::ServerAction(i)
            | FnOrigin::Seed(i)
            | FnOrigin::Query(i)
            | FnOrigin::Predicate(i)
            | FnOrigin::RelDerive(i) => i,
            _ => unreachable!(),
        };
        if map.contains_key(&key) {
            continue;
        }
        let f = FnLower::new(tir, &prog).lower_body(name, origin, &params, ret, body);
        let id = prog.functions.len();
        prog.functions.push(f);
        let map = match origin {
            FnOrigin::Mutation(_) => &mut prog.mutation_fns,
            FnOrigin::ServerAction(_) => &mut prog.action_fns,
            FnOrigin::Seed(_) => &mut prog.seed_fns,
            FnOrigin::Query(_) => &mut prog.query_fns,
            FnOrigin::Predicate(_) => &mut prog.predicate_fns,
            _ => &mut prog.rel_derive_fns,
        };
        map.insert(key, id);
    }

    for (c_idx, info) in tir.consts.iter().enumerate() {
        let Some(decl) = const_decls.get(info.name.as_str()) else {
            continue;
        };
        let mut fl = FnLower::new(tir, &prog);
        let mut body = Vec::new();
        let v = fl.expr(&decl.value, &mut body);
        body.push(Stmt::Return(Some(v)));
        let f = Function {
            name: info.name.clone(),
            origin: FnOrigin::ConstInit(c_idx),
            params: Vec::new(),
            locals: fl.locals,
            ret: nir_type(&info.ty),
            body,
        };
        let id = prog.functions.len();
        prog.functions.push(f);
        prog.consts.push(ConstEntry {
            name: info.name.clone(),
            ty: nir_type(&info.ty),
            init: id,
            value: None,
        });
    }

    for st in &tir.styles.styles {
        let f = lower_style(tir, vir, st);
        let id = prog.functions.len();
        prog.functions.push(f);
        prog.style_by_name
            .insert(st.name.clone(), prog.styles.len());
        prog.styles.push(StyleEntry {
            name: st.name.clone(),
            func: id,
            classes: StyleClasses::Dynamic,
        });
    }

    let mut targets: Vec<(&str, PolicyTarget)> = tir
        .policies
        .keys()
        .filter_map(|t| {
            let name = match t {
                PolicyTarget::Scope(i) => &tir.scopes[*i].name,
                PolicyTarget::Entity(i) => &tir.entities[*i].name,
                PolicyTarget::Component(i) => &tir.components[*i].name,
                PolicyTarget::Tag(i) => &tir.tags[*i].name,
                PolicyTarget::ServerAction(i) => &tir.server_actions[*i].name,
                PolicyTarget::Query(_) => return None,
            };
            Some((name.as_str(), *t))
        })
        .collect();
    targets.sort_by(|a, b| a.0.cmp(b.0));
    for (_, target) in targets {
        for (ri, rule) in tir.policies[&target].rules.iter().enumerate() {
            let Some(cond) = &rule.condition else {
                continue;
            };
            let env = rule_env(tir, target, rule);
            let mut fl = FnLower::new(tir, &prog);
            let params: Vec<LocalId> = env
                .iter()
                .map(|(n, t)| fl.declare(n, nir_type(t), false))
                .collect();
            let mut body = Vec::new();
            let v = fl.expr(cond, &mut body);
            body.push(Stmt::Return(Some(v)));
            let f = Function {
                name: format!("rule_{}_{ri}", tir_target_name(tir, target)),
                origin: FnOrigin::Fragment,
                params,
                locals: fl.locals,
                ret: Type::Bool,
                body,
            };
            prog.rule_fns.insert((target, ri), prog.functions.len());
            prog.functions.push(f);
        }
    }

    crate::nir_interp::fold_program(tir, &mut prog)?;
    crate::nir_own::run_program(tir, &mut prog);
    let (views, not_found) = crate::nir_view::lower_views(tir, vir, &prog);
    prog.views = views;
    prog.not_found = not_found;
    Ok(prog)
}

/// The name of a policy target's declaration.
pub fn tir_target_name(tir: &TirProgram, target: PolicyTarget) -> &str {
    match target {
        PolicyTarget::Scope(i) => &tir.scopes[i].name,
        PolicyTarget::Entity(i) => &tir.entities[i].name,
        PolicyTarget::Component(i) => &tir.components[i].name,
        PolicyTarget::Tag(i) => &tir.tags[i].name,
        PolicyTarget::ServerAction(i) => &tir.server_actions[i].name,
        PolicyTarget::Query(i) => &tir.queries[i].name,
    }
}

/// The parameters of a policy rule's function: a server action's arguments
/// (sorted by name), then the viewer for `for: Viewer` rules, then the
/// target row.
pub fn rule_env(
    tir: &TirProgram,
    target: PolicyTarget,
    rule: &ast::PolicyRule,
) -> Vec<(String, Ty)> {
    let (target_ty, mut env) = match target {
        PolicyTarget::Scope(i) => (Some(Ty::Scope(i)), Vec::new()),
        PolicyTarget::Entity(i) => (Some(Ty::Entity(i)), Vec::new()),
        PolicyTarget::Component(i) => (Some(Ty::Component(i)), Vec::new()),
        PolicyTarget::Tag(i) => (Some(tir.table_ty(tir.tags[i].target)), Vec::new()),
        PolicyTarget::ServerAction(i) => (None, tir.server_actions[i].params.clone()),
        PolicyTarget::Query(_) => (None, Vec::new()),
    };
    env.sort_by(|a, b| a.0.cmp(&b.0));
    let mut bind = |p: Option<&ast::Ident>, ty: Ty| {
        if let Some(p) = p
            && p.name != "_"
        {
            env.push((p.name.clone(), ty));
        }
    };
    let user = rule.audience == ast::PolicyAudience::User;
    match &target_ty {
        Some(tt) if user => {
            bind(rule.params.first(), Ty::Viewer);
            bind(rule.params.get(1), tt.clone());
        }
        Some(tt) => bind(rule.params.first(), tt.clone()),
        None if user => bind(rule.params.first(), Ty::Viewer),
        None => {}
    }
    env
}

fn lower_style(tir: &TirProgram, vir: &VirProgram, st: &crate::tir::CheckedStyle) -> Function {
    let mut fl = StyleLower {
        tir,
        vir,
        locals: Vec::new(),
        params: HashMap::new(),
    };
    let mut params = Vec::new();
    for (n, ty) in &st.params {
        let id = fl.locals.len();
        fl.locals.push(Local {
            name: n.clone(),
            ty: nir_type(ty),
            mutable: false,
        });
        fl.params.insert(n.clone(), id);
        params.push(id);
    }
    let cls = fl.locals.len();
    fl.locals.push(Local {
        name: "__cls".into(),
        ty: Type::List(Box::new(Type::String)),
        mutable: true,
    });
    let mut body = vec![Stmt::Let(
        cls,
        Expr::op(Type::List(Box::new(Type::String)), Op::MakeList, Vec::new()),
    )];
    fl.entries(&st.base_entries, CssLayer::Base, "", cls, &mut body);
    for overlay in &st.overlays {
        let (layer, pseudo) = style_state_layer_pseudo(overlay.cond);
        fl.entries(&overlay.entries, layer, pseudo, cls, &mut body);
    }
    body.push(Stmt::Return(Some(Expr::op(
        Type::String,
        Op::ListJoin,
        vec![
            Expr::local(Type::List(Box::new(Type::String)), cls),
            Expr::lit(Type::String, Value::Str(" ".into())),
        ],
    ))));
    Function {
        name: st.name.clone(),
        origin: FnOrigin::Style(tir.styles.style_by_name[&st.name]),
        params,
        locals: fl.locals,
        ret: Type::String,
        body,
    }
}

struct StyleLower<'a> {
    tir: &'a TirProgram,
    vir: &'a VirProgram,
    locals: Vec<Local>,
    params: HashMap<String, LocalId>,
}

impl StyleLower<'_> {
    fn entries(
        &mut self,
        entries: &[AstStyleEntry],
        layer: CssLayer,
        pseudo: &str,
        cls: LocalId,
        out: &mut Vec<Stmt>,
    ) {
        for entry in entries {
            match entry {
                AstStyleEntry::Prop(p) => {
                    self.prop(&p.name.name, &p.value, layer, pseudo, cls, out)
                }
                AstStyleEntry::Overlay { conds, entries, .. } => {
                    for cond in conds {
                        let kind = match (cond.enum_name.name.as_str(), cond.variant.name.as_str())
                        {
                            ("State", "Hover") => Some(ast::StyleStateKind::Hover),
                            ("State", "Focus") => Some(ast::StyleStateKind::Focus),
                            ("State", "Active") => Some(ast::StyleStateKind::Active),
                            ("State", "Disabled") => Some(ast::StyleStateKind::Disabled),
                            ("Media", "Print") => Some(ast::StyleStateKind::Print),
                            _ => None,
                        };
                        if let Some(kind) = kind {
                            let (sl, sp) = style_state_layer_pseudo(kind);
                            self.entries(entries, sl, sp, cls, out);
                        }
                    }
                }
                AstStyleEntry::If {
                    cond,
                    then_entries,
                    else_entries,
                    ..
                } => {
                    let c = self.cond(cond);
                    let mut t = Vec::new();
                    self.entries(then_entries, layer, pseudo, cls, &mut t);
                    let mut f = Vec::new();
                    if let Some(ee) = else_entries {
                        self.entries(ee, layer, pseudo, cls, &mut f);
                    }
                    out.push(Stmt::If(c, t, f));
                }
                AstStyleEntry::Case {
                    subject,
                    arms,
                    else_entries,
                    ..
                } => {
                    let AK::Var(name) = &subject.kind else {
                        panic!("style case subject is not a parameter");
                    };
                    let subj = self.params[name];
                    let Type::Enum(e_idx) = self.locals[subj].ty else {
                        panic!("style case subject is not an enum");
                    };
                    let mut nir_arms = Vec::new();
                    for arm in arms {
                        let pats = arm
                            .patterns
                            .iter()
                            .map(|p| match &p.kind {
                                PatternKind::EnumVariant { variant, .. } => {
                                    Pat::Variant(variant_index(self.tir, e_idx, &variant.name))
                                }
                                _ => Pat::Wildcard,
                            })
                            .collect();
                        let mut body = Vec::new();
                        self.entries(&arm.entries, layer, pseudo, cls, &mut body);
                        nir_arms.push(Arm { pats, body });
                    }
                    let default = else_entries.as_ref().map(|ee| {
                        let mut body = Vec::new();
                        self.entries(ee, layer, pseudo, cls, &mut body);
                        body
                    });
                    out.push(Stmt::Switch {
                        subject: subj,
                        arms: nir_arms,
                        default,
                    });
                }
            }
        }
    }

    fn cond(&self, e: &ast::Expr) -> Expr {
        match &e.kind {
            AK::Bool(b) => Expr::lit(Type::Bool, Value::Bool(*b)),
            AK::Var(name) => {
                let id = self.params[name];
                Expr::local(self.locals[id].ty.clone(), id)
            }
            AK::EnumVariant {
                enum_name, variant, ..
            } => {
                let e_idx = self.tir.enum_by_name[&enum_name.name];
                let v_idx = variant_index(self.tir, e_idx, &variant.name);
                Expr::lit(Type::Enum(e_idx), Value::Variant(v_idx, Vec::new()))
            }
            AK::Unary {
                op: UnaryOp::Not,
                expr,
            } => Expr::op(Type::Bool, Op::Not, vec![self.cond(expr)]),
            AK::Binary {
                op: BinaryOp::And,
                left,
                right,
            } => Expr::new(
                Type::Bool,
                ExprKind::And(Box::new(self.cond(left)), Box::new(self.cond(right))),
            ),
            AK::Binary {
                op: BinaryOp::Or,
                left,
                right,
            } => Expr::new(
                Type::Bool,
                ExprKind::Or(Box::new(self.cond(left)), Box::new(self.cond(right))),
            ),
            AK::Binary {
                op: BinaryOp::Eq,
                left,
                right,
            } => Expr::op(
                Type::Bool,
                Op::Eq(EqKind::Scalar),
                vec![self.cond(left), self.cond(right)],
            ),
            AK::Binary {
                op: BinaryOp::Ne,
                left,
                right,
            } => Expr::op(
                Type::Bool,
                Op::Ne(EqKind::Scalar),
                vec![self.cond(left), self.cond(right)],
            ),
            _ => panic!("invalid style condition expression at {:?}", e.span),
        }
    }

    fn push_decl(
        &self,
        layer: CssLayer,
        pseudo: &str,
        decl: &str,
        cls: LocalId,
        out: &mut Vec<Stmt>,
    ) {
        if let Some(c) = class_for(self.vir, layer, pseudo, decl) {
            out.push(Stmt::ListPush {
                local: cls,
                value: Expr::lit(Type::String, Value::Str(c.to_string())),
                owned: false,
            });
        }
    }

    fn prop(
        &mut self,
        name: &str,
        value: &ast::Expr,
        layer: CssLayer,
        pseudo: &str,
        cls: LocalId,
        out: &mut Vec<Stmt>,
    ) {
        match &value.kind {
            AK::If {
                cond,
                then_block,
                else_block,
            } => {
                let c = self.cond(cond);
                let mut t = Vec::new();
                if let Some(ast::Stmt {
                    kind: StmtKind::Expr(e),
                    ..
                }) = then_block.stmts.first()
                {
                    self.prop(name, e, layer, pseudo, cls, &mut t);
                }
                let mut f = Vec::new();
                if let Some(eb) = else_block
                    && let Some(ast::Stmt {
                        kind: StmtKind::Expr(e),
                        ..
                    }) = eb.stmts.first()
                {
                    self.prop(name, e, layer, pseudo, cls, &mut f);
                }
                out.push(Stmt::If(c, t, f));
            }
            AK::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.cond(cond);
                let mut t = Vec::new();
                self.prop(name, then_expr, layer, pseudo, cls, &mut t);
                let mut f = Vec::new();
                self.prop(name, else_expr, layer, pseudo, cls, &mut f);
                out.push(Stmt::If(c, t, f));
            }
            AK::NamedTuple(fields)
                if fields
                    .iter()
                    .any(|(_, v)| matches!(v.kind, AK::Ternary { .. })) =>
            {
                let lifted = lift_tuple_ternaries(value);
                self.prop(name, &lifted, layer, pseudo, cls, out);
            }
            _ => match name {
                "uppercase" if !matches!(value.kind, AK::Bool(_)) => {
                    let c = self.cond(value);
                    let mut t = Vec::new();
                    self.push_decl(layer, pseudo, "text-transform:uppercase", cls, &mut t);
                    let mut f = Vec::new();
                    self.push_decl(layer, pseudo, "text-transform:none", cls, &mut f);
                    out.push(Stmt::If(c, t, f));
                }
                "hide" if !matches!(value.kind, AK::Bool(_)) => {
                    let c = self.cond(value);
                    let mut t = Vec::new();
                    self.push_decl(layer, pseudo, "display:none", cls, &mut t);
                    out.push(Stmt::If(c, t, Vec::new()));
                }
                "keep_with_next" if !matches!(value.kind, AK::Bool(_)) => {
                    let c = self.cond(value);
                    let mut t = Vec::new();
                    self.push_decl(layer, pseudo, "break-after:avoid", cls, &mut t);
                    out.push(Stmt::If(c, t, Vec::new()));
                }
                _ => {
                    for decl in prop_to_css_decls(name, value) {
                        self.push_decl(layer, pseudo, &decl, cls, out);
                    }
                }
            },
        }
    }
}

/// The declared default of column `col` of `table`.
pub fn column_default(tir: &TirProgram, table: TableRef, col: &str) -> Option<ast::Expr> {
    let table_name = tir.table_name(table);
    for item in &tir.ast.items {
        let cols = match &item.kind {
            ast::ItemKind::Scope(s) if s.name.name == table_name => &s.columns,
            ast::ItemKind::Entity(e) if e.name.name == table_name => &e.columns,
            ast::ItemKind::Component(c) if c.name.name == table_name => &c.columns,
            _ => continue,
        };
        return cols
            .iter()
            .find(|c| c.name.name == col)
            .and_then(|c| c.default.clone());
    }
    None
}

/// What a fragment lowered at its emission site evaluates.
pub enum Fragment<'b> {
    /// An expression; the function returns its value.
    Expr(&'b ast::Expr),
    /// Statements; the function returns nothing.
    Stmts(&'b [ast::Stmt]),
}

/// Lowers a fragment whose free variables are `env` (its parameters, named
/// as at the emission site).
pub fn lower_fragment(
    tir: &TirProgram,
    prog: &NirProgram,
    env: &[(String, Ty)],
    body: Fragment<'_>,
) -> Function {
    let mut fl = FnLower::new(tir, prog);
    let params: Vec<LocalId> = env
        .iter()
        .map(|(n, t)| fl.declare(n, nir_type(t), false))
        .collect();
    let mut out = Vec::new();
    let ret = match body {
        Fragment::Expr(e) => {
            let v = fl.expr(e, &mut out);
            let ty = v.ty.clone();
            out.push(Stmt::Return(Some(v)));
            ty
        }
        Fragment::Stmts(stmts) => {
            fl.push_scope();
            fl.stmts(stmts, &mut out);
            fl.pop_scope();
            Type::Unit
        }
    };
    let mut f = Function {
        name: "__fragment".into(),
        origin: FnOrigin::Fragment,
        params,
        locals: fl.locals,
        ret,
        body: out,
    };
    crate::nir_interp::fold_function(tir, prog, &mut f);
    crate::nir_own::run(tir, prog, &mut f);
    f
}

/// The NIR pattern of `p` on a subject of type `sty` and, with `bind`, the
/// names it binds: each name, its type, and the projection of the subject.
pub fn case_pattern(
    tir: &TirProgram,
    prog: &NirProgram,
    p: &ast::Pattern,
    sty: &Type,
    bind: bool,
) -> (Pat, Vec<(String, Type, Op)>) {
    let mut fl = FnLower::new(tir, prog);
    let subj = fl.temp(sty.clone(), false);
    let pat = fl.pattern(p, sty);
    let mut body = Vec::new();
    if bind {
        fl.pattern_bindings(p, subj, sty, &mut body);
    }
    let bindings = body
        .into_iter()
        .filter_map(|s| match s {
            Stmt::Let(
                l,
                Expr {
                    ty,
                    kind: ExprKind::Op(op, _),
                },
            ) => Some((fl.locals[l].name.clone(), ty, op)),
            _ => None,
        })
        .collect();
    (pat, bindings)
}

/// The key type a sort compares: `T` of `T` or `Option<T>`.
fn sort_key_ty(t: &Type) -> Type {
    match t {
        Type::Option(i) => (**i).clone(),
        other => other.clone(),
    }
}

/// The items of a relational evaluator: single rows until the first `.join`,
/// then tuples `(_0, _1, ...)` of the active rows.
struct Items {
    list: Expr,
    ty: Type,
    active: Vec<Type>,
    tupled: bool,
}

impl FnLower<'_> {
    /// The active row `i` of `item`.
    fn active_row(&self, items: &Items, item: LocalId, i: usize) -> Expr {
        let it = Expr::local(items.ty.clone(), item);
        if items.tupled {
            Expr::op(items.active[i].clone(), Op::TupleField(i), vec![it])
        } else {
            it
        }
    }

    /// Declares stage binders over the active rows of `item` (and `extra`,
    /// a joined row, as the last binder).
    fn bind_rows(
        &mut self,
        names: &[String],
        items: &Items,
        item: LocalId,
        extra: Option<(LocalId, &Type)>,
        out: &mut Vec<Stmt>,
    ) {
        for (i, n) in names.iter().enumerate() {
            if n == "_" || self.scopes.last().is_some_and(|s| s.contains_key(n)) {
                continue;
            }
            let (e, ty) = if i < items.active.len() {
                (self.active_row(items, item, i), items.active[i].clone())
            } else if let Some((r, rt)) = extra {
                (Expr::local(rt.clone(), r), rt.clone())
            } else {
                continue;
            };
            let l = self.declare(n, ty, false);
            out.push(Stmt::Let(l, e));
        }
    }

    /// `list` sorted by the parallel key lists `keys` (one per spec).
    fn sort_multi(
        &mut self,
        items: &Items,
        specs: Vec<SortKey>,
        keys: Vec<LocalId>,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let mut args = vec![items.list.clone()];
        for k in &keys {
            args.push(Expr::local(self.locals[*k].ty.clone(), *k));
        }
        let sorted = Expr::op(
            Type::List(Box::new(items.ty.clone())),
            Op::ListSortMulti(specs),
            args,
        );
        self.hold(sorted, out)
    }

    /// Items sorted by the ids of their active rows (the total-order tie-breaker).
    fn tie_break(&mut self, items: &Items, out: &mut Vec<Stmt>) -> Expr {
        let mut ids = Vec::new();
        let mut specs = Vec::new();
        let item = self.temp(items.ty.clone(), false);
        let mut body = Vec::new();
        for (i, rt) in items.active.clone().iter().enumerate() {
            let Type::Row { table, .. } = rt else {
                continue;
            };
            let idt = Type::Id(*table);
            let l = self.temp(Type::List(Box::new(idt.clone())), true);
            out.push(Stmt::Let(
                l,
                Expr::op(Type::List(Box::new(idt.clone())), Op::MakeList, Vec::new()),
            ));
            let row = self.active_row(items, item, i);
            body.push(Stmt::ListPush {
                local: l,
                value: Expr::op(idt.clone(), Op::RowId, vec![row]),
                owned: false,
            });
            ids.push(l);
            specs.push(SortKey {
                ty: idt,
                desc: false,
                nulls_first: false,
            });
        }
        out.push(Stmt::For {
            var: item,
            list: items.list.clone(),
            body,
            span: None,
        });
        self.sort_multi(items, specs, ids, out)
    }

    /// A fresh list accumulator of `ty` items.
    fn acc(&mut self, ty: &Type, out: &mut Vec<Stmt>) -> LocalId {
        let lt = Type::List(Box::new(ty.clone()));
        let l = self.temp(lt.clone(), true);
        out.push(Stmt::Let(l, Expr::op(lt, Op::MakeList, Vec::new())));
        l
    }
}

/// Lowers the stages of relational chain `rq` (whose source rows have type
/// `row_ty`) to an evaluator over given rows returning `ret`. Parameters:
/// `env` (the variables its stages capture), `__rows` (the source rows after
/// scope, tag, and component filtering), and `__right<k>` (the rows of the
/// table of the `k`th `.join`). With `presorted`, `__rows` arrive in the
/// order of the chain's `.order` (which only `.where` stages precede) and
/// `id` tie-breaker, so the evaluator does not sort them.
pub fn lower_rel_eval(
    tir: &TirProgram,
    prog: &NirProgram,
    env: &[(String, Ty)],
    rq: &crate::tir::RelationalQuery,
    row_ty: &Ty,
    ret: &Ty,
    presorted: bool,
) -> Function {
    use crate::tir::{RelSourceKind, RelStage};
    let mut fl = FnLower::new(tir, prog);
    let mut params: Vec<LocalId> = env
        .iter()
        .map(|(n, t)| fl.declare(n, nir_type(t), false))
        .collect();
    let row = nir_type(row_ty);
    let rows = fl.declare("__rows", Type::List(Box::new(row.clone())), false);
    params.push(rows);
    let mut rights = Vec::new();
    for st in &rq.stages {
        if let RelStage::Join { target, .. } = st {
            let name = format!("__right{}", rights.len());
            let l = fl.declare(&name, Type::List(Box::new(Type::row(*target))), false);
            params.push(l);
            rights.push(l);
        }
    }
    let ret_ty = nir_type(ret);
    let mut out = Vec::new();
    let mut items = Items {
        list: Expr::local(Type::List(Box::new(row.clone())), rows),
        ty: row.clone(),
        active: vec![row],
        tupled: false,
    };
    let mut sorted = presorted || matches!(rq.source.kind, RelSourceKind::Derive { .. });
    let mut projected = false;
    let distinct = rq
        .stages
        .iter()
        .any(|s| matches!(s, RelStage::Distinct { .. }));
    let mut joins = 0;
    let mut result: Option<Expr> = None;
    for st in &rq.stages {
        match st {
            RelStage::Where {
                params: ps, cond, ..
            } => {
                let acc = fl.acc(&items.ty, &mut out);
                let item = fl.temp(items.ty.clone(), false);
                let mut body = Vec::new();
                fl.push_scope();
                fl.bind_rows(ps, &items, item, None, &mut body);
                let c = fl.expr(cond, &mut body);
                fl.pop_scope();
                body.push(Stmt::If(
                    c,
                    vec![Stmt::ListPush {
                        local: acc,
                        value: Expr::local(items.ty.clone(), item),
                        owned: false,
                    }],
                    Vec::new(),
                ));
                out.push(Stmt::For {
                    var: item,
                    list: items.list.clone(),
                    body,
                    span: Some(rq.span),
                });
                items.list = Expr::local(Type::List(Box::new(items.ty.clone())), acc);
            }
            RelStage::Join {
                target,
                params: ps,
                on,
                ..
            } => {
                let rt = Type::row(*target);
                let mut right = Expr::local(Type::List(Box::new(rt.clone())), rights[joins]);
                joins += 1;
                if sorted {
                    let right_items = Items {
                        list: right.clone(),
                        ty: rt.clone(),
                        active: vec![rt.clone()],
                        tupled: false,
                    };
                    right = fl.tie_break(&right_items, &mut out);
                }
                let mut active = items.active.clone();
                active.push(rt.clone());
                let tup = Type::Tuple(
                    active
                        .iter()
                        .enumerate()
                        .map(|(i, t)| (format!("_{i}"), t.clone()))
                        .collect(),
                );
                let acc = fl.acc(&tup, &mut out);
                let item = fl.temp(items.ty.clone(), false);
                let r = fl.temp(rt.clone(), false);
                let mut inner = Vec::new();
                fl.push_scope();
                fl.bind_rows(ps, &items, item, Some((r, &rt)), &mut inner);
                let c = fl.expr(on, &mut inner);
                fl.pop_scope();
                let mut fields: Vec<Expr> = (0..items.active.len())
                    .map(|i| fl.active_row(&items, item, i))
                    .collect();
                fields.push(Expr::local(rt.clone(), r));
                inner.push(Stmt::If(
                    c,
                    vec![Stmt::ListPush {
                        local: acc,
                        value: Expr::op(tup.clone(), Op::MakeTuple, fields),
                        owned: false,
                    }],
                    Vec::new(),
                ));
                out.push(Stmt::For {
                    var: item,
                    list: items.list.clone(),
                    body: vec![Stmt::For {
                        var: r,
                        list: right,
                        body: inner,
                        span: Some(rq.span),
                    }],
                    span: Some(rq.span),
                });
                items = Items {
                    list: Expr::local(Type::List(Box::new(tup.clone())), acc),
                    ty: tup,
                    active,
                    tupled: true,
                };
            }
            RelStage::Order { keys, .. } => {
                if presorted && joins == 0 {
                    sorted = true;
                    continue;
                }
                let mut lists = Vec::new();
                let mut specs = Vec::new();
                let item = fl.temp(items.ty.clone(), false);
                let mut body = Vec::new();
                fl.push_scope();
                for k in keys {
                    let kty = fl.ty(&k.expr);
                    let l = fl.acc(&kty, &mut out);
                    fl.bind_rows(&k.params, &items, item, None, &mut body);
                    let v = fl.expr(&k.expr, &mut body);
                    body.push(Stmt::ListPush {
                        local: l,
                        value: v,
                        owned: false,
                    });
                    lists.push(l);
                    specs.push(SortKey {
                        ty: sort_key_ty(&kty),
                        desc: k.desc,
                        nulls_first: k.nulls == Some(ast::NullsOrder::First),
                    });
                }
                fl.pop_scope();
                // Distinct tuples: the projected fields no key names, in
                // order, ascending with `None` last.
                if distinct
                    && projected
                    && let Type::Tuple(fields) = items.ty.clone()
                {
                    let named: Vec<&str> = keys
                        .iter()
                        .filter_map(|k| match &k.expr.kind {
                            ast::ExprKind::Field { target, field }
                                if matches!(&target.kind, ast::ExprKind::Var(p) if k.params.first() == Some(p)) =>
                            {
                                Some(field.name.as_str())
                            }
                            _ => None,
                        })
                        .collect();
                    for (fi, (fname, fty)) in fields.iter().enumerate() {
                        if named.contains(&fname.as_str()) {
                            continue;
                        }
                        let l = fl.acc(fty, &mut out);
                        let it = Expr::local(items.ty.clone(), item);
                        body.push(Stmt::ListPush {
                            local: l,
                            value: Expr::op(fty.clone(), Op::TupleField(fi), vec![it]),
                            owned: false,
                        });
                        lists.push(l);
                        specs.push(SortKey {
                            ty: sort_key_ty(fty),
                            desc: false,
                            nulls_first: false,
                        });
                    }
                }
                for (i, rt) in items.active.clone().iter().enumerate() {
                    let Type::Row { table, .. } = rt else {
                        continue;
                    };
                    let idt = Type::Id(*table);
                    let l = fl.acc(&idt, &mut out);
                    let r = fl.active_row(&items, item, i);
                    body.push(Stmt::ListPush {
                        local: l,
                        value: Expr::op(idt.clone(), Op::RowId, vec![r]),
                        owned: false,
                    });
                    lists.push(l);
                    specs.push(SortKey {
                        ty: idt,
                        desc: false,
                        nulls_first: false,
                    });
                }
                out.push(Stmt::For {
                    var: item,
                    list: items.list.clone(),
                    body,
                    span: Some(rq.span),
                });
                items.list = fl.sort_multi(&items, specs, lists, &mut out);
                sorted = true;
            }
            RelStage::Offset { count, .. } | RelStage::Limit { count, .. } => {
                if !sorted && !projected {
                    items.list = fl.tie_break(&items, &mut out);
                    sorted = true;
                }
                let n = fl.expr(count, &mut out);
                let check = if matches!(st, RelStage::Offset { .. }) {
                    Op::CheckOffset
                } else {
                    Op::CheckLimit
                };
                let n = Expr::op(Type::Int, check, vec![n]);
                let n = fl.hold(n, &mut out);
                let len = Expr::op(Type::Int, Op::ListLen, vec![items.list.clone()]);
                let len = fl.hold(len, &mut out);
                let at = Expr::op(Type::Int, Op::IntMin, vec![n, len.clone()]);
                let (a, b) = if matches!(st, RelStage::Offset { .. }) {
                    (at, len)
                } else {
                    (Expr::lit(Type::Int, Value::Int(0)), at)
                };
                let sliced = Expr::op(
                    Type::List(Box::new(items.ty.clone())),
                    Op::ListSlice,
                    vec![items.list.clone(), a, b],
                );
                items.list = fl.hold(sliced, &mut out);
            }
            RelStage::Select {
                params: ps, fields, ..
            } => {
                if !sorted && !projected {
                    items.list = fl.tie_break(&items, &mut out);
                    sorted = true;
                }
                let tup = Type::Tuple(fields.iter().map(|(n, e)| (n.clone(), fl.ty(e))).collect());
                let acc = fl.acc(&tup, &mut out);
                let item = fl.temp(items.ty.clone(), false);
                let mut body = Vec::new();
                fl.push_scope();
                fl.bind_rows(ps, &items, item, None, &mut body);
                let vs: Vec<Expr> = fields.iter().map(|(_, e)| fl.expr(e, &mut body)).collect();
                fl.pop_scope();
                body.push(Stmt::ListPush {
                    local: acc,
                    value: Expr::op(tup.clone(), Op::MakeTuple, vs),
                    owned: false,
                });
                out.push(Stmt::For {
                    var: item,
                    list: items.list.clone(),
                    body,
                    span: Some(rq.span),
                });
                items.list = Expr::local(Type::List(Box::new(tup.clone())), acc);
                items.ty = tup.clone();
                items.active = vec![tup];
                items.tupled = false;
                projected = true;
            }
            RelStage::Distinct { .. } => {
                let ty = Type::List(Box::new(items.ty.clone()));
                let distinct = Expr::op(ty, Op::ListDistinct, vec![items.list.clone()]);
                items.list = fl.hold(distinct, &mut out);
                // Distinct tuples in the order of their fields, ascending
                // with `None` last; a later `.order` sorts again.
                if let Type::Tuple(fields) = items.ty.clone() {
                    let item = fl.temp(items.ty.clone(), false);
                    let mut body = Vec::new();
                    let mut lists = Vec::new();
                    let mut specs = Vec::new();
                    for (fi, (_, fty)) in fields.iter().enumerate() {
                        let l = fl.acc(fty, &mut out);
                        let it = Expr::local(items.ty.clone(), item);
                        body.push(Stmt::ListPush {
                            local: l,
                            value: Expr::op(fty.clone(), Op::TupleField(fi), vec![it]),
                            owned: false,
                        });
                        lists.push(l);
                        specs.push(SortKey {
                            ty: sort_key_ty(fty),
                            desc: false,
                            nulls_first: false,
                        });
                    }
                    out.push(Stmt::For {
                        var: item,
                        list: items.list.clone(),
                        body,
                        span: Some(rq.span),
                    });
                    items.list = fl.sort_multi(&items, specs, lists, &mut out);
                    sorted = true;
                }
            }
            RelStage::First { .. } => {
                if !sorted && !projected {
                    items.list = fl.tie_break(&items, &mut out);
                }
                let first = Expr::op(
                    Type::Option(Box::new(items.ty.clone())),
                    Op::ListFirst,
                    vec![items.list.clone()],
                );
                if projected || !items.tupled {
                    result = Some(first);
                } else {
                    let first = fl.hold(first, &mut out);
                    let r = fl.temp(ret_ty.clone(), true);
                    out.push(Stmt::Decl(r));
                    let payload = Expr::op(items.ty.clone(), Op::OptPayload, vec![first.clone()]);
                    let row0 = Expr::op(items.active[0].clone(), Op::TupleField(0), vec![payload]);
                    out.push(Stmt::If(
                        Expr::op(Type::Bool, Op::OptIsSome, vec![first]),
                        vec![Stmt::Assign(
                            r,
                            Expr::op(ret_ty.clone(), Op::OptSome, vec![row0]),
                        )],
                        vec![Stmt::Assign(r, Expr::lit(ret_ty.clone(), Value::None))],
                    ));
                    result = Some(Expr::local(ret_ty.clone(), r));
                }
                break;
            }
            RelStage::Any {
                params: ps, cond, ..
            } => {
                match cond {
                    None => {
                        let len = Expr::op(Type::Int, Op::ListLen, vec![items.list.clone()]);
                        result = Some(Expr::op(
                            Type::Bool,
                            Op::Cmp(CmpKind::Int, CmpOp::Gt),
                            vec![len, Expr::lit(Type::Int, Value::Int(0))],
                        ));
                    }
                    Some(c) => {
                        let found = fl.temp(Type::Bool, true);
                        out.push(Stmt::Let(found, Expr::lit(Type::Bool, Value::Bool(false))));
                        let item = fl.temp(items.ty.clone(), false);
                        let mut body = Vec::new();
                        fl.push_scope();
                        fl.bind_rows(ps, &items, item, None, &mut body);
                        let v = fl.expr(c, &mut body);
                        fl.pop_scope();
                        body.push(Stmt::If(
                            v,
                            vec![
                                Stmt::Assign(found, Expr::lit(Type::Bool, Value::Bool(true))),
                                Stmt::Break,
                            ],
                            Vec::new(),
                        ));
                        out.push(Stmt::For {
                            var: item,
                            list: items.list.clone(),
                            body,
                            span: Some(rq.span),
                        });
                        result = Some(Expr::local(Type::Bool, found));
                    }
                }
                break;
            }
            RelStage::Count { .. } => {
                result = Some(Expr::op(Type::Int, Op::ListLen, vec![items.list.clone()]));
                break;
            }
        }
    }
    let result = match result {
        Some(r) => r,
        None => {
            if !sorted && !projected {
                items.list = fl.tie_break(&items, &mut out);
            }
            if projected || !items.tupled {
                items.list.clone()
            } else {
                let row0 = items.active[0].clone();
                let acc = fl.acc(&row0, &mut out);
                let item = fl.temp(items.ty.clone(), false);
                let v = fl.active_row(&items, item, 0);
                out.push(Stmt::For {
                    var: item,
                    list: items.list.clone(),
                    body: vec![Stmt::ListPush {
                        local: acc,
                        value: v,
                        owned: false,
                    }],
                    span: Some(rq.span),
                });
                Expr::local(Type::List(Box::new(row0)), acc)
            }
        }
    };
    out.push(Stmt::Return(Some(result)));
    let mut f = Function {
        name: "__rel".into(),
        origin: FnOrigin::RelEval,
        params,
        locals: fl.locals,
        ret: ret_ty,
        body: out,
    };
    crate::nir_interp::fold_function(tir, prog, &mut f);
    crate::nir_own::run(tir, prog, &mut f);
    f
}

pub fn variant_index(tir: &TirProgram, e_idx: usize, name: &str) -> usize {
    tir.enums[e_idx]
        .variants
        .iter()
        .position(|v| v.name == name)
        .unwrap_or_else(|| panic!("unknown variant `{name}`"))
}

struct FnLower<'a> {
    tir: &'a TirProgram,
    prog: &'a NirProgram,
    locals: Vec<Local>,
    scopes: Vec<HashMap<String, LocalId>>,
}

impl<'a> FnLower<'a> {
    fn new(tir: &'a TirProgram, prog: &'a NirProgram) -> FnLower<'a> {
        FnLower {
            tir,
            prog,
            locals: Vec::new(),
            scopes: vec![HashMap::new()],
        }
    }

    fn lower_body(
        mut self,
        name: &str,
        origin: FnOrigin,
        params: &[(String, Ty)],
        ret: &Ty,
        body: &ast::Block,
    ) -> Function {
        let mut ps = Vec::new();
        for (n, t) in params {
            let id = self.declare(n, nir_type(t), false);
            ps.push(id);
        }
        let mut out = Vec::new();
        let ret_ty = nir_type(ret);
        if ret_ty == Type::Unit {
            for s in &body.stmts {
                self.stmt(s, &mut out);
            }
        } else if let Some(v) = self.block_value(body, &mut out) {
            if v.ty == Type::Never {
                out.push(Stmt::Expr(v));
            } else {
                out.push(Stmt::Return(Some(v)));
            }
        }
        Function {
            name: name.to_string(),
            origin,
            params: ps,
            locals: self.locals,
            ret: ret_ty,
            body: out,
        }
    }

    // ---- locals and scopes ----

    fn declare(&mut self, name: &str, ty: Type, mutable: bool) -> LocalId {
        let id = self.locals.len();
        self.locals.push(Local {
            name: name.to_string(),
            ty,
            mutable,
        });
        self.scopes.last_mut().unwrap().insert(name.to_string(), id);
        id
    }

    fn temp(&mut self, ty: Type, mutable: bool) -> LocalId {
        let id = self.locals.len();
        self.locals.push(Local {
            name: format!("__t{id}"),
            ty,
            mutable,
        });
        id
    }

    fn lookup(&self, name: &str) -> Option<LocalId> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn ty(&self, e: &ast::Expr) -> Type {
        match self.tir.expr_types.get(&e.span) {
            Some(t) => nir_type(t),
            None => panic!("expression at {:?} has no checked type", e.span),
        }
    }

    /// Binds `e` to a local unless it already is one or a literal.
    fn hold(&mut self, e: Expr, out: &mut Vec<Stmt>) -> Expr {
        match e.kind {
            ExprKind::Local(_) | ExprKind::Lit(_) => e,
            _ => {
                let t = self.temp(e.ty.clone(), false);
                let ty = e.ty.clone();
                out.push(Stmt::Let(t, e));
                Expr::local(ty, t)
            }
        }
    }

    // ---- statements ----

    fn stmts(&mut self, stmts: &[ast::Stmt], out: &mut Vec<Stmt>) {
        for s in stmts {
            self.stmt(s, out);
        }
    }

    fn scoped_stmts(&mut self, stmts: &[ast::Stmt]) -> Vec<Stmt> {
        self.push_scope();
        let mut out = Vec::new();
        self.stmts(stmts, &mut out);
        self.pop_scope();
        out
    }

    /// Lowers a block whose last statement is its value. Returns `None` for
    /// blocks that end in a statement with no value.
    fn block_value(&mut self, block: &ast::Block, out: &mut Vec<Stmt>) -> Option<Expr> {
        let n = block.stmts.len();
        for (i, s) in block.stmts.iter().enumerate() {
            if i + 1 < n {
                self.stmt(s, out);
                continue;
            }
            match &s.kind {
                StmtKind::Expr(e)
                    if !self.tir.entity_ops.contains_key(&e.span)
                        && !self.tir.map_mut_ops.contains_key(&e.span) =>
                {
                    return Some(self.expr(e, out));
                }
                _ => {
                    self.stmt(s, out);
                    return None;
                }
            }
        }
        None
    }

    fn stmt(&mut self, s: &ast::Stmt, out: &mut Vec<Stmt>) {
        match &s.kind {
            StmtKind::Assign {
                target,
                ty: ann,
                op,
                value,
            } => match target {
                AssignTarget::Local(id) if id.name == "_" => {
                    let v = if let AK::Spawn { target, args } = &value.kind {
                        self.spawn_effect(target, args, out)
                    } else {
                        self.expr(value, out)
                    };
                    out.push(Stmt::Expr(v));
                }
                AssignTarget::Local(id) => {
                    let v = if let AK::Spawn { target, args } = &value.kind {
                        self.spawn_effect(target, args, out)
                    } else {
                        self.expr(value, out)
                    };
                    if let Some(local) = self.lookup(&id.name) {
                        out.push(Stmt::Assign(local, v));
                    } else {
                        let ty = match ann {
                            Some(t) => {
                                let mut errs = Vec::new();
                                nir_type(&crate::check::resolve_type(self.tir, t, &mut errs))
                            }
                            None => v.ty.clone(),
                        };
                        let mutable = *op == ast::AssignOp::MutAssign
                            || *self.tir.local_mutated.get(&id.span).unwrap_or(&false);
                        let local = self.declare(&id.name, ty, mutable);
                        out.push(Stmt::Let(local, v));
                    }
                }
                AssignTarget::ResourceField { resource, field } => {
                    let r_idx = self.tir.client_resource_by_name[&resource.name];
                    let _ = op;
                    let v = self.expr(value, out);
                    out.push(Stmt::Expr(Expr::new(
                        Type::Unit,
                        ExprKind::Effect(
                            Effect::ResourceWrite {
                                resource: r_idx,
                                field: field.name.clone(),
                            },
                            vec![v],
                        ),
                    )));
                }
            },
            StmtKind::Return { commit, value: e } => {
                let v = e.as_ref().map(|e| self.expr(e, out));
                if *commit {
                    out.push(Stmt::ReturnCommit(
                        v.unwrap_or_else(|| Expr::lit(Type::Unit, Value::Unit)),
                    ));
                } else {
                    out.push(Stmt::Return(v));
                }
            }
            StmtKind::Break => out.push(Stmt::Break),
            StmtKind::Next => out.push(Stmt::Next),
            StmtKind::While { cond, body } => {
                let mut pre = Vec::new();
                let c = self.expr(cond, &mut pre);
                let b = self.scoped_stmts(&body.stmts);
                if pre.is_empty() {
                    out.push(Stmt::While(c, b, Some(s.span)));
                } else {
                    pre.push(Stmt::If(
                        Expr::op(Type::Bool, Op::Not, vec![c]),
                        vec![Stmt::Break],
                        Vec::new(),
                    ));
                    pre.extend(b);
                    out.push(Stmt::While(
                        Expr::lit(Type::Bool, Value::Bool(true)),
                        pre,
                        Some(s.span),
                    ));
                }
            }
            StmtKind::Each {
                collection,
                binding,
                body,
                ..
            } => self.each(collection, binding, body, s.span, out),
            StmtKind::AddTag { tag, target } => {
                let t_idx = self.tir.tag_by_name[&tag.name];
                self.tag_write(Effect::TagAdd(t_idx), t_idx, target, out);
            }
            StmtKind::Remove { item, target } if self.tir.tag_by_name.contains_key(&item.name) => {
                let t_idx = self.tir.tag_by_name[&item.name];
                self.tag_write(Effect::TagRemove(t_idx), t_idx, target, out);
            }
            StmtKind::ClearTag { tag } => {
                let t_idx = self.tir.tag_by_name[&tag.name];
                out.push(Stmt::Expr(Expr::new(
                    Type::Unit,
                    ExprKind::Effect(Effect::TagClear(t_idx), Vec::new()),
                )));
            }
            StmtKind::Navigate { target } => {
                let t = self.expr(target, out);
                out.push(Stmt::Expr(Expr::new(
                    Type::Unit,
                    ExprKind::Effect(Effect::Navigate, vec![t]),
                )));
            }
            StmtKind::Expr(e) => self.expr_stmt(e, out),
            StmtKind::Update { target, args } => self.update(target, args, out),
            StmtKind::Despawn { target } => self.despawn(target, out),
            StmtKind::SetComponent {
                component,
                target,
                args,
            } => {
                let c_idx = self.tir.component_by_name[&component.name];
                self.set_component(c_idx, target, args, out);
            }
            StmtKind::Remove { item, target } => {
                let c_idx = self.tir.component_by_name[&item.name];
                self.target_write(TableRef::Component(c_idx), WriteKind::Delete, target, out);
            }
            StmtKind::Element { .. } => {
                panic!(
                    "statement at {:?} is not lowered to NIR in this context",
                    s.span
                )
            }
            StmtKind::OnKey { .. } => {}
        }
    }

    /// The table a row or id expression refers to.
    fn table_of(&self, ty: &Type) -> TableRef {
        match ty {
            Type::Row { table, .. } | Type::Id(table) => *table,
            other => panic!("no table for {other:?}"),
        }
    }

    /// Binds a write operand to a local unless it is a local, a literal, or the instant.
    fn operand(&mut self, e: Expr, out: &mut Vec<Stmt>) -> Expr {
        match e.kind {
            ExprKind::Effect(Effect::Now, _) => e,
            _ => self.hold(e, out),
        }
    }

    fn now(&self) -> Expr {
        Expr::new(Type::Instant, ExprKind::Effect(Effect::Now, Vec::new()))
    }

    fn null_of(&self, ty: &Ty) -> Expr {
        Expr::lit(Type::Option(Box::new(nir_type(ty))), Value::None)
    }

    /// Named arguments lowered in source order, each bound to an operand.
    fn named_operands(&mut self, args: &[CallArg], out: &mut Vec<Stmt>) -> HashMap<String, Expr> {
        let mut provided = HashMap::new();
        for a in args {
            if let Some(k) = &a.name {
                let v = self.expr(&a.value, out);
                let v = self.operand(v, out);
                provided.insert(k.name.clone(), v);
            }
        }
        provided
    }

    /// The value written to each column: the argument, the instant for a
    /// `stamped` column, the column default, or `None`.
    fn column_values(
        &mut self,
        table: TableRef,
        provided: &mut HashMap<String, Expr>,
        out: &mut Vec<Stmt>,
    ) -> (Vec<String>, Vec<Expr>) {
        let cols = self.tir.table_columns(table).to_vec();
        let mut names = Vec::new();
        let mut vals = Vec::new();
        for col in &cols {
            let v = if col.modifier == ColumnModifier::Stamped {
                self.now()
            } else if let Some(v) = provided.remove(&col.name) {
                v
            } else if let Some(d) = column_default(self.tir, table, &col.name) {
                let v = self.expr(&d, out);
                self.operand(v, out)
            } else {
                self.null_of(&col.ty)
            };
            names.push(col.name.clone());
            vals.push(v);
        }
        (names, vals)
    }

    fn write(&self, table: TableRef, kind: WriteKind, cols: Vec<String>, args: Vec<Expr>) -> Stmt {
        Stmt::Expr(Expr::new(
            Type::Unit,
            ExprKind::Effect(Effect::RowWrite { table, kind, cols }, args),
        ))
    }

    fn spawn_effect(&mut self, target: &ast::Ident, args: &[CallArg], out: &mut Vec<Stmt>) -> Expr {
        let table = match self.tir.scope_by_name.get(&target.name) {
            Some(&s) => TableRef::Scope(s),
            None => TableRef::Entity(self.tir.entity_by_name[&target.name]),
        };
        let scoped = matches!(table, TableRef::Entity(e) if self.tir.entities[e].scope.is_some());
        let mut provided = self.named_operands(args, out);
        let mut ops = vec![provided.remove("id").expect("spawn `id`")];
        if scoped {
            let sc = provided
                .remove("scope")
                .unwrap_or_else(|| Expr::lit(Type::Option(Box::new(Type::Unit)), Value::None));
            ops.push(sc);
        }
        let (cols, vals) = self.column_values(table, &mut provided, out);
        ops.extend(vals);
        Expr::new(
            Type::row(table),
            ExprKind::Effect(
                Effect::RowWrite {
                    table,
                    kind: WriteKind::Insert,
                    cols,
                },
                ops,
            ),
        )
    }

    fn update(&mut self, target: &ast::Expr, args: &[CallArg], out: &mut Vec<Stmt>) {
        let t = self.expr(target, out);
        let t = self.operand(t, out);
        let table = self.table_of(&t.ty);
        let mut provided = self.named_operands(args, out);
        let mut cols = Vec::new();
        let mut ops = vec![t];
        let table_cols = self.tir.table_columns(table).to_vec();
        for col in &table_cols {
            if col.modifier != ColumnModifier::Stamped
                && let Some(v) = provided.remove(&col.name)
            {
                cols.push(col.name.clone());
                ops.push(v);
            }
        }
        for col in &table_cols {
            if col.modifier == ColumnModifier::Stamped {
                cols.push(col.name.clone());
                ops.push(self.now());
            }
        }
        out.push(self.write(table, WriteKind::Update, cols, ops));
    }

    fn despawn(&mut self, target: &ast::Expr, out: &mut Vec<Stmt>) {
        let t = self.expr(target, out);
        let t = self.operand(t, out);
        let table = self.table_of(&t.ty);
        out.push(self.write(table, WriteKind::Delete, Vec::new(), vec![t]));
    }

    fn set_component(
        &mut self,
        c_idx: usize,
        target: &ast::Expr,
        args: &[CallArg],
        out: &mut Vec<Stmt>,
    ) {
        let t = self.expr(target, out);
        let t = self.operand(t, out);
        let mut provided = self.named_operands(args, out);
        let table = TableRef::Component(c_idx);
        let (cols, vals) = self.column_values(table, &mut provided, out);
        let mut ops = vec![t];
        ops.extend(vals);
        out.push(self.write(table, WriteKind::Insert, cols, ops));
    }

    /// A write whose only operand is the target row: component removal and
    /// synced tag writes.
    fn target_write(
        &mut self,
        table: TableRef,
        kind: WriteKind,
        target: &ast::Expr,
        out: &mut Vec<Stmt>,
    ) {
        let t = self.expr(target, out);
        let t = self.operand(t, out);
        out.push(self.write(table, kind, Vec::new(), vec![t]));
    }

    fn ensure(&mut self, e: &ast::Expr, args: &[CallArg], out: &mut Vec<Stmt>) -> Expr {
        let op = self.tir.ensure_ops[&e.span].clone();
        let mut provided = self.named_operands(args, out);
        let mut cols = Vec::new();
        let mut ops = Vec::new();
        for key in ["id", "scope"] {
            if let Some(v) = provided.remove(key) {
                cols.push(key.to_string());
                ops.push(v);
            }
        }
        for col in self.tir.table_columns(op.target).to_vec() {
            if col.modifier == ColumnModifier::Stamped {
                continue;
            }
            let v = match provided.remove(&col.name) {
                Some(v) => v,
                None => match column_default(self.tir, op.target, &col.name) {
                    Some(d) => {
                        let v = self.expr(&d, out);
                        self.operand(v, out)
                    }
                    None => continue,
                },
            };
            cols.push(col.name.clone());
            ops.push(v);
        }
        Expr::new(
            self.ty(e),
            ExprKind::Effect(
                Effect::EnsureRow {
                    span: e.span,
                    table: op.target,
                    cols,
                },
                ops,
            ),
        )
    }

    fn tag_write(&mut self, eff: Effect, t_idx: usize, target: &ast::Expr, out: &mut Vec<Stmt>) {
        if self.tir.tags[t_idx].tier != TagTier::Client {
            let kind = if matches!(eff, Effect::TagAdd(_)) {
                WriteKind::Insert
            } else {
                WriteKind::Delete
            };
            self.target_write(TableRef::Tag(t_idx), kind, target, out);
            return;
        }
        let t = self.expr(target, out);
        let id = self.to_id(t);
        out.push(Stmt::Expr(Expr::new(
            Type::Unit,
            ExprKind::Effect(eff, vec![id]),
        )));
    }

    /// A row as its `Id`; an `Id` unchanged.
    fn to_id(&self, e: Expr) -> Expr {
        match &e.ty {
            Type::Row { table, .. } => Expr::op(Type::Id(*table), Op::RowId, vec![e]),
            _ => e,
        }
    }

    fn named_args(
        &mut self,
        params: &[(String, Ty)],
        args: &[CallArg],
        out: &mut Vec<Stmt>,
    ) -> (Vec<String>, Vec<Expr>) {
        let vals = self.ordered_args(params, args, out);
        let mut keys = Vec::with_capacity(params.len());
        let mut out_vals = Vec::with_capacity(params.len());
        for ((name, ty), v) in params.iter().zip(vals) {
            let is_ref = matches!(ty, Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_));
            keys.push(name.clone());
            out_vals.push(if is_ref { self.to_id(v) } else { v });
        }
        (keys, out_vals)
    }

    fn expr_stmt(&mut self, e: &ast::Expr, out: &mut Vec<Stmt>) {
        if let Some(&op) = self.tir.entity_ops.get(&e.span) {
            match (op, &e.kind) {
                (EntityOp::AddTag { tag_idx }, AK::MethodCall { target, .. }) => {
                    self.tag_write(Effect::TagAdd(tag_idx), tag_idx, target, out)
                }
                (EntityOp::RemoveTag { tag_idx }, AK::MethodCall { target, .. }) => {
                    self.tag_write(Effect::TagRemove(tag_idx), tag_idx, target, out)
                }
                (EntityOp::ClearClientTag { tag_idx }, _) => out.push(Stmt::Expr(Expr::new(
                    Type::Unit,
                    ExprKind::Effect(Effect::TagClear(tag_idx), Vec::new()),
                ))),
                (EntityOp::Update { .. }, AK::MethodCall { target, args, .. }) => {
                    self.update(target, args, out)
                }
                (
                    EntityOp::Despawn { .. },
                    AK::Field { target, .. } | AK::MethodCall { target, .. },
                ) => self.despawn(target, out),
                (EntityOp::AddComponent { comp_idx }, AK::MethodCall { target, args, .. }) => {
                    let comp_args = match args.first().map(|a| &a.value.kind) {
                        Some(AK::Call { args: cargs, .. }) => cargs.as_slice(),
                        _ => &[],
                    };
                    self.set_component(comp_idx, target, comp_args, out)
                }
                (EntityOp::RemoveComponent { comp_idx }, AK::MethodCall { target, .. }) => self
                    .target_write(
                        TableRef::Component(comp_idx),
                        WriteKind::Delete,
                        target,
                        out,
                    ),
                _ => panic!(
                    "entity operation at {:?} is not lowered to NIR in this context",
                    e.span
                ),
            }
            return;
        }
        if let Some(&op) = self.tir.map_mut_ops.get(&e.span)
            && let AK::MethodCall { target, args, .. } = &e.kind
            && let AK::Var(vname) = &target.kind
        {
            let local = self.lookup(vname).expect("map local");
            match op {
                MapMutOp::Set => {
                    let k = self.expr(&args[0].value, out);
                    let v = self.expr(&args[1].value, out);
                    out.push(Stmt::MapSet {
                        local,
                        key: k,
                        value: v,
                        owned: false,
                    });
                }
                MapMutOp::Remove => {
                    let k = self.expr(&args[0].value, out);
                    out.push(Stmt::MapRemove {
                        local,
                        key: k,
                        owned: false,
                    });
                }
            }
            return;
        }
        match &e.kind {
            AK::MethodCall {
                target,
                method,
                args,
                ..
            } if method.name == "push!" && matches!(target.kind, AK::Var(_)) => {
                let AK::Var(vname) = &target.kind else {
                    unreachable!()
                };
                if let Some(local) = self.lookup(vname) {
                    let v = self.expr(&args[0].value, out);
                    out.push(Stmt::ListPush {
                        local,
                        value: v,
                        owned: false,
                    });
                    return;
                }
                let v = self.expr(e, out);
                out.push(Stmt::Expr(v));
            }
            AK::Spawn { target, args } => {
                let eff = self.spawn_effect(target, args, out);
                out.push(Stmt::Expr(eff));
            }
            AK::If {
                cond,
                then_block,
                else_block,
            } => {
                let c = self.expr(cond, out);
                let t = self.scoped_stmts(&then_block.stmts);
                let f = else_block
                    .as_ref()
                    .map(|b| self.scoped_stmts(&b.stmts))
                    .unwrap_or_default();
                out.push(Stmt::If(c, t, f));
            }
            AK::IfLet {
                pattern,
                value,
                body,
            } => {
                self.if_let(pattern, value, body, out);
            }
            AK::Case {
                subject,
                arms,
                else_block,
            } => {
                self.case(subject, arms, else_block.as_ref(), None, out);
            }
            AK::Each {
                collection,
                binding,
                body,
                ..
            } => self.each(collection, binding, body, e.span, out),
            _ => {
                let v = self.expr(e, out);
                out.push(Stmt::Expr(v));
            }
        }
    }

    fn if_let(
        &mut self,
        pattern: &ast::Pattern,
        value: &ast::Expr,
        body: &ast::Block,
        out: &mut Vec<Stmt>,
    ) {
        let s = self.expr(value, out);
        let sty = s.ty.clone();
        let subj = match s.kind {
            ExprKind::Local(id) => id,
            _ => {
                let t = self.temp(sty.clone(), false);
                out.push(Stmt::Let(t, s));
                t
            }
        };
        self.push_scope();
        let mut arm_body = Vec::new();
        let pat = self.pattern(pattern, &sty);
        self.pattern_bindings(pattern, subj, &sty, &mut arm_body);
        self.stmts(&body.stmts, &mut arm_body);
        self.pop_scope();
        out.push(Stmt::Switch {
            subject: subj,
            arms: vec![Arm {
                pats: vec![pat],
                body: arm_body,
            }],
            default: Some(Vec::new()),
        });
    }

    fn each(
        &mut self,
        collection: &ast::Expr,
        binding: &ast::Ident,
        body: &ast::Block,
        span: crate::source::Span,
        out: &mut Vec<Stmt>,
    ) {
        let list = self.expr(collection, out);
        let elem = list.ty.list_elem().clone();
        self.push_scope();
        let var = self.declare(&binding.name, elem, false);
        let mut b = Vec::new();
        self.stmts(&body.stmts, &mut b);
        self.pop_scope();
        out.push(Stmt::For {
            var,
            list,
            body: b,
            span: Some(span),
        });
    }

    /// Lowers `case`. With `dest`, each arm's value is assigned to it.
    fn case(
        &mut self,
        subject: &ast::Expr,
        arms: &[ast::CaseArm],
        else_block: Option<&ast::Block>,
        dest: Option<LocalId>,
        out: &mut Vec<Stmt>,
    ) {
        let s = self.expr(subject, out);
        let sty = s.ty.clone();
        let subj = match s.kind {
            ExprKind::Local(id) => id,
            _ => {
                let t = self.temp(sty.clone(), false);
                out.push(Stmt::Let(t, s));
                t
            }
        };
        let mut nir_arms = Vec::new();
        for arm in arms {
            self.push_scope();
            let mut body = Vec::new();
            let pats: Vec<Pat> = arm.patterns.iter().map(|p| self.pattern(p, &sty)).collect();
            if arm.patterns.len() == 1 {
                self.pattern_bindings(&arm.patterns[0], subj, &sty, &mut body);
            }
            self.arm_body(&arm.body, dest, &mut body);
            self.pop_scope();
            nir_arms.push(Arm { pats, body });
        }
        let default = else_block.map(|b| {
            self.push_scope();
            let mut body = Vec::new();
            self.arm_body(b, dest, &mut body);
            self.pop_scope();
            body
        });
        out.push(Stmt::Switch {
            subject: subj,
            arms: nir_arms,
            default,
        });
    }

    fn arm_body(&mut self, block: &ast::Block, dest: Option<LocalId>, body: &mut Vec<Stmt>) {
        match dest {
            Some(d) => {
                if let Some(v) = self.block_value(block, body) {
                    if v.ty == Type::Never {
                        body.push(Stmt::Expr(v));
                    } else {
                        body.push(Stmt::Assign(d, v));
                    }
                }
            }
            None => self.stmts(&block.stmts, body),
        }
    }

    fn pattern(&self, p: &ast::Pattern, sty: &Type) -> Pat {
        match &p.kind {
            PatternKind::Wildcard => Pat::Wildcard,
            PatternKind::Bool(b) => Pat::Bool(*b),
            PatternKind::Int(n) => Pat::Int(*n),
            PatternKind::Str(s) => Pat::Str(s.clone()),
            PatternKind::PreludeUnit { name, .. } => match name.as_str() {
                "None" => Pat::None,
                other => panic!("unknown prelude pattern `{other}`"),
            },
            PatternKind::PreludePayload { variant, .. } => match variant.as_str() {
                "Some" => Pat::Some,
                "Ok" => Pat::Ok,
                "Error" => Pat::Err,
                other => panic!("unknown prelude pattern `{other}`"),
            },
            PatternKind::EnumVariant {
                enum_name, variant, ..
            } => {
                if enum_name.name == "Stamped" {
                    return if variant.name == "Pending" {
                        Pat::Pending
                    } else {
                        Pat::Confirmed
                    };
                }
                let Type::Enum(e_idx) = sty else {
                    panic!("enum pattern on non-enum subject");
                };
                Pat::Variant(variant_index(self.tir, *e_idx, &variant.name))
            }
        }
    }

    fn pattern_bindings(
        &mut self,
        p: &ast::Pattern,
        subj: LocalId,
        sty: &Type,
        body: &mut Vec<Stmt>,
    ) {
        let s = Expr::local(sty.clone(), subj);
        match &p.kind {
            PatternKind::PreludePayload {
                variant,
                binding: PatternBinding::Ident(id),
            } => {
                let (op, ty) = match (variant.as_str(), sty) {
                    ("Some", Type::Option(inner)) => (Op::OptPayload, (**inner).clone()),
                    ("Ok", Type::Result(ok, _)) => (Op::ResultPayload, (**ok).clone()),
                    ("Error", Type::Result(_, err)) => (Op::ResultPayload, (**err).clone()),
                    _ => panic!("payload pattern on wrong subject type"),
                };
                let local = self.declare(&id.name, ty.clone(), false);
                body.push(Stmt::Let(local, Expr::op(ty, op, vec![s])));
            }
            PatternKind::EnumVariant {
                enum_name,
                variant,
                fields,
                positional,
                ..
            } => {
                if enum_name.name == "Stamped" {
                    if let Some(PatternBinding::Ident(id)) = positional {
                        let Type::Stamped(inner) = sty else {
                            panic!("stamped pattern on non-stamped subject");
                        };
                        let ty = (**inner).clone();
                        let local = self.declare(&id.name, ty.clone(), false);
                        body.push(Stmt::Let(local, Expr::op(ty, Op::StampedPayload, vec![s])));
                    }
                    return;
                }
                let Type::Enum(e_idx) = sty else {
                    panic!("enum pattern on non-enum subject");
                };
                let v_idx = variant_index(self.tir, *e_idx, &variant.name);
                let vfields = self.tir.enums[*e_idx].variants[v_idx].fields.clone();
                for (fname, bind) in fields {
                    if let PatternBinding::Ident(id) = bind {
                        let f_idx = vfields
                            .iter()
                            .position(|(n, _, _)| n == &fname.name)
                            .unwrap();
                        let ty = nir_type(&vfields[f_idx].1);
                        let local = self.declare(&id.name, ty.clone(), false);
                        body.push(Stmt::Let(
                            local,
                            Expr::op(ty, Op::VariantField(*e_idx, v_idx, f_idx), vec![s.clone()]),
                        ));
                    }
                }
                if let Some(PatternBinding::Ident(id)) = positional
                    && vfields.len() == 1
                {
                    let ty = nir_type(&vfields[0].1);
                    let local = self.declare(&id.name, ty.clone(), false);
                    body.push(Stmt::Let(
                        local,
                        Expr::op(ty, Op::VariantField(*e_idx, v_idx, 0), vec![s]),
                    ));
                }
            }
            _ => {}
        }
    }

    // ---- expressions ----

    fn expr(&mut self, e: &ast::Expr, out: &mut Vec<Stmt>) -> Expr {
        if self.tir.relational_queries.contains_key(&e.span) {
            let mut env: Vec<LocalId> = Vec::new();
            let mut seen = std::collections::HashSet::new();
            for scope in self.scopes.iter().rev() {
                for (name, id) in scope {
                    if seen.insert(name.clone()) {
                        env.push(*id);
                    }
                }
            }
            env.sort_unstable();
            return Expr::new(
                self.ty(e),
                ExprKind::Effect(Effect::RelQuery { span: e.span, env }, Vec::new()),
            );
        }
        match &e.kind {
            AK::Ensure { args, .. } => self.ensure(e, args, out),
            AK::Spawn { target, args } => {
                let eff = self.spawn_effect(target, args, out);
                let ty = eff.ty.clone();
                let tmp = self.temp(ty.clone(), false);
                out.push(Stmt::Let(tmp, eff));
                Expr::local(ty, tmp)
            }
            AK::Run { name, args, .. } => {
                if let Some(&s_idx) = self.tir.seed_by_name.get(&name.name) {
                    let params: Vec<(String, Ty)> = self.tir.seeds[s_idx]
                        .params
                        .iter()
                        .map(|(n, t, _)| (n.clone(), t.clone()))
                        .collect();
                    let xs = self.ordered_args(&params, args, out);
                    let ty = self
                        .tir
                        .expr_types
                        .get(&e.span)
                        .map(nir_type)
                        .unwrap_or_else(|| nir_type(&self.tir.seeds[s_idx].ret));
                    return Expr::new(ty, ExprKind::Effect(Effect::SeedCall(s_idx), xs));
                }
                let m_idx = self.tir.mutation_by_name[&name.name];
                let params = self.tir.mutations[m_idx].params.clone();
                let (keys, vals) = self.named_args(&params, args, out);
                let ty = self
                    .tir
                    .expr_types
                    .get(&e.span)
                    .map(nir_type)
                    .unwrap_or(Type::Unit);
                Expr::new(
                    ty,
                    ExprKind::Effect(
                        Effect::Enqueue {
                            mutation: m_idx,
                            keys,
                        },
                        vals,
                    ),
                )
            }
            AK::Int(n) => Expr::lit(Type::Int, Value::Int(*n)),
            AK::Float(f) => Expr::lit(Type::Float, Value::Float(if *f == 0.0 { 0.0 } else { *f })),
            AK::Bool(b) => Expr::lit(Type::Bool, Value::Bool(*b)),
            AK::Str(parts) => self.string(parts, out),
            AK::List(items) => {
                let ty = self.ty(e);
                let xs = items.iter().map(|x| self.expr(x, out)).collect();
                Expr::op(ty, Op::MakeList, xs)
            }
            AK::NamedTuple(fields) => {
                let ty = self.ty(e);
                let xs = fields.iter().map(|(_, x)| self.expr(x, out)).collect();
                Expr::op(ty, Op::MakeTuple, xs)
            }
            AK::Var(name) => {
                if let Some(local) = self.lookup(name) {
                    return Expr::local(self.locals[local].ty.clone(), local);
                }
                if let Some(&d_idx) = self.tir.zero_arg_def_calls.get(&e.span) {
                    let f = self.prog.def_fns[&d_idx];
                    return Expr::new(
                        nir_type(&self.tir.defs[d_idx].ret),
                        ExprKind::Call(f, Vec::new()),
                    );
                }
                if let Some(&p_idx) = self.tir.zero_arg_predicate_calls.get(&e.span) {
                    return Expr::new(
                        Type::Bool,
                        ExprKind::Effect(Effect::PredicateCall(p_idx), Vec::new()),
                    );
                }
                panic!(
                    "`{name}` at {:?} is not lowered to NIR in this context",
                    e.span
                )
            }
            AK::Const(name) => {
                let idx = self.tir.const_by_name[name];
                Expr::new(nir_type(&self.tir.consts[idx].ty), ExprKind::ConstRef(idx))
            }
            AK::TypeRef(name) => {
                if let Some(&d_idx) = self.tir.zero_arg_derive_calls.get(&e.span) {
                    return Expr::new(
                        nir_type(&self.tir.derives[d_idx].ret),
                        ExprKind::Effect(Effect::DeriveCall(d_idx), Vec::new()),
                    );
                }
                if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                    return Expr::new(
                        nir_type(&self.tir.queries[q_idx].ret),
                        ExprKind::Effect(Effect::QueryCall(q_idx), Vec::new()),
                    );
                }
                match name.as_str() {
                    "None" => Expr::lit(self.ty(e), Value::None),
                    "Unit" => Expr::lit(Type::Unit, Value::Unit),
                    other => panic!("type name `{other}` is not a value"),
                }
            }
            AK::EnumVariant {
                enum_name,
                variant,
                args,
                ..
            } => {
                let ty = self.ty(e);
                if enum_name.name == "Routes" {
                    let v_idx = self.tir.view_by_name[&variant.name];
                    let r_idx = self.tir.route_by_view[&v_idx];
                    let xs = self.route_args(r_idx, args, out);
                    return Expr::op(ty, Op::RouteUrl(r_idx), xs);
                }
                if enum_name.name == "Stamped" {
                    return if variant.name == "Pending" {
                        Expr::op(ty, Op::StampedPending, Vec::new())
                    } else {
                        let v = self.expr(&args[0].value, out);
                        Expr::op(ty, Op::StampedConfirmed, vec![v])
                    };
                }
                let e_idx = self.tir.enum_by_name[&enum_name.name];
                let v_idx = variant_index(self.tir, e_idx, &variant.name);
                if self.tir.enums[e_idx].is_unit {
                    return Expr::lit(ty, Value::Variant(v_idx, Vec::new()));
                }
                let fields = self.record_fields(&self.enum_field_decls(e_idx, v_idx), args, out);
                Expr::op(ty, Op::MakeVariant(e_idx, v_idx), fields)
            }
            AK::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let ty = self.ty(e);
                let c = self.expr(cond, out);
                let mut ts = Vec::new();
                let t = self.expr(then_expr, &mut ts);
                let mut fs = Vec::new();
                let f = self.expr(else_expr, &mut fs);
                if ts.is_empty() && fs.is_empty() {
                    return Expr::new(ty, ExprKind::Cond(Box::new(c), Box::new(t), Box::new(f)));
                }
                let d = self.temp(ty.clone(), true);
                out.push(Stmt::Decl(d));
                ts.push(Stmt::Assign(d, t));
                fs.push(Stmt::Assign(d, f));
                out.push(Stmt::If(c, ts, fs));
                Expr::local(ty, d)
            }
            AK::Unary { op, expr: inner } => {
                let v = self.expr(inner, out);
                match op {
                    UnaryOp::Not => Expr::op(Type::Bool, Op::Not, vec![v]),
                    UnaryOp::Neg => {
                        let o = if v.ty == Type::Float {
                            Op::FloatNeg
                        } else {
                            Op::IntNeg
                        };
                        Expr::op(v.ty.clone(), o, vec![v])
                    }
                }
            }
            AK::Binary { op, left, right } => self.binary(*op, left, right, out),
            AK::Field { target, field } => self.field(e, target, field, out),
            AK::MethodCall {
                target,
                method,
                args,
                ..
            } => self.method(e, target, method, args, out),
            AK::Call { callee, args, .. } => self.call(e, callee, args, out),
            AK::CallAction { name, args, .. } => {
                let a_idx = self.tir.server_action_by_name[&name.name];
                let params = self.tir.server_actions[a_idx].params.clone();
                let (keys, vals) = self.named_args(&params, args, out);
                Expr::new(
                    self.ty(e),
                    ExprKind::Effect(
                        Effect::CallAction {
                            action: a_idx,
                            keys,
                        },
                        vals,
                    ),
                )
            }
            AK::Index { target, index } => {
                let t = self.expr(target, out);
                let i = self.expr(index, out);
                Expr::op(self.ty(e), Op::ListGet, vec![t, i])
            }
            AK::If {
                cond,
                then_block,
                else_block,
            } => {
                let ty = self.ty(e);
                let c = self.expr(cond, out);
                if matches!(ty, Type::Unit | Type::Never) {
                    let t = self.scoped_stmts(&then_block.stmts);
                    let f = else_block
                        .as_ref()
                        .map(|b| self.scoped_stmts(&b.stmts))
                        .unwrap_or_default();
                    out.push(Stmt::If(c, t, f));
                    return Expr::lit(ty, Value::Unit);
                }
                let d = self.temp(ty.clone(), true);
                out.push(Stmt::Decl(d));
                let mut t = Vec::new();
                self.push_scope();
                self.arm_body(then_block, Some(d), &mut t);
                self.pop_scope();
                let mut f = Vec::new();
                if let Some(b) = else_block {
                    self.push_scope();
                    self.arm_body(b, Some(d), &mut f);
                    self.pop_scope();
                }
                out.push(Stmt::If(c, t, f));
                Expr::local(ty, d)
            }
            AK::IfLet {
                pattern,
                value,
                body,
            } => {
                self.if_let(pattern, value, body, out);
                Expr::lit(Type::Unit, Value::Unit)
            }
            AK::Each {
                collection,
                binding,
                body,
                ..
            } => {
                self.each(collection, binding, body, e.span, out);
                Expr::lit(Type::Unit, Value::Unit)
            }
            AK::Case {
                subject,
                arms,
                else_block,
            } => {
                let ty = self.ty(e);
                if matches!(ty, Type::Unit | Type::Never) {
                    self.case(subject, arms, else_block.as_ref(), None, out);
                    return Expr::lit(ty, Value::Unit);
                }
                let d = self.temp(ty.clone(), true);
                out.push(Stmt::Decl(d));
                self.case(subject, arms, else_block.as_ref(), Some(d), out);
                Expr::local(ty, d)
            }
            AK::MethodBlock {
                target,
                method,
                args,
                params,
                body,
                ..
            } => self.method_block(e, target, method, args, params, body, out),
            _ => panic!(
                "expression at {:?} is not lowered to NIR in this context",
                e.span
            ),
        }
    }

    fn string(&mut self, parts: &[ast::StrPart], out: &mut Vec<Stmt>) -> Expr {
        let mut xs = Vec::new();
        for p in parts {
            match p {
                ast::StrPart::Lit(s) => xs.push(Expr::lit(Type::String, Value::Str(s.clone()))),
                ast::StrPart::Expr(sub, _) => {
                    let v = self.expr(sub, out);
                    xs.push(self.to_text(v));
                }
            }
        }
        match xs.len() {
            0 => Expr::lit(Type::String, Value::Str(String::new())),
            1 if xs[0].ty == Type::String && xs[0].as_lit().is_some() => xs.pop().unwrap(),
            _ => Expr::op(Type::String, Op::StrConcat, xs),
        }
    }

    fn to_text(&self, v: Expr) -> Expr {
        let k = text_kind(&v.ty);
        Expr::op(Type::String, Op::ToText(k), vec![v])
    }

    fn binary(
        &mut self,
        op: BinaryOp,
        left: &ast::Expr,
        right: &ast::Expr,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let l = self.expr(left, out);
        if matches!(op, BinaryOp::And | BinaryOp::Or) {
            let mut rs = Vec::new();
            let r = self.expr(right, &mut rs);
            if rs.is_empty() {
                return Expr::new(
                    Type::Bool,
                    if op == BinaryOp::And {
                        ExprKind::And(Box::new(l), Box::new(r))
                    } else {
                        ExprKind::Or(Box::new(l), Box::new(r))
                    },
                );
            }
            let d = self.temp(Type::Bool, true);
            out.push(Stmt::Let(d, l));
            rs.push(Stmt::Assign(d, r));
            let test = Expr::local(Type::Bool, d);
            let test = if op == BinaryOp::And {
                test
            } else {
                Expr::op(Type::Bool, Op::Not, vec![test])
            };
            out.push(Stmt::If(test, rs, Vec::new()));
            return Expr::local(Type::Bool, d);
        }
        let r = self.expr(right, out);
        let float = l.ty == Type::Float;
        let arith = |o_int: Op, o_float: Op| if float { o_float } else { o_int };
        let o = match op {
            BinaryOp::Add => arith(Op::IntAdd, Op::FloatAdd),
            BinaryOp::Sub => arith(Op::IntSub, Op::FloatSub),
            BinaryOp::Mul => arith(Op::IntMul, Op::FloatMul),
            BinaryOp::Div => arith(Op::IntDiv, Op::FloatDiv),
            BinaryOp::Rem => arith(Op::IntRem, Op::FloatRem),
            BinaryOp::Lt => Op::Cmp(cmp_kind(&l.ty), CmpOp::Lt),
            BinaryOp::Le => Op::Cmp(cmp_kind(&l.ty), CmpOp::Le),
            BinaryOp::Gt => Op::Cmp(cmp_kind(&l.ty), CmpOp::Gt),
            BinaryOp::Ge => Op::Cmp(cmp_kind(&l.ty), CmpOp::Ge),
            BinaryOp::Eq | BinaryOp::Ne => {
                let (l, r) = match (&l.ty, &r.ty) {
                    (Type::Row { .. }, Type::Id(_)) => (self.to_id(l), r),
                    (Type::Id(_), Type::Row { .. }) => (l, self.to_id(r)),
                    _ => (l, r),
                };
                let k = eq_kind(self.tir, &l.ty);
                let o = if op == BinaryOp::Eq {
                    Op::Eq(k)
                } else {
                    Op::Ne(k)
                };
                return Expr::op(Type::Bool, o, vec![l, r]);
            }
            BinaryOp::And | BinaryOp::Or => unreachable!(),
        };
        let ty = if matches!(
            op,
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
        ) {
            Type::Bool
        } else {
            l.ty.clone()
        };
        Expr::op(ty, o, vec![l, r])
    }

    fn field(
        &mut self,
        e: &ast::Expr,
        target: &ast::Expr,
        field: &ast::Ident,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let ty = self.ty(e);
        if let AK::TypeRef(type_name) = &target.kind {
            match (type_name.as_str(), field.name.as_str()) {
                ("Id", "new") => {
                    return Expr::new(ty, ExprKind::Effect(Effect::NextId, Vec::new()));
                }
                ("Instant", "now") => {
                    return Expr::new(ty, ExprKind::Effect(Effect::Now, Vec::new()));
                }
                ("OrderKey", "first") => return Expr::op(ty, Op::OrderKeyFirst, Vec::new()),
                ("Map", "empty") => return Expr::op(ty, Op::MapEmpty, Vec::new()),
                ("Viewer", "current") => {
                    return Expr::new(ty, ExprKind::Effect(Effect::ViewerCurrent, Vec::new()));
                }
                ("Session", "revoke") => {
                    return Expr::new(
                        ty,
                        ExprKind::Effect(Effect::Session(SessionOp::Revoke), Vec::new()),
                    );
                }
                ("Routes", view_name) => {
                    let v_idx = self.tir.view_by_name[view_name];
                    let r_idx = self.tir.route_by_view[&v_idx];
                    let xs = self.route_args(r_idx, &[], &mut Vec::new());
                    return Expr::op(ty, Op::RouteUrl(r_idx), xs);
                }
                _ => {}
            }
            if field.name == "pending?"
                && let Some(&a_idx) = self.tir.server_action_by_name.get(type_name)
            {
                return Expr::new(
                    ty,
                    ExprKind::Effect(Effect::ActionPending(a_idx), Vec::new()),
                );
            }
            if let Some(&r_idx) = self.tir.client_resource_by_name.get(type_name) {
                return Expr::new(
                    ty,
                    ExprKind::Effect(
                        Effect::ResourceRead {
                            resource: r_idx,
                            field: field.name.clone(),
                        },
                        Vec::new(),
                    ),
                );
            }
            if let Some(&e_idx) = self.tir.enum_by_name.get(type_name) {
                let v_idx = variant_index(self.tir, e_idx, &field.name);
                return Expr::lit(ty, Value::Variant(v_idx, Vec::new()));
            }
        }
        let t = self.expr(target, out);
        let tty = t.ty.clone();
        let one = |o: Op, t: Expr| Expr::op(ty.clone(), o, vec![t]);
        if tty == Type::Viewer {
            return if field.name == "id" {
                one(Op::ViewerId, t)
            } else {
                one(Op::ViewerField(field.name.clone()), t)
            };
        }
        match (&tty, field.name.as_str()) {
            (Type::Map(..), "length") => return one(Op::MapLen, t),
            (Type::Map(..), "keys") => return one(Op::MapKeys, t),
            (Type::Map(..), "values") => return one(Op::MapValues, t),
            (Type::Map(..), "entries") => return one(Op::MapEntries, t),
            (Type::Row { .. }, "id") => return one(Op::RowId, t),
            (Type::String, "length") => return one(Op::StrLen, t),
            (Type::List(_), "length") => return one(Op::ListLen, t),
            (Type::String, "trim") => return one(Op::StrTrim, t),
            (Type::String, "to_lower") => return one(Op::StrLower, t),
            (Type::String, "to_upper") => return one(Op::StrUpper, t),
            (Type::String, "parse_int") => return one(Op::StrParseInt, t),
            (Type::String, "parse_float") => return one(Op::StrParseFloat, t),
            (Type::List(_), "first") => return one(Op::ListFirst, t),
            (Type::List(_), "last") => return one(Op::ListLast, t),
            (Type::Int, "abs") => return one(Op::IntAbs, t),
            (Type::Float, "abs") => return one(Op::FloatAbs, t),
            (Type::Int, "to_f") => return one(Op::IntToFloat, t),
            (Type::Float, "to_i") => return one(Op::FloatTrunc, t),
            (Type::Float, "floor") => return one(Op::FloatFloor, t),
            (Type::Float, "ceil") => return one(Op::FloatCeil, t),
            (Type::Float, "round") => return one(Op::FloatRound, t),
            (Type::Instant, "to_ms") => return one(Op::InstantToMs, t),
            (Type::RegexMatch, "text") => return one(Op::MatchText, t),
            (Type::RegexMatch, "start") => return one(Op::MatchStart, t),
            (Type::RegexMatch, "end") => return one(Op::MatchEnd, t),
            (_, "to_s") => return self.to_text(t),
            (Type::Row { .. }, "scope") => return one(Op::RowScope, t),
            (
                Type::Row {
                    table: TableRef::Component(_),
                    ..
                },
                "entity",
            ) => return one(Op::RowField("entity_id".into()), t),
            _ => {}
        }
        match &tty {
            Type::Row { table, .. } => {
                let stamped = self
                    .tir
                    .table_columns(*table)
                    .iter()
                    .any(|c| c.name == field.name && c.modifier == ColumnModifier::Stamped);
                if stamped && matches!(ty, Type::Stamped(_)) {
                    one(Op::RowStamped(field.name.clone()), t)
                } else {
                    one(Op::RowField(field.name.clone()), t)
                }
            }
            Type::Struct(s_idx) => {
                let f_idx = self.tir.structs[*s_idx]
                    .fields
                    .iter()
                    .position(|(n, _, _)| n == &field.name)
                    .unwrap();
                one(Op::StructField(*s_idx, f_idx), t)
            }
            Type::Tuple(fs) => {
                let f_idx = fs.iter().position(|(n, _)| n == &field.name).unwrap();
                one(Op::TupleField(f_idx), t)
            }
            other => panic!("field `{}` on {other:?} is not lowered to NIR", field.name),
        }
    }

    fn method(
        &mut self,
        e: &ast::Expr,
        target: &ast::Expr,
        method: &ast::Ident,
        args: &[CallArg],
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let ty = self.ty(e);
        if let AK::TypeRef(type_name) = &target.kind {
            match (type_name.as_str(), method.name.as_str()) {
                ("Id", "new") => {
                    return Expr::new(ty, ExprKind::Effect(Effect::NextId, Vec::new()));
                }
                ("Instant", "now") => {
                    return Expr::new(ty, ExprKind::Effect(Effect::Now, Vec::new()));
                }
                ("OrderKey", "first") => return Expr::op(ty, Op::OrderKeyFirst, Vec::new()),
                ("Map", "empty") => return Expr::op(ty, Op::MapEmpty, Vec::new()),
                ("Viewer", "current") => {
                    return Expr::new(ty, ExprKind::Effect(Effect::ViewerCurrent, Vec::new()));
                }
                ("Viewer", "required") => {
                    return Expr::new(ty, ExprKind::Effect(Effect::ViewerRequired, Vec::new()));
                }
                ("OrderKey", m @ ("after" | "before" | "between")) => {
                    let xs: Vec<Expr> = args.iter().map(|a| self.expr(&a.value, out)).collect();
                    let o = match m {
                        "after" => Op::OrderKeyAfter,
                        "before" => Op::OrderKeyBefore,
                        _ => Op::OrderKeyBetween,
                    };
                    return Expr::op(ty, o, xs);
                }
                ("Id", "named") => {
                    let table = self.tir.named_id_targets.get(&e.span).copied();
                    let label = self.expr(&args[0].value, out);
                    return Expr::new(ty, ExprKind::Effect(Effect::NamedId(table), vec![label]));
                }
                ("Password", "hash") => {
                    let pw = self.expr(&args[0].value, out);
                    return Expr::new(ty, ExprKind::Effect(Effect::PasswordHash, vec![pw]));
                }
                ("Password", "verify?") => {
                    let params = vec![
                        ("plaintext".to_string(), Ty::String),
                        ("hash".to_string(), Ty::Option(Box::new(Ty::String))),
                    ];
                    let xs = self.ordered_args(&params, args, out);
                    return Expr::new(ty, ExprKind::Effect(Effect::PasswordVerify, xs));
                }
                ("Session", m @ ("create!" | "revoke!" | "revoke_all!")) => {
                    let op = match m {
                        "create!" => SessionOp::Create,
                        "revoke!" => SessionOp::Revoke,
                        _ => SessionOp::RevokeAll,
                    };
                    let xs: Vec<Expr> = args.iter().map(|a| self.expr(&a.value, out)).collect();
                    return Expr::new(ty, ExprKind::Effect(Effect::Session(op), xs));
                }
                ("Regex", "compile") => {
                    let key = &self.tir.regex_compile_keys[&e.span];
                    let idx = self
                        .tir
                        .compiled_regexes
                        .keys()
                        .position(|k| k == key)
                        .unwrap();
                    return Expr::op(ty, Op::RegexProgram(idx), Vec::new());
                }
                ("Routes", view_name) => {
                    let v_idx = self.tir.view_by_name[view_name];
                    let r_idx = self.tir.route_by_view[&v_idx];
                    let xs = self.route_args(r_idx, args, out);
                    return Expr::op(ty, Op::RouteUrl(r_idx), xs);
                }
                (_, "get" | "must_get")
                    if self.tir.scope_by_name.contains_key(type_name)
                        || self.tir.entity_by_name.contains_key(type_name) =>
                {
                    let table = self
                        .tir
                        .scope_by_name
                        .get(type_name)
                        .map(|&i| TableRef::Scope(i))
                        .unwrap_or_else(|| TableRef::Entity(self.tir.entity_by_name[type_name]));
                    let id = self.expr(&args[0].value, out);
                    let id = self.to_id(id);
                    return Expr::new(
                        ty,
                        ExprKind::Effect(
                            Effect::StoreGetRow {
                                table,
                                bang: method.name == "must_get",
                            },
                            vec![id],
                        ),
                    );
                }
                (_, "pending?") if self.tir.server_action_by_name.contains_key(type_name) => {
                    let a_idx = self.tir.server_action_by_name[type_name];
                    return Expr::new(
                        ty,
                        ExprKind::Effect(Effect::ActionPending(a_idx), Vec::new()),
                    );
                }
                _ => {}
            }
        }
        // Tag and component reads take a type name as their argument.
        if matches!(method.name.as_str(), "has?" | "get")
            && let Some(a0) = args.first()
            && let AK::TypeRef(name) = &a0.value.kind
        {
            let row = self.expr(target, out);
            if method.name == "has?" {
                let t_idx = self.tir.tag_by_name[name];
                return Expr::new(ty, ExprKind::Effect(Effect::TagHas(t_idx), vec![row]));
            }
            let c_idx = self.tir.component_by_name[name];
            return Expr::new(ty, ExprKind::Effect(Effect::CompGet(c_idx), vec![row]));
        }
        let t = self.expr(target, out);
        let tty = t.ty.clone();
        let m = method.name.as_str();
        if m == "unwrap_or" {
            let t = self.hold(t, out);
            let inner = tty.option_inner().clone();
            let mut ds = Vec::new();
            let d = self.expr(&args[0].value, &mut ds);
            let is_some = Expr::op(Type::Bool, Op::OptIsSome, vec![t.clone()]);
            let payload = Expr::op(inner.clone(), Op::OptPayload, vec![t]);
            if ds.is_empty() {
                return Expr::new(
                    ty,
                    ExprKind::Cond(Box::new(is_some), Box::new(payload), Box::new(d)),
                );
            }
            let r = self.temp(ty.clone(), true);
            out.push(Stmt::Decl(r));
            ds.push(Stmt::Assign(r, d));
            out.push(Stmt::If(is_some, vec![Stmt::Assign(r, payload)], ds));
            return Expr::local(ty, r);
        }
        let mut xs = vec![t];
        let o = match (&tty, m) {
            (Type::String, "trim") => Op::StrTrim,
            (Type::String, "to_lower") => Op::StrLower,
            (Type::String, "to_upper") => Op::StrUpper,
            (Type::String, "parse_int") => Op::StrParseInt,
            (Type::String, "parse_float") => Op::StrParseFloat,
            (Type::String, "contains?") => Op::StrContains,
            (Type::List(elem), "contains?") => Op::ListContains(eq_kind(self.tir, elem)),
            (Type::String, "starts_with?") => Op::StrStartsWith,
            (Type::String, "ends_with?") => Op::StrEndsWith,
            (Type::String, "index_of") => Op::StrIndexOf,
            (Type::String, "split") => Op::StrSplit,
            (Type::Regex, "replace") => {
                let params = vec![
                    ("text".to_string(), Ty::String),
                    ("with".to_string(), Ty::String),
                ];
                xs.extend(self.ordered_args(&params, args, out));
                return Expr::op(ty, Op::RegexReplace, xs);
            }
            (Type::String, "replace") => {
                let params = vec![
                    ("from".to_string(), Ty::String),
                    ("to".to_string(), Ty::String),
                ];
                xs.extend(self.ordered_args(&params, args, out));
                return Expr::op(ty, Op::StrReplace, xs);
            }
            (Type::List(_), "first") => Op::ListFirst,
            (Type::List(_), "last") => Op::ListLast,
            (Type::List(_), "join") => Op::ListJoin,
            (Type::Int, "abs") => Op::IntAbs,
            (Type::Float, "abs") => Op::FloatAbs,
            (Type::Int, "min") => Op::IntMin,
            (Type::Int, "max") => Op::IntMax,
            (Type::Float, "min") => Op::FloatMin,
            (Type::Float, "max") => Op::FloatMax,
            (Type::Regex, "match?") => Op::RegexTest,
            (Type::Regex, "find") => Op::RegexFind,
            (Type::Regex, "find_all") => Op::RegexFindAll,
            (Type::RegexMatch, "group") => Op::MatchGroup,
            (Type::RegexMatch, "text") => Op::MatchText,
            (Type::RegexMatch, "start") => Op::MatchStart,
            (Type::RegexMatch, "end") => Op::MatchEnd,
            (Type::Int, "to_f" | "to_float") => Op::IntToFloat,
            (Type::Float, "to_i" | "to_int") => Op::FloatTrunc,
            (Type::Float, "floor") => Op::FloatFloor,
            (Type::Float, "ceil") => Op::FloatCeil,
            (Type::Float, "round") => Op::FloatRound,
            (Type::Instant, "to_ms") => Op::InstantToMs,
            (_, "to_s") => {
                let v = xs.pop().unwrap();
                return self.to_text(v);
            }
            (Type::String, "length") => Op::StrLen,
            (Type::List(_), "length") => Op::ListLen,
            (Type::Map(..), "length") => Op::MapLen,
            (Type::Map(..), "keys") => Op::MapKeys,
            (Type::Map(..), "values") => Op::MapValues,
            (Type::Map(..), "entries") => Op::MapEntries,
            (Type::String, "slice") => Op::StrSlice,
            (Type::List(_), "slice") => Op::ListSlice,
            (Type::Map(..), "has?") => Op::MapHas,
            (Type::Map(..), "get") => Op::MapGet,
            (other, m) => panic!("method `{m}` on {other:?} is not lowered to NIR"),
        };
        for a in args {
            xs.push(self.expr(&a.value, out));
        }
        Expr::op(ty, o, xs)
    }

    /// The arguments of `Routes::<View>(...)` in parameter order, each omitted
    /// query parameter at its declared default; rows become their ids.
    fn route_args(&mut self, r_idx: usize, args: &[CallArg], out: &mut Vec<Stmt>) -> Vec<Expr> {
        let route = &self.tir.routes[r_idx];
        let params = route.params.clone();
        let query = route.query.clone();
        let mut slots: Vec<Option<Expr>> = vec![None; params.len()];
        for (i, a) in args.iter().enumerate() {
            let v = self.expr(&a.value, out);
            let pos = match &a.name {
                Some(k) => params.iter().position(|(n, _)| n == &k.name),
                None => Some(i),
            };
            if let Some(p) = pos
                && p < slots.len()
            {
                slots[p] = Some(v);
            }
        }
        slots
            .into_iter()
            .zip(&params)
            .map(|(s, (pn, pt))| {
                let x = s.unwrap_or_else(|| {
                    let q = query
                        .iter()
                        .find(|q| &q.name == pn)
                        .expect("a default for every omitted route argument");
                    let v = match &q.default {
                        QVal::Str(s) => Value::Str(s.clone()),
                        QVal::Int(n) => Value::Int(*n),
                        QVal::Bool(b) => Value::Bool(*b),
                        QVal::Enum(i) => Value::Variant(*i, Vec::new()),
                        QVal::None => Value::None,
                    };
                    Expr::lit(nir_type(pt), v)
                });
                self.to_id(x)
            })
            .collect()
    }

    fn ordered_args(
        &mut self,
        params: &[(String, Ty)],
        args: &[CallArg],
        out: &mut Vec<Stmt>,
    ) -> Vec<Expr> {
        let mut slots: Vec<Option<Expr>> = vec![None; params.len()];
        for (i, a) in args.iter().enumerate() {
            let v = self.expr(&a.value, out);
            let pos = match &a.name {
                Some(k) => params.iter().position(|(n, _)| n == &k.name),
                None => Some(i),
            };
            if let Some(p) = pos
                && p < slots.len()
            {
                slots[p] = Some(v);
            }
        }
        slots
            .into_iter()
            .map(|s| s.expect("argument for every parameter"))
            .collect()
    }

    fn enum_field_decls(&self, e_idx: usize, v_idx: usize) -> Vec<ast::FieldDecl> {
        let name = &self.tir.enums[e_idx].name;
        let vname = &self.tir.enums[e_idx].variants[v_idx].name;
        self.tir
            .ast
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ast::ItemKind::Enum(en) if &en.name.name == name => en
                    .variants
                    .iter()
                    .find(|v| &v.name.name == vname)
                    .map(|v| v.fields.clone()),
                _ => None,
            })
            .unwrap_or_default()
    }

    fn struct_field_decls(&self, s_idx: usize) -> Vec<ast::FieldDecl> {
        let name = &self.tir.structs[s_idx].name;
        self.tir
            .ast
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ast::ItemKind::Struct(s) if &s.name.name == name => Some(s.fields.clone()),
                _ => None,
            })
            .unwrap_or_default()
    }

    /// Field values in declaration order: the named argument, else the default.
    fn record_fields(
        &mut self,
        decls: &[ast::FieldDecl],
        args: &[CallArg],
        out: &mut Vec<Stmt>,
    ) -> Vec<Expr> {
        let mut provided: HashMap<String, Expr> = HashMap::new();
        for a in args {
            if let Some(k) = &a.name {
                let v = self.expr(&a.value, out);
                provided.insert(k.name.clone(), v);
            }
        }
        let mut xs = Vec::new();
        for f in decls {
            if let Some(v) = provided.remove(&f.name.name) {
                xs.push(v);
            } else if let Some(d) = &f.default {
                xs.push(self.expr(d, out));
            } else {
                panic!("missing field `{}`", f.name.name);
            }
        }
        xs
    }

    fn call(
        &mut self,
        e: &ast::Expr,
        callee: &ast::Expr,
        args: &[CallArg],
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let ty = self.ty(e);
        match &callee.kind {
            AK::TypeRef(name) => match name.as_str() {
                "Some" => {
                    let v = self.expr(&args[0].value, out);
                    Expr::op(ty, Op::OptSome, vec![v])
                }
                "Ok" => {
                    let v = self.expr(&args[0].value, out);
                    Expr::op(ty, Op::ResultOk, vec![v])
                }
                "Error" => {
                    let v = self.expr(&args[0].value, out);
                    Expr::op(ty, Op::ResultErr, vec![v])
                }
                _ => {
                    if let Some(&d_idx) = self.tir.derive_by_name.get(name) {
                        let params = self.tir.derives[d_idx].params.clone();
                        let xs = self.ordered_args(&params, args, out);
                        return Expr::new(ty, ExprKind::Effect(Effect::DeriveCall(d_idx), xs));
                    }
                    if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                        let params = self.tir.queries[q_idx].params.clone();
                        let xs = self.ordered_args(&params, args, out);
                        return Expr::new(ty, ExprKind::Effect(Effect::QueryCall(q_idx), xs));
                    }
                    if let Some(&s_idx) = self.tir.struct_by_name.get(name) {
                        let decls = self.struct_field_decls(s_idx);
                        let xs = self.record_fields(&decls, args, out);
                        return Expr::op(ty, Op::MakeStruct(s_idx), xs);
                    }
                    panic!("call to `{name}` is not lowered to NIR in this context")
                }
            },
            AK::Var(name) if self.tir.predicate_by_name.contains_key(name) => {
                let p_idx = self.tir.predicate_by_name[name];
                let params = self.tir.predicates[p_idx].params.clone();
                let xs = self.ordered_args(&params, args, out);
                Expr::new(ty, ExprKind::Effect(Effect::PredicateCall(p_idx), xs))
            }
            AK::Var(name) => {
                let d_idx = *self.tir.def_by_name.get(name).unwrap_or_else(|| {
                    panic!("call to `{name}` is not lowered to NIR in this context")
                });
                let params = self.tir.defs[d_idx].params.clone();
                let xs = self.ordered_args(&params, args, out);
                Expr::new(ty, ExprKind::Call(self.prog.def_fns[&d_idx], xs))
            }
            _ => panic!("callee at {:?} is not lowered to NIR", callee.span),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn method_block(
        &mut self,
        e: &ast::Expr,
        target: &ast::Expr,
        method: &ast::Ident,
        args: &[CallArg],
        params: &[ast::Ident],
        body: &ast::Expr,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let ty = self.ty(e);
        let recv = self.expr(target, out);
        let m = method.name.as_str();
        if m == "map"
            && let Type::Option(inner) = recv.ty.clone()
        {
            let subj = match recv.kind {
                ExprKind::Local(id) => id,
                _ => {
                    let t = self.temp(recv.ty.clone(), false);
                    out.push(Stmt::Let(t, recv));
                    t
                }
            };
            let res = self.temp(ty.clone(), true);
            out.push(Stmt::Let(res, Expr::lit(ty.clone(), Value::None)));
            self.push_scope();
            let mut arm_body = Vec::new();
            let payload = Expr::op(
                (*inner).clone(),
                Op::OptPayload,
                vec![Expr::local(Type::Option(inner.clone()), subj)],
            );
            if let Some(p) = params.first()
                && p.name != "_"
            {
                let local = self.declare(&p.name, (*inner).clone(), false);
                arm_body.push(Stmt::Let(local, payload));
            }
            let v = self.expr(body, &mut arm_body);
            arm_body.push(Stmt::Assign(
                res,
                Expr::op(ty.clone(), Op::OptSome, vec![v]),
            ));
            self.pop_scope();
            out.push(Stmt::Switch {
                subject: subj,
                arms: vec![Arm {
                    pats: vec![Pat::Some],
                    body: arm_body,
                }],
                default: Some(Vec::new()),
            });
            return Expr::local(ty, res);
        }
        let list = self.hold(recv, out);
        let elem = list.ty.list_elem().clone();
        // Accumulator.
        let (acc, acc_ty) = match m {
            "any?" => (self.temp(Type::Bool, true), Type::Bool),
            "all?" => (self.temp(Type::Bool, true), Type::Bool),
            "filter" => (self.temp(ty.clone(), true), ty.clone()),
            "map" => (self.temp(ty.clone(), true), ty.clone()),
            "sort_by" | "group_by" => {
                let kty = Type::List(Box::new(self.ty(body)));
                (self.temp(kty.clone(), true), kty)
            }
            other => panic!("block method `{other}` is not lowered to NIR"),
        };
        let init = match m {
            "any?" => Expr::lit(Type::Bool, Value::Bool(false)),
            "all?" => Expr::lit(Type::Bool, Value::Bool(true)),
            _ => Expr::op(acc_ty.clone(), Op::MakeList, Vec::new()),
        };
        out.push(Stmt::Let(acc, init));
        self.push_scope();
        let var = match params.first() {
            Some(p) => self.declare(&p.name, elem.clone(), false),
            None => self.temp(elem.clone(), false),
        };
        let mut b = Vec::new();
        let v = self.expr(body, &mut b);
        self.pop_scope();
        let item = Expr::local(elem.clone(), var);
        match m {
            "any?" => b.push(Stmt::If(
                v,
                vec![
                    Stmt::Assign(acc, Expr::lit(Type::Bool, Value::Bool(true))),
                    Stmt::Break,
                ],
                Vec::new(),
            )),
            "all?" => b.push(Stmt::If(
                Expr::op(Type::Bool, Op::Not, vec![v]),
                vec![
                    Stmt::Assign(acc, Expr::lit(Type::Bool, Value::Bool(false))),
                    Stmt::Break,
                ],
                Vec::new(),
            )),
            "filter" => b.push(Stmt::If(
                v,
                vec![Stmt::ListPush {
                    local: acc,
                    value: item,
                    owned: false,
                }],
                Vec::new(),
            )),
            "map" | "sort_by" | "group_by" => b.push(Stmt::ListPush {
                local: acc,
                value: v,
                owned: false,
            }),
            _ => unreachable!(),
        }
        out.push(Stmt::For {
            var,
            list: list.clone(),
            body: b,
            span: Some(e.span),
        });
        let acc_e = Expr::local(acc_ty.clone(), acc);
        match m {
            "sort_by" => {
                let mut desc = Expr::lit(Type::Bool, Value::Bool(false));
                let mut nulls_first = false;
                for a in args {
                    match a.name.as_ref().map(|k| k.name.as_str()) {
                        Some("desc") => desc = self.expr(&a.value, out),
                        Some("nulls") => {
                            if let AK::EnumVariant { variant, .. } = &a.value.kind {
                                nulls_first = variant.name == "First";
                            }
                        }
                        _ => {}
                    }
                }
                let kty = acc_ty.list_elem().clone();
                let key = match kty {
                    Type::Option(inner) => *inner,
                    other => other,
                };
                Expr::op(
                    ty,
                    Op::ListSortByKeys { key, nulls_first },
                    vec![list, acc_e, desc],
                )
            }
            "group_by" => Expr::op(ty, Op::ListGroupByKeys, vec![list, acc_e]),
            _ => acc_e,
        }
    }
}
