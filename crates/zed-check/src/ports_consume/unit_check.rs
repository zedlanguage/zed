//! Unit-level `check_unit` port descriptor, purity-region (`Law 23` / `T-Fold`
//! / `T-Fix`), `retry`/`hedge`, push-ack bubbling, and `mustConsume` facet
//! extraction (`R5-03/ddg-static-gen-b`, `F-11`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Param, PushTarget};
use zed_types::atom_tags;

use super::unit_visit::{
    check_port_read, check_push_target, enter_for_body, visit_else_expr, visit_for_expr,
    visit_index_expr, visit_match_expr, visit_method_expr, visit_with_facet,
};
use super::walk::{
    bind_target_syms, first_bind_sym, must_consume_site_tag, push_decl_root_exprs,
    push_expr_subexprs, push_port_stmt, push_punned_substeps, unwrap_facet_chain,
};
use super::{MustConsumeDecl, parse_must_consume_facet};
use crate::env::TypeEnv;
use crate::fix_check::IterationOrder;
use crate::ports::{PortSpec, PureRegionKind};

/// Collects valid `with mustConsume(by:, else:)` declarations across `top_decls`
/// for end-to-end verification in [`crate::elab::elaborate_unit_checked`].
#[must_use]
pub(crate) fn collect_unit_must_consume_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> Vec<MustConsumeDecl> {
    let mut out = Vec::new();
    let mut seen_tags: FastHashSet<SymId> = FastHashSet::default();
    let mut work: Vec<(ExprId, Option<SymId>)> = Vec::new();
    for &d in top_decls {
        push_decl_root_exprs(ast, d, &mut work);
    }
    while let Some((eid, _)) = work.pop() {
        if matches!(ast.expr(eid), Some(Expr::WithFacet { .. })) {
            let tag = must_consume_site_tag(eid);
            if let Ok(Some(decl)) = parse_must_consume_facet(ast, eid, tag, interner)
                && seen_tags.insert(decl.resource_tag)
            {
                out.push(decl);
            }
            let mut fargs = Vec::new();
            let base = unwrap_facet_chain(ast, eid, &mut fargs);
            for arg in fargs {
                work.push((arg, None));
            }
            work.push((base, None));
            continue;
        }
        push_expr_subexprs(ast, eid, &mut work);
    }
    out
}

/// Runs unit-wide port descriptor, purity-region (`Law 23` / `T-Fold` / `T-Fix`),
/// `retry`/`hedge`, push-ack bubbling, and `mustConsume`/`onAbort` facet checks
/// directly inside [`crate::check_unit`] (`F-11`).
pub(crate) fn check_unit_ports(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) {
    let mut ports: FastHashMap<SymId, PortSpec> = FastHashMap::default();
    for &raw_decl in top_decls {
        check_decl_ports(env, ast, raw_decl, resolved, interner, &mut ports);
    }
}

pub(super) struct PushStmtStep {
    pub(super) target: PushTarget,
    pub(super) value: ExprId,
    pub(super) span: Span,
}

pub(super) struct EnterForBodyStep {
    pub(super) key_binders: Vec<Option<SymId>>,
    pub(super) all_syms: Vec<SymId>,
    pub(super) guard: Option<ExprId>,
    pub(super) body: ExprId,
}

pub(super) enum PortStep {
    Expr {
        eid: ExprId,
        bound_sym: Option<SymId>,
    },
    ReadSym {
        sym: SymId,
        span: Span,
    },
    PushStmt(Box<PushStmtStep>),
    LocalDecl(DeclId),
    BindPort {
        sym: SymId,
        spec: Box<PortSpec>,
    },
    ShadowNames(Box<[SymId]>),
    EnterForBody(Box<EnterForBodyStep>),
    PushRegion(PureRegionKind),
    PopRegion,
    PopBinders(usize),
    PopScope {
        port_mark: usize,
        shadow_mark: usize,
    },
    PopHandled(usize),
}

pub(super) struct PortWalkCtx<'a> {
    pub(super) env: &'a mut TypeEnv,
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a mut Interner,
    pub(super) ports: &'a mut FastHashMap<SymId, PortSpec>,
    pub(super) port_undo: Vec<(SymId, Option<PortSpec>)>,
    pub(super) shadowed_binders: Vec<SymId>,
    pub(super) in_nonblocking: bool,
    pub(super) ret_atoms: Vec<SymId>,
    pub(super) regions: Vec<PureRegionKind>,
    pub(super) active_for_binders: Vec<Option<SymId>>,
    pub(super) handled_atoms: Vec<SymId>,
}

impl PortWalkCtx<'_> {
    pub(super) fn mark_scope(&self) -> (usize, usize) {
        (self.port_undo.len(), self.shadowed_binders.len())
    }

    pub(super) fn rollback_scope(&mut self, port_mark: usize, shadow_mark: usize) {
        while self.port_undo.len() > port_mark {
            if let Some((sym, prev)) = self.port_undo.pop() {
                match prev {
                    Some(spec) => {
                        self.ports.insert(sym, spec);
                    }
                    None => {
                        self.ports.remove(&sym);
                    }
                }
            }
        }
        self.shadowed_binders.truncate(shadow_mark);
    }

    pub(super) fn bind_port(&mut self, sym: SymId, spec: PortSpec) {
        let prev = self.ports.insert(sym, spec);
        self.port_undo.push((sym, prev));
        if self.active_for_binders.contains(&Some(sym)) {
            self.shadowed_binders.push(sym);
        }
    }

    pub(super) fn shadow_name(&mut self, sym: SymId) {
        if let Some(prev) = self.ports.remove(&sym) {
            self.port_undo.push((sym, Some(prev)));
        }
        if self.active_for_binders.contains(&Some(sym)) {
            self.shadowed_binders.push(sym);
        }
    }
}

fn check_decl_ports(
    env: &mut TypeEnv,
    ast: &AstArena,
    mut decl_id: DeclId,
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    ports: &mut FastHashMap<SymId, PortSpec>,
) {
    let mut in_nonblocking = false;
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(decl_id) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("nonblocking"))
        {
            in_nonblocking = true;
        }
        decl_id = *decl;
    }
    let ret_atoms = resolved
        .decl_def(decl_id)
        .and_then(|d| env.fn_sigs.get(&d))
        .map_or_else(Vec::new, |s| atom_tags(&env.arena, s.ret_ty));
    let mut ctx = PortWalkCtx {
        env,
        ast,
        interner,
        ports,
        port_undo: Vec::new(),
        shadowed_binders: Vec::new(),
        in_nonblocking,
        ret_atoms,
        regions: Vec::new(),
        active_for_binders: Vec::new(),
        handled_atoms: Vec::new(),
    };
    let mut work = Vec::new();
    if enqueue_decl(&mut ctx, decl_id, &mut work) {
        run_port_walk(&mut ctx, work);
    }
}

fn enqueue_decl(ctx: &mut PortWalkCtx<'_>, mut decl_id: DeclId, work: &mut Vec<PortStep>) -> bool {
    while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(decl_id) {
        decl_id = *decl;
    }
    match ctx.ast.decl(decl_id) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            enqueue_scoped_body(ctx, params, *body, work);
            true
        }
        Some(Decl::Expr(body) | Decl::IndexedDef { value: body, .. }) => {
            let (port_mark, shadow_mark) = ctx.mark_scope();
            work.push(PortStep::PopScope {
                port_mark,
                shadow_mark,
            });
            work.push(PortStep::Expr {
                eid: *body,
                bound_sym: None,
            });
            true
        }
        Some(Decl::Bind { targets, value, .. }) => {
            let names = bind_target_syms(targets);
            let is_facet = matches!(ctx.ast.expr(*value), Some(Expr::WithFacet { .. }));
            if !is_facet && !names.is_empty() {
                work.push(PortStep::ShadowNames(names.into_boxed_slice()));
            } else if is_facet && names.len() > 1 {
                work.push(PortStep::ShadowNames(
                    names[1..].to_vec().into_boxed_slice(),
                ));
            }
            work.push(PortStep::Expr {
                eid: *value,
                bound_sym: first_bind_sym(targets),
            });
            true
        }
        Some(Decl::Push { target, value }) => {
            let span = ctx.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
            work.push(PortStep::PushStmt(Box::new(PushStmtStep {
                target: target.clone(),
                value: *value,
                span,
            })));
            true
        }
        _ => false,
    }
}

fn enqueue_scoped_body(
    ctx: &PortWalkCtx<'_>,
    params: &[Param],
    body: ExprId,
    work: &mut Vec<PortStep>,
) {
    let (port_mark, shadow_mark) = ctx.mark_scope();
    work.push(PortStep::PopScope {
        port_mark,
        shadow_mark,
    });
    work.push(PortStep::Expr {
        eid: body,
        bound_sym: None,
    });
    let pnames: Vec<SymId> = params.iter().map(|p| p.name).collect();
    if !pnames.is_empty() {
        work.push(PortStep::ShadowNames(pnames.into_boxed_slice()));
    }
    for p in params.iter().rev() {
        if let Some(d) = p.default {
            work.push(PortStep::Expr {
                eid: d,
                bound_sym: None,
            });
        }
    }
}

fn run_port_walk(ctx: &mut PortWalkCtx<'_>, mut work: Vec<PortStep>) {
    let mut sub_buf: Vec<(ExprId, Option<SymId>)> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            PortStep::PushRegion(r) => ctx.regions.push(r),
            PortStep::PopRegion => {
                let _ = ctx.regions.pop();
            }
            PortStep::PopBinders(n) => ctx.active_for_binders.truncate(n),
            PortStep::PopScope {
                port_mark,
                shadow_mark,
            } => ctx.rollback_scope(port_mark, shadow_mark),
            PortStep::PopHandled(n) => ctx.handled_atoms.truncate(n),
            PortStep::BindPort { sym, spec } => ctx.bind_port(sym, *spec),
            PortStep::ShadowNames(syms) => {
                for &sym in &syms {
                    ctx.shadow_name(sym);
                }
            }
            PortStep::ReadSym { sym, span } => check_port_read(ctx, sym, span),
            PortStep::LocalDecl(did) => {
                let _ = enqueue_decl(ctx, did, &mut work);
            }
            PortStep::EnterForBody(step) => enter_for_body(
                ctx,
                step.key_binders,
                step.all_syms,
                step.guard,
                step.body,
                &mut work,
            ),
            PortStep::PushStmt(step) => {
                check_push_target(ctx, &step.target, step.span);
                work.push(PortStep::Expr {
                    eid: step.value,
                    bound_sym: None,
                });
                for &k in step.target.keys.iter().rev() {
                    work.push(PortStep::Expr {
                        eid: k,
                        bound_sym: None,
                    });
                }
            }
            PortStep::Expr { eid, bound_sym } => {
                visit_port_expr(ctx, eid, bound_sym, &mut work, &mut sub_buf);
            }
        }
    }
}

fn visit_port_expr(
    ctx: &mut PortWalkCtx<'_>,
    eid: ExprId,
    bound_sym: Option<SymId>,
    work: &mut Vec<PortStep>,
    sub_buf: &mut Vec<(ExprId, Option<SymId>)>,
) {
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    super::unit_visit::check_via(ctx, eid, span);
    let Some(expr) = ctx.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::WithFacet { .. } => visit_with_facet(ctx, eid, bound_sym, span, work),
        Expr::Name(sym) => check_port_read(ctx, *sym, span),
        Expr::Index { .. } => visit_index_expr(ctx, eid, span, work),
        Expr::Block { stmts, tail } => {
            let (port_mark, shadow_mark) = ctx.mark_scope();
            work.push(PortStep::PopScope {
                port_mark,
                shadow_mark,
            });
            if let Some(t) = tail {
                work.push(PortStep::Expr {
                    eid: *t,
                    bound_sym: None,
                });
            }
            for &sid in stmts.iter().rev() {
                push_port_stmt(ctx.ast, sid, work);
            }
        }
        Expr::For { gens, guard, body } => visit_for_expr(gens, *guard, *body, work),
        Expr::Lambda { params, body } => enqueue_scoped_body(ctx, params, *body, work),
        Expr::Loop { step_var, body } => {
            let (port_mark, shadow_mark) = ctx.mark_scope();
            work.push(PortStep::PopScope {
                port_mark,
                shadow_mark,
            });
            if ctx
                .env
                .rec
                .fix_classifications
                .get(&eid)
                .is_some_and(|c| matches!(c.order, IterationOrder::Fix(_)))
            {
                ctx.regions.push(PureRegionKind::Fix);
                work.push(PortStep::PopRegion);
            }
            work.push(PortStep::Expr {
                eid: *body,
                bound_sym: None,
            });
            if let Some(t) = step_var {
                work.push(PortStep::ShadowNames(Box::new([*t])));
            }
        }
        Expr::Match { scrutinee, arms } => visit_match_expr(ctx, *scrutinee, arms, work),
        Expr::Else { expr: inner, arms } => visit_else_expr(ctx, *inner, arms, work),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => visit_method_expr(ctx, *receiver, *method, args, work),
        _ => {
            push_punned_substeps(ctx.ast, eid, work);
            sub_buf.clear();
            push_expr_subexprs(ctx.ast, eid, sub_buf);
            for &(s, b) in sub_buf.iter() {
                work.push(PortStep::Expr {
                    eid: s,
                    bound_sym: b,
                });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::FileId;
    use zed_syntax::parse_module;

    #[test]
    fn collect_unit_must_consume_extracts_bound_and_unbound_facets() {
        let mut i = Interner::new();
        let src = r#"
release_h(x: int) -> int = x;
h = raw with mustConsume(by: [release_h], else: "close");
raw2 with mustConsume(by: [release_h], else: "close");
"#;
        let p = parse_module(FileId(0), src, &mut i);
        let decls = collect_unit_must_consume_decls(&p.arena, &p.top_decls, &i);
        assert_eq!(decls.len(), 2);
    }
}
