//! Shared handler thunk lowering for multi-tag `else (#e0 | #e1 | ...) -> body`
//! arms, eliminating `O(n^2)` handler body duplication while preserving exact
//! minimal captures, RC balance, and payload-binder semantics.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, Pat, PatId, Stmt};
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{
    ApplyTarget, EdgeFact, ElseArm as ZirElseArm, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::elab::lower_closure::{CaptureInputs, CaptureSet, compute_lambda_captures_typed};
use crate::elab::lower_expr_step::{
    ElseBuildState, LowerStep, PendingElseTag, SavedLambdaEnv, ScopeMark, ZirLowerer,
};
use crate::order::push_expr_children;

/// Precomputes the set of atom tags in `root` that are guaranteed payloadless
/// in a single `O(|root|)` pass (`None` means conservative: any tag may carry a payload).
pub(super) fn collect_payloadless_tags(
    arena: &TypeArena,
    root: TypeId,
) -> Option<FastHashSet<SymId>> {
    let mut stack = vec![root];
    let mut bare = FastHashSet::default();
    let mut with_payload = FastHashSet::default();
    while let Some(id) = stack.pop() {
        match arena.get(id) {
            Some(TypeNode::Atom(tag)) => {
                bare.insert(*tag);
            }
            Some(TypeNode::AtomPayload { tag, .. }) => {
                with_payload.insert(*tag);
            }
            Some(TypeNode::AnyAtom | TypeNode::Any | TypeNode::Neg(_)) => return None,
            Some(TypeNode::Union(items) | TypeNode::Inter(items)) => {
                stack.extend(items.iter().copied());
            }
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    for tag in with_payload {
        bare.remove(&tag);
    }
    Some(bare)
}

pub(super) fn tag_is_statically_payloadless(
    arena: &TypeArena,
    root: TypeId,
    target: SymId,
) -> bool {
    collect_payloadless_tags(arena, root).is_some_and(|bare| bare.contains(&target))
}

/// Returns `true` when `root` contains a `Stmt::Return` targeting the enclosing
/// function (skipping nested `Expr::Lambda` and local `Decl::Function` scopes).
pub(crate) fn expr_contains_return(ast: &AstArena, root: ExprId) -> bool {
    let mut work = vec![root];
    while let Some(eid) = work.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Block { stmts, tail } = expr {
            work.extend(tail.iter().copied());
            for &sid in stmts {
                match ast.stmt(sid) {
                    Some(Stmt::Return(_)) => return true,
                    Some(
                        Stmt::Bind { value, .. }
                        | Stmt::Expr(value)
                        | Stmt::While(value)
                        | Stmt::Until(value)
                        | Stmt::Push { value, .. }
                        | Stmt::Emit { value, .. },
                    ) => work.push(*value),
                    _ => {}
                }
            }
        } else {
            push_expr_children(expr, &mut work);
        }
    }
    false
}

/// Checks whether every tag in `fresh` has identical simple variable payload
/// binders `(DefId, SymId)` so all arms can share a single `k`-parameter thunk.
pub(crate) fn extract_shared_payload_params(
    ctx: &ZirLowerer<'_>,
    fresh: &[SymId],
    payload_binders: &[(PatId, SymId)],
) -> Option<Vec<(DefId, SymId)>> {
    if payload_binders.is_empty() {
        return Some(Vec::new());
    }
    let mut by_tag: FastHashMap<SymId, Vec<PatId>> = FastHashMap::default();
    for &(pid, tag) in payload_binders {
        by_tag.entry(tag).or_default().push(pid);
    }
    let first_pids = by_tag.get(&fresh[0])?;
    let mut shared = Vec::with_capacity(first_pids.len());
    for &pid in first_pids {
        let (Pat::Name(sym), Resolution::Single(def_id)) =
            (ctx.ast.pat(pid)?, ctx.resolved.pat_resolution(pid)?)
        else {
            return None;
        };
        shared.push((*def_id, *sym));
    }
    for &tag in &fresh[1..] {
        let pids = by_tag.get(&tag)?;
        let same_shape = pids.len() == shared.len()
            && pids.iter().zip(&shared).all(|(&pid, &(exp_def, _))| {
                matches!(ctx.ast.pat(pid), Some(Pat::Name(_)))
                    && matches!(
                        ctx.resolved.pat_resolution(pid),
                        Some(Resolution::Single(d)) if *d == exp_def
                    )
            });
        if !same_shape {
            return None;
        }
    }
    Some(shared)
}

/// Launches iterative lowering of a single shared handler `NodeKind::Lambda`
/// in `st.parent` for all `fresh` tags in a multi-tag `else` or-pattern arm.
pub(crate) fn launch_shared_tag_thunk(
    ctx: &mut ZirLowerer<'_>,
    mut st: ElseBuildState,
    fresh: Vec<SymId>,
    shared_params: &[(DefId, SymId)],
    body_expr: ExprId,
    work: &mut Vec<LowerStep>,
) {
    ctx.cur_region = st.parent;
    let cap_inputs = CaptureInputs {
        ast: ctx.ast,
        resolved: ctx.resolved,
        binder_defs: &ctx.binder_defs,
        outer_locals: &ctx.def_values,
        outer_scope_syms: &ctx.scope_syms,
        has_this: ctx.this_val.is_some(),
    };
    let mut captures = compute_lambda_captures_typed(
        &cap_inputs,
        Some(ctx.typed),
        &[],
        body_expr,
        &mut ctx.capture_scratch,
    );
    if !shared_params.is_empty() {
        captures
            .free_defs
            .retain(|d| !shared_params.iter().any(|&(sd, _)| sd == *d));
    }
    let (specs, cap_vids) = build_thunk_specs(ctx, shared_params, &captures);
    let param_tys: Vec<ZirType> = specs[..shared_params.len()]
        .iter()
        .map(|s| s.fact.ty.clone())
        .collect();
    let (lam_rid, lam_params) = ctx.create_region(RegionKind::Lambda, &specs);
    let saved = swap_in_thunk_env(ctx, lam_rid, &lam_params, shared_params, &captures);
    let param_count = u32::try_from(shared_params.len()).unwrap_or(u32::MAX);
    let fn_fact = EdgeFact::typed(ZirType::Function {
        params: param_tys,
        results: vec![st.out_fact.ty.clone()],
    });
    for tag in fresh.into_iter().rev() {
        st.pending_tags.push(PendingElseTag {
            tag,
            payload_binders: Vec::new(),
            body: body_expr,
        });
    }
    st.active_handler = Some((
        st.parent,
        None,
        ScopeMark {
            def_undo_len: shared_params.len(),
            sym_undo_len: 0,
        },
    ));
    let span = ctx.ast.expr_span(body_expr).unwrap_or_else(Span::synthetic);
    work.push(LowerStep::StepElse(st));
    work.push(LowerStep::FinishLambda {
        saved,
        body_rid: lam_rid,
        param_count,
        captures: cap_vids,
        fn_fact,
        span,
    });
    work.push(LowerStep::EnterExpr(body_expr));
}

/// Emits one minimal `ElseHandler` region per tag in `st.pending_tags`, each
/// calling the shared `lam_val` thunk in `O(1)` nodes.
pub(crate) fn finish_shared_tag_thunk(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ElseBuildState,
    param_count: usize,
    lam_val: ValueId,
) {
    let payloadless_tags = (param_count == 0)
        .then(|| collect_payloadless_tags(&ctx.typed.arena, st.base_ty))
        .flatten();
    let mut call_args = Vec::with_capacity(param_count + 1);
    while let Some(pending) = st.pending_tags.pop() {
        let payloadless = payloadless_tags
            .as_ref()
            .is_some_and(|bare| bare.contains(&pending.tag));
        let atom_fact = EdgeFact::typed(if payloadless {
            ZirType::Atom(Some(pending.tag))
        } else {
            ZirType::Atom(None)
        });
        let (h_rid, h_params) =
            ctx.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_fact)]);
        call_args.clear();
        call_args.push(lam_val);
        if param_count > 0 {
            let payload = ctx.emit_prim(
                h_rid,
                PrimOp::AtomPayload,
                &[h_params[0]],
                EdgeFact::unknown(),
                st.span,
            );
            if param_count == 1 {
                call_args.push(payload);
            } else {
                for i in 0..param_count {
                    let idx = u32::try_from(i).unwrap_or(u32::MAX);
                    let elem = ctx.emit_prim(
                        h_rid,
                        PrimOp::TupleGet(idx),
                        &[payload],
                        EdgeFact::unknown(),
                        st.span,
                    );
                    call_args.push(elem);
                }
            }
        }
        let call_val = ctx.emit_apply(
            h_rid,
            ApplyTarget::Indirect,
            &call_args,
            &st.out_fact,
            st.span,
        );
        ctx.set_region_results(h_rid, &[call_val]);
        st.zir_arms.push(ZirElseArm {
            atom: pending.tag,
            handler: h_rid,
        });
    }
    ctx.cur_region = st.parent;
}

fn build_thunk_specs(
    ctx: &ZirLowerer<'_>,
    shared_params: &[(DefId, SymId)],
    captures: &CaptureSet,
) -> (Vec<ParamSpec>, Vec<ValueId>) {
    let mut cap_vids =
        Vec::with_capacity(captures.free_defs.len() + usize::from(captures.captures_this));
    let mut specs = Vec::with_capacity(shared_params.len() + cap_vids.capacity());
    for &(def_id, sym) in shared_params {
        specs.push(ParamSpec::named(sym, ctx.def_fact(def_id)));
    }
    if captures.captures_this
        && let Some(tv) = ctx.this_val
    {
        let tf = ctx
            .builder
            .module()
            .edge_fact(tv)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        cap_vids.push(tv);
        specs.push(ParamSpec::new(tf));
    }
    for &def_id in &captures.free_defs {
        if let Some(&ov) = ctx.def_values.get(&def_id) {
            let of = ctx
                .builder
                .module()
                .edge_fact(ov)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            cap_vids.push(ov);
            specs.push(ParamSpec {
                name: ctx.resolved.def(def_id).map(|info| info.name),
                fact: of,
            });
        }
    }
    (specs, cap_vids)
}

fn swap_in_thunk_env(
    ctx: &mut ZirLowerer<'_>,
    body_rid: RegionId,
    body_params: &[ValueId],
    shared_params: &[(DefId, SymId)],
    captures: &CaptureSet,
) -> SavedLambdaEnv {
    let saved = SavedLambdaEnv {
        region: ctx.cur_region,
        def_values: std::mem::take(&mut ctx.def_values),
        scope_syms: std::mem::take(&mut ctx.scope_syms),
        def_undo: std::mem::take(&mut ctx.def_undo),
        sym_undo: std::mem::take(&mut ctx.sym_undo),
        this_val: ctx.this_val.take(),
        non_tail_depth: std::mem::replace(&mut ctx.non_tail_depth, 0),
    };
    ctx.cur_region = body_rid;
    ctx.def_values = FastHashMap::default();
    ctx.def_values.reserve(body_params.len());
    for (i, &(def_id, sym)) in shared_params.iter().enumerate() {
        if let Some(&p_vid) = body_params.get(i) {
            ctx.def_values.insert(def_id, p_vid);
            ctx.scope_syms.insert(sym, def_id);
        }
    }
    let mut cap_slot = shared_params.len();
    if captures.captures_this && cap_slot < body_params.len() {
        ctx.this_val = Some(body_params[cap_slot]);
        cap_slot += 1;
    }
    for &def_id in &captures.free_defs {
        if let Some(&cap_param_vid) = body_params.get(cap_slot) {
            ctx.def_values.insert(def_id, cap_param_vid);
            if let Some(info) = ctx.resolved.def(def_id) {
                ctx.scope_syms.entry(info.name).or_insert(def_id);
            }
            cap_slot += 1;
        }
    }
    saved
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;

    #[test]
    fn tag_is_statically_payloadless_handles_neg_and_inter_conservatively() {
        let mut interner = Interner::new();
        let mut arena = TypeArena::new();
        let err = interner.intern("err");
        let other = interner.intern("other");
        let bare = arena.atom(err);
        let bare_other = arena.atom(other);
        let pay = arena.atom_payload(err, arena.str_ty);
        let int_ty = arena.int_ty;
        let pure_u = arena.union([int_ty, bare, bare_other]);
        assert!(tag_is_statically_payloadless(&arena, pure_u, err));
        let mixed_u = arena.union([int_ty, bare, pay, bare_other]);
        assert!(!tag_is_statically_payloadless(&arena, mixed_u, err));
        assert!(tag_is_statically_payloadless(&arena, mixed_u, other));
        let neg_int = arena.neg(int_ty);
        let neg_u = arena.union([bare, neg_int]);
        assert!(!tag_is_statically_payloadless(&arena, neg_u, err));
        let inter_p = arena.inter([pay, arena.any_atom]);
        let inter_u = arena.union([bare, inter_p]);
        assert!(!tag_is_statically_payloadless(&arena, inter_u, err));
    }
}
