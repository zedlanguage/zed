//! ZIR elaboration for surface calculus-register `Expr::Remap` (`as`/`into`),
//! emitting validated, RC-balanced `PrimOp::Reindex` (with `ValueKeyPath`
//! metadata and outer captures) and optional nested `emit_reduced_folds` (`R3-02a`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, Param, RemapClause};
use zed_zir::{
    EdgeFact, KeyPath, NodeId, OriginDescriptor, PrimOp, RegionId, RegionKind, ReindexEmitSpec,
    ValueId, ValueKeyPath, ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_as_into_fold::{emit_reduced_folds, nested_map_zir_type};
use crate::elab::lower_closure::{CapWork, CaptureScratch, CaptureSet};
use crate::elab::lower_expr_keypath::enter_zir_keypath;
use crate::elab::lower_expr_remap_key::{OutKeySpec, build_key_lambda, build_val_lambda};
use crate::elab::lower_expr_step::{LowerStep, SavedLambdaEnv, ZirLowerer, pop_val};
use crate::elab::lower_remap::{RemapStep, lower_cert_to_zir};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::remap_expr::{CheckedRemapExpr, RemapReducerKind};
use crate::remap_lit::synthesize_identity_cert;

/// Completion frame for surface `Expr::Remap` ZIR lowering.
pub(crate) struct RemapExprZirStep {
    pub(crate) eid: ExprId,
    pub(crate) plan: CheckedRemapExpr,
    pub(crate) fact: EdgeFact,
    pub(crate) span: Span,
}

/// Dispatches `R3-02a` keypath provenance queries and surface `Expr::Remap`
/// clauses in [`crate::elab::lower_expr_enter`], returning `Ok(true)` if handled.
pub(crate) fn try_enter_r3_wire_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<bool, ElabError> {
    if let Some(q) = ctx.typed.remap_wire.keypath_queries.get(&eid).cloned() {
        enter_zir_keypath(ctx, q, fact, span, work, vals)?;
        return Ok(true);
    }
    if let Some(plan) = ctx.typed.orders.coll_part_win_plan(eid).cloned() {
        let expr = ctx
            .ast
            .expr(eid)
            .cloned()
            .ok_or(ElabError::MissingAstNode {
                kind: "cpw",
                id: eid.0,
            })?;
        crate::elab::lower_coll_part_win::enter_zir_coll_part_win(
            ctx, plan, expr, fact, span, work, vals,
        )?;
        return Ok(true);
    }
    if let Some(plan) = ctx.typed.remap_wire.remap_exprs.get(&eid).cloned() {
        enter_zir_remap_expr(ctx, eid, plan, fact, span, work)?;
        return Ok(true);
    }
    Ok(false)
}

/// Schedules ZIR lowering for a checked surface `Expr::Remap`.
pub(crate) fn enter_zir_remap_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    plan: CheckedRemapExpr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let Some(Expr::Remap(r)) = ctx.ast.expr(eid) else {
        return Err(ElabError::MissingAstNode {
            kind: "remap",
            id: eid.0,
        });
    };
    let source = r.source;
    let custom_red = matches!(plan.reducer, Some(RemapReducerKind::CustomFn))
        .then_some(r.reducer)
        .flatten();
    work.push(LowerStep::Remap(Box::new(RemapStep::RemapExpr(
        RemapExprZirStep {
            eid,
            plan,
            fact,
            span,
        },
    ))));
    if let Some(red_eid) = custom_red {
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(red_eid));
    }
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(source));
    Ok(())
}

/// Completes a [`RemapExprZirStep`] frame, emitting `key_fn`, `val_fn`,
/// `emit_reindex`, and optional `emit_reduced_folds`.
pub(crate) fn run_zir_remap_expr_step(
    ctx: &mut ZirLowerer<'_>,
    step: RemapExprZirStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let custom_red_val =
        matches!(step.plan.reducer, Some(RemapReducerKind::CustomFn)).then(|| pop_val(vals));
    let src_val = pop_val(vals);
    let Some(Expr::Remap(r)) = ctx.ast.expr(step.eid).cloned() else {
        return Err(ElabError::MissingAstNode {
            kind: "remap",
            id: step.eid.0,
        });
    };
    let span = step.span;
    let plan = &step.plan;
    let in_depth = if plan.input_is_flat_tuple {
        1
    } else {
        r.key_binders.len()
    };
    let in_key_zir: Vec<ZirType> = plan
        .in_key_tys
        .iter()
        .map(|&t| lower_type_to_edge_fact(&ctx.typed.arena, t).ty)
        .collect();
    let in_val_fact = lower_type_to_edge_fact(&ctx.typed.arena, plan.in_val_ty);
    let eff_keys = build_eff_out_keys(&r, plan);
    let level_key_tys = collect_eff_key_tys(ctx, &r, plan, &in_key_zir);
    let is_flat_tuple_out = r.output_tupled && r.out_keys.len() >= 2 && plan.reducer.is_none();
    let reindex_out_depth = if is_flat_tuple_out { 1 } else { eff_keys.len() };
    let leaf_fact = lower_type_to_edge_fact(&ctx.typed.arena, plan.out_val_ty);

    let key_fn = build_key_lambda(
        ctx,
        &r,
        plan,
        (&in_key_zir, &in_val_fact),
        &eff_keys,
        (in_depth, reindex_out_depth, is_flat_tuple_out),
        span,
    )?;
    let val_fn = build_val_lambda(
        ctx,
        &r,
        plan,
        (&in_key_zir, &in_val_fact, &leaf_fact),
        in_depth,
        span,
    )?;

    let spec = build_reindex_spec(plan, src_val, span);
    let reindex_fact = if plan.reducer.is_some() {
        EdgeFact::typed(nested_map_zir_type(&level_key_tys, &leaf_fact.ty))
    } else {
        step.fact.clone()
    };
    let reindex_res = ctx.builder.emit_reindex(
        ctx.cur_region,
        src_val,
        key_fn,
        Some(val_fn),
        spec,
        reindex_fact,
        span,
    );
    let reindexed = ctx.try_zir(reindex_res, (NodeId(0), ValueId(0))).1;
    let out_val = finish_zir_remap_reducer(
        ctx,
        &r,
        &step,
        reindexed,
        custom_red_val,
        &level_key_tys,
        &leaf_fact,
    )?;
    vals.push(out_val);
    Ok(())
}

fn finish_zir_remap_reducer(
    ctx: &mut ZirLowerer<'_>,
    r: &RemapClause,
    step: &RemapExprZirStep,
    reindexed: ValueId,
    custom_red_val: Option<ValueId>,
    level_key_tys: &[ZirType],
    leaf_fact: &EdgeFact,
) -> Result<ValueId, ElabError> {
    match step.plan.reducer {
        Some(RemapReducerKind::Monoid(op)) => Ok(emit_guarded_monoid_folds(
            ctx,
            step.eid,
            reindexed,
            level_key_tys,
            r.out_keys.len(),
            leaf_fact,
            &step.fact,
            op,
            step.span,
        )),
        Some(RemapReducerKind::CustomFn) => {
            let red_val = custom_red_val.unwrap_or(ValueId(0));
            Ok(
                crate::elab::lower_as_into_fold_custom::emit_guarded_custom_folds(
                    ctx,
                    step.eid,
                    reindexed,
                    red_val,
                    level_key_tys,
                    r.out_keys.len(),
                    leaf_fact,
                    &step.fact,
                    step.span,
                ),
            )
        }
        None => Ok(reindexed),
    }
}

fn build_eff_out_keys(r: &RemapClause, plan: &CheckedRemapExpr) -> Vec<OutKeySpec> {
    let mut keys: Vec<OutKeySpec> = r
        .out_keys
        .iter()
        .map(|lv| OutKeySpec::Expr(lv.expr))
        .collect();
    for &idx in &plan.residue_in_indices {
        keys.push(OutKeySpec::InputCoord(idx));
    }
    keys
}

fn collect_eff_key_tys(
    ctx: &ZirLowerer<'_>,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    in_key_zir: &[ZirType],
) -> Vec<ZirType> {
    let mut tys: Vec<ZirType> = plan
        .out_key_tys
        .iter()
        .map(|&t| lower_type_to_edge_fact(&ctx.typed.arena, t).ty)
        .collect();
    if r.reducer.is_some() {
        for &idx in &plan.residue_in_indices {
            tys.push(in_key_zir.get(idx).cloned().unwrap_or(ZirType::Unknown));
        }
    }
    tys
}

fn build_reindex_spec(plan: &CheckedRemapExpr, src_val: ValueId, span: Span) -> ReindexEmitSpec {
    let cert = match &plan.cert {
        Some(c) => lower_cert_to_zir(c),
        None => lower_cert_to_zir(&synthesize_identity_cert()),
    };
    let kp = ValueKeyPath::derived(
        ValueId(0),
        src_val,
        plan.lineage.clone(),
        KeyPath::root(),
        OriginDescriptor::with_span(span),
    );
    ReindexEmitSpec {
        move_kind: plan.move_kind,
        cert,
        lineage: plan.lineage.clone(),
        empty_level_policy: plan.empty_level_policy,
        may_collide: plan.may_collide,
        keypath: Some(kp),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "guarded fold emission threads lowerer, expr id, reindexed value, level types, counts, facts, op, and span"
)]
fn emit_guarded_monoid_folds(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    reindexed: ValueId,
    level_key_tys: &[ZirType],
    out_count: usize,
    leaf_fact: &EdgeFact,
    out_fact: &EdgeFact,
    op: crate::elab::lower_as_into_fold::ReducerOp,
    span: Span,
) -> ValueId {
    let parent = ctx.cur_region;
    let total_levels = level_key_tys.len();
    let sym_count: usize = ((out_count + 1)..=total_levels).sum();
    let base_sym = 0x7000_0000u32 | ((eid.0 & 0x000F_FFFF) << 8);
    let fold_syms: Vec<SymId> = (0..sym_count)
        .map(|i| SymId(base_sym.wrapping_add(u32::try_from(i).unwrap_or(0))))
        .collect();
    let is_atom = ctx.emit_prim(
        parent,
        PrimOp::IsAnyAtom,
        &[reindexed],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (ok_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let folded = emit_reduced_folds(
        ctx,
        ok_rid,
        reindexed,
        level_key_tys,
        out_count,
        total_levels,
        leaf_fact,
        op,
        &fold_syms,
        span,
    );
    ctx.set_region_results(ok_rid, &[folded]);
    let (err_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(err_rid, &[reindexed]);
    ctx.emit_gamma(parent, is_atom, &[], &[ok_rid, err_rid], out_fact, span)
}

/// Computes the highest input key binder coordinate and value-binder dependency
/// referenced by `root`, used to preserve empty inner map prefixes identically
/// across ZIR and `zed-kernel` lowering.
pub(crate) fn expr_binder_dep(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    root: ExprId,
    key_defs: &[Option<DefId>],
    val_def: Option<DefId>,
) -> (Option<usize>, bool) {
    let mut max_key: Option<usize> = None;
    let mut uses_val = false;
    crate::cone_walk::walk_expr_preorder(ast, root, |eid| {
        if matches!(ast.expr(eid), Some(Expr::Name(_)))
            && let Some(Resolution::Single(d)) = resolved.expr_resolution(eid)
        {
            if val_def == Some(*d) {
                uses_val = true;
            }
            if let Some(pos) = key_defs.iter().position(|k| *k == Some(*d)) {
                max_key = Some(max_key.map_or(pos, |m| m.max(pos)));
            }
        }
        true
    });
    (max_key, uses_val)
}

/// Number of leading output key levels evaluable when only the first `d` input
/// key coordinates are bound (for preserving empty inner levels).
pub(crate) fn prefix_len_for_depth(deps: &[(Option<usize>, bool)], d: usize) -> usize {
    let mut keep = 0usize;
    for &(max_key, uses_val) in deps {
        if uses_val || max_key.is_some_and(|k| k >= d) {
            break;
        }
        keep += 1;
    }
    keep
}

pub(crate) fn params_kp_zir_type(
    in_key_zir: &[ZirType],
    in_depth: usize,
    flat_tuple: bool,
) -> ZirType {
    if in_depth == 1 && !flat_tuple {
        in_key_zir.first().cloned().unwrap_or(ZirType::Unknown)
    } else {
        ZirType::Tuple(in_key_zir.to_vec())
    }
}

pub(crate) fn synthetic_binder_params(r: &RemapClause) -> Vec<Param> {
    let mut out = Vec::with_capacity(r.key_binders.len() + 1);
    for b in &r.key_binders {
        if let Some(name) = b.name {
            out.push(Param {
                name,
                ty: None,
                default: None,
                span: b.span,
            });
        }
    }
    if let Some(name) = r.val_binder.name {
        out.push(Param {
            name,
            ty: None,
            default: None,
            span: r.val_binder.span,
        });
    }
    out
}

pub(crate) fn swap_remap_env(
    ctx: &mut ZirLowerer<'_>,
    lam_rid: RegionId,
    cap_params: &[ValueId],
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
    ctx.cur_region = lam_rid;
    let mut idx = 0usize;
    if captures.captures_this && saved.this_val.is_some() {
        ctx.this_val = cap_params.get(idx).copied();
        idx += 1;
    }
    for &def_id in &captures.free_defs {
        if saved.def_values.contains_key(&def_id)
            && let Some(&pv) = cap_params.get(idx)
        {
            let sym = ctx.resolved.def(def_id).map(|info| info.name);
            ctx.bind_local(def_id, sym, pv);
            idx += 1;
        }
    }
    saved
}

/// Schedules capture discovery across `Expr::Remap` while respecting binder
/// shadowing of `key_binders` and `val_binder`.
pub(crate) fn visit_remap_captures(r: &RemapClause, scratch: &mut CaptureScratch) {
    if let Some(red) = r.reducer {
        scratch.push_work(CapWork::Expr(red));
    }
    scratch.push_work(CapWork::PopBoundScope);
    scratch.push_work(CapWork::Expr(r.out_val));
    for lv in r.out_keys.iter().rev() {
        scratch.push_work(CapWork::Expr(lv.expr));
    }
    if let Some(sym) = r.val_binder.name {
        scratch.push_work(CapWork::BindName(sym, r.val_binder.span));
    }
    for b in r.key_binders.iter().rev() {
        if let Some(sym) = b.name {
            scratch.push_work(CapWork::BindName(sym, b.span));
        }
    }
    scratch.push_work(CapWork::PushBoundScope);
    scratch.push_work(CapWork::Expr(r.source));
}

pub(crate) fn restore_remap_lambda(ctx: &mut ZirLowerer<'_>, saved: SavedLambdaEnv) -> RegionId {
    let parent = saved.region;
    ctx.cur_region = parent;
    ctx.def_values = saved.def_values;
    ctx.scope_syms = saved.scope_syms;
    ctx.def_undo = saved.def_undo;
    ctx.sym_undo = saved.sym_undo;
    ctx.this_val = saved.this_val;
    ctx.non_tail_depth = saved.non_tail_depth;
    parent
}
