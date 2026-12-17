//! Iterative ZIR elaboration and eager Layer-2 AD lowering (`jvp`, `vjp`,
//! `grad`) for checked surface AD and symbolic call sites (`R6-02b`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, Param};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType, tangent_zir_type,
};

use crate::ad::wire::{AdCallPlan, AdInvokeMode, AdSurfaceKind, AdTarget};
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::elab::{ArgSource, ElabError};

/// Call-completion payload for a surface AD or symbolic call site.
pub(crate) struct AdCallFinish {
    pub(crate) ad_fid: FuncId,
    pub(crate) primal_fid: FuncId,
    pub(crate) mode: AdInvokeMode,
    pub(crate) ad_param_facts: Vec<EdgeFact>,
    pub(crate) ad_ret_fact: EdgeFact,
    pub(crate) primal_ret_fact: EdgeFact,
}

pub(crate) struct PendingInlineLambda {
    pub(crate) body_rid: RegionId,
    pub(crate) param_vids: Vec<ValueId>,
    pub(crate) ast_params: Vec<Param>,
    pub(crate) body_expr: ExprId,
}

pub(crate) struct PendingAdElab {
    pub(crate) ad_fid: FuncId,
    pub(crate) primal_fid: FuncId,
    pub(crate) plan: AdCallPlan,
}

/// Deferred AD/symbolic elaboration queues attached to [`ZirLowerer`].
#[derive(Default)]
pub(crate) struct PendingAdState {
    pub(crate) entries: Vec<PendingAdElab>,
    pub(crate) by_call: FastHashMap<ExprId, FuncId>,
    pub(crate) inline_lambdas: Vec<PendingInlineLambda>,
    pub(crate) lambda_funcs: FastHashMap<ExprId, FuncId>,
    pub(crate) min_max_funcs: FastHashMap<(bool, u8), FuncId>,
    pub(crate) next_synth_sym: u32,
}

impl PendingAdState {
    fn fresh_name(&mut self) -> SymId {
        let id = 0x7000_0000u32.saturating_add(self.next_synth_sym);
        self.next_synth_sym = self.next_synth_sym.saturating_add(1);
        SymId(id)
    }
}

pub(crate) use super::lower_ad_fin::emit_min_max_gamma;

/// Intercepts checked surface AD / symbolic calls (`jvp`, `vjp`, `grad`, `hvp`,
/// `diff`, `simplify`, `expand`) during ZIR call elaboration.
pub(crate) fn try_enter_ad_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Option<Result<(), ElabError>> {
    let plan = ctx.typed.linalg_ad.ad_calls.get(&call_id)?.clone();
    Some(enter_ad_call_inner(
        ctx, call_id, plan, ret_fact, span, work,
    ))
}

fn enter_ad_call_inner(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    plan: AdCallPlan,
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let (ad_fid, primal_fid) = ensure_ad_func(ctx, call_id, &plan)?;
    let (ad_param_facts, ad_ret_fact) = ad_func_signature(ctx, &plan);
    let primal_ret_fact = lower_type_to_edge_fact(&ctx.typed.arena, plan.ret_ty);
    let sources: Vec<ArgSource> = plan
        .arg_exprs
        .iter()
        .copied()
        .map(ArgSource::Expr)
        .collect();
    work.push(LowerStep::FinishCall {
        call_id,
        kind: CallFinishKind::AdCall(Box::new(AdCallFinish {
            ad_fid,
            primal_fid,
            mode: plan.mode,
            ad_param_facts,
            ad_ret_fact,
            primal_ret_fact,
        })),
        arg_count: sources.len(),
        ret_fact,
        span,
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

fn ensure_ad_func(
    ctx: &mut ZirLowerer<'_>,
    root_call: ExprId,
    root_plan: &AdCallPlan,
) -> Result<(FuncId, FuncId), ElabError> {
    let mut chain: Vec<(ExprId, AdCallPlan)> = vec![(root_call, root_plan.clone())];
    while let Some((_, top)) = chain.last() {
        if let AdTarget::NestedAd(inner_eid) = top.target
            && !ctx.pending_ad.by_call.contains_key(&inner_eid)
            && let Some(inner_plan) = ctx.typed.linalg_ad.ad_calls.get(&inner_eid).cloned()
        {
            chain.push((inner_eid, inner_plan));
        } else {
            break;
        }
    }
    let mut last_pair = (FuncId(0), FuncId(0));
    while let Some((cid, plan)) = chain.pop() {
        let primal_fid = resolve_primal_target(ctx, &plan)?;
        let ad_fid = if let Some(&existing) = ctx.pending_ad.by_call.get(&cid) {
            existing
        } else {
            let fid = alloc_ad_placeholder(ctx, &plan);
            ctx.pending_ad.by_call.insert(cid, fid);
            ctx.pending_ad.entries.push(PendingAdElab {
                ad_fid: fid,
                primal_fid,
                plan,
            });
            fid
        };
        last_pair = (ad_fid, primal_fid);
    }
    Ok(last_pair)
}

fn resolve_primal_target(ctx: &mut ZirLowerer<'_>, plan: &AdCallPlan) -> Result<FuncId, ElabError> {
    match plan.target {
        AdTarget::TopFunc(def_id) => {
            ctx.func_ids
                .get(def_id)
                .copied()
                .ok_or(ElabError::UnresolvedBinding {
                    name: SymId(def_id.0),
                    span: plan.span,
                })
        }
        AdTarget::NestedAd(inner_eid) => {
            ctx.pending_ad
                .by_call
                .get(&inner_eid)
                .copied()
                .ok_or(ElabError::UnsupportedExpr {
                    kind: "nested AD callee not elaborated",
                    span: plan.span,
                })
        }
        AdTarget::InlineLambda(lam_eid) => alloc_inline_lambda_helper(ctx, lam_eid, plan),
    }
}

fn alloc_inline_lambda_helper(
    ctx: &mut ZirLowerer<'_>,
    lam_eid: ExprId,
    plan: &AdCallPlan,
) -> Result<FuncId, ElabError> {
    if let Some(&fid) = ctx.pending_ad.lambda_funcs.get(&lam_eid) {
        return Ok(fid);
    }
    let Some(Expr::Lambda { params, body, .. }) = ctx.ast.expr(lam_eid).cloned() else {
        return Err(ElabError::UnsupportedExpr {
            kind: "expected inline lambda AD callee",
            span: plan.span,
        });
    };
    let specs: Vec<ParamSpec> = params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let ty = plan
                .param_tys
                .get(i)
                .copied()
                .unwrap_or(ctx.typed.arena.any);
            ParamSpec::named(p.name, lower_type_to_edge_fact(&ctx.typed.arena, ty))
        })
        .collect();
    let (body_rid, param_vids) = ctx.create_region(RegionKind::Function, &specs);
    let name = ctx.pending_ad.fresh_name();
    let fid = ctx.add_function(name, body_rid, false, plan.span);
    ctx.pending_ad.lambda_funcs.insert(lam_eid, fid);
    ctx.pending_ad.inline_lambdas.push(PendingInlineLambda {
        body_rid,
        param_vids,
        ast_params: params,
        body_expr: body,
    });
    Ok(fid)
}

fn ad_func_signature(ctx: &ZirLowerer<'_>, plan: &AdCallPlan) -> (Vec<EdgeFact>, EdgeFact) {
    let primal_params: Vec<EdgeFact> = plan
        .param_tys
        .iter()
        .map(|&t| lower_type_to_edge_fact(&ctx.typed.arena, t))
        .collect();
    let primal_ret = lower_type_to_edge_fact(&ctx.typed.arena, plan.ret_ty);
    let nd = (!plan.kinks_zero && plan.may_kink)
        .then_some(ctx.typed.linalg_ad.not_diff_sym)
        .flatten();
    let tan_of = |ty: &ZirType| -> ZirType {
        let base = tangent_zir_type(ty);
        match nd {
            Some(sym) => ZirType::Union(vec![base, ZirType::Atom(Some(sym))]),
            None => base,
        }
    };
    let dx_packed = || -> ZirType {
        let ts: Vec<ZirType> = primal_params.iter().map(|f| tan_of(&f.ty)).collect();
        let packed = match ts.as_slice() {
            [] => ZirType::Unit,
            [one] => one.clone(),
            many => ZirType::Tuple(many.to_vec()),
        };
        match nd {
            Some(sym) if primal_params.len() != 1 => {
                ZirType::Union(vec![packed, ZirType::Atom(Some(sym))])
            }
            _ => packed,
        }
    };
    match plan.kind {
        AdSurfaceKind::Jvp => {
            let mut ps = primal_params.clone();
            ps.extend(primal_params.iter().map(|f| EdgeFact::typed(tan_of(&f.ty))));
            let out = EdgeFact::typed(ZirType::Tuple(vec![
                primal_ret.ty.clone(),
                tan_of(&primal_ret.ty),
            ]));
            (ps, out)
        }
        AdSurfaceKind::Vjp => {
            let dx = dx_packed();
            let mut ps = primal_params;
            ps.push(EdgeFact::typed(tan_of(&primal_ret.ty)));
            let out = EdgeFact::typed(ZirType::Tuple(vec![primal_ret.ty, dx]));
            (ps, out)
        }
        AdSurfaceKind::Grad => {
            let dx = dx_packed();
            (primal_params, EdgeFact::typed(dx))
        }
        AdSurfaceKind::Hvp => {
            let mut ps = primal_params.clone();
            ps.extend(
                primal_params
                    .iter()
                    .map(|f| EdgeFact::typed(tangent_zir_type(&f.ty))),
            );
            (ps, EdgeFact::typed(dx_packed()))
        }
        AdSurfaceKind::SymIntegral => {
            let mut ps = primal_params;
            ps.push(primal_ret.clone());
            (ps, primal_ret)
        }
        AdSurfaceKind::SymDiff
        | AdSurfaceKind::SymSimplify
        | AdSurfaceKind::SymExpand
        | AdSurfaceKind::SymNnf
        | AdSurfaceKind::SymAnf
        | AdSurfaceKind::SymDnf
        | AdSurfaceKind::SymCnf
        | AdSurfaceKind::SymCollect => (primal_params, primal_ret),
    }
}

fn alloc_ad_placeholder(ctx: &mut ZirLowerer<'_>, plan: &AdCallPlan) -> FuncId {
    let (param_facts, ret_fact) = ad_func_signature(ctx, plan);
    let specs: Vec<ParamSpec> = param_facts.into_iter().map(ParamSpec::new).collect();
    let (body_rid, _) = ctx.create_region(RegionKind::Function, &specs);
    let dummy = emit_placeholder_val(ctx, body_rid, &ret_fact.ty, plan.span);
    ctx.set_region_results(body_rid, &[dummy]);
    let name = ctx.pending_ad.fresh_name();
    ctx.add_function(name, body_rid, false, plan.span)
}

fn emit_placeholder_val(
    ctx: &mut ZirLowerer<'_>,
    rid: RegionId,
    ty: &ZirType,
    span: Span,
) -> ValueId {
    let f = EdgeFact::typed(ty.clone());
    match ty {
        ZirType::F64 => ctx.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f, span),
        ZirType::F32 => ctx.emit_const(rid, ConstVal::F32(CanonF32::new(0.0)), f, span),
        ZirType::Int => ctx.emit_const(rid, ConstVal::Int(Int::from(0)), f, span),
        ZirType::Rat => ctx.emit_const(rid, ConstVal::Rat(Rat::zero()), f, span),
        ZirType::Bool => ctx.emit_const(rid, ConstVal::Bool(false), f, span),
        ZirType::Atom(Some(sym)) => ctx.emit_const(rid, ConstVal::Atom(*sym), f, span),
        ZirType::Tuple(elems) => {
            let parts: Vec<ValueId> = elems
                .iter()
                .map(|e| emit_placeholder_val(ctx, rid, e, span))
                .collect();
            ctx.emit_prim(rid, PrimOp::TupleMake, &parts, f, span)
        }
        ZirType::Array(_) => ctx.emit_prim(rid, PrimOp::ArrayMake, &[], f, span),
        ZirType::Union(arms) => {
            if let Some(first) = arms.first() {
                emit_placeholder_val(ctx, rid, first, span)
            } else {
                ctx.emit_const(rid, ConstVal::Unit, f, span)
            }
        }
        _ => ctx.emit_const(rid, ConstVal::Unit, f, span),
    }
}

/// Emits the ZIR call, curried eta-wrapper, or two-stage `vjp` pullback closure.
pub(crate) fn finish_ad_call(
    ctx: &mut ZirLowerer<'_>,
    ad: AdCallFinish,
    args: &[ValueId],
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    match ad.mode {
        AdInvokeMode::Applied => Ok(ctx.emit_apply(
            ctx.cur_region,
            ApplyTarget::Direct(ad.ad_fid),
            args,
            ret_fact,
            span,
        )),
        AdInvokeMode::Curried => {
            let specs: Vec<ParamSpec> = ad.ad_param_facts.into_iter().map(ParamSpec::new).collect();
            let (lam_rid, p_vids) = ctx.create_region(RegionKind::Lambda, &specs);
            let out = ctx.emit_apply(
                lam_rid,
                ApplyTarget::Direct(ad.ad_fid),
                &p_vids,
                &ad.ad_ret_fact,
                span,
            );
            ctx.set_region_results(lam_rid, &[out]);
            let p_cnt = u32::try_from(p_vids.len()).unwrap_or(u32::MAX);
            Ok(ctx.emit_lambda(
                ctx.cur_region,
                lam_rid,
                p_cnt,
                1,
                &[],
                ret_fact.clone(),
                span,
            ))
        }
        AdInvokeMode::VjpPullback => emit_vjp_pullback_pair(ctx, ad, args, ret_fact, span),
    }
}

fn emit_vjp_pullback_pair(
    ctx: &mut ZirLowerer<'_>,
    ad: AdCallFinish,
    args: &[ValueId],
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let y = ctx.emit_apply(
        ctx.cur_region,
        ApplyTarget::Direct(ad.primal_fid),
        args,
        &ad.primal_ret_fact,
        span,
    );
    let u_fact = ad
        .ad_param_facts
        .last()
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let dx_fact = match &ad.ad_ret_fact.ty {
        ZirType::Tuple(es) => es
            .get(1)
            .cloned()
            .map_or_else(EdgeFact::unknown, EdgeFact::typed),
        _ => EdgeFact::unknown(),
    };
    let mut lam_specs = Vec::with_capacity(1 + args.len());
    lam_specs.push(ParamSpec::new(u_fact.clone()));
    for &arg_vid in args {
        let af = ctx
            .builder
            .module()
            .edge_fact(arg_vid)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        lam_specs.push(ParamSpec::new(af));
    }
    let (lam_rid, lam_params) = ctx.create_region(RegionKind::Lambda, &lam_specs);
    let mut call_ins = Vec::with_capacity(args.len() + 1);
    call_ins.extend_from_slice(&lam_params[1..]);
    call_ins.push(lam_params[0]);
    let pair = ctx.emit_apply(
        lam_rid,
        ApplyTarget::Direct(ad.ad_fid),
        &call_ins,
        &ad.ad_ret_fact,
        span,
    );
    let dx = ctx.emit_prim(lam_rid, PrimOp::TupleGet(1), &[pair], dx_fact.clone(), span);
    ctx.set_region_results(lam_rid, &[dx]);
    let pb_fact = EdgeFact::typed(ZirType::Function {
        params: vec![u_fact.ty],
        results: vec![dx_fact.ty],
    });
    let pb = ctx.emit_lambda(ctx.cur_region, lam_rid, 1, 1, args, pb_fact, span);
    Ok(ctx.emit_prim(
        ctx.cur_region,
        PrimOp::TupleMake,
        &[y, pb],
        ret_fact.clone(),
        span,
    ))
}

/// Lowers any deferred inline-lambda helper functions targeted by AD calls.
pub(crate) fn lower_pending_ad_inline_lambdas(ctx: &mut ZirLowerer<'_>) -> Result<(), ElabError> {
    while let Some(lam) = ctx.pending_ad.inline_lambdas.pop() {
        let mark = ctx.mark_scope();
        ctx.cur_region = lam.body_rid;
        ctx.this_val = None;
        for (p, &vid) in lam.ast_params.iter().zip(lam.param_vids.iter()) {
            if let Some(&def_id) = ctx.binder_defs.get(&(p.name, p.span)) {
                ctx.bind_local(def_id, Some(p.name), vid);
            }
        }
        let result = lower_expr_iter(ctx, lam.body_expr)?;
        ctx.set_region_results(lam.body_rid, &[result]);
        ctx.rollback_scope(mark);
    }
    Ok(())
}

#[cfg(test)]
mod d1_cov_ad {
    use super::*;
    use crate::ad::wire::{AdInvokeMode, AdSurfaceKind};
    #[test]
    fn d1_ad_inline_lambda_helper_cache_and_err() {
        let mut i = zed_intern::Interner::new();
        let (p, r, t, _) =
            crate::elaborate_module_source(zed_span::FileId(0), "main() -> int = 1;", &mut i)
                .expect("elab");
        let mut z = ZirLowerer::new(&p.arena, &r, &t, &i);
        let plan = AdCallPlan {
            kind: AdSurfaceKind::Grad,
            mode: AdInvokeMode::Applied,
            target: AdTarget::InlineLambda(ExprId(u32::MAX)),
            target_expr: ExprId(u32::MAX),
            arg_exprs: vec![],
            arg_tys: vec![],
            param_tys: vec![],
            ret_ty: t.arena.f64_ty,
            result_ty: t.arena.f64_ty,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            may_kink: false,
            span: Span::synthetic(),
        };
        assert!(alloc_inline_lambda_helper(&mut z, ExprId(u32::MAX), &plan).is_err());
        z.pending_ad.lambda_funcs.insert(ExprId(0), FuncId(0));
        assert_eq!(
            alloc_inline_lambda_helper(&mut z, ExprId(0), &plan).ok(),
            Some(FuncId(0))
        );
    }
}
