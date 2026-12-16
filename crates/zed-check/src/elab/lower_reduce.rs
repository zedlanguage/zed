//! Iterative ZIR lowering for surface collection reduction (`lhs >< rhs`).
//!
//! Evaluates the collection's canonical ordered elements left-to-right,
//! returning `#empty` on empty collections, the lone element on singletons, and
//! `op(op(e0, e1), ...)` on length `>= 2`.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};
use zed_zir::par_fold_flags::ParFoldFlags;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_expr::binop_to_prim;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::elab::reduce_par_lower::{
    ParFoldEmitCfg, emit_zir_par_fold, extract_elem_fact, plan_zir_par_fold, strip_empty_atom,
    type_matches_atom,
};
use crate::elab::reduce_plan::SurfaceFoldPolicy;

/// Worklist completion frame for ZIR lowering of `lhs >< rhs`.
pub(crate) struct ZirReduceStep {
    pub(crate) eid: ExprId,
    pub(crate) lhs: ExprId,
    pub(crate) rhs: ExprId,
    pub(crate) op_func: Option<BinOp>,
    pub(crate) par_fold: Option<ParFoldFlags>,
    pub(crate) fact: EdgeFact,
    pub(crate) span: Span,
}

pub(crate) fn unwrap_op_func(ast: &AstArena, mut expr: ExprId) -> Option<BinOp> {
    loop {
        match ast.expr(expr) {
            Some(Expr::OpFunc(op)) => return Some(*op),
            Some(Expr::Annotated { expr: inner, .. }) => expr = *inner,
            _ => return None,
        }
    }
}

/// Enqueues ZIR lowering frames for `lhs >< rhs`.
pub(crate) fn enter_zir_reduce(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    lhs: ExprId,
    rhs: ExprId,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    enter_zir_reduce_with_policy(
        ctx,
        eid,
        lhs,
        rhs,
        SurfaceFoldPolicy::Default,
        fact,
        span,
        work,
    )
}

/// Enqueues ZIR lowering frames for `lhs >< rhs` with an explicit surface policy.
#[expect(
    clippy::too_many_arguments,
    reason = "forwards unpacked reduce AST operands, policy, and lowering worklist"
)]
pub(crate) fn enter_zir_reduce_with_policy(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    lhs: ExprId,
    rhs: ExprId,
    policy: SurfaceFoldPolicy,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let op_func = unwrap_op_func(ctx.ast, rhs);
    let par_fold = plan_zir_par_fold(ctx, lhs, rhs, policy);
    let skip_rhs = op_func.is_some() || par_fold.is_some();
    work.push(LowerStep::Reduce(Box::new(ZirReduceStep {
        eid,
        lhs,
        rhs,
        op_func,
        par_fold,
        fact,
        span,
    })));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    if !skip_rhs {
        work.push(LowerStep::EnterExpr(rhs));
    }
    work.push(LowerStep::EnterExpr(lhs));
    Ok(())
}

/// Executes a [`ZirReduceStep`] completion frame, pushing the reduced value onto `vals`.
pub(crate) fn run_zir_reduce(
    ctx: &mut ZirLowerer<'_>,
    st: ZirReduceStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let fn_val = if st.op_func.is_none() && st.par_fold.is_none() {
        Some(pop_val(vals))
    } else {
        None
    };
    let lhs_val = pop_val(vals);
    let empty_sym = ctx.interner.get("empty").unwrap_or(SymId(0));
    let lhs_ty = ctx.typed.expr_type(st.lhs).unwrap_or(ctx.typed.arena.any);
    let rhs_ty = ctx.typed.expr_type(st.rhs).unwrap_or(ctx.typed.arena.any);
    let out_ty = ctx.typed.expr_type(st.eid).unwrap_or(ctx.typed.arena.any);
    let lhs_may_atom = type_matches_atom(&ctx.typed.arena, lhs_ty, None);
    let acc_ty = strip_empty_atom(&st.fact.ty, empty_sym);
    let known_empty = acc_ty.is_none();
    let reg = ctx.cur_region;
    if let Some(flags) = st.par_fold {
        let pcfg = ParFoldEmitCfg {
            flags,
            lhs_may_atom,
            known_empty,
            empty_sym,
            out_fact: &st.fact,
            span: st.span,
        };
        vals.push(emit_zir_par_fold(ctx, reg, lhs_val, &pcfg));
        return Ok(());
    }
    let rhs_may_atom = st.op_func.is_none() && type_matches_atom(&ctx.typed.arena, rhs_ty, None);
    let admits_empty = type_matches_atom(&ctx.typed.arena, out_ty, Some(empty_sym));
    let elem_fact = extract_elem_fact(ctx, lhs_ty);
    let acc_fact = EdgeFact::typed(acc_ty.unwrap_or(ZirType::Unknown));
    let lhs_fact = ctx.expr_fact(st.lhs);
    let arr = if matches!(lhs_fact.ty, ZirType::Array(_)) && !lhs_may_atom {
        lhs_val
    } else {
        let arr_fact = if lhs_may_atom {
            EdgeFact::typed(ZirType::Unknown)
        } else {
            EdgeFact::typed(ZirType::Array(Box::new(elem_fact.ty.clone())))
        };
        ctx.emit_prim(reg, PrimOp::SeqOrderedValues, &[lhs_val], arr_fact, st.span)
    };
    let cfg = ReduceEmitCfg {
        arr,
        fn_val,
        op_func: st.op_func,
        empty_sym,
        admits_empty,
        known_empty,
        elem_fact,
        acc_fact,
        out_fact: st.fact,
        span: st.span,
    };
    let out = emit_guarded_reduce(ctx, reg, &cfg, lhs_may_atom, rhs_may_atom)?;
    vals.push(out);
    Ok(())
}

struct ReduceEmitCfg {
    arr: ValueId,
    fn_val: Option<ValueId>,
    op_func: Option<BinOp>,
    empty_sym: SymId,
    admits_empty: bool,
    known_empty: bool,
    elem_fact: EdgeFact,
    acc_fact: EdgeFact,
    out_fact: EdgeFact,
    span: Span,
}

fn emit_guarded_reduce(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    cfg: &ReduceEmitCfg,
    lhs_may_atom: bool,
    rhs_may_atom: bool,
) -> Result<ValueId, ElabError> {
    if lhs_may_atom {
        let bool_fact = EdgeFact::typed(ZirType::Bool);
        let is_atom = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[cfg.arr], bool_fact, cfg.span);
        let (atom_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(atom_rid, &[cfg.arr]);
        let (ok_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let inner = emit_guarded_reduce(ctx, ok_rid, cfg, false, rhs_may_atom)?;
        ctx.set_region_results(ok_rid, &[inner]);
        return Ok(ctx.emit_gamma(
            reg,
            is_atom,
            &[],
            &[ok_rid, atom_rid],
            &cfg.out_fact,
            cfg.span,
        ));
    }
    if rhs_may_atom && let Some(fv) = cfg.fn_val {
        let bool_fact = EdgeFact::typed(ZirType::Bool);
        let is_atom = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[fv], bool_fact, cfg.span);
        let (atom_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(atom_rid, &[fv]);
        let (ok_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let inner = emit_reduce_body(ctx, ok_rid, cfg)?;
        ctx.set_region_results(ok_rid, &[inner]);
        return Ok(ctx.emit_gamma(
            reg,
            is_atom,
            &[],
            &[ok_rid, atom_rid],
            &cfg.out_fact,
            cfg.span,
        ));
    }
    emit_reduce_body(ctx, reg, cfg)
}

fn emit_reduce_body(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    cfg: &ReduceEmitCfg,
) -> Result<ValueId, ElabError> {
    if cfg.known_empty {
        return Ok(ctx.emit_const(
            reg,
            ConstVal::Atom(cfg.empty_sym),
            EdgeFact::typed(ZirType::Atom(Some(cfg.empty_sym))),
            cfg.span,
        ));
    }
    let int_fact = EdgeFact::typed(ZirType::Int);
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let len = ctx.emit_prim(
        reg,
        PrimOp::ArrayLen,
        &[cfg.arr],
        int_fact.clone(),
        cfg.span,
    );
    let zero = ctx.emit_const(reg, ConstVal::Int(Int::zero()), int_fact.clone(), cfg.span);
    if !cfg.admits_empty {
        return emit_non_empty_reduce(ctx, reg, cfg, len, zero, &int_fact, &bool_fact);
    }
    let is_empty = ctx.emit_prim(reg, PrimOp::Eq, &[len, zero], bool_fact.clone(), cfg.span);
    let (non_empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let ne_val = emit_non_empty_reduce(ctx, non_empty_rid, cfg, len, zero, &int_fact, &bool_fact)?;
    ctx.set_region_results(non_empty_rid, &[ne_val]);
    let (empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let empty_val = ctx.emit_const(
        empty_rid,
        ConstVal::Atom(cfg.empty_sym),
        EdgeFact::typed(ZirType::Atom(Some(cfg.empty_sym))),
        cfg.span,
    );
    ctx.set_region_results(empty_rid, &[empty_val]);
    Ok(ctx.emit_gamma(
        reg,
        is_empty,
        &[],
        &[non_empty_rid, empty_rid],
        &cfg.out_fact,
        cfg.span,
    ))
}

fn emit_non_empty_reduce(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    cfg: &ReduceEmitCfg,
    len: ValueId,
    zero: ValueId,
    int_fact: &EdgeFact,
    bool_fact: &EdgeFact,
) -> Result<ValueId, ElabError> {
    let first = ctx.emit_prim(
        reg,
        PrimOp::ArrayGet,
        &[cfg.arr, zero],
        cfg.acc_fact.clone(),
        cfg.span,
    );
    let one = ctx.emit_const(reg, ConstVal::Int(Int::one()), int_fact.clone(), cfg.span);
    let has_more = ctx.emit_prim(reg, PrimOp::Lt, &[one, len], bool_fact.clone(), cfg.span);
    let (single_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(single_rid, &[first]);
    let (loop_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let theta_rid = build_reduce_theta(ctx, cfg, (len, one), int_fact, bool_fact)?;
    let theta_res = ctx.builder.emit_theta(
        loop_rid,
        theta_rid,
        &[one, first],
        &[int_fact.clone(), cfg.acc_fact.clone()],
        cfg.span,
    );
    let theta_outs = ctx.try_zir(theta_res, (NodeId(0), Vec::new())).1;
    let final_acc = theta_outs.get(1).copied().unwrap_or(first);
    ctx.set_region_results(loop_rid, &[final_acc]);
    Ok(ctx.emit_gamma(
        reg,
        has_more,
        &[],
        &[single_rid, loop_rid],
        &cfg.acc_fact,
        cfg.span,
    ))
}

fn build_reduce_theta(
    ctx: &mut ZirLowerer<'_>,
    cfg: &ReduceEmitCfg,
    (len, one): (ValueId, ValueId),
    int_fact: &EdgeFact,
    bool_fact: &EdgeFact,
) -> Result<RegionId, ElabError> {
    let (theta_rid, t_params) = ctx.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_fact.clone()),
            ParamSpec::new(cfg.acc_fact.clone()),
        ],
    );
    let (idx, acc) = (t_params[0], t_params[1]);
    let elem = ctx.emit_prim(
        theta_rid,
        PrimOp::ArrayGet,
        &[cfg.arr, idx],
        cfg.elem_fact.clone(),
        cfg.span,
    );
    let next_acc = emit_reduce_combine(ctx, theta_rid, cfg, acc, elem, bool_fact)?;
    let next_idx = ctx.emit_prim(
        theta_rid,
        PrimOp::Add,
        &[idx, one],
        int_fact.clone(),
        cfg.span,
    );
    let cont = ctx.emit_prim(
        theta_rid,
        PrimOp::Lt,
        &[next_idx, len],
        bool_fact.clone(),
        cfg.span,
    );
    ctx.set_region_results(theta_rid, &[cont, next_idx, next_acc]);
    Ok(theta_rid)
}

fn emit_reduce_combine(
    ctx: &mut ZirLowerer<'_>,
    theta_rid: RegionId,
    cfg: &ReduceEmitCfg,
    acc: ValueId,
    elem: ValueId,
    bool_fact: &EdgeFact,
) -> Result<ValueId, ElabError> {
    if let Some(op) = cfg.op_func {
        return emit_op_func_combine(ctx, theta_rid, cfg, op, acc, elem, bool_fact);
    }
    emit_closure_combine(ctx, theta_rid, cfg, acc, elem, bool_fact)
}

fn emit_op_func_combine(
    ctx: &mut ZirLowerer<'_>,
    theta_rid: RegionId,
    cfg: &ReduceEmitCfg,
    op: BinOp,
    acc: ValueId,
    elem: ValueId,
    bool_fact: &EdgeFact,
) -> Result<ValueId, ElabError> {
    match op {
        BinOp::And | BinOp::ParAnd => {
            let (f_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            let f_val = ctx.emit_const(f_rid, ConstVal::Bool(false), bool_fact.clone(), cfg.span);
            ctx.set_region_results(f_rid, &[f_val]);
            let (t_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(t_rid, &[elem]);
            Ok(ctx.emit_gamma(
                theta_rid,
                acc,
                &[],
                &[f_rid, t_rid],
                &cfg.acc_fact,
                cfg.span,
            ))
        }
        BinOp::Or | BinOp::ParOr => {
            let (f_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(f_rid, &[elem]);
            let (t_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            let t_val = ctx.emit_const(t_rid, ConstVal::Bool(true), bool_fact.clone(), cfg.span);
            ctx.set_region_results(t_rid, &[t_val]);
            Ok(ctx.emit_gamma(
                theta_rid,
                acc,
                &[],
                &[f_rid, t_rid],
                &cfg.acc_fact,
                cfg.span,
            ))
        }
        other => {
            let prim = match (other, &cfg.acc_fact.ty) {
                (BinOp::Concat, ZirType::Array(_)) => PrimOp::SeqConcat,
                (BinOp::Concat, ZirType::Bytes) => PrimOp::BytesConcat,
                _ => binop_to_prim(other, cfg.span)?,
            };
            Ok(ctx.emit_prim(
                theta_rid,
                prim,
                &[acc, elem],
                cfg.acc_fact.clone(),
                cfg.span,
            ))
        }
    }
}

fn emit_closure_combine(
    ctx: &mut ZirLowerer<'_>,
    theta_rid: RegionId,
    cfg: &ReduceEmitCfg,
    acc: ValueId,
    elem: ValueId,
    bool_fact: &EdgeFact,
) -> Result<ValueId, ElabError> {
    let fn_val = cfg.fn_val.ok_or(ElabError::UnsupportedExpr {
        kind: "><",
        span: cfg.span,
    })?;
    let acc_may_atom = matches!(
        cfg.acc_fact.ty,
        ZirType::Union(_) | ZirType::Unknown | ZirType::Atom(_)
    );
    if !acc_may_atom {
        return Ok(ctx.emit_apply(
            theta_rid,
            ApplyTarget::Indirect,
            &[fn_val, acc, elem],
            &cfg.acc_fact,
            cfg.span,
        ));
    }
    let is_atom = ctx.emit_prim(
        theta_rid,
        PrimOp::IsAnyAtom,
        &[acc],
        bool_fact.clone(),
        cfg.span,
    );
    let (atom_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(atom_rid, &[acc]);
    let (call_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let called = ctx.emit_apply(
        call_rid,
        ApplyTarget::Indirect,
        &[fn_val, acc, elem],
        &cfg.acc_fact,
        cfg.span,
    );
    ctx.set_region_results(call_rid, &[called]);
    Ok(ctx.emit_gamma(
        theta_rid,
        is_atom,
        &[],
        &[call_rid, atom_rid],
        &cfg.acc_fact,
        cfg.span,
    ))
}
