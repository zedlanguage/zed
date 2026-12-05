//! Singleton `PrefixScan` step simplifier for Law 8 (`SingletonFold`), handling
//! fast-op sentinel (`Const(Unit)`) and closure steps with exact carrier proofs.

use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::fold_plan_zir_map::init_is_identity;

use super::clone::set_region_results;

use super::group_b2::{
    classify_scan_monoid, fast_scan_prim, is_callable_binary_fn, is_concrete_non_atom_type,
    is_fast_step_sentinel,
};
use super::guards::{is_float_type, lambda_body_of, region_cannot_fail};
use super::index::{ModuleIndex, RewriteBatch};

const SCAN_FLAG_EXCLUSIVE: i64 = 1;

pub(crate) fn singleton_step_fact(out_fact: &EdgeFact, elem_fact: &EdgeFact) -> Option<EdgeFact> {
    if !is_concrete_non_atom_type(&elem_fact.ty) {
        return None;
    }
    match &out_fact.ty {
        ZirType::Array(inner) if is_concrete_non_atom_type(inner) => {
            Some(if elem_fact.ty == **inner {
                elem_fact.clone()
            } else {
                EdgeFact::typed((**inner).clone())
            })
        }
        ZirType::Array(inner) if matches!(inner.as_ref(), ZirType::Unknown) => {
            Some(elem_fact.clone())
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "singleton step dispatches between fast-op primitive and closure-step helpers"
)]
pub(crate) fn simplify_singleton_step(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    inputs: &[ValueId],
    flags: i64,
    x: ValueId,
    elem_ty: &ZirType,
    step_fact: EdgeFact,
    forbid_float: bool,
    span: Span,
) -> Option<ValueId> {
    let (step_fn, init_opt) = (inputs[2], inputs.get(3).copied());
    if ((flags >> 5) & 0x1F) != 0 {
        simplify_fast_step(
            module,
            idx,
            batch,
            rid,
            anchor,
            step_fn,
            init_opt,
            flags,
            x,
            elem_ty,
            step_fact,
            forbid_float,
            span,
        )
    } else {
        simplify_closure_step(
            module,
            idx,
            batch,
            rid,
            anchor,
            step_fn,
            init_opt,
            flags,
            x,
            step_fact,
            forbid_float,
            span,
        )
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "fast-op singleton scan validates carrier/flags and emits exact primitive op"
)]
fn simplify_fast_step(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    step_fn: ValueId,
    init_opt: Option<ValueId>,
    flags: i64,
    x: ValueId,
    elem_ty: &ZirType,
    step_fact: EdgeFact,
    forbid_float: bool,
    span: Span,
) -> Option<ValueId> {
    let (prim_op, carrier_ty, is_exact) = fast_scan_prim((flags >> 5) & 0x1F)?;
    if !is_fast_step_sentinel(module, idx, step_fn)
        || step_fact.ty != carrier_ty
        || *elem_ty != carrier_ty
    {
        return None;
    }
    let Some(init_v) = init_opt else {
        return Some(x);
    };
    if !module.edge_fact(init_v).is_some_and(|f| f.ty == carrier_ty) {
        return None;
    }
    if (flags & 3) == SCAN_FLAG_EXCLUSIVE {
        return Some(batch.resolve(init_v));
    }
    if is_exact
        && !forbid_float
        && let Some((spec, _)) = classify_scan_monoid(module, idx, step_fn, flags, &step_fact.ty)
        && spec.props.exact
        && init_is_identity(module, init_v, spec.identity)
    {
        return Some(x);
    }
    Some(
        batch
            .emit_prim(
                module,
                rid,
                Some(anchor),
                prim_op,
                &[batch.resolve(init_v), x],
                step_fact,
                span,
            )
            .1,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "closure singleton scan validates callable step_fn, flags, and exact monoid identity"
)]
fn simplify_closure_step(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    step_fn: ValueId,
    init_opt: Option<ValueId>,
    flags: i64,
    x: ValueId,
    step_fact: EdgeFact,
    forbid_float: bool,
    span: Span,
) -> Option<ValueId> {
    if !is_callable_binary_fn(module, idx, step_fn) {
        return None;
    }
    let Some(init_v) = init_opt else {
        return Some(x);
    };
    if (flags & 3) == SCAN_FLAG_EXCLUSIVE {
        let init_ok = module
            .edge_fact(init_v)
            .is_some_and(|f| is_concrete_non_atom_type(&f.ty));
        let step_no_fail = lambda_body_of(module, idx, step_fn)
            .is_some_and(|b| region_cannot_fail(module, idx, b));
        return (step_no_fail && init_ok).then(|| batch.resolve(init_v));
    }
    let step_no_atom = match lambda_body_of(module, idx, step_fn) {
        Some(b) => region_cannot_fail(module, idx, b),
        None => matches!(
            module.edge_fact(step_fn).map(|f| &f.ty),
            Some(ZirType::Function { results, .. })
                if results.len() == 1 && is_concrete_non_atom_type(&results[0])
        ),
    };
    if !step_no_atom {
        return None;
    }
    if !forbid_float
        && !is_float_type(&step_fact.ty)
        && let Some((spec, _)) = classify_scan_monoid(module, idx, step_fn, flags, &step_fact.ty)
        && spec.props.exact
        && init_is_identity(module, init_v, spec.identity)
    {
        return Some(x);
    }
    Some(
        batch
            .emit_apply_indirect(
                module,
                rid,
                Some(anchor),
                &[batch.resolve(step_fn), batch.resolve(init_v), x],
                step_fact,
                span,
            )
            .1,
    )
}

pub(crate) fn emit_fold_loop_branch(
    m: &mut ZirModule,
    b: &mut RewriteBatch,
    ctx: &super::group_b1::FoldEmitCtx<'_>,
    int_f: &EdgeFact,
    bool_f: &EdgeFact,
) -> RegionId {
    let sp = ctx.sp;
    let (br_loop, pl) = b.create_region(
        m,
        RegionKind::GammaBranch,
        &[ctx.arr_fact.clone(), ctx.res_fact.clone()],
    );
    let (_, l_len) = b.emit_prim(
        m,
        br_loop,
        None,
        PrimOp::ArrayLen,
        &[pl[0]],
        int_f.clone(),
        sp,
    );
    let (_, l_0) = b.emit_const(
        m,
        br_loop,
        None,
        ConstVal::Int(Int::zero()),
        int_f.clone(),
        sp,
    );
    let (tbody, tp) = b.create_region(
        m,
        RegionKind::ThetaBody,
        &[int_f.clone(), ctx.res_fact.clone()],
    );
    let (_, elem) = b.emit_prim(
        m,
        tbody,
        None,
        PrimOp::ArrayGet,
        &[pl[0], tp[0]],
        ctx.res_fact.clone(),
        sp,
    );
    let (_, acc1) = b.emit_prim(
        m,
        tbody,
        None,
        ctx.comb_prim,
        &[tp[1], elem],
        ctx.res_fact.clone(),
        sp,
    );
    let (_, c1) = b.emit_const(m, tbody, None, ConstVal::Int(Int::one()), int_f.clone(), sp);
    let (_, i1) = b.emit_prim(m, tbody, None, PrimOp::Add, &[tp[0], c1], int_f.clone(), sp);
    let (_, tcont) = b.emit_prim(m, tbody, None, PrimOp::Lt, &[i1, l_len], bool_f.clone(), sp);
    set_region_results(m, tbody, vec![tcont, i1, acc1]);
    let outs = b
        .emit_node(
            m,
            br_loop,
            None,
            NodeKind::Theta { body: tbody },
            &[l_0, pl[1]],
            &[int_f.clone(), ctx.res_fact.clone()],
            sp,
        )
        .1;
    set_region_results(m, br_loop, vec![outs[1]]);
    br_loop
}
