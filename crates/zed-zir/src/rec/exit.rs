//! Constant-stack Euler-tour RVSDG exit contraction emitter (`build_exit_fn`),
//! dispatching on [`EulerOpKind`] (`Fold`, `Map`, `FusedMapFold`) with exact
//! `ApplyTarget::Indirect` calls to member algebras and mapped-parameter callbacks.

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{CostHint, ZirType};
use crate::ir::{ApplyTarget, ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId};

use super::emit::{EulerTypes, RecEmitter, callable_facts, callable_param_specs, pure_fact};
use super::{EulerMemberSpec, EulerOpKind, EulerSlotKind, EulerTourPlan, EulerVariantSpec};

pub(super) fn build_exit_fn(
    e: &mut RecEmitter,
    plan: &EulerTourPlan,
    tys: &EulerTypes,
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let fname = interner.intern("__zed_rec_euler_exit");
    let mut params = vec![
        ParamSpec::named(interner.intern("res"), tys.res_stack_f.clone()),
        ParamSpec::named(interner.intern("node"), tys.node_f.clone()),
        ParamSpec::named(interner.intern("member_idx"), tys.int_f.clone()),
        ParamSpec::named(interner.intern("tag_idx"), tys.int_f.clone()),
    ];
    params.extend(callable_param_specs(plan.op_kind, tys, interner));
    let (fid, body, p) = e.begin_function(fname, &params, false, span);
    let (res_stack, node, member_idx, tag_idx) = (p[0], p[1], p[2], p[3]);
    let callables = &p[4..];

    let mut br_specs = vec![
        ParamSpec::new(tys.res_stack_f.clone()),
        ParamSpec::new(tys.node_f.clone()),
        ParamSpec::new(tys.int_f.clone()),
    ];
    for cf in callable_facts(plan.op_kind, tys) {
        br_specs.push(ParamSpec::new(cf));
    }
    let mut member_branches = Vec::with_capacity(plan.members.len());
    for (m_idx, member) in plan.members.iter().enumerate() {
        let (mbr, mp) = e.create_region(RegionKind::GammaBranch, &br_specs);
        let next_res = emit_member_exit(e, mbr, plan, m_idx, member, &mp, tys, span);
        e.set_region_results(mbr, &[next_res]);
        member_branches.push(mbr);
    }
    let mut forwarded = vec![res_stack, node, tag_idx];
    forwarded.extend_from_slice(callables);
    let out = e.emit_gamma(
        body,
        member_idx,
        &forwarded,
        &member_branches,
        std::slice::from_ref(&tys.res_stack_f),
        span,
    );
    e.set_region_results(body, &[out[0]]);
    fid
}

#[expect(
    clippy::too_many_arguments,
    reason = "member exit dispatches in O(1) on cached tag_idx and selects member algebra once"
)]
fn emit_member_exit(
    e: &mut RecEmitter,
    region: RegionId,
    plan: &EulerTourPlan,
    member_idx: usize,
    member: &EulerMemberSpec,
    mp: &[ValueId],
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let (res_stack, node, tag_idx) = (mp[0], mp[1], mp[2]);
    let alg_fn_f = pure_fact(
        ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![member.result_ty.clone()],
        },
        CostHint::Constant(1),
    );
    let mut var_specs = vec![
        ParamSpec::new(tys.res_stack_f.clone()),
        ParamSpec::new(tys.node_f.clone()),
    ];
    let mut var_fwd = vec![res_stack, node];
    match plan.op_kind {
        EulerOpKind::Fold => {
            let alg_fn = fetch_member_alg(e, region, mp[3], member_idx, &alg_fn_f, tys, span);
            var_specs.push(ParamSpec::new(alg_fn_f));
            var_fwd.push(alg_fn);
        }
        EulerOpKind::Map => {
            var_specs.push(ParamSpec::new(tys.mappers_f.clone()));
            var_fwd.push(mp[3]);
        }
        EulerOpKind::FusedMapFold => {
            let alg_fn = fetch_member_alg(e, region, mp[4], member_idx, &alg_fn_f, tys, span);
            var_specs.push(ParamSpec::new(tys.mappers_f.clone()));
            var_specs.push(ParamSpec::new(alg_fn_f));
            var_fwd.push(mp[3]);
            var_fwd.push(alg_fn);
        }
    }

    let mut var_branches = Vec::with_capacity(member.variants.len());
    for variant in &member.variants {
        let (vbr, vp) = e.create_region(RegionKind::GammaBranch, &var_specs);
        let next_res = emit_variant_exit(e, vbr, plan, member, variant, &vp, tys, span);
        e.set_region_results(vbr, &[next_res]);
        var_branches.push(vbr);
    }
    let out = e.emit_gamma(
        region,
        tag_idx,
        &var_fwd,
        &var_branches,
        std::slice::from_ref(&tys.res_stack_f),
        span,
    );
    out[0]
}

fn fetch_member_alg(
    e: &mut RecEmitter,
    region: RegionId,
    algs: ValueId,
    member_idx: usize,
    alg_fn_f: &crate::facts::EdgeFact,
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let m_c = e.emit_const(
        region,
        ConstVal::Int(Int::from(i64::try_from(member_idx).unwrap_or(0))),
        tys.int_f.clone(),
        span,
    );
    e.emit_prim(
        region,
        PrimOp::ArrayGet,
        &[algs, m_c],
        alg_fn_f.clone(),
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "variant exit reconstructs slots, invokes mappers/algebras via ApplyTarget::Indirect, and pushes contracted result"
)]
fn emit_variant_exit(
    e: &mut RecEmitter,
    region: RegionId,
    plan: &EulerTourPlan,
    member: &EulerMemberSpec,
    variant: &EulerVariantSpec,
    vp: &[ValueId],
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let (cur_res, popped_children) =
        pop_recursive_children(e, region, vp[0], variant.recursive_child_count(), tys, span);
    let mappers = match plan.op_kind {
        EulerOpKind::Map | EulerOpKind::FusedMapFold => Some(vp[2]),
        EulerOpKind::Fold => None,
    };
    let alg_fn = match plan.op_kind {
        EulerOpKind::Fold => Some(vp[2]),
        EulerOpKind::FusedMapFold => Some(vp[3]),
        EulerOpKind::Map => None,
    };
    let tagged_val = build_variant_tagged_val(
        e,
        region,
        plan,
        variant,
        vp[1],
        mappers,
        &popped_children,
        tys,
        span,
    );
    let contracted = if let Some(alg) = alg_fn {
        let out_f = pure_fact(member.result_ty.clone(), CostHint::Constant(1));
        let applied = e.emit_apply(
            region,
            ApplyTarget::Indirect,
            &[alg, tagged_val],
            std::slice::from_ref(&out_f),
            span,
        );
        applied[0]
    } else {
        tagged_val
    };
    e.emit_prim(
        region,
        PrimOp::ArrayPush,
        &[cur_res, contracted],
        tys.res_stack_f.clone(),
        span,
    )
}

fn pop_recursive_children(
    e: &mut RecEmitter,
    region: RegionId,
    mut cur_res: ValueId,
    child_count: usize,
    tys: &EulerTypes,
    span: Span,
) -> (ValueId, Vec<ValueId>) {
    let pop_pair_f = pure_fact(
        ZirType::Tuple(vec![tys.res_stack_f.ty.clone(), tys.res_elem_f.ty.clone()]),
        CostHint::Constant(1),
    );
    let mut popped_children = Vec::with_capacity(child_count);
    for _ in 0..child_count {
        let popped = e.emit_prim(
            region,
            PrimOp::ArrayPop,
            &[cur_res],
            pop_pair_f.clone(),
            span,
        );
        cur_res = e.emit_prim(
            region,
            PrimOp::TupleGet(0),
            &[popped],
            tys.res_stack_f.clone(),
            span,
        );
        let child_val = e.emit_prim(
            region,
            PrimOp::TupleGet(1),
            &[popped],
            tys.res_elem_f.clone(),
            span,
        );
        popped_children.push(child_val);
    }
    popped_children.reverse();
    (cur_res, popped_children)
}

#[expect(
    clippy::too_many_arguments,
    reason = "variant reconstruction extracts scalar/mapped slots, invokes mapper closures, and tags with exact Atom(Some(tag))"
)]
fn build_variant_tagged_val(
    e: &mut RecEmitter,
    region: RegionId,
    plan: &EulerTourPlan,
    variant: &EulerVariantSpec,
    node: ValueId,
    mappers: Option<ValueId>,
    popped_children: &[ValueId],
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let needs_payload = variant
        .slots
        .iter()
        .any(|s| !matches!(s, EulerSlotKind::RecursiveChild { .. }));
    let payload = needs_payload.then(|| {
        e.emit_prim(
            region,
            PrimOp::AtomPayload,
            &[node],
            tys.node_f.clone(),
            span,
        )
    });
    let multi_slot = variant.slots.len() > 1;
    let mut slot_vals = Vec::with_capacity(variant.slots.len());
    let mut slot_tys = Vec::with_capacity(variant.slots.len());
    let mut child_cursor = 0usize;

    for (slot_idx, slot) in variant.slots.iter().enumerate() {
        match slot {
            EulerSlotKind::ScalarPayload(ty) => {
                let raw = extract_slot(e, region, payload, slot_idx, multi_slot, ty, span);
                slot_vals.push(raw);
                slot_tys.push(ty.clone());
            }
            EulerSlotKind::MappedParam {
                param,
                src_ty,
                dst_ty,
            } => {
                let raw = extract_slot(e, region, payload, slot_idx, multi_slot, src_ty, span);
                let val = emit_mapped_slot(
                    e, region, plan, mappers, *param, raw, src_ty, dst_ty, tys, span,
                );
                slot_vals.push(val);
                slot_tys.push(dst_ty.clone());
            }
            EulerSlotKind::RecursiveChild { .. } => {
                slot_vals.push(popped_children[child_cursor]);
                slot_tys.push(tys.res_elem_f.ty.clone());
                child_cursor += 1;
            }
        }
    }

    wrap_variant_slots(e, region, variant.tag, &slot_vals, slot_tys, span)
}

fn wrap_variant_slots(
    e: &mut RecEmitter,
    region: RegionId,
    tag: zed_intern::SymId,
    slot_vals: &[ValueId],
    slot_tys: Vec<ZirType>,
    span: Span,
) -> ValueId {
    let atom_f = pure_fact(ZirType::Atom(Some(tag)), CostHint::Constant(1));
    match slot_vals {
        [] => e.emit_const(region, ConstVal::Atom(tag), atom_f, span),
        [single] => e.emit_prim(region, PrimOp::AtomWrap(tag), &[*single], atom_f, span),
        many => {
            let tup_f = pure_fact(ZirType::Tuple(slot_tys), CostHint::Constant(1));
            let packed = e.emit_prim(region, PrimOp::TupleMake, many, tup_f, span);
            e.emit_prim(region, PrimOp::AtomWrap(tag), &[packed], atom_f, span)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "mapped slot dispatch indexes the parameter callback table and invokes ApplyTarget::Indirect"
)]
fn emit_mapped_slot(
    e: &mut RecEmitter,
    region: RegionId,
    plan: &EulerTourPlan,
    mappers: Option<ValueId>,
    param: SymId,
    raw: ValueId,
    src_ty: &ZirType,
    dst_ty: &ZirType,
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let pidx = plan
        .mapped_params
        .iter()
        .position(|&p| p == param)
        .unwrap_or(0);
    let idx_c = e.emit_const(
        region,
        ConstVal::Int(Int::from(i64::try_from(pidx).unwrap_or(0))),
        tys.int_f.clone(),
        span,
    );
    let fn_f = pure_fact(
        ZirType::Function {
            params: vec![src_ty.clone()],
            results: vec![dst_ty.clone()],
        },
        CostHint::Constant(1),
    );
    let map_arr = mappers.unwrap_or(ValueId(0));
    let mapper_fn = e.emit_prim(region, PrimOp::ArrayGet, &[map_arr, idx_c], fn_f, span);
    let out_f = pure_fact(dst_ty.clone(), CostHint::Constant(1));
    let mapped = e.emit_apply(
        region,
        ApplyTarget::Indirect,
        &[mapper_fn, raw],
        std::slice::from_ref(&out_f),
        span,
    );
    mapped[0]
}

fn extract_slot(
    e: &mut RecEmitter,
    region: RegionId,
    payload: Option<ValueId>,
    slot_idx: usize,
    multi_slot: bool,
    ty: &ZirType,
    span: Span,
) -> ValueId {
    let base = payload.unwrap_or(ValueId(0));
    if multi_slot {
        let fact = pure_fact(ty.clone(), CostHint::Constant(1));
        e.emit_prim(
            region,
            PrimOp::TupleGet(u32::try_from(slot_idx).unwrap_or(u32::MAX)),
            &[base],
            fact,
            span,
        )
    } else {
        base
    }
}
