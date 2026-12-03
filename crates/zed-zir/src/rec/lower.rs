//! Constant-stack Euler-tour RVSDG enter emitter (`emit_euler_module`,
//! sublinear `O(1)`/`O(log V)` `emit_variant_tag_index`, and `enter_fn` caching
//! resolved `variant_idx` into the exit work-stack frame).

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::error::ZirError;
use crate::facts::{CostHint, ZirType};
use crate::ir::{ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId, ZirModule};

use super::emit::{EulerTypes, RecEmitter, build_driver_fn, pure_fact};
use super::exit::build_exit_fn;
use super::{EulerMemberSpec, EulerSlotKind, EulerTourPlan, EulerVariantSpec};

/// Emits a flat-arena RVSDG [`ZirModule`] implementing constant-stack Euler-tour
/// traversal via `enter_fn`, `exit_fn`, and a single non-recursive `Theta` driver.
pub(super) fn emit_euler_module(
    plan: &EulerTourPlan,
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId, FuncId, FuncId), ZirError> {
    let span = Span::synthetic();
    let tys = EulerTypes::for_plan(plan);
    let mut e = RecEmitter::new();

    let enter_fn = build_enter_fn(&mut e, plan, &tys, interner, span);
    let exit_fn = build_exit_fn(&mut e, plan, &tys, interner, span);
    let driver_fn = build_driver_fn(&mut e, plan, &tys, (enter_fn, exit_fn), interner, span);
    e.set_entry(driver_fn);

    let module = e.finish()?;
    Ok((module, enter_fn, exit_fn, driver_fn))
}

/// Computes a dense `0..variants.len()` integer tag discriminant in `O(1)` (for
/// `V <= 2`) or `O(log V)` (via loop-invariant `PMap<Atom, Int>` lookup for `V >= 3`).
#[expect(
    clippy::too_many_arguments,
    reason = "tag index emitter threads emitter, region, node, variants, tag_maps, member_idx, types, and span"
)]
pub(super) fn emit_variant_tag_index(
    e: &mut RecEmitter,
    region: RegionId,
    node: ValueId,
    variants: &[EulerVariantSpec],
    tag_maps: ValueId,
    member_idx: usize,
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    match variants {
        [] | [_] => e.emit_const(region, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span),
        [_, v1] => {
            let is_v1 = e.emit_prim(
                region,
                PrimOp::AtomIs(v1.tag),
                &[node],
                tys.bool_f.clone(),
                span,
            );
            let (br0, _) = e.create_region(RegionKind::GammaBranch, &[]);
            let c0 = e.emit_const(br0, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span);
            e.set_region_results(br0, &[c0]);
            let (br1, _) = e.create_region(RegionKind::GammaBranch, &[]);
            let c1 = e.emit_const(br1, ConstVal::Int(Int::from(1)), tys.int_f.clone(), span);
            e.set_region_results(br1, &[c1]);
            e.emit_gamma(
                region,
                is_v1,
                &[],
                &[br0, br1],
                std::slice::from_ref(&tys.int_f),
                span,
            )[0]
        }
        _ => {
            let m_c = e.emit_const(
                region,
                ConstVal::Int(Int::from(i64::try_from(member_idx).unwrap_or(0))),
                tys.int_f.clone(),
                span,
            );
            let m_map = e.emit_prim(
                region,
                PrimOp::ArrayGet,
                &[tag_maps, m_c],
                tys.tag_map_f.clone(),
                span,
            );
            let any_atom_f = pure_fact(ZirType::Atom(None), CostHint::Constant(1));
            let raw_tag = e.emit_prim(region, PrimOp::AtomTag, &[node], any_atom_f, span);
            e.emit_prim(
                region,
                PrimOp::MapGet,
                &[m_map, raw_tag],
                tys.int_f.clone(),
                span,
            )
        }
    }
}

fn build_enter_fn(
    e: &mut RecEmitter,
    plan: &EulerTourPlan,
    tys: &EulerTypes,
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let fname = interner.intern("__zed_rec_euler_enter");
    let params = [
        ParamSpec::named(interner.intern("work"), tys.work_f.clone()),
        ParamSpec::named(interner.intern("node"), tys.node_f.clone()),
        ParamSpec::named(interner.intern("member_idx"), tys.int_f.clone()),
        ParamSpec::named(interner.intern("tag_maps"), tys.tag_maps_f.clone()),
    ];
    let (fid, body, p) = e.begin_function(fname, &params, false, span);
    let (work, node, member_idx, tag_maps) = (p[0], p[1], p[2], p[3]);

    let mut member_branches = Vec::with_capacity(plan.members.len());
    let br_specs = [
        ParamSpec::new(tys.work_f.clone()),
        ParamSpec::new(tys.node_f.clone()),
        ParamSpec::new(tys.int_f.clone()),
        ParamSpec::new(tys.tag_maps_f.clone()),
    ];
    for (m_idx, member) in plan.members.iter().enumerate() {
        let (mbr, mp) = e.create_region(RegionKind::GammaBranch, &br_specs);
        let out_work = emit_member_enter(
            e,
            mbr,
            m_idx,
            member,
            (mp[0], mp[1], mp[2], mp[3]),
            tys,
            span,
        );
        e.set_region_results(mbr, &[out_work]);
        member_branches.push(mbr);
    }

    let out = e.emit_gamma(
        body,
        member_idx,
        &[work, node, member_idx, tag_maps],
        &member_branches,
        std::slice::from_ref(&tys.work_f),
        span,
    );
    e.set_region_results(body, &[out[0]]);
    fid
}

fn emit_member_enter(
    e: &mut RecEmitter,
    region: RegionId,
    member_idx_const: usize,
    member: &EulerMemberSpec,
    vals: (ValueId, ValueId, ValueId, ValueId),
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let (work, node, member_idx, tag_maps) = vals;
    let tag_idx = emit_variant_tag_index(
        e,
        region,
        node,
        &member.variants,
        tag_maps,
        member_idx_const,
        tys,
        span,
    );
    let br_specs = [
        ParamSpec::new(tys.work_f.clone()),
        ParamSpec::new(tys.node_f.clone()),
        ParamSpec::new(tys.int_f.clone()),
    ];
    let mut var_branches = Vec::with_capacity(member.variants.len());
    for (vidx, variant) in member.variants.iter().enumerate() {
        let (vbr, vp) = e.create_region(RegionKind::GammaBranch, &br_specs);
        let next_work = emit_variant_enter(e, vbr, vidx, variant, (vp[0], vp[1], vp[2]), tys, span);
        e.set_region_results(vbr, &[next_work]);
        var_branches.push(vbr);
    }
    let out = e.emit_gamma(
        region,
        tag_idx,
        &[work, node, member_idx],
        &var_branches,
        std::slice::from_ref(&tys.work_f),
        span,
    );
    out[0]
}

fn emit_variant_enter(
    e: &mut RecEmitter,
    region: RegionId,
    variant_idx: usize,
    variant: &EulerVariantSpec,
    vals: (ValueId, ValueId, ValueId),
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let (mut cur_work, node, member_idx) = vals;
    let child_count = variant.recursive_child_count();
    let exit_phase = e.emit_const(region, ConstVal::Int(Int::from(1)), tys.int_f.clone(), span);
    let vidx_c = e.emit_const(
        region,
        ConstVal::Int(Int::from(i64::try_from(variant_idx).unwrap_or(0))),
        tys.int_f.clone(),
        span,
    );
    let exit_frame = e.emit_prim(
        region,
        PrimOp::TupleMake,
        &[exit_phase, member_idx, node, vidx_c],
        tys.frame_f.clone(),
        span,
    );
    cur_work = e.emit_prim(
        region,
        PrimOp::ArrayPush,
        &[cur_work, exit_frame],
        tys.work_f.clone(),
        span,
    );
    if child_count == 0 {
        return cur_work;
    }
    emit_variant_child_pushes(e, region, variant, cur_work, node, tys, span)
}

fn emit_variant_child_pushes(
    e: &mut RecEmitter,
    region: RegionId,
    variant: &EulerVariantSpec,
    mut cur_work: ValueId,
    node: ValueId,
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let payload = e.emit_prim(
        region,
        PrimOp::AtomPayload,
        &[node],
        tys.node_f.clone(),
        span,
    );
    let enter_phase = e.emit_const(region, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span);
    let zero = e.emit_const(region, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span);
    let multi_slot = variant.slots.len() > 1;
    for (slot_idx, slot) in variant.slots.iter().enumerate().rev() {
        let EulerSlotKind::RecursiveChild {
            member_idx: child_m,
        } = *slot
        else {
            continue;
        };
        let child_node = if multi_slot {
            e.emit_prim(
                region,
                PrimOp::TupleGet(u32::try_from(slot_idx).unwrap_or(u32::MAX)),
                &[payload],
                tys.node_f.clone(),
                span,
            )
        } else {
            payload
        };
        let child_m_val = e.emit_const(
            region,
            ConstVal::Int(Int::from(i64::from(child_m))),
            tys.int_f.clone(),
            span,
        );
        let enter_frame = e.emit_prim(
            region,
            PrimOp::TupleMake,
            &[enter_phase, child_m_val, child_node, zero],
            tys.frame_f.clone(),
            span,
        );
        cur_work = e.emit_prim(
            region,
            PrimOp::ArrayPush,
            &[cur_work, enter_frame],
            tys.work_f.clone(),
            span,
        );
    }
    cur_work
}
