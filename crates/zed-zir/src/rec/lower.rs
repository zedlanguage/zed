//! Constant-stack Euler-tour RVSDG enter emitter (`emit_euler_module`,
//! `emit_variant_tag_index`, and `enter_fn` with `O(1)` region nesting depth).

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::error::ZirError;
use crate::ir::{ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId, ZirModule};

use super::emit::{EulerTypes, RecEmitter, build_driver_fn};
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

/// Computes a dense `0..variants.len()` integer tag discriminant via `PrimOp::AtomIs`
/// using strictly sequential flat 2-branch `Gamma`s (`O(V)` work, `O(1)` depth).
pub(super) fn emit_variant_tag_index(
    e: &mut RecEmitter,
    region: RegionId,
    node: ValueId,
    variants: &[EulerVariantSpec],
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let mut tag_idx = e.emit_const(region, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span);
    let fwd_spec = [ParamSpec::new(tys.int_f.clone())];
    for (vidx, variant) in variants.iter().enumerate().skip(1) {
        let is_v = e.emit_prim(
            region,
            PrimOp::AtomIs(variant.tag),
            &[node],
            tys.bool_f.clone(),
            span,
        );
        let (br_keep, pk) = e.create_region(RegionKind::GammaBranch, &fwd_spec);
        e.set_region_results(br_keep, &[pk[0]]);
        let (br_hit, _) = e.create_region(RegionKind::GammaBranch, &fwd_spec);
        let hit_c = e.emit_const(
            br_hit,
            ConstVal::Int(Int::from(i64::try_from(vidx).unwrap_or(0))),
            tys.int_f.clone(),
            span,
        );
        e.set_region_results(br_hit, &[hit_c]);
        let next = e.emit_gamma(
            region,
            is_v,
            &[tag_idx],
            &[br_keep, br_hit],
            std::slice::from_ref(&tys.int_f),
            span,
        );
        tag_idx = next[0];
    }
    tag_idx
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
    ];
    let (fid, body, p) = e.begin_function(fname, &params, false, span);
    let (work, node, member_idx) = (p[0], p[1], p[2]);

    let mut member_branches = Vec::with_capacity(plan.members.len());
    let br_specs = [
        ParamSpec::new(tys.work_f.clone()),
        ParamSpec::new(tys.node_f.clone()),
        ParamSpec::new(tys.int_f.clone()),
    ];
    for member in &plan.members {
        let (mbr, mp) = e.create_region(RegionKind::GammaBranch, &br_specs);
        let out_work = emit_member_enter(e, mbr, member, (mp[0], mp[1], mp[2]), tys, span);
        e.set_region_results(mbr, &[out_work]);
        member_branches.push(mbr);
    }

    let out = e.emit_gamma(
        body,
        member_idx,
        &[work, node, member_idx],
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
    member: &EulerMemberSpec,
    vals: (ValueId, ValueId, ValueId),
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let (work, node, member_idx) = vals;
    let tag_idx = emit_variant_tag_index(e, region, node, &member.variants, tys, span);
    let br_specs = [
        ParamSpec::new(tys.work_f.clone()),
        ParamSpec::new(tys.node_f.clone()),
        ParamSpec::new(tys.int_f.clone()),
    ];
    let mut var_branches = Vec::with_capacity(member.variants.len());
    for variant in &member.variants {
        let (vbr, vp) = e.create_region(RegionKind::GammaBranch, &br_specs);
        let next_work = emit_variant_enter(e, vbr, variant, (vp[0], vp[1], vp[2]), tys, span);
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
    variant: &EulerVariantSpec,
    vals: (ValueId, ValueId, ValueId),
    tys: &EulerTypes,
    span: Span,
) -> ValueId {
    let (mut cur_work, node, member_idx) = vals;
    let child_count = variant.recursive_child_count();
    let exit_phase = e.emit_const(region, ConstVal::Int(Int::from(1)), tys.int_f.clone(), span);
    let arity_c = e.emit_const(
        region,
        ConstVal::Int(Int::from(i64::try_from(child_count).unwrap_or(0))),
        tys.int_f.clone(),
        span,
    );
    let exit_frame = e.emit_prim(
        region,
        PrimOp::TupleMake,
        &[exit_phase, member_idx, node, arity_c],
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
