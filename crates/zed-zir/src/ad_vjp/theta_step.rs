//! Flat direct `Theta` step helpers: `step_primal(s_packed) -> (Bool, next_s)`
//! and `step_vjp(s_packed, bar_packed) -> next_bar_packed`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;

use crate::ad_jvp::carrier::is_differentiable_zir_type;
use crate::facts::ZirType;
use crate::ir::{ApplyTarget, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::VjpError;
use super::cotan::{
    CotanMap, CotanVal, cotan_type_for, materialize_cotan, pack_tuple_values, unpack_tuple_values,
};
use super::ctrl::{FwdRegionState, RevCtx, VjpState};
use super::ctrl_clone::{clone_node_verbatim, region_parts};
use super::ctrl_region::{run_forward_nodes, run_reverse_nodes};
use super::lift_outer::direct_child_regions;

/// Returns `true` iff `state_orig_tys` carries a `ZirType::Function` or `orig_rid`
/// (or any nested region) contains a `Lambda` or `ApplyTarget::Indirect`.
pub(crate) fn region_needs_vjp_fn_types(
    src: &ZirModule,
    orig_rid: RegionId,
    state_orig_tys: &[ZirType],
) -> bool {
    if state_orig_tys.iter().any(type_contains_fn) {
        return true;
    }
    let mut visited: FastHashSet<RegionId> = FastHashSet::default();
    let mut stack = vec![orig_rid];
    while let Some(rid) = stack.pop() {
        if !visited.insert(rid) {
            continue;
        }
        let Some(reg) = src.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let kind = src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            match kind {
                NodeKind::Lambda { .. }
                | NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => return true,
                other => stack.extend(direct_child_regions(src, other)),
            }
        }
    }
    false
}

fn type_contains_fn(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Function { .. } => return true,
            ZirType::Tuple(es) | ZirType::Union(es) => stack.extend(es.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(e) => stack.push(e),
            _ => {}
        }
    }
    false
}

/// Translates a checkpointed `Theta` pure-primal step helper `(s_packed) -> (Bool, next_s_packed)`.
pub(crate) fn translate_theta_primal_step(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
    packed_param: ValueId,
    state_orig_tys: &[ZirType],
    state_vjp_tys: &[ZirType],
) -> Result<(), VjpError> {
    let (orig_params, orig_nodes, orig_results) = region_parts(st.src, orig_rid);
    let sp = Span::synthetic();
    let unpacked = unpack_tuple_values(&mut st.builder, dst_rid, packed_param, state_vjp_tys, sp);
    let (&pred_orig, carried_orig) = orig_results.split_first().unwrap_or((&ValueId(0), &[]));
    let (pred_v, next_vals) = if region_needs_vjp_fn_types(st.src, orig_rid, state_orig_tys) {
        let mut fwd = FwdRegionState::new(dst_rid);
        for (&op, &dp) in orig_params.iter().zip(unpacked.iter()) {
            fwd.record_primal(st, op, dp);
        }
        let _ = run_forward_nodes(st, orig_rid, &orig_nodes, &mut fwd)?;
        let nv: Vec<ValueId> = carried_orig.iter().map(|&v| fwd.primal(v)).collect();
        (fwd.primal(pred_orig), nv)
    } else {
        let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
        for (&op, &dp) in orig_params.iter().zip(unpacked.iter()) {
            val_map.insert(op, dp);
        }
        for &nid in &orig_nodes {
            let kind = st.src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            let span = st.src.node_span(nid).unwrap_or(sp);
            if !matches!(kind, NodeKind::Return) {
                clone_node_verbatim(st, dst_rid, nid, kind, &mut val_map, span)?;
            }
        }
        let pv = val_map.get(&pred_orig).copied().unwrap_or(ValueId(0));
        let nv: Vec<ValueId> = carried_orig
            .iter()
            .map(|&v| val_map.get(&v).copied().unwrap_or(ValueId(0)))
            .collect();
        (pv, nv)
    };
    let (next_packed, state_ty) =
        pack_tuple_values(&mut st.builder, dst_rid, &next_vals, state_vjp_tys, sp);
    let ret = st.builder.emit_prim_ty(
        dst_rid,
        PrimOp::TupleMake,
        &[pred_v, next_packed],
        ZirType::Tuple(vec![ZirType::Bool, state_ty]),
        sp,
    );
    st.builder.set_region_results(dst_rid, &[ret]);
    Ok(())
}

/// Translates flat direct `step_vjp(s_packed, bar_packed) -> next_bar_packed`.
pub(crate) fn translate_theta_vjp_step(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
    s_packed_param: ValueId,
    bar_packed_param: ValueId,
    state_orig_tys: &[ZirType],
    state_vjp_tys: &[ZirType],
) -> Result<(), VjpError> {
    let (orig_params, orig_nodes, orig_results) = region_parts(st.src, orig_rid);
    let sp = Span::synthetic();
    let unpacked_s =
        unpack_tuple_values(&mut st.builder, dst_rid, s_packed_param, state_vjp_tys, sp);
    let mut fwd = FwdRegionState::new(dst_rid);
    for (&op, &dp) in orig_params.iter().zip(unpacked_s.iter()) {
        fwd.record_primal(st, op, dp);
    }
    let ret_span = run_forward_nodes(st, orig_rid, &orig_nodes, &mut fwd)?;
    let carried_orig = orig_results.get(1..).unwrap_or(&[]);
    let nd = st.config.not_diff_atom();
    let state_ctys: Vec<ZirType> = state_orig_tys
        .iter()
        .map(|t| cotan_type_for(t, st.slice_has_kinks, nd))
        .collect();
    let unpacked_bars = unpack_tuple_values(
        &mut st.builder,
        dst_rid,
        bar_packed_param,
        &state_ctys,
        ret_span,
    );
    let mut cotans = CotanMap::new();
    for ((&cv_orig, &bv), cty) in carried_orig
        .iter()
        .zip(unpacked_bars.iter())
        .zip(state_ctys.iter())
    {
        let cv = if is_differentiable_zir_type(&st.orig_ty(cv_orig)) {
            CotanVal::Val(bv)
        } else {
            CotanVal::Unit
        };
        cotans.add_contrib(st, dst_rid, cv_orig, cv, cty.clone(), ret_span);
    }
    let rcx = RevCtx {
        rev_rid: dst_rid,
        primal_map: fwd.local_primals,
        pb_map: fwd.node_pullbacks,
    };
    run_reverse_nodes(st, &rcx, &orig_nodes, &fwd.local_cap_lambdas, &mut cotans)?;

    let mut dx_vals = Vec::with_capacity(orig_params.len());
    for (&op, cty) in orig_params.iter().zip(state_ctys.iter()) {
        let (cv, _) = cotans.get(op);
        dx_vals.push(materialize_cotan(
            &mut st.builder,
            dst_rid,
            cv,
            cty,
            ret_span,
        ));
    }
    let (next_bar_packed, _) =
        pack_tuple_values(&mut st.builder, dst_rid, &dx_vals, &state_ctys, ret_span);
    st.builder.set_region_results(dst_rid, &[next_bar_packed]);
    Ok(())
}
