//! Pullback closure (`Lambda`) synthesis and minimal capture collection for
//! structured child regions (`Gamma`, `ElseHandle`, `Lambda`, helper `Apply`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;

use crate::ad_jvp::carrier::is_differentiable_zir_type;
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId};

use super::VjpError;
use super::cotan::{CotanMap, CotanVal, cotan_type_for, materialize_cotan, pack_tuple_values};
use super::ctrl::{FwdRegionState, RevCtx, VjpState};
use super::ctrl_flow::pullback_fn_type;
use super::ctrl_region::run_reverse_nodes;

/// Synthesizes a pullback `Lambda` capturing only the forward primals and child
/// pullbacks actually required by the reverse pass of `orig_nodes`.
#[expect(
    clippy::too_many_arguments,
    reason = "builds pullback closure capturing minimal forward values"
)]
pub(crate) fn emit_pullback_lambda(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    orig_nodes: &[NodeId],
    orig_results: &[ValueId],
    pb_targets: &[ValueId],
    pb_in_tys: &[ZirType],
    pb_out_tys: &[ZirType],
    fwd: &FwdRegionState,
    span: Span,
) -> Result<ValueId, VjpError> {
    let nd = st.config.not_diff_atom();
    let (cap_vals, cap_primal_keys, cap_pb_keys) = collect_pb_captures(st, orig_nodes, fwd);
    let out_ctys: Vec<ZirType> = pb_out_tys
        .iter()
        .map(|t| cotan_type_for(t, st.slice_has_kinks, nd))
        .collect();
    let (pb_rid, pb_params, rcx) = build_pb_rev_ctx(
        st,
        &out_ctys,
        &cap_vals,
        &cap_primal_keys,
        &cap_pb_keys,
        fwd,
    );

    let mut cotans = CotanMap::new();
    for (i, &rv) in orig_results.iter().enumerate() {
        let cty = out_ctys.get(i).cloned().unwrap_or(ZirType::Unit);
        let cv = if is_differentiable_zir_type(&st.orig_ty(rv)) {
            CotanVal::Val(pb_params[i])
        } else {
            CotanVal::Unit
        };
        cotans.add_contrib(st, pb_rid, rv, cv, cty, span);
    }
    run_reverse_nodes(st, &rcx, orig_nodes, &fwd.local_cap_lambdas, &mut cotans)?;

    let mut dx_vals = Vec::with_capacity(pb_targets.len());
    let mut dx_tys = Vec::with_capacity(pb_targets.len());
    for (&tv, orig_t) in pb_targets.iter().zip(pb_in_tys.iter()) {
        let cty = cotan_type_for(orig_t, st.slice_has_kinks, nd);
        let (cv, _) = cotans.get(tv);
        dx_vals.push(materialize_cotan(&mut st.builder, pb_rid, cv, &cty, span));
        dx_tys.push(cty);
    }
    let (packed, _) = pack_tuple_values(&mut st.builder, pb_rid, &dx_vals, &dx_tys, span);
    st.builder.set_region_results(pb_rid, &[packed]);

    let pb_fn_ty = pullback_fn_type(pb_in_tys, pb_out_tys, st.slice_has_kinks, nd);
    Ok(st.builder.emit_lambda(
        dst_rid,
        pb_rid,
        out_ctys.len() as u32,
        1,
        &cap_vals,
        EdgeFact::typed(pb_fn_ty),
        span,
    ))
}

fn build_pb_rev_ctx(
    st: &mut VjpState<'_>,
    out_ctys: &[ZirType],
    cap_vals: &[ValueId],
    cap_primal_keys: &[ValueId],
    cap_pb_keys: &[NodeId],
    fwd: &FwdRegionState,
) -> (RegionId, Vec<ValueId>, RevCtx) {
    let mut specs = Vec::with_capacity(out_ctys.len() + cap_vals.len());
    for cty in out_ctys {
        specs.push(ParamSpec::typed(None, cty.clone()));
    }
    for &cv in cap_vals {
        let ty = st
            .builder
            .module()
            .edge_fact(cv)
            .map_or(ZirType::Unknown, |f| f.ty.clone());
        specs.push(ParamSpec::typed(None, ty));
    }
    let (pb_rid, pb_params) = st.builder.create_region(RegionKind::Lambda, &specs);
    let q = out_ctys.len();
    let mut dst_to_cap: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (&dst_v, &cap_p) in cap_vals.iter().zip(pb_params.iter().skip(q)) {
        dst_to_cap.insert(dst_v, cap_p);
    }
    let mut primal_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for &orig_v in cap_primal_keys {
        if let Some(&cap_p) = dst_to_cap.get(&fwd.primal(orig_v)) {
            primal_map.insert(orig_v, cap_p);
        }
    }
    let mut pb_map: FastHashMap<NodeId, ValueId> = FastHashMap::default();
    for &nid in cap_pb_keys {
        if let Some(&dst_pb) = fwd.node_pullbacks.get(&nid)
            && let Some(&cap_p) = dst_to_cap.get(&dst_pb)
        {
            pb_map.insert(nid, cap_p);
        }
    }
    (
        pb_rid,
        pb_params,
        RevCtx {
            rev_rid: pb_rid,
            primal_map,
            pb_map,
        },
    )
}

fn collect_pb_captures(
    st: &VjpState<'_>,
    orig_nodes: &[NodeId],
    fwd: &FwdRegionState,
) -> (Vec<ValueId>, Vec<ValueId>, Vec<NodeId>) {
    let mut seen: FastHashSet<ValueId> = FastHashSet::default();
    let mut cap_vals: Vec<ValueId> = Vec::new();
    let mut primal_keys: Vec<ValueId> = Vec::new();
    let mut pb_keys: Vec<NodeId> = Vec::new();
    for &nid in orig_nodes {
        if let Some(&dst_pb) = fwd.node_pullbacks.get(&nid) {
            pb_keys.push(nid);
            if seen.insert(dst_pb) {
                cap_vals.push(dst_pb);
            }
        }
        let Some(kind) = st.src.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let ins = st.src.node_inputs(nid).unwrap_or(&[]);
        let outs = st.src.node_outputs(nid).unwrap_or(&[]);
        let mut push_primal = |orig_v: ValueId| {
            if let Some(&dst_v) = fwd.local_primals.get(&orig_v) {
                primal_keys.push(orig_v);
                if seen.insert(dst_v) {
                    cap_vals.push(dst_v);
                }
            }
        };
        match kind {
            NodeKind::Prim(op) if prim_needs_primal_inputs(op) => {
                for &v in ins {
                    push_primal(v);
                }
                if op == PrimOp::Pow {
                    for &v in outs {
                        push_primal(v);
                    }
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } if st.config.math.lookup_func(fid).is_some() => {
                for &v in ins {
                    push_primal(v);
                }
                for &v in outs {
                    push_primal(v);
                }
            }
            _ => {}
        }
    }
    (cap_vals, primal_keys, pb_keys)
}

const fn prim_needs_primal_inputs(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Pow
            | PrimOp::Abs
            | PrimOp::ArrayGet
            | PrimOp::ArraySet
            | PrimOp::ArrayPop
            | PrimOp::ArrayConcat
            | PrimOp::ArraySlice
    )
}
