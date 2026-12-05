//! Verbatim iterative region cloner used to preserve primal helper functions
//! registered in [`super::JvpMathCatalog`] inside the output JVP module.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{ApplyTarget, NodeId, NodeKind, RegionId, ValueId};

use super::JvpError;
use super::ctrl::{JvpState, RegionWorkItem, region_kind_of};

/// Clones `orig_rid` verbatim into `dst_rid` using the shared iterative worklist.
pub(crate) fn clone_region_verbatim(
    st: &mut JvpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
) -> Result<(), JvpError> {
    let (node_ids, orig_results) = st
        .src
        .regions
        .get(orig_rid)
        .map_or((Vec::new(), Vec::new()), |r| {
            (r.nodes.clone(), r.results.clone())
        });
    let mut had_return = false;
    let mut ret_span = Span::synthetic();

    for nid in node_ids {
        let kind = st.src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
        let span = st.src.node_span(nid).unwrap_or(Span::synthetic());
        if matches!(kind, NodeKind::Return) {
            had_return = true;
            ret_span = span;
            continue;
        }
        clone_node_verbatim(st, dst_rid, nid, kind, span)?;
    }

    let mut dst_results = Vec::with_capacity(orig_results.len());
    for ov in orig_results {
        dst_results.push(st.clone_values.get(ov).copied().unwrap_or(ValueId(0)));
    }
    st.builder.set_region_results(dst_rid, &dst_results);
    if had_return {
        st.builder.emit_return(dst_rid, &dst_results, ret_span);
    }
    Ok(())
}

fn clone_node_verbatim(
    st: &mut JvpState<'_>,
    dst_rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    span: Span,
) -> Result<(), JvpError> {
    let orig_in = st.src.node_inputs(nid).unwrap_or(&[]).to_vec();
    let orig_out = st.src.node_outputs(nid).unwrap_or(&[]).to_vec();
    let mapped_in: Vec<ValueId> = orig_in
        .iter()
        .map(|&iv| st.clone_values.get(iv).copied().unwrap_or(ValueId(0)))
        .collect();
    let out_facts: Vec<EdgeFact> = orig_out
        .iter()
        .map(|&v| {
            st.src
                .edge_fact(v)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown)
        })
        .collect();
    let dst_outs = emit_verbatim_kind(st, dst_rid, nid, kind, &mapped_in, &out_facts, span)?;
    for (&ov, &dv) in orig_out.iter().zip(dst_outs.iter()) {
        st.clone_values.insert(ov, dv);
    }
    Ok(())
}

fn emit_verbatim_kind(
    st: &mut JvpState<'_>,
    dst_rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    span: Span,
) -> Result<Vec<ValueId>, JvpError> {
    let first_fact = || out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
    match kind {
        NodeKind::Const(cid) => {
            let cv = st
                .src
                .const_val(cid)
                .cloned()
                .unwrap_or(crate::ir::ConstVal::Unit);
            Ok(vec![st.builder.emit_const(dst_rid, cv, first_fact(), span)])
        }
        NodeKind::Prim(op) => Ok(vec![st.builder.emit_prim(
            dst_rid,
            op,
            mapped_in,
            first_fact(),
            span,
        )]),
        NodeKind::LoadParam { index } => Ok(vec![st.builder.emit_load_param(
            dst_rid,
            index,
            first_fact(),
            span,
        )]),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            let target_fid =
                st.math_orig_to_clone
                    .get(&fid)
                    .copied()
                    .ok_or(JvpError::MalformedOperand {
                        node: nid,
                        reason: "math helper calls non-catalog function",
                    })?;
            Ok(st.builder.emit_apply(
                dst_rid,
                ApplyTarget::Direct(target_fid),
                mapped_in,
                out_facts,
                span,
            ))
        }
        NodeKind::Gamma { branches } => Ok(emit_verbatim_gamma(
            st, dst_rid, branches, mapped_in, out_facts, span,
        )),
        NodeKind::Theta { body } => {
            let dst_body = alloc_verbatim_child_region(st, body);
            Ok(st
                .builder
                .emit_theta(dst_rid, dst_body, mapped_in, out_facts, span))
        }
        _ => Err(JvpError::MalformedOperand {
            node: nid,
            reason: "unsupported node inside math catalog helper function",
        }),
    }
}

fn emit_verbatim_gamma(
    st: &mut JvpState<'_>,
    dst_rid: RegionId,
    branches: crate::ir::IdSpan,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    span: Span,
) -> Vec<ValueId> {
    let orig_brs = st.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let (&sel, fwd) = mapped_in.split_first().unwrap_or((&ValueId(0), &[]));
    let mut dst_brs = Vec::with_capacity(orig_brs.len());
    for orig_br in orig_brs {
        dst_brs.push(alloc_verbatim_child_region(st, orig_br));
    }
    st.builder
        .emit_gamma(dst_rid, sel, fwd, &dst_brs, out_facts, span)
}

fn alloc_verbatim_child_region(st: &mut JvpState<'_>, orig_rid: RegionId) -> RegionId {
    let orig_params = st
        .src
        .regions
        .get(orig_rid)
        .map(|r| r.params.clone())
        .unwrap_or_default();
    let specs: Vec<ParamSpec> = orig_params
        .iter()
        .map(|&pv| {
            ParamSpec::new(
                st.src
                    .edge_fact(pv)
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown),
            )
        })
        .collect();
    let (dst_rid, dst_params) = st
        .builder
        .create_region(region_kind_of(st.src, orig_rid), &specs);
    for (&op, &dp) in orig_params.iter().zip(dst_params.iter()) {
        st.clone_values.insert(op, dp);
    }
    st.worklist
        .push(RegionWorkItem::Verbatim { orig_rid, dst_rid });
    dst_rid
}
