//! Verbatim iterative region cloner used to preserve primal helper functions
//! registered in [`super::JvpMathCatalog`] inside the output JVP module.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::analyze::for_each_child_region;
use super::ctrl::{JvpState, RegionWorkItem, region_kind_of};
use super::{JvpConfig, JvpError, JvpMathOp};

/// Computes the exact set of primal math catalog helpers (plus derivative
/// companions `Sin <-> Cos` and `Pow -> Log` and their transitive direct callees)
/// needed for `target_funcs` (or all catalog helpers when `root.is_none()`).
pub(crate) fn collect_needed_math_clones(
    src: &ZirModule,
    root: Option<FuncId>,
    target_funcs: &[FuncId],
    config: &JvpConfig,
) -> Vec<(FuncId, Option<JvpMathOp>)> {
    let mut entries: Vec<(FuncId, Option<JvpMathOp>)> = Vec::new();
    let mut seen: FastHashSet<FuncId> = FastHashSet::default();
    let mut queue: Vec<FuncId> = Vec::new();
    if root.is_none() {
        for (fid, op) in config.math.iter_funcs() {
            seed_math_with_companion(config, fid, op, &mut seen, &mut entries, &mut queue);
        }
    } else {
        scan_target_math_seeds(
            src,
            target_funcs,
            config,
            &mut seen,
            &mut entries,
            &mut queue,
        );
    }

    close_transitive_math_callees(src, config, &mut seen, &mut entries, &mut queue);
    entries.sort_by_key(|(fid, _)| *fid);
    entries
}

fn seed_math_op(
    config: &JvpConfig,
    op: JvpMathOp,
    seen: &mut FastHashSet<FuncId>,
    entries: &mut Vec<(FuncId, Option<JvpMathOp>)>,
    queue: &mut Vec<FuncId>,
) {
    if let Some(fid) = config.math.lookup_op(op)
        && seen.insert(fid)
    {
        entries.push((fid, Some(op)));
        queue.push(fid);
    }
}

fn seed_math_with_companion(
    config: &JvpConfig,
    fid: FuncId,
    op: JvpMathOp,
    seen: &mut FastHashSet<FuncId>,
    entries: &mut Vec<(FuncId, Option<JvpMathOp>)>,
    queue: &mut Vec<FuncId>,
) {
    if matches!(op, JvpMathOp::Min | JvpMathOp::Max) {
        return;
    }
    if seen.insert(fid) {
        entries.push((fid, Some(op)));
        queue.push(fid);
    }
    match op {
        JvpMathOp::Sin => seed_math_op(config, JvpMathOp::Cos, seen, entries, queue),
        JvpMathOp::Cos => seed_math_op(config, JvpMathOp::Sin, seen, entries, queue),
        _ => {}
    }
}

fn scan_target_math_seeds(
    src: &ZirModule,
    target_funcs: &[FuncId],
    config: &JvpConfig,
    seen: &mut FastHashSet<FuncId>,
    entries: &mut Vec<(FuncId, Option<JvpMathOp>)>,
    queue: &mut Vec<FuncId>,
) {
    let mut reg_seen: FastHashSet<RegionId> = FastHashSet::default();
    let mut reg_stack: Vec<RegionId> = Vec::new();
    for &fid in target_funcs {
        if let Some(op) = config.math.lookup_func(fid) {
            seed_math_with_companion(config, fid, op, seen, entries, queue);
            continue;
        }
        if let Some(fdef) = src.funcs.get(fid)
            && reg_seen.insert(fdef.body)
        {
            reg_stack.push(fdef.body);
        }
    }
    while let Some(rid) = reg_stack.pop() {
        for &nid in src.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    if let Some(op) = config.math.lookup_func(callee) {
                        seed_math_with_companion(config, callee, op, seen, entries, queue);
                    }
                }
                NodeKind::Prim(PrimOp::Pow) => {
                    seed_math_op(config, JvpMathOp::Log, seen, entries, queue);
                }
                other => for_each_child_region(src, other, |ch| {
                    if reg_seen.insert(ch) {
                        reg_stack.push(ch);
                    }
                }),
            }
        }
    }
}

fn close_transitive_math_callees(
    src: &ZirModule,
    config: &JvpConfig,
    seen: &mut FastHashSet<FuncId>,
    entries: &mut Vec<(FuncId, Option<JvpMathOp>)>,
    queue: &mut Vec<FuncId>,
) {
    let mut reg_seen: FastHashSet<RegionId> = FastHashSet::default();
    let mut reg_stack: Vec<RegionId> = Vec::new();
    while let Some(fid) = queue.pop() {
        if let Some(fdef) = src.funcs.get(fid)
            && reg_seen.insert(fdef.body)
        {
            reg_stack.push(fdef.body);
        }
        while let Some(rid) = reg_stack.pop() {
            for &nid in src.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = kind
                {
                    if seen.insert(callee) {
                        entries.push((callee, config.math.lookup_func(callee)));
                        queue.push(callee);
                    }
                } else {
                    for_each_child_region(src, kind, |ch| {
                        if reg_seen.insert(ch) {
                            reg_stack.push(ch);
                        }
                    });
                }
            }
        }
    }
}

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
        let &dv = st.clone_values.get(ov).ok_or(JvpError::MalformedOperand {
            node: NodeId(0),
            reason: "unmapped region result in verbatim math clone",
        })?;
        dst_results.push(dv);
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
    let mut mapped_in = Vec::with_capacity(orig_in.len());
    for &iv in &orig_in {
        let &dv = st.clone_values.get(iv).ok_or(JvpError::MalformedOperand {
            node: nid,
            reason: "unmapped node operand in verbatim math clone",
        })?;
        mapped_in.push(dv);
    }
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
