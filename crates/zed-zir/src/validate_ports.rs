//! Iterative `O(V + E)` port-state typing and single-consumption linearity validation.
//!
//! Ensures every [`NodeKind::PortCall`] accepts a valid linear state token at
//! `inputs[0]`, produces `ZirType::State(port)` in its designated state output
//! slot, and never forks or replays a consumed state token along any executable
//! path (including across `Gamma`, `ElseHandle`, `Theta`, and `Lambda` regions).

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;

use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{
    ConstVal, IdSpan, NodeId, NodeKind, PortOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

/// Validates port-specific state operand/result types on a single [`NodeKind::PortCall`].
pub(crate) fn check_port_call_types(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    port: SymId,
    op: PortOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let state_in = inputs[0];
    if !is_valid_port_state_input(module, state_in) {
        return Err(ZirError::PortStateViolation {
            region: rid,
            node: nid,
            value: state_in,
            reason: "port call input 0 must have type State(_) or root Unit constant",
        });
    }
    let state_out = match op {
        PortOp::Read => outputs[1],
        PortOp::Push | PortOp::Sync => outputs[0],
    };
    let out_ok = module
        .edge_fact(state_out)
        .is_some_and(|f| f.ty == ZirType::State(port));
    if !out_ok {
        return Err(ZirError::PortStateViolation {
            region: rid,
            node: nid,
            value: state_out,
            reason: "port call state output must have type State(port)",
        });
    }
    Ok(())
}

fn is_valid_port_state_input(module: &ZirModule, vid: ValueId) -> bool {
    let Some(fact) = module.edge_fact(vid) else {
        return false;
    };
    match fact.ty {
        ZirType::State(_) => true,
        ZirType::Unit => matches!(
            module.values.get(vid).map(|v| v.origin),
            Some(ValueOrigin::NodeOutput { node, .. })
                if matches!(
                    module.nodes.get(node).map(|n| n.kind),
                    Some(NodeKind::Const(cid))
                        if matches!(module.const_val(cid), Some(ConstVal::Unit))
                )
        ),
        _ => false,
    }
}

fn is_state_value(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
}

#[derive(Default)]
struct RegionStateSummary {
    consumed_outer: FastHashSet<ValueId>,
    consumed_param_indices: Vec<usize>,
}

/// Validates linear single-consumption of port state tokens across every
/// executable path in `module` via iterative post-order over the region tree.
pub(crate) fn validate_port_linearity(
    module: &ZirModule,
    root_regions: &[RegionId],
) -> Result<(), ZirError> {
    let has_ports = module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::PortCall { .. }));
    if !has_ports {
        return Ok(());
    }

    let post = compute_region_postorder(module, root_regions);
    let mut summaries: Vec<RegionStateSummary> = (0..module.regions.len())
        .map(|_| RegionStateSummary::default())
        .collect();

    for rid in post {
        summaries[rid.index()] = summarize_region(module, rid, &summaries)?;
    }
    Ok(())
}

fn compute_region_postorder(module: &ZirModule, root_regions: &[RegionId]) -> Vec<RegionId> {
    let mut post = Vec::with_capacity(module.regions.len());
    let mut stack: Vec<(RegionId, bool)> = root_regions.iter().rev().map(|&r| (r, false)).collect();
    while let Some((rid, expanded)) = stack.pop() {
        if expanded {
            post.push(rid);
            continue;
        }
        stack.push((rid, true));
        for &nid in module.regions.as_slice()[rid.index()].nodes.iter().rev() {
            match module.nodes.as_slice()[nid.index()].kind {
                NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
                    stack.push((body, false));
                }
                NodeKind::Gamma { branches } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                        stack.push((br, false));
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    if let Some(def) = default_arm {
                        stack.push((def, false));
                    }
                    for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                        stack.push((arm.handler, false));
                    }
                    stack.push((body, false));
                }
                _ => {}
            }
        }
    }
    post
}

fn consume_once(
    consumed: &mut FastHashSet<ValueId>,
    rid: RegionId,
    nid: NodeId,
    val: ValueId,
    reason: &'static str,
) -> Result<(), ZirError> {
    if !consumed.insert(val) {
        return Err(ZirError::PortStateViolation {
            region: rid,
            node: nid,
            value: val,
            reason,
        });
    }
    Ok(())
}

fn collect_child_consumed(
    summary: &RegionStateSummary,
    forwarded: &[ValueId],
    param_offset: usize,
    rid: RegionId,
    nid: NodeId,
) -> Result<FastHashSet<ValueId>, ZirError> {
    let mut used = FastHashSet::default();
    for &v in &summary.consumed_outer {
        used.insert(v);
    }
    for &pidx in &summary.consumed_param_indices {
        if let Some(fv) = pidx
            .checked_sub(param_offset)
            .and_then(|k| forwarded.get(k).copied())
        {
            consume_once(
                &mut used,
                rid,
                nid,
                fv,
                "aliased linear port state token consumed twice in child region",
            )?;
        }
    }
    Ok(used)
}

fn summarize_region(
    module: &ZirModule,
    rid: RegionId,
    summaries: &[RegionStateSummary],
) -> Result<RegionStateSummary, ZirError> {
    let region = &module.regions.as_slice()[rid.index()];
    let mut consumed_here: FastHashSet<ValueId> = FastHashSet::default();

    for &nid in &region.nodes {
        check_node_linearity(module, rid, nid, summaries, &mut consumed_here)?;
    }

    let err_node = region.nodes.first().copied().unwrap_or(NodeId(0));
    for &rv in &region.results {
        if consumed_here.contains(&rv) {
            return Err(ZirError::PortStateViolation {
                region: rid,
                node: err_node,
                value: rv,
                reason: "region returns an already-consumed linear port state token",
            });
        }
    }

    let mut consumed_param_indices = Vec::new();
    for (pidx, &pv) in region.params.iter().enumerate() {
        if consumed_here.contains(&pv) {
            consumed_param_indices.push(pidx);
        }
    }
    let mut consumed_outer = FastHashSet::default();
    for v in consumed_here {
        if module.values.as_slice()[v.index()].region != rid {
            consumed_outer.insert(v);
        }
    }
    Ok(RegionStateSummary {
        consumed_outer,
        consumed_param_indices,
    })
}

fn check_node_linearity(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    summaries: &[RegionStateSummary],
    consumed_here: &mut FastHashSet<ValueId>,
) -> Result<(), ZirError> {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match module.nodes.as_slice()[nid.index()].kind {
        NodeKind::PortCall { .. } => {
            consume_once(
                consumed_here,
                rid,
                nid,
                inputs[0],
                "linear port state token consumed more than once on an executable path",
            )?;
        }
        NodeKind::Apply { .. } => {
            for &v in inputs {
                if is_state_value(module, v) {
                    consume_once(
                        consumed_here,
                        rid,
                        nid,
                        v,
                        "linear port state token consumed more than once on an executable path",
                    )?;
                }
            }
        }
        NodeKind::Gamma { branches } => {
            check_gamma_linearity(
                module,
                rid,
                nid,
                branches,
                &inputs[1..],
                summaries,
                consumed_here,
            )?;
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            check_else_linearity(
                module,
                rid,
                nid,
                body,
                arms,
                default_arm,
                inputs,
                summaries,
                consumed_here,
            )?;
        }
        NodeKind::Theta { body } => {
            check_theta_linearity(rid, nid, body, inputs, summaries, consumed_here)?;
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            check_lambda_linearity(rid, nid, body, param_count, inputs, summaries)?;
        }
        _ => {}
    }
    Ok(())
}

fn check_theta_linearity(
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    inputs: &[ValueId],
    summaries: &[RegionStateSummary],
    consumed_here: &mut FastHashSet<ValueId>,
) -> Result<(), ZirError> {
    let sub = &summaries[body.index()];
    if let Some(&outer_v) = sub.consumed_outer.iter().next() {
        return Err(ZirError::PortStateViolation {
            region: rid,
            node: nid,
            value: outer_v,
            reason: "loop body cannot consume outer linear port state token across iterations",
        });
    }
    for &pidx in &sub.consumed_param_indices {
        consume_once(
            consumed_here,
            rid,
            nid,
            inputs[pidx],
            "linear port state token consumed more than once by theta",
        )?;
    }
    Ok(())
}

fn check_lambda_linearity(
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    param_count: u32,
    inputs: &[ValueId],
    summaries: &[RegionStateSummary],
) -> Result<(), ZirError> {
    let sub = &summaries[body.index()];
    if let Some(&outer_v) = sub.consumed_outer.iter().next() {
        return Err(ZirError::PortStateViolation {
            region: rid,
            node: nid,
            value: outer_v,
            reason: "lambda body cannot consume captured outer linear port state token",
        });
    }
    let p_cnt = param_count as usize;
    for &pidx in &sub.consumed_param_indices {
        if let Some(cap_val) = pidx.checked_sub(p_cnt).and_then(|k| inputs.get(k).copied()) {
            return Err(ZirError::PortStateViolation {
                region: rid,
                node: nid,
                value: cap_val,
                reason: "lambda closure cannot capture a linear port state token",
            });
        }
    }
    Ok(())
}

fn check_gamma_linearity(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    branches: IdSpan,
    forwarded: &[ValueId],
    summaries: &[RegionStateSummary],
    consumed_here: &mut FastHashSet<ValueId>,
) -> Result<(), ZirError> {
    let mut union_used = FastHashSet::default();
    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
        let br_used = collect_child_consumed(&summaries[br.index()], forwarded, 0, rid, nid)?;
        union_used.extend(br_used);
    }
    for v in union_used {
        consume_once(
            consumed_here,
            rid,
            nid,
            v,
            "linear port state token consumed more than once on an executable path",
        )?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle linearity validation requires module, region, node, body/arms/default, forwarded inputs, child summaries, and consumed set"
)]
fn check_else_linearity(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    forwarded: &[ValueId],
    summaries: &[RegionStateSummary],
    consumed_here: &mut FastHashSet<ValueId>,
) -> Result<(), ZirError> {
    let body_used = collect_child_consumed(&summaries[body.index()], forwarded, 0, rid, nid)?;
    for v in body_used {
        consume_once(
            consumed_here,
            rid,
            nid,
            v,
            "linear port state token consumed more than once on an executable path",
        )?;
    }
    let mut arms_union = FastHashSet::default();
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        arms_union.extend(collect_child_consumed(
            &summaries[arm.handler.index()],
            forwarded,
            1,
            rid,
            nid,
        )?);
    }
    if let Some(def) = default_arm {
        arms_union.extend(collect_child_consumed(
            &summaries[def.index()],
            forwarded,
            1,
            rid,
            nid,
        )?);
    }
    for v in arms_union {
        consume_once(
            consumed_here,
            rid,
            nid,
            v,
            "linear port state token consumed by both else-handle body and handler arm",
        )?;
    }
    Ok(())
}
