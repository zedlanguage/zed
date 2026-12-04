//! Iterative `O(V + E)` port-state typing and single-consumption linearity validation.
//! Ensures every [`NodeKind::PortCall`] uses linear state tokens without forking,
//! aliasing, packing, or replaying across `Gamma`, `ElseHandle`, `Theta`, `Lambda`,
//! direct `Apply`, `LoadParam`, `Prim`, `Return`, and root `ConstVal::Unit` minting.

pub(crate) mod consume;
mod consume_ctrl;
mod consume_graph;
mod state_graph;

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;

use self::state_graph::{canon_val, compute_region_postorder, propagate_region_states};
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{
    ConstVal, IdSpan, NodeId, NodeKind, PortOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

const MSG_BAD_IN: &str = "port call input 0 must have type State(_) or root Unit constant";
const MSG_BAD_OUT: &str = "port call state output must have type State(port)";
const MSG_FORK: &str = "linear port state token consumed more than once on an executable path";
const MSG_ROOT_DUP: &str = "root Unit port state token minted more than once on an executable path";
const MSG_ALIAS_CHILD: &str = "aliased linear port state token consumed twice in child region";
const MSG_RET_USED: &str = "region returns an already-consumed linear port state token";
const MSG_RET_DUP: &str = "region returns duplicate linear port state token";
const MSG_PRIM_PACK: &str =
    "linear port state token cannot be packed or operated on by data primitives";
const MSG_THETA_OUTER: &str = "loop body cannot consume or alias outer linear port state token";
const MSG_THETA_DUP: &str = "linear port state token consumed more than once by theta";
const MSG_LAM_OUTER: &str =
    "lambda body cannot consume or return captured outer linear port state token";
const MSG_LAM_CAP: &str = "lambda closure cannot capture a linear port state token";
const MSG_ELSE_BOTH: &str =
    "linear port state token consumed by both else-handle body and handler arm";

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum LinearToken {
    Val(ValueId),
    RootPort(SymId),
}

impl LinearToken {
    const fn error_val(self) -> ValueId {
        match self {
            Self::Val(v) => v,
            Self::RootPort(_) => ValueId(u32::MAX),
        }
    }
}

const fn port_err(r: RegionId, n: NodeId, v: ValueId, reason: &'static str) -> ZirError {
    ZirError::PortStateViolation {
        region: r,
        node: n,
        value: v,
        reason,
    }
}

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
    if !is_valid_port_state_input(module, inputs[0]) {
        return Err(port_err(rid, nid, inputs[0], MSG_BAD_IN));
    }
    let st_out = outputs[usize::from(matches!(op, PortOp::Read))];
    if !module
        .edge_fact(st_out)
        .is_some_and(|f| f.ty == ZirType::State(port))
    {
        return Err(port_err(rid, nid, st_out, MSG_BAD_OUT));
    }
    Ok(())
}

fn is_valid_port_state_input(module: &ZirModule, vid: ValueId) -> bool {
    match module.edge_fact(vid).map(|f| &f.ty) {
        Some(ZirType::State(_)) => true,
        Some(ZirType::Unit) => matches!(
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

#[derive(Default)]
struct RegionStateSummary {
    consumed_outer: FastHashSet<LinearToken>,
    consumed_param_indices: Vec<usize>,
    returned_outer: FastHashSet<LinearToken>,
    returned_param_indices: Vec<usize>,
}

/// Validates linear single-consumption of port state tokens across every
/// executable path in `m` via iterative post-order over the region tree.
pub(crate) fn validate_port_linearity(m: &ZirModule, roots: &[RegionId]) -> Result<(), ZirError> {
    let has_port_state = m
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::PortCall { .. }))
        || m.edge_facts
            .iter()
            .any(|f| matches!(f.ty, ZirType::State(_)));
    if !has_port_state {
        return Ok(());
    }
    let mut state: Vec<bool> = m
        .edge_facts
        .iter()
        .map(|f| matches!(f.ty, ZirType::State(_)))
        .collect();
    let post = compute_region_postorder(m, roots);
    propagate_region_states(m, &mut state);
    let mut summaries = Vec::new();
    summaries.resize_with(m.regions.len(), RegionStateSummary::default);
    for rid in post {
        summaries[rid.index()] = summarize_region(m, rid, &state, &summaries)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct LinCtx<'a> {
    m: &'a ZirModule,
    state: &'a [bool],
    sums: &'a [RegionStateSummary],
    rid: RegionId,
    nid: NodeId,
}

impl LinCtx<'_> {
    const fn err(self, value: ValueId, reason: &'static str) -> ZirError {
        port_err(self.rid, self.nid, value, reason)
    }

    fn consume(
        self,
        consumed: &mut FastHashSet<LinearToken>,
        tok: LinearToken,
        err_val: ValueId,
        reason: &'static str,
    ) -> Result<(), ZirError> {
        if !consumed.insert(tok) {
            return Err(self.err(err_val, reason));
        }
        Ok(())
    }

    fn consume_all(
        self,
        consumed: &mut FastHashSet<LinearToken>,
        toks: FastHashSet<LinearToken>,
        reason: &'static str,
    ) -> Result<(), ZirError> {
        for tok in toks {
            self.consume(consumed, tok, tok.error_val(), reason)?;
        }
        Ok(())
    }
}

fn child_used(
    c: LinCtx<'_>,
    r: RegionId,
    include_ret: bool,
    fwd: &[ValueId],
    off: usize,
) -> Result<FastHashSet<LinearToken>, ZirError> {
    let s = &c.sums[r.index()];
    let mut used = s.consumed_outer.clone();
    if include_ret {
        for &tok in &s.returned_outer {
            c.consume(&mut used, tok, tok.error_val(), MSG_ALIAS_CHILD)?;
        }
    }
    let extra = if include_ret {
        s.returned_param_indices.as_slice()
    } else {
        &[]
    };
    for &pidx in s.consumed_param_indices.iter().chain(extra) {
        if let Some(&fv) = pidx.checked_sub(off).and_then(|k| fwd.get(k)) {
            c.consume(
                &mut used,
                LinearToken::Val(canon_val(c.m, fv)),
                fv,
                MSG_ALIAS_CHILD,
            )?;
        }
    }
    Ok(used)
}

fn summarize_region(
    module: &ZirModule,
    rid: RegionId,
    state: &[bool],
    summaries: &[RegionStateSummary],
) -> Result<RegionStateSummary, ZirError> {
    let region = &module.regions.as_slice()[rid.index()];
    let (mut consumed_here, mut returned_here) = (FastHashSet::default(), FastHashSet::default());
    let first_nid = region.nodes.first().copied().unwrap_or(NodeId(0));
    let mut c = LinCtx {
        m: module,
        state,
        sums: summaries,
        rid,
        nid: first_nid,
    };
    for &nid in &region.nodes {
        c.nid = nid;
        check_node_linearity(c, &mut consumed_here, &mut returned_here)?;
    }
    c.nid = first_nid;
    let mut res_seen = FastHashSet::default();
    check_exit_values(c, &region.results, &consumed_here, &mut res_seen)?;
    returned_here.extend(res_seen);
    let (consumed_param_indices, consumed_outer) =
        partition_region_states(module, rid, &region.params, consumed_here);
    let (returned_param_indices, returned_outer) =
        partition_region_states(module, rid, &region.params, returned_here);
    Ok(RegionStateSummary {
        consumed_outer,
        consumed_param_indices,
        returned_outer,
        returned_param_indices,
    })
}

fn check_exit_values(
    c: LinCtx<'_>,
    vals: &[ValueId],
    consumed_here: &FastHashSet<LinearToken>,
    seen_out: &mut FastHashSet<LinearToken>,
) -> Result<(), ZirError> {
    for &raw_v in vals {
        let tok = LinearToken::Val(canon_val(c.m, raw_v));
        if consumed_here.contains(&tok) {
            return Err(c.err(raw_v, MSG_RET_USED));
        }
        if c.state[raw_v.index()] {
            c.consume(seen_out, tok, raw_v, MSG_RET_DUP)?;
        }
    }
    Ok(())
}

fn partition_region_states(
    module: &ZirModule,
    rid: RegionId,
    params: &[ValueId],
    states: FastHashSet<LinearToken>,
) -> (Vec<usize>, FastHashSet<LinearToken>) {
    let param_indices = params
        .iter()
        .enumerate()
        .filter_map(|(i, &pv)| states.contains(&LinearToken::Val(pv)).then_some(i))
        .collect();
    let outer = states
        .into_iter()
        .filter(|tok| match *tok {
            LinearToken::RootPort(_) => true,
            LinearToken::Val(v) => module.values.as_slice()[v.index()].region != rid,
        })
        .collect();
    (param_indices, outer)
}

fn check_node_linearity(
    c: LinCtx<'_>,
    consumed: &mut FastHashSet<LinearToken>,
    returned: &mut FastHashSet<LinearToken>,
) -> Result<(), ZirError> {
    let (m, state, nid) = (c.m, c.state, c.nid);
    let ins = m.node_inputs(nid).unwrap_or(&[]);
    match m.nodes.as_slice()[nid.index()].kind {
        NodeKind::PortCall { port, .. } => {
            let (tok, msg) = if state[ins[0].index()] {
                (LinearToken::Val(canon_val(m, ins[0])), MSG_FORK)
            } else {
                (LinearToken::RootPort(port), MSG_ROOT_DUP)
            };
            c.consume(consumed, tok, ins[0], msg)?;
            if let Some(&v) = ins[1..].iter().find(|&&v| state[v.index()]) {
                return Err(c.err(v, MSG_PRIM_PACK));
            }
        }
        NodeKind::Apply { .. } => {
            for &v in ins.iter().filter(|&&v| state[v.index()]) {
                c.consume(consumed, LinearToken::Val(canon_val(m, v)), v, MSG_FORK)?;
            }
        }
        NodeKind::Gamma { branches } => {
            let mut union_used = FastHashSet::default();
            for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                union_used.extend(child_used(c, br, true, &ins[1..], 0)?);
            }
            c.consume_all(consumed, union_used, MSG_FORK)?;
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => check_else_lin(c, body, arms, default_arm, ins, consumed)?,
        NodeKind::Theta { body } => {
            let sub = &c.sums[body.index()];
            if let Some(&tok) = sub.consumed_outer.iter().chain(&sub.returned_outer).next() {
                return Err(c.err(tok.error_val(), MSG_THETA_OUTER));
            }
            c.consume_all(consumed, child_used(c, body, true, ins, 0)?, MSG_THETA_DUP)?;
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => check_lambda_lin(c, body, param_count, ins)?,
        NodeKind::Prim(_) => {
            if let Some(&v) = ins.iter().find(|&&v| state[v.index()]) {
                return Err(c.err(v, MSG_PRIM_PACK));
            }
        }
        NodeKind::Return => {
            let mut ret_seen = FastHashSet::default();
            check_exit_values(c, ins, consumed, &mut ret_seen)?;
            returned.extend(ret_seen);
        }
        NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
    }
    Ok(())
}

fn check_else_lin(
    c: LinCtx<'_>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<LinearToken>,
) -> Result<(), ZirError> {
    let body_consumed = child_used(c, body, false, fwd, 0)?;
    let mut all_moved = child_used(c, body, true, fwd, 0)?;
    let mut arms_moved = FastHashSet::default();
    let arm_slice = c.m.else_arms(arms).unwrap_or(&[]);
    for hr in arm_slice.iter().map(|a| a.handler).chain(default_arm) {
        let hr_moved = child_used(c, hr, true, fwd, 1)?;
        arms_moved.extend(hr_moved.iter().copied());
        all_moved.extend(hr_moved);
    }
    if let Some(&tok) = arms_moved.iter().find(|t| body_consumed.contains(t)) {
        return Err(c.err(tok.error_val(), MSG_ELSE_BOTH));
    }
    c.consume_all(consumed, all_moved, MSG_FORK)
}

fn check_lambda_lin(
    c: LinCtx<'_>,
    body: RegionId,
    param_count: u32,
    ins: &[ValueId],
) -> Result<(), ZirError> {
    if let Some(&cap) = ins.iter().find(|&&v| c.state[v.index()]) {
        return Err(c.err(cap, MSG_LAM_CAP));
    }
    let cap_off = param_count as usize;
    let creg = &c.m.regions.as_slice()[body.index()];
    let sub = &c.sums[body.index()];
    let bad_cap = creg
        .params
        .get(cap_off..)
        .unwrap_or(&[])
        .iter()
        .copied()
        .find(|&pv| c.state[pv.index()])
        .or_else(|| {
            sub.consumed_param_indices
                .iter()
                .chain(&sub.returned_param_indices)
                .copied()
                .find(|&pidx| pidx >= cap_off)
                .map(|pidx| creg.params[pidx])
        });
    if let Some(pv) = bad_cap {
        return Err(c.err(pv, MSG_LAM_CAP));
    }
    if let Some(&tok) = sub.consumed_outer.iter().chain(&sub.returned_outer).next() {
        return Err(c.err(tok.error_val(), MSG_LAM_OUTER));
    }
    Ok(())
}
