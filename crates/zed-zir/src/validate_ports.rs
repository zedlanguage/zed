//! Iterative `O(V + E)` port-state typing and single-consumption linearity validation.
//! Ensures every [`NodeKind::PortCall`] uses linear state tokens without forking,
//! aliasing, packing, or replaying across `Gamma`, `ElseHandle`, `Theta`, `Lambda`,
//! `LoadParam`, `Prim`, `Return`, and root `ConstVal::Unit` minting.

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;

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

const fn port_err(
    region: RegionId,
    node: NodeId,
    value: ValueId,
    reason: &'static str,
) -> ZirError {
    ZirError::PortStateViolation {
        region,
        node,
        value,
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
    let state_in = inputs[0];
    if !is_valid_port_state_input(module, state_in) {
        return Err(port_err(rid, nid, state_in, MSG_BAD_IN));
    }
    let st_out = if matches!(op, PortOp::Read) {
        outputs[1]
    } else {
        outputs[0]
    };
    if !module
        .edge_fact(st_out)
        .is_some_and(|f| f.ty == ZirType::State(port))
    {
        return Err(port_err(rid, nid, st_out, MSG_BAD_OUT));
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

fn is_raw_state(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
}

fn propagate_load_params(module: &ZirModule, state: &mut [bool]) {
    for dir in [false, true] {
        for (vid, _) in module.values.iter_enumerated() {
            let cv = canon_val(module, vid);
            if (!dir && state[vid.index()]) || (dir && state[cv.index()]) {
                state[if dir { vid.index() } else { cv.index() }] = true;
            }
        }
    }
}

fn canon_val(module: &ZirModule, vid: ValueId) -> ValueId {
    if let Some(vdef) = module.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
        && let Some(n) = module.nodes.get(node)
        && let NodeKind::LoadParam { index } = n.kind
        && let Some(&pv) = module
            .regions
            .get(n.region)
            .and_then(|r| r.params.get(index as usize))
    {
        return pv;
    }
    vid
}

#[derive(Default)]
struct RegionStateSummary {
    consumed_outer: FastHashSet<LinearToken>,
    consumed_param_indices: Vec<usize>,
    returned_outer: FastHashSet<LinearToken>,
    returned_param_indices: Vec<usize>,
}

/// Validates linear single-consumption of port state tokens across every
/// executable path in `module` via iterative post-order over the region tree.
pub(crate) fn validate_port_linearity(
    module: &ZirModule,
    root_regions: &[RegionId],
) -> Result<(), ZirError> {
    let has_port_state = module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::PortCall { .. }))
        || module
            .values
            .iter_enumerated()
            .any(|(v, _)| is_raw_state(module, v));
    if !has_port_state {
        return Ok(());
    }
    let mut state: Vec<bool> = module
        .values
        .iter_enumerated()
        .map(|(v, _)| is_raw_state(module, v))
        .collect();
    propagate_load_params(module, &mut state);
    let mut summaries = Vec::new();
    summaries.resize_with(module.regions.len(), RegionStateSummary::default);
    for rid in compute_region_postorder(module, root_regions) {
        summaries[rid.index()] = summarize_region(module, rid, &state, &summaries)?;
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
    consumed: &mut FastHashSet<LinearToken>,
    rid: RegionId,
    nid: NodeId,
    tok: LinearToken,
    err_val: ValueId,
    reason: &'static str,
) -> Result<(), ZirError> {
    if !consumed.insert(tok) {
        return Err(port_err(rid, nid, err_val, reason));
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

fn child_used(
    c: LinCtx<'_>,
    r: RegionId,
    include_ret: bool,
    fwd: &[ValueId],
    off: usize,
) -> Result<FastHashSet<LinearToken>, ZirError> {
    let s = &c.sums[r.index()];
    let mut used: FastHashSet<LinearToken> = s.consumed_outer.iter().copied().collect();
    if include_ret {
        for &tok in &s.returned_outer {
            consume_once(
                &mut used,
                c.rid,
                c.nid,
                tok,
                tok.error_val(),
                MSG_ALIAS_CHILD,
            )?;
        }
    }
    let extra = if include_ret {
        s.returned_param_indices.as_slice()
    } else {
        &[]
    };
    for &pidx in s.consumed_param_indices.iter().chain(extra) {
        if let Some(&fv) = pidx.checked_sub(off).and_then(|k| fwd.get(k)) {
            let tok = LinearToken::Val(canon_val(c.m, fv));
            consume_once(&mut used, c.rid, c.nid, tok, fv, MSG_ALIAS_CHILD)?;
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
    let mut consumed_here = FastHashSet::default();
    let mut returned_here = FastHashSet::default();
    for &nid in &region.nodes {
        let c = LinCtx {
            m: module,
            state,
            sums: summaries,
            rid,
            nid,
        };
        check_node_linearity(c, &mut consumed_here, &mut returned_here)?;
    }
    let err_node = region.nodes.first().copied().unwrap_or(NodeId(0));
    let mut res_seen = FastHashSet::default();
    check_exit_values(
        module,
        state,
        rid,
        err_node,
        &region.results,
        &consumed_here,
        &mut res_seen,
    )?;
    returned_here.extend(res_seen);
    let (c_params, c_outer) = partition_region_states(module, rid, &region.params, consumed_here);
    let (r_params, r_outer) = partition_region_states(module, rid, &region.params, returned_here);
    Ok(RegionStateSummary {
        consumed_outer: c_outer,
        consumed_param_indices: c_params,
        returned_outer: r_outer,
        returned_param_indices: r_params,
    })
}

fn check_exit_values(
    module: &ZirModule,
    state: &[bool],
    rid: RegionId,
    nid: NodeId,
    vals: &[ValueId],
    consumed_here: &FastHashSet<LinearToken>,
    seen_out: &mut FastHashSet<LinearToken>,
) -> Result<(), ZirError> {
    for &raw_v in vals {
        let tok = LinearToken::Val(canon_val(module, raw_v));
        if consumed_here.contains(&tok) {
            return Err(port_err(rid, nid, raw_v, MSG_RET_USED));
        }
        if state[raw_v.index()] {
            consume_once(seen_out, rid, nid, tok, raw_v, MSG_RET_DUP)?;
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
    let mut param_indices = Vec::new();
    for (pidx, &pv) in params.iter().enumerate() {
        if states.contains(&LinearToken::Val(pv)) {
            param_indices.push(pidx);
        }
    }
    let mut outer = FastHashSet::default();
    for tok in states {
        let is_outer = match tok {
            LinearToken::RootPort(_) => true,
            LinearToken::Val(v) => module.values.as_slice()[v.index()].region != rid,
        };
        if is_outer {
            outer.insert(tok);
        }
    }
    (param_indices, outer)
}

fn check_node_linearity(
    c: LinCtx<'_>,
    consumed: &mut FastHashSet<LinearToken>,
    returned: &mut FastHashSet<LinearToken>,
) -> Result<(), ZirError> {
    let (m, state, rid, nid) = (c.m, c.state, c.rid, c.nid);
    let ins = m.node_inputs(nid).unwrap_or(&[]);
    match m.nodes.as_slice()[nid.index()].kind {
        NodeKind::PortCall { port, .. } => {
            if state[ins[0].index()] {
                let tok = LinearToken::Val(canon_val(m, ins[0]));
                consume_once(consumed, rid, nid, tok, ins[0], MSG_FORK)?;
            } else {
                let tok = LinearToken::RootPort(port);
                consume_once(consumed, rid, nid, tok, ins[0], MSG_ROOT_DUP)?;
            }
            if let Some(&v) = ins[1..].iter().find(|&&v| state[v.index()]) {
                return Err(port_err(rid, nid, v, MSG_PRIM_PACK));
            }
        }
        NodeKind::Apply { .. } => {
            for &v in ins.iter().filter(|&&v| state[v.index()]) {
                let tok = LinearToken::Val(canon_val(m, v));
                consume_once(consumed, rid, nid, tok, v, MSG_FORK)?;
            }
        }
        NodeKind::Gamma { branches } => check_gamma_lin(c, branches, &ins[1..], consumed)?,
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => check_else_lin(c, body, arms, default_arm, ins, consumed)?,
        NodeKind::Theta { body } => check_theta_lin(c, body, ins, consumed)?,
        NodeKind::Lambda {
            body, param_count, ..
        } => check_lambda_lin(c, body, param_count, ins)?,
        NodeKind::Prim(_) => {
            if let Some(&v) = ins.iter().find(|&&v| state[v.index()]) {
                return Err(port_err(rid, nid, v, MSG_PRIM_PACK));
            }
        }
        NodeKind::Return => {
            let mut ret_seen = FastHashSet::default();
            check_exit_values(m, state, rid, nid, ins, consumed, &mut ret_seen)?;
            returned.extend(ret_seen);
        }
        NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
    }
    Ok(())
}

fn check_theta_lin(
    c: LinCtx<'_>,
    body: RegionId,
    ins: &[ValueId],
    consumed: &mut FastHashSet<LinearToken>,
) -> Result<(), ZirError> {
    let sub = &c.sums[body.index()];
    if let Some(&tok) = sub.consumed_outer.iter().chain(&sub.returned_outer).next() {
        return Err(port_err(c.rid, c.nid, tok.error_val(), MSG_THETA_OUTER));
    }
    for tok in child_used(c, body, true, ins, 0)? {
        consume_once(consumed, c.rid, c.nid, tok, tok.error_val(), MSG_THETA_DUP)?;
    }
    Ok(())
}

fn check_lambda_lin(
    c: LinCtx<'_>,
    body: RegionId,
    param_count: u32,
    ins: &[ValueId],
) -> Result<(), ZirError> {
    if let Some(&cap) = ins.iter().find(|&&v| c.state[v.index()]) {
        return Err(port_err(c.rid, c.nid, cap, MSG_LAM_CAP));
    }
    let sub = &c.sums[body.index()];
    if let Some(&tok) = sub.consumed_outer.iter().chain(&sub.returned_outer).next() {
        return Err(port_err(c.rid, c.nid, tok.error_val(), MSG_LAM_OUTER));
    }
    let p_cnt = param_count as usize;
    let params = sub
        .consumed_param_indices
        .iter()
        .chain(&sub.returned_param_indices);
    for &pidx in params {
        if let Some(&cap) = pidx.checked_sub(p_cnt).and_then(|k| ins.get(k)) {
            return Err(port_err(c.rid, c.nid, cap, MSG_LAM_CAP));
        }
    }
    Ok(())
}

fn check_gamma_lin(
    c: LinCtx<'_>,
    branches: IdSpan,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<LinearToken>,
) -> Result<(), ZirError> {
    let mut union_used = FastHashSet::default();
    for &br in c.m.gamma_branches(branches).unwrap_or(&[]) {
        union_used.extend(child_used(c, br, true, fwd, 0)?);
    }
    for tok in union_used {
        consume_once(consumed, c.rid, c.nid, tok, tok.error_val(), MSG_FORK)?;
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
        return Err(port_err(c.rid, c.nid, tok.error_val(), MSG_ELSE_BOTH));
    }
    for tok in all_moved {
        consume_once(consumed, c.rid, c.nid, tok, tok.error_val(), MSG_FORK)?;
    }
    Ok(())
}
