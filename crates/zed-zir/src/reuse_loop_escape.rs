//! Iterative post-RC greatest-fixpoint escape analysis for Frame Callables
//! (`REFCOUNT_FRAME = -1`, `design/05-01 §2.4.3(2)`).
//!
//! Computes exact 64-bit `nonescaping_fn_params` bitmasks for every top-level
//! function (`0..64` params; indices `>= 64` are conservatively treated as
//! escaping) in strictly `O(V + E)` time via a monotone worklist, then
//! classifies each `NodeKind::Lambda` as [`ClosureAllocMode::FrameCallable`]
//! iff it flows exclusively into non-escaping callee positions without escaping
//! its enclosing `Function`, `Lambda`, or `ThetaBody` activation frame.

use zed_ds::Id;

use crate::ir::{
    ApplyTarget, FuncId, NodeId, NodeKind, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule,
};
use crate::rc_liveness::{ModuleLiveness, analyze_liveness, collect_child_regions};
use crate::rc_verify::check_no_uncaptured_lambda_refs;
use crate::validate::validate_module;

use super::{
    ClosureAllocMode, FrameCallableSite, FuncEscapeSummary, MAX_NONESCAPING_PARAM_BITS,
    REFCOUNT_FRAME, ReuseLoopError,
};

/// Result of the greatest-fixpoint escape pass: per-function 64-bit masks and
/// per-`Lambda` allocation mode classifications.
pub type FrameCallableAnalysis = (Vec<FuncEscapeSummary>, Vec<FrameCallableSite>);

/// Runs the strictly `O(V + E)` iterative greatest-fixpoint escape pass over
/// `module`, validating the module and rejecting uncaptured outer references in
/// `Lambda` bodies fail-closed.
pub fn analyze_frame_callables(
    module: &ZirModule,
) -> Result<FrameCallableAnalysis, ReuseLoopError> {
    validate_module(module)?;
    let liveness = analyze_liveness(module)?;
    analyze_frame_callables_with_liveness(module, &liveness)
}

pub(crate) fn analyze_frame_callables_with_liveness(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> Result<FrameCallableAnalysis, ReuseLoopError> {
    check_no_uncaptured_lambda_refs(module, liveness)?;
    let escapes = compute_escape_fixpoint(module);
    let func_escapes = build_func_escape_summaries(module, &escapes);
    let closure_sites = classify_closures(module, &escapes);
    Ok((func_escapes, closure_sites))
}

/// Computes `escapes[vid] == true` for every value that may escape its
/// defining activation frame (dual of the greatest-fixpoint non-escaping set).
pub(crate) fn compute_escape_fixpoint(module: &ZirModule) -> Vec<bool> {
    let v_len = module.values.len();
    let mut escapes = vec![false; v_len];
    let mut rev_edges: Vec<Vec<ValueId>> = vec![Vec::new(); v_len];
    let mut queue: Vec<ValueId> = Vec::new();

    for (rid, reg) in module.regions.iter_enumerated() {
        let is_par_reg = matches!(
            reg.kind,
            RegionKind::ParBoolBranch | RegionKind::ParForkBranch | RegionKind::DagChunk
        );
        if matches!(reg.kind, RegionKind::Function | RegionKind::Lambda) || is_par_reg {
            for &rv in &reg.results {
                mark_escaping(rv, &mut escapes, &mut queue);
            }
        }
        for &nid in &reg.nodes {
            if is_par_reg {
                for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                    if module.values.get(iv).is_some_and(|d| d.region != rid) {
                        mark_escaping(iv, &mut escapes, &mut queue);
                    }
                }
            }
            collect_node_escape_constraints(
                module,
                rid,
                nid,
                &mut escapes,
                &mut rev_edges,
                &mut queue,
            );
        }
    }

    propagate_theta_local_escapes(module, &rev_edges, &mut escapes, &mut queue);

    while let Some(v) = queue.pop() {
        for &src in &rev_edges[v.index()] {
            mark_escaping(src, &mut escapes, &mut queue);
        }
    }
    escapes
}

fn mark_escaping(v: ValueId, escapes: &mut [bool], queue: &mut Vec<ValueId>) {
    if let Some(slot) = escapes.get_mut(v.index())
        && !*slot
    {
        *slot = true;
        queue.push(v);
    }
}

fn add_flow_edge(src: ValueId, dst: ValueId, rev_edges: &mut [Vec<ValueId>]) {
    if src != dst
        && let Some(slot) = rev_edges.get_mut(dst.index())
    {
        slot.push(src);
    }
}

/// Marks any `Lambda` defined inside a `ThetaBody` (or non-`Lambda` descendant
/// of a `ThetaBody`) that flows into that `ThetaBody`'s loop-carried
/// `results[1..]` as escaping (`HeapRc`), while preserving outer loop-invariant
/// `FrameCallable` lambdas threaded through `ThetaBody.params`.
///
/// Processing depths `1..=max_depth` in ascending order visits every value at
/// most once across all nested loops (`O(V + E)` unconditionally).
fn propagate_theta_local_escapes(
    module: &ZirModule,
    rev_edges: &[Vec<ValueId>],
    escapes: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    let (theta_depth, max_depth) = compute_theta_depths(module);
    if max_depth == 0 {
        return;
    }
    let mut by_depth: Vec<Vec<RegionId>> = vec![Vec::new(); (max_depth as usize) + 1];
    for (rid, reg) in module.regions.iter_enumerated() {
        if reg.kind == RegionKind::ThetaBody {
            let d = theta_depth[rid.index()] as usize;
            if d > 0 && d < by_depth.len() {
                by_depth[d].push(rid);
            }
        }
    }
    let mut reach = vec![u32::MAX; module.values.len()];
    let mut work: Vec<ValueId> = Vec::new();
    for (d_usize, thetas) in by_depth.iter().enumerate().skip(1) {
        let d = d_usize as u32;
        for &tb in thetas {
            if let Some(reg) = module.regions.get(tb) {
                for &next in reg.results.iter().skip(1) {
                    if let Some(slot) = reach.get_mut(next.index())
                        && *slot > d
                    {
                        *slot = d;
                        work.push(next);
                    }
                }
            }
        }
        drain_theta_depth_work(
            module,
            d,
            &theta_depth,
            rev_edges,
            &mut reach,
            &mut work,
            escapes,
            queue,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "O(V + E) monotone backward walk over Theta-local escape worklist at depth d"
)]
fn drain_theta_depth_work(
    module: &ZirModule,
    d: u32,
    theta_depth: &[u32],
    rev_edges: &[Vec<ValueId>],
    reach: &mut [u32],
    work: &mut Vec<ValueId>,
    escapes: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    while let Some(v) = work.pop() {
        let Some(vdef) = module.values.get(v) else {
            continue;
        };
        let v_td = theta_depth.get(vdef.region.index()).copied().unwrap_or(0);
        if v_td < d {
            continue;
        }
        let is_own_theta_param = matches!(vdef.origin, ValueOrigin::RegionParam { .. })
            && v_td == d
            && module
                .regions
                .get(vdef.region)
                .is_some_and(|r| r.kind == RegionKind::ThetaBody);
        if is_own_theta_param {
            continue;
        }
        if let ValueOrigin::NodeOutput { node, .. } = vdef.origin
            && matches!(
                module.nodes.get(node).map(|n| n.kind),
                Some(NodeKind::Lambda { .. })
            )
        {
            mark_escaping(v, escapes, queue);
        }
        for &src in &rev_edges[v.index()] {
            if let Some(slot) = reach.get_mut(src.index())
                && *slot > d
            {
                *slot = d;
                work.push(src);
            }
        }
    }
}

fn compute_theta_depths(module: &ZirModule) -> (Vec<u32>, u32) {
    let r_len = module.regions.len();
    let mut depths = vec![0u32; r_len];
    let mut visited = vec![false; r_len];
    let mut stack: Vec<(RegionId, u32)> = Vec::with_capacity(module.funcs.len());
    let mut child_buf = Vec::new();
    let mut max_depth = 0u32;

    for (_, func) in module.funcs.iter_enumerated() {
        stack.push((func.body, 0));
    }
    while let Some((rid, parent_depth)) = stack.pop() {
        let idx = rid.index();
        if idx >= r_len || visited[idx] {
            continue;
        }
        visited[idx] = true;
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        let cur_depth = match reg.kind {
            RegionKind::ThetaBody => parent_depth + 1,
            RegionKind::Lambda => 0,
            _ => parent_depth,
        };
        depths[idx] = cur_depth;
        if cur_depth > max_depth {
            max_depth = cur_depth;
        }
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                child_buf.clear();
                let _ = collect_child_regions(module, node.kind, &mut child_buf);
                for &child in &child_buf {
                    stack.push((child, cur_depth));
                }
            }
        }
    }
    (depths, max_depth)
}

fn collect_node_escape_constraints(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    escapes: &mut [bool],
    rev_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::Const(_) => {}
        NodeKind::LoadParam { index } => {
            if let Some(&pv) = module
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize))
                && let Some(&ov) = outs.first()
            {
                add_flow_edge(pv, ov, rev_edges);
            }
        }
        NodeKind::Return
        | NodeKind::PortCall { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. } => {
            for &iv in ins {
                mark_escaping(iv, escapes, queue);
            }
        }
        NodeKind::Prim(_) => {
            for &iv in ins {
                mark_escaping(iv, escapes, queue);
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            wire_direct_call_escape(module, callee, ins, rev_edges, escapes, queue);
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => {
            for &arg in ins.iter().skip(1) {
                mark_escaping(arg, escapes, queue);
            }
        }
        NodeKind::Gamma { branches } => {
            wire_gamma_escape(module, branches, ins, outs, rev_edges, escapes, queue);
        }
        NodeKind::Theta { body } => {
            wire_theta_escape(module, body, ins, outs, rev_edges);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            wire_else_escape(module, body, arms, default_arm, ins, outs, rev_edges);
        }
    }
}

fn wire_direct_call_escape(
    module: &ZirModule,
    callee: FuncId,
    ins: &[ValueId],
    rev_edges: &mut [Vec<ValueId>],
    escapes: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    let callee_params = module
        .funcs
        .get(callee)
        .and_then(|f| module.regions.get(f.body))
        .map_or(&[][..], |r| r.params.as_slice());
    for (slot, &arg) in ins.iter().enumerate() {
        if slot >= MAX_NONESCAPING_PARAM_BITS {
            mark_escaping(arg, escapes, queue);
        } else if let Some(&pvid) = callee_params.get(slot) {
            add_flow_edge(arg, pvid, rev_edges);
        }
    }
}

fn wire_gamma_escape(
    module: &ZirModule,
    branches: crate::ir::IdSpan,
    ins: &[ValueId],
    outs: &[ValueId],
    rev_edges: &mut [Vec<ValueId>],
    escapes: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    if let Some(&pred) = ins.first() {
        mark_escaping(pred, escapes, queue);
    }
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    for &br in brs {
        if let Some(reg) = module.regions.get(br) {
            for (&fwd, &pv) in ins.iter().skip(1).zip(reg.params.iter()) {
                add_flow_edge(fwd, pv, rev_edges);
            }
            for (&rv, &ov) in reg.results.iter().zip(outs.iter()) {
                add_flow_edge(rv, ov, rev_edges);
            }
        }
    }
}

fn wire_theta_escape(
    module: &ZirModule,
    body: RegionId,
    ins: &[ValueId],
    outs: &[ValueId],
    rev_edges: &mut [Vec<ValueId>],
) {
    if let Some(reg) = module.regions.get(body) {
        for (&init, &pv) in ins.iter().zip(reg.params.iter()) {
            add_flow_edge(init, pv, rev_edges);
        }
        for (&next, &pv) in reg.results.iter().skip(1).zip(reg.params.iter()) {
            add_flow_edge(next, pv, rev_edges);
        }
        for (&next, &ov) in reg.results.iter().skip(1).zip(outs.iter()) {
            add_flow_edge(next, ov, rev_edges);
        }
    }
}

fn wire_else_escape(
    module: &ZirModule,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    ins: &[ValueId],
    outs: &[ValueId],
    rev_edges: &mut [Vec<ValueId>],
) {
    if let Some(breg) = module.regions.get(body) {
        for (&iv, &pv) in ins.iter().zip(breg.params.iter()) {
            add_flow_edge(iv, pv, rev_edges);
        }
        for (&rv, &ov) in breg.results.iter().zip(outs.iter()) {
            add_flow_edge(rv, ov, rev_edges);
        }
    }
    let arm_rids = module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.handler)
        .chain(default_arm);
    for hrid in arm_rids {
        if let Some(hreg) = module.regions.get(hrid) {
            for (&iv, &pv) in ins.iter().zip(hreg.params.iter().skip(1)) {
                add_flow_edge(iv, pv, rev_edges);
            }
            for (&rv, &ov) in hreg.results.iter().zip(outs.iter()) {
                add_flow_edge(rv, ov, rev_edges);
            }
        }
    }
}

pub(crate) fn build_func_escape_summaries(
    module: &ZirModule,
    escapes: &[bool],
) -> Vec<FuncEscapeSummary> {
    let mut out = Vec::with_capacity(module.funcs.len());
    for (fid, func) in module.funcs.iter_enumerated() {
        let params = module
            .regions
            .get(func.body)
            .map_or(&[][..], |r| r.params.as_slice());
        let mut mask = 0u64;
        for (slot, &pv) in params.iter().enumerate().take(MAX_NONESCAPING_PARAM_BITS) {
            if !escapes.get(pv.index()).copied().unwrap_or(true) {
                mask |= 1u64 << slot;
            }
        }
        out.push(FuncEscapeSummary {
            func: fid,
            param_count: u32::try_from(params.len()).unwrap_or(u32::MAX),
            nonescaping_fn_params: mask,
        });
    }
    out
}

fn classify_closures(module: &ZirModule, escapes: &[bool]) -> Vec<FrameCallableSite> {
    let mut sites = Vec::new();
    for (nid, node) in module.nodes.iter_enumerated() {
        if !matches!(node.kind, NodeKind::Lambda { .. }) {
            continue;
        }
        let Some(&lambda_value) = module.node_outputs(nid).and_then(|o| o.first()) else {
            continue;
        };
        let is_esc = escapes.get(lambda_value.index()).copied().unwrap_or(true);
        let (alloc_mode, refcount_sentinel) = if is_esc {
            (ClosureAllocMode::HeapRc, None)
        } else {
            (ClosureAllocMode::FrameCallable, Some(REFCOUNT_FRAME))
        };
        sites.push(FrameCallableSite {
            region: node.region,
            lambda_node: nid,
            lambda_value,
            alloc_mode,
            refcount_sentinel,
        });
    }
    sites
}
