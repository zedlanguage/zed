//! Strictly iterative `O(V + E)` pre-passes for JVP: reachable-function BFS,
//! scoped port/state rejection, and bidirectional interprocedural kink propagation.

#![forbid(unsafe_code)]

use zed_ds::Id;

use crate::facts::ZirType;
use crate::ir::{ApplyTarget, FuncId, NodeKind, PrimOp, RegionId, ZirModule};

use super::carrier::scalar_carrier_of;
use super::{JvpConfig, JvpError, JvpMathOp};

/// Result of bidirectional interprocedural kink analysis over the target slice.
pub(crate) struct KinkAnalysis {
    pub(crate) region_may_kink: Vec<bool>,
    pub(crate) func_may_kink: Vec<bool>,
    pub(crate) func_in_kink: Vec<bool>,
    pub(crate) slice_has_kinks: bool,
}

/// Collects functions to differentiate in deterministic [`FuncId`] order.
pub(crate) fn collect_target_funcs(
    src: &ZirModule,
    root: Option<FuncId>,
    config: &JvpConfig,
) -> Vec<FuncId> {
    let Some(root_fid) = root else {
        return src.funcs.iter_enumerated().map(|(f, _)| f).collect();
    };
    let mut visited = vec![false; src.funcs.len()];
    let mut func_queue = vec![root_fid];
    if let Some(slot) = visited.get_mut(root_fid.index()) {
        *slot = true;
    }
    let mut region_stack: Vec<RegionId> = Vec::new();
    while let Some(fid) = func_queue.pop() {
        if let Some(fdef) = src.funcs.get(fid)
            && config.math.lookup_func(fid).is_none()
        {
            region_stack.push(fdef.body);
            while let Some(rid) = region_stack.pop() {
                scan_region_callees(
                    src,
                    rid,
                    config,
                    &mut visited,
                    &mut func_queue,
                    &mut region_stack,
                );
            }
        }
    }
    visited
        .into_iter()
        .enumerate()
        .filter(|&(_, keep)| keep)
        .map(|(i, _)| FuncId::from_u32(i as u32))
        .collect()
}

fn scan_region_callees(
    src: &ZirModule,
    rid: RegionId,
    config: &JvpConfig,
    visited: &mut [bool],
    func_queue: &mut Vec<FuncId>,
    region_stack: &mut Vec<RegionId>,
) {
    let nodes = src
        .regions
        .get(rid)
        .map(|r| r.nodes.as_slice())
        .unwrap_or(&[]);
    for &nid in nodes {
        let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        match kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } => {
                if config.math.lookup_func(callee).is_none()
                    && let Some(slot) = visited.get_mut(callee.index())
                    && !*slot
                {
                    *slot = true;
                    func_queue.push(callee);
                }
            }
            NodeKind::Gamma { branches } => {
                region_stack.extend_from_slice(src.gamma_branches(branches).unwrap_or(&[]));
            }
            NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => region_stack.push(body),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                region_stack.push(body);
                region_stack.extend(src.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                region_stack.extend(default_arm);
            }
            _ => {}
        }
    }
}

/// Rejects any `NodeKind::PortCall` and any linear `ZirType::State(port)` token
/// inside `src` (whole module for `jvp_module`, or strictly reachable regions
/// from `target_funcs` + reachable math catalog helpers for `jvp_function`).
pub(crate) fn check_no_state_tokens(
    src: &ZirModule,
    root: Option<FuncId>,
    target_funcs: &[FuncId],
    config: &JvpConfig,
) -> Result<(), JvpError> {
    if root.is_none() {
        for (nid, node) in src.nodes.iter_enumerated() {
            if let NodeKind::PortCall { port, op } = node.kind {
                return Err(JvpError::ImpurePortCall {
                    node: nid,
                    port,
                    op,
                });
            }
        }
        for (vid, _) in src.values.iter_enumerated() {
            if let Some(fact) = src.edge_fact(vid)
                && let ZirType::State(port) = fact.ty
            {
                return Err(JvpError::StateTokenNotDifferentiable { value: vid, port });
            }
        }
        return Ok(());
    }
    let reachable_regs = collect_reachable_regions(src, target_funcs, config);
    for (idx, &keep) in reachable_regs.iter().enumerate() {
        if !keep {
            continue;
        }
        let rid = RegionId::from_u32(idx as u32);
        let Some(reg) = src.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(node) = src.nodes.get(nid)
                && let NodeKind::PortCall { port, op } = node.kind
            {
                return Err(JvpError::ImpurePortCall {
                    node: nid,
                    port,
                    op,
                });
            }
        }
        for &pv in &reg.params {
            check_val_no_state(src, pv)?;
        }
        for &nid in &reg.nodes {
            for &ov in src.node_outputs(nid).unwrap_or(&[]) {
                check_val_no_state(src, ov)?;
            }
        }
    }
    Ok(())
}

fn check_val_no_state(src: &ZirModule, vid: crate::ir::ValueId) -> Result<(), JvpError> {
    if let Some(fact) = src.edge_fact(vid)
        && let ZirType::State(port) = fact.ty
    {
        return Err(JvpError::StateTokenNotDifferentiable { value: vid, port });
    }
    Ok(())
}

fn collect_reachable_regions(
    src: &ZirModule,
    target_funcs: &[FuncId],
    config: &JvpConfig,
) -> Vec<bool> {
    let mut visited = vec![false; src.regions.len()];
    let mut stack: Vec<RegionId> = Vec::new();
    for &fid in target_funcs {
        if let Some(fdef) = src.funcs.get(fid) {
            push_region_once(fdef.body, &mut visited, &mut stack);
        }
    }
    while let Some(rid) = stack.pop() {
        let nodes = src
            .regions
            .get(rid)
            .map(|r| r.nodes.as_slice())
            .unwrap_or(&[]);
        for &nid in nodes {
            let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    if config.math.lookup_func(callee).is_some()
                        && let Some(fdef) = src.funcs.get(callee)
                    {
                        push_region_once(fdef.body, &mut visited, &mut stack);
                    }
                }
                NodeKind::Gamma { branches } => {
                    for &b in src.gamma_branches(branches).unwrap_or(&[]) {
                        push_region_once(b, &mut visited, &mut stack);
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                    push_region_once(body, &mut visited, &mut stack);
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    push_region_once(body, &mut visited, &mut stack);
                    for a in src.else_arms(arms).unwrap_or(&[]) {
                        push_region_once(a.handler, &mut visited, &mut stack);
                    }
                    if let Some(def) = default_arm {
                        push_region_once(def, &mut visited, &mut stack);
                    }
                }
                _ => {}
            }
        }
    }
    visited
}

fn push_region_once(rid: RegionId, visited: &mut [bool], stack: &mut Vec<RegionId>) {
    if let Some(slot) = visited.get_mut(rid.index())
        && !*slot
    {
        *slot = true;
        stack.push(rid);
    }
}

struct KinkGraph {
    reg_kink: Vec<bool>,
    fn_kink: Vec<bool>,
    fn_in_kink: Vec<bool>,
    parent_reg: Vec<Option<RegionId>>,
    child_regs: Vec<Vec<RegionId>>,
    reg_to_func: Vec<Option<FuncId>>,
    reverse_calls: Vec<Vec<RegionId>>,
    forward_calls: Vec<Vec<FuncId>>,
    indirect_regs: Vec<RegionId>,
    queue_regs: Vec<RegionId>,
    queue_fns: Vec<FuncId>,
}

/// Iterative `O(V + E)` pre-pass finding all regions & functions that may produce
/// or receive `#notDifferentiable` atoms (bottom-up AND top-down across calls and closures).
pub(crate) fn analyze_kink_propagation(
    src: &ZirModule,
    target_funcs: &[FuncId],
    config: &JvpConfig,
) -> KinkAnalysis {
    let n_reg = src.regions.len();
    let n_fn = src.funcs.len();
    if config.not_diff_atom().is_none() {
        return KinkAnalysis {
            region_may_kink: vec![false; n_reg],
            func_may_kink: vec![false; n_fn],
            func_in_kink: vec![false; n_fn],
            slice_has_kinks: false,
        };
    }
    let reachable_regs = collect_reachable_regions(src, target_funcs, config);
    let mut g = KinkGraph {
        reg_kink: vec![false; n_reg],
        fn_kink: vec![false; n_fn],
        fn_in_kink: vec![false; n_fn],
        parent_reg: vec![None; n_reg],
        child_regs: vec![Vec::new(); n_reg],
        reg_to_func: vec![None; n_reg],
        reverse_calls: vec![Vec::new(); n_fn],
        forward_calls: vec![Vec::new(); n_reg],
        indirect_regs: Vec::new(),
        queue_regs: Vec::new(),
        queue_fns: Vec::new(),
    };
    seed_func_roots(src, &reachable_regs, config, &mut g);
    scan_reachable_regions_for_kinks(src, &reachable_regs, config, &mut g);
    let slice_has_kinks = !g.queue_regs.is_empty() || !g.queue_fns.is_empty();
    if slice_has_kinks {
        let ind = std::mem::take(&mut g.indirect_regs);
        for rid in ind {
            mark_reg_kink(&mut g, rid);
        }
        propagate_kinks(src, &mut g);
    }
    KinkAnalysis {
        region_may_kink: g.reg_kink,
        func_may_kink: g.fn_kink,
        func_in_kink: g.fn_in_kink,
        slice_has_kinks,
    }
}

fn seed_func_roots(
    src: &ZirModule,
    reachable_regs: &[bool],
    config: &JvpConfig,
    g: &mut KinkGraph,
) {
    for (fid, fdef) in src.funcs.iter_enumerated() {
        g.reg_to_func
            .get_mut(fdef.body.index())
            .into_iter()
            .for_each(|slot| *slot = Some(fid));
        if reachable_regs
            .get(fdef.body.index())
            .copied()
            .unwrap_or(false)
            && matches!(
                config.math.lookup_func(fid),
                Some(JvpMathOp::Min | JvpMathOp::Max)
            )
            && let Some(slot) = g.fn_kink.get_mut(fid.index())
            && !*slot
        {
            *slot = true;
            g.queue_fns.push(fid);
        }
    }
}

fn scan_reachable_regions_for_kinks(
    src: &ZirModule,
    reachable_regs: &[bool],
    config: &JvpConfig,
    g: &mut KinkGraph,
) {
    for (rid, reg) in src.regions.iter_enumerated() {
        if !reachable_regs.get(rid.index()).copied().unwrap_or(false) {
            continue;
        }
        for &nid in &reg.nodes {
            let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::Abs) => {
                    let is_cont = src
                        .node_outputs(nid)
                        .and_then(|o| o.first())
                        .and_then(|&v| src.edge_fact(v))
                        .is_some_and(|f| scalar_carrier_of(&f.ty).is_some());
                    if is_cont {
                        mark_reg_kink(g, rid);
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    if matches!(
                        config.math.lookup_func(callee),
                        Some(JvpMathOp::Min | JvpMathOp::Max)
                    ) {
                        mark_reg_kink(g, rid);
                    } else {
                        if let Some(callers) = g.reverse_calls.get_mut(callee.index()) {
                            callers.push(rid);
                        }
                        if let Some(callees) = g.forward_calls.get_mut(rid.index()) {
                            callees.push(callee);
                        }
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => g.indirect_regs.push(rid),
                NodeKind::Gamma { branches } => {
                    for &b in src.gamma_branches(branches).unwrap_or(&[]) {
                        link_child_reg(g, rid, b);
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                    link_child_reg(g, rid, body);
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    link_child_reg(g, rid, body);
                    for arm in src.else_arms(arms).unwrap_or(&[]) {
                        link_child_reg(g, rid, arm.handler);
                    }
                    if let Some(def) = default_arm {
                        link_child_reg(g, rid, def);
                    }
                }
                _ => {}
            }
        }
    }
}

fn propagate_kinks(src: &ZirModule, g: &mut KinkGraph) {
    while !g.queue_regs.is_empty() || !g.queue_fns.is_empty() {
        while let Some(rid) = g.queue_regs.pop() {
            if let Some(Some(parent)) = g.parent_reg.get(rid.index()).copied() {
                mark_reg_kink(g, parent);
            }
            if let Some(Some(fid)) = g.reg_to_func.get(rid.index()).copied()
                && let Some(slot) = g.fn_kink.get_mut(fid.index())
                && !*slot
            {
                *slot = true;
                g.queue_fns.push(fid);
            }
            let children = g.child_regs.get(rid.index()).cloned().unwrap_or_default();
            for ch in children {
                mark_reg_kink(g, ch);
            }
            let callees = g
                .forward_calls
                .get(rid.index())
                .cloned()
                .unwrap_or_default();
            for callee in callees {
                if let Some(slot) = g.fn_in_kink.get_mut(callee.index())
                    && !*slot
                {
                    *slot = true;
                    if let Some(fdef) = src.funcs.get(callee) {
                        mark_reg_kink(g, fdef.body);
                    }
                }
            }
        }
        while let Some(fid) = g.queue_fns.pop() {
            let callers = g
                .reverse_calls
                .get(fid.index())
                .cloned()
                .unwrap_or_default();
            for call_rid in callers {
                mark_reg_kink(g, call_rid);
            }
        }
    }
}

fn mark_reg_kink(g: &mut KinkGraph, rid: RegionId) {
    if let Some(slot) = g.reg_kink.get_mut(rid.index())
        && !*slot
    {
        *slot = true;
        g.queue_regs.push(rid);
    }
}

fn link_child_reg(g: &mut KinkGraph, parent: RegionId, child: RegionId) {
    g.parent_reg
        .get_mut(child.index())
        .into_iter()
        .for_each(|slot| *slot = Some(parent));
    if let Some(children) = g.child_regs.get_mut(parent.index()) {
        children.push(child);
    }
}
