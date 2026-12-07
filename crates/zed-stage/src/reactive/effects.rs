//! Strictly iterative `O(V + E)` interprocedural impurity propagation over
//! canonical RVSDG [`ZirModule`] call graphs (`design/05-07` Axis 4).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_ds::Id;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, Purity, ZirModule, ZirType};

use super::seed::collect_child_regions;

/// Returns `true` iff any input or output edge of `nid` carries a `ZirType::State(_)` token.
pub(super) fn node_touches_state(module: &ZirModule, nid: NodeId) -> bool {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    ins.iter().chain(outs.iter()).any(|&vid| {
        module
            .edge_fact(vid)
            .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
    })
}

/// Returns `true` iff any output edge of `nid` carries a non-`Pure` effect fact.
pub(super) fn node_has_impure_output(module: &ZirModule, nid: NodeId) -> bool {
    module.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity != Purity::Pure)
    })
}

/// Computes transitive function impurity in iterative `O(V + E)` time via reverse BFS.
pub(super) fn compute_func_impurity(module: &ZirModule) -> Vec<bool> {
    let f_len = module.funcs.len();
    let region_owner = map_regions_to_funcs(module);
    let mut func_impure = vec![false; f_len];
    let mut callers_of: Vec<Vec<FuncId>> = vec![Vec::new(); f_len];

    for (nid, node) in module.nodes.iter_enumerated() {
        let Some(owner) = region_owner.get(node.region.index()).copied().flatten() else {
            continue;
        };
        let directly_impure = matches!(
            node.kind,
            NodeKind::PortCall { .. }
                | NodeKind::Apply {
                    target: ApplyTarget::Indirect
                }
        ) || node_has_impure_output(module, nid)
            || node_touches_state(module, nid);
        if directly_impure {
            func_impure[owner.index()] = true;
        }
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = node.kind
            && callee.index() < f_len
        {
            callers_of[callee.index()].push(owner);
        }
    }

    let mut queue = VecDeque::new();
    for (idx, &imp) in func_impure.iter().enumerate() {
        if imp {
            queue.push_back(FuncId(idx as u32));
        }
    }
    while let Some(callee) = queue.pop_front() {
        for &caller in &callers_of[callee.index()] {
            if !func_impure[caller.index()] {
                func_impure[caller.index()] = true;
                queue.push_back(caller);
            }
        }
    }
    func_impure
}

fn map_regions_to_funcs(module: &ZirModule) -> Vec<Option<FuncId>> {
    let mut owner = vec![None; module.regions.len()];
    let mut stack = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push((func.body, fid));
    }
    while let Some((rid, fid)) = stack.pop() {
        if owner.get(rid.index()).is_none_or(Option::is_some) {
            continue;
        }
        owner[rid.index()] = Some(fid);
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                for crid in collect_child_regions(module, node.kind) {
                    stack.push((crid, fid));
                }
            }
        }
    }
    owner
}
