//! Small-`Theta` callee eligibility, `Theta` region cloning, and `O(V + E)`
//! bottom-up call-DAG ordering helpers for [`crate::inline_small`] (`Wave P3`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ValueId, ZirModule};

use crate::inline_small::{CalleeEligibility, InlineSmallConfig};
use crate::inline_small_clone::{clone_sub_region_pub, push_child_regions};

#[derive(Default)]
struct CalleeCounts {
    nodes: usize,
    gammas: usize,
    thetas: usize,
    has_direct_calls: bool,
}

fn scan_callee_node(
    module: &ZirModule,
    kind: NodeKind,
    theta_depth: usize,
    counts: &mut CalleeCounts,
    work: &mut Vec<(RegionId, usize)>,
) -> bool {
    counts.nodes += 1;
    match kind {
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Apply {
            target: ApplyTarget::Direct(_),
        } => {
            counts.has_direct_calls = true;
            true
        }
        NodeKind::Gamma { .. } => {
            counts.gammas += 1;
            let mut kids = Vec::new();
            push_child_regions(module, kind, &mut kids);
            for k in kids {
                work.push((k, theta_depth));
            }
            true
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            counts.gammas += 1;
            let mut kids = Vec::new();
            crate::inline_small_else::push_else_handle_regions(
                module,
                body,
                arms,
                default_arm,
                &mut kids,
            );
            for k in kids {
                work.push((k, theta_depth));
            }
            true
        }
        NodeKind::Theta { body } => {
            if theta_depth >= 1 {
                return false;
            }
            counts.thetas += 1;
            work.push((body, theta_depth + 1));
            true
        }
        NodeKind::Lambda { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Return => false,
    }
}

/// Classifies `fid` for small pure helper inlining, permitting at most
/// `cfg.max_theta_nodes` non-nested (`theta_depth <= 1`) `Theta` loops alongside
/// `Gamma`/`ElseHandle` control flow within `cfg.max_callee_nodes`.
pub(crate) fn classify_callee_theta_aware(
    module: &ZirModule,
    fid: FuncId,
    is_recursive: bool,
    is_special: bool,
    cfg: &InlineSmallConfig,
) -> CalleeEligibility {
    if is_recursive {
        return CalleeEligibility::Recursive;
    }
    if is_special {
        return CalleeEligibility::ImpureOrSpecial;
    }
    let Some(fdef) = module.funcs.get(fid) else {
        return CalleeEligibility::ImpureOrSpecial;
    };
    let mut work: Vec<(RegionId, usize)> = vec![(fdef.body, 0)];
    let mut counts = CalleeCounts::default();

    while let Some((rid, theta_depth)) = work.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid)
                    && !scan_callee_node(module, node.kind, theta_depth, &mut counts, &mut work)
                {
                    return CalleeEligibility::ImpureOrSpecial;
                }
            }
        }
    }
    if counts.thetas > cfg.max_theta_nodes {
        return if cfg.max_theta_nodes == 0 {
            CalleeEligibility::ImpureOrSpecial
        } else {
            CalleeEligibility::TooLarge
        };
    }
    if counts.nodes > cfg.max_callee_nodes || counts.gammas > cfg.max_gamma_nodes {
        return CalleeEligibility::TooLarge;
    }
    CalleeEligibility::Eligible(counts.nodes, counts.has_direct_calls)
}

/// Deep-clones a `NodeKind::Theta { body }` into a fresh `RegionKind::ThetaBody`
/// region with fresh `RegionParam` values and remapped internal edges.
pub(crate) fn clone_theta_node(
    module: &mut ZirModule,
    body: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<NodeKind> {
    let new_body = clone_sub_region_pub(module, body, outer_map)?;
    Some(NodeKind::Theta { body: new_body })
}

/// Returns a deterministic `O(V + E)` bottom-up topological ordering over the
/// direct-call graph `adj` (callees before callers on acyclic paths).
pub(crate) fn compute_bottom_up_order(adj: &[Vec<usize>]) -> Vec<usize> {
    let n = adj.len();
    let mut state = vec![0u8; n];
    let mut order = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..n {
        if state[start] != 0 {
            continue;
        }
        state[start] = 1;
        stack.push((start, 0));
        while let Some((u, ei)) = stack.last_mut() {
            let u = *u;
            if *ei < adj[u].len() {
                let v = adj[u][*ei];
                *ei += 1;
                if v < n && state[v] == 0 {
                    state[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                stack.pop();
                state[u] = 2;
                order.push(u);
            }
        }
    }
    order
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn theta_helpers_handle_oob_func_and_region_cleanly() {
        let mut m = ZirModule::new();
        let cfg = InlineSmallConfig::default();
        assert_eq!(
            classify_callee_theta_aware(&m, FuncId(99), false, false, &cfg),
            CalleeEligibility::ImpureOrSpecial
        );
        let vm = FastHashMap::default();
        assert!(clone_theta_node(&mut m, RegionId(99), &vm).is_none());
    }
}
