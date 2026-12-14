//! Linear `O(V + E)` SCC fact propagation (including `@sanitizer` taint
//! boundaries) and combined Wait-SCC / guard-readiness analysis
//! (`design/05-02 §2.10(5)`).

#![forbid(unsafe_code)]

use zed_check::effects::FactSummary;
use zed_ds::{DiGraphBuilder, NodeId};
use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::fact_wave::FactWaveError;
use crate::fact_wave::dag_wave::solve_dirty_subgraph_sccs;
use crate::spec_dedup::CanonicalSpecId;
use crate::{StageError, StageLimits};

/// Solves a single call-graph SCC in strictly `O(V_scc + E_scc)` time.
///
/// - When no member clears taints, every vertex in the SCC receives the single
///   lattice union of all local and external-callee summaries.
/// - When one or more members are `@sanitizer` (`clears_taints[u] == true`),
///   non-taint summaries (`effects`, `reads_order_dependent_external`,
///   `writes_non_keypath_external`, `capability_grants`, `facets`) are still
///   identical across the entire SCC (`O(V_scc)`), while `taints` are solved in
///   one `O(V_scc + E_scc)` Tarjan/topo pass over the non-sanitizer subgraph
///   (sanitizer vertices always output empty taints).
pub(crate) fn solve_scc_facts_linear(
    locals: &[FactSummary],
    clears_taints: &[bool],
    intra_callees: &[Vec<usize>],
    external_joined: &[FactSummary],
) -> Vec<FactSummary> {
    let k = locals.len();
    if k == 0 {
        return Vec::new();
    }
    let mut shared = FactSummary::empty();
    for u in 0..k {
        shared.join_in_place(&locals[u]);
        shared.join_in_place(&external_joined[u]);
    }
    if !clears_taints.iter().any(|&c| c) {
        return vec![shared; k];
    }
    shared.taints.clear();
    let taints = solve_non_sanitizer_taints(locals, clears_taints, intra_callees, external_joined);
    let mut out = Vec::with_capacity(k);
    for ts in taints {
        let mut f = shared.clone();
        f.taints = ts;
        out.push(f);
    }
    out
}

fn solve_non_sanitizer_taints(
    locals: &[FactSummary],
    clears_taints: &[bool],
    intra_callees: &[Vec<usize>],
    external_joined: &[FactSummary],
) -> Vec<Vec<SymId>> {
    let k = locals.len();
    let mut gb = DiGraphBuilder::with_nodes(k);
    for u in 0..k {
        if clears_taints[u] {
            continue;
        }
        for &v in &intra_callees[u] {
            if !clears_taints[v] {
                // Callee `v` must be settled before caller `u`.
                gb.add_edge(NodeId(v as u32), NodeId(u as u32));
            }
        }
    }
    let (sub_comps, _, _) = solve_dirty_subgraph_sccs(&gb.build());
    let mut sub_of = vec![0usize; k];
    for (si, comp) in sub_comps.iter().enumerate() {
        for &u in comp {
            sub_of[u] = si;
        }
    }
    let mut taints: Vec<Vec<SymId>> = vec![Vec::new(); k];
    for (si, comp) in sub_comps.iter().enumerate() {
        if comp.len() == 1 && clears_taints[comp[0]] {
            continue;
        }
        let mut acc: Vec<SymId> = Vec::new();
        for &u in comp {
            if clears_taints[u] {
                continue;
            }
            acc.extend_from_slice(&locals[u].taints);
            acc.extend_from_slice(&external_joined[u].taints);
            for &v in &intra_callees[u] {
                if !clears_taints[v] && sub_of[v] != si {
                    acc.extend_from_slice(&taints[v]);
                }
            }
        }
        acc.sort_unstable();
        acc.dedup();
        for &u in comp {
            if !clears_taints[u] {
                taints[u] = acc.clone();
            }
        }
    }
    taints
}

/// Result of combined call + pending-guard Wait-SCC and upstream readiness analysis.
pub(crate) struct PendingGuardAnalysis {
    /// Combined adjacency `u -> v` where `u` depends on `v` via live call or pending guard.
    pub(crate) dep_adj: Vec<Vec<usize>>,
    /// Tarjan component id for each specialization in `dep_adj`.
    pub(crate) scc_of: Vec<usize>,
    /// `true` iff `u` owns a pending guard or transitively depends on a node that does.
    pub(crate) has_pending_in_cone: Vec<bool>,
}

/// Builds `dep = callees U {(owner, subject) | pending}` and computes Wait-SCC
/// membership and upstream pending-guard reachability in `O(V + E + G)`.
pub(crate) fn analyze_pending_guards(
    n: usize,
    callees: &[Vec<usize>],
    pending_edges: &[(usize, usize)],
) -> PendingGuardAnalysis {
    let mut dep_adj = callees.to_vec();
    let mut owns_pending = vec![false; n];
    for &(owner, subject) in pending_edges {
        owns_pending[owner] = true;
        dep_adj[owner].push(subject);
    }
    let mut rev_gb = DiGraphBuilder::with_nodes(n);
    for (u, adj) in dep_adj.iter_mut().enumerate() {
        adj.sort_unstable();
        adj.dedup();
        for &v in adj.iter() {
            // Dependency `v` must settle before dependent `u`.
            rev_gb.add_edge(NodeId(v as u32), NodeId(u as u32));
        }
    }
    let (ordered_comps, _, _) = solve_dirty_subgraph_sccs(&rev_gb.build());
    let mut scc_of = vec![0usize; n];
    for (ci, comp) in ordered_comps.iter().enumerate() {
        for &u in comp {
            scc_of[u] = ci;
        }
    }
    let mut has_pending_in_cone = vec![false; n];
    for (ci, comp) in ordered_comps.iter().enumerate() {
        let pending = comp.iter().any(|&u| {
            owns_pending[u]
                || dep_adj[u]
                    .iter()
                    .any(|&v| scc_of[v] != ci && has_pending_in_cone[v])
        });
        for &u in comp {
            has_pending_in_cone[u] = pending;
        }
    }
    PendingGuardAnalysis {
        dep_adj,
        scc_of,
        has_pending_in_cone,
    }
}

/// Rebuilds canonical callee/caller adjacency maps from `live_edges` and returns
/// every caller whose sorted callee slice changed relative to the previous graph.
pub(crate) fn rebuild_edge_maps(
    callees: &mut FastHashMap<CanonicalSpecId, Vec<CanonicalSpecId>>,
    callers: &mut FastHashMap<CanonicalSpecId, Vec<CanonicalSpecId>>,
    live_edges: &[(CanonicalSpecId, CanonicalSpecId)],
) -> Vec<CanonicalSpecId> {
    let prev_callees = std::mem::take(callees);
    callers.clear();
    for &(caller, callee) in live_edges {
        callees.entry(caller).or_default().push(callee);
        callers.entry(callee).or_default().push(caller);
    }
    for adj in callees.values_mut() {
        adj.sort_unstable();
        adj.dedup();
    }
    for adj in callers.values_mut() {
        adj.sort_unstable();
        adj.dedup();
    }
    let mut changed = Vec::new();
    for (&caller, old_adj) in &prev_callees {
        if callees.get(&caller).map(Vec::as_slice) != Some(old_adj.as_slice()) {
            changed.push(caller);
        }
    }
    for &caller in callees.keys() {
        if !prev_callees.contains_key(&caller) {
            changed.push(caller);
        }
    }
    changed.sort_unstable();
    changed
}

/// Charges `steps` against `limits.work_limit`, returning `WorkLimitExceeded` on overflow.
pub(crate) fn tick_work(
    work: &mut u64,
    steps: u64,
    limits: StageLimits,
) -> Result<(), FactWaveError> {
    *work = work.saturating_add(steps);
    if *work > limits.work_limit {
        return Err(StageError::WorkLimitExceeded {
            limit: limits.work_limit,
        }
        .into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::solve_scc_facts_linear;
    use zed_check::effects::FactSummary;
    use zed_intern::SymId;

    #[test]
    fn solve_scc_facts_linear_handles_empty_and_mixed_sanitizer_scc() {
        assert!(solve_scc_facts_linear(&[], &[], &[], &[]).is_empty());
        let mut f0 = FactSummary::empty();
        f0.taints.push(SymId(1));
        let mut f1 = FactSummary::empty();
        f1.taints.push(SymId(2));
        let mut f2 = FactSummary::empty();
        f2.taints.push(SymId(3));
        let mut ext1 = FactSummary::empty();
        ext1.taints.push(SymId(4));
        let locals = vec![f0, f1, f2];
        let clears = vec![true, false, false];
        // 0 (sanitizer) -> 1 -> 2 -> 0; plus 1 -> 2 non-sanitizer edge
        let intra = vec![vec![1], vec![2], vec![0]];
        let exts = vec![FactSummary::empty(), ext1, FactSummary::empty()];
        let out = solve_scc_facts_linear(&locals, &clears, &intra, &exts);
        assert_eq!(out.len(), 3);
        assert!(out[0].taints.is_empty());
        assert_eq!(out[1].taints, vec![SymId(2), SymId(3), SymId(4)]);
        assert_eq!(out[2].taints, vec![SymId(3)]);
    }
}
