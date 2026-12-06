//! Deterministic DAG-sharing-aware bottom-up extraction refinement
//! (`R7-02a/cost-extract`, `design/05-compilation-and-runtime/03-optimization-and-certs.md §3.2(3)`).
//!
//! Starts from the Knuth–Dijkstra tree-optimal acyclic selection and refines
//! active classes bottom-up to reuse already-materialized shared subexpressions
//! at `0` marginal cost while preserving strict acyclicity, `@cryptosafe`/`Wipe`
//! invariants, and `total_dag_cost <= total_tree_cost`.

#![forbid(unsafe_code)]

use super::super::core::EGraph;
use super::super::node::EClassId;
use super::knuth::{
    ExtractSnapshot, KnuthSolution, build_snapshot, materialize_dag, run_knuth_dijkstra,
};
use super::model::{CostModel, ExtractConfig, ExtractError, ExtractedDag};

/// Bounded step budget for live-selection reachability cycle guards so refinement
/// remains strictly `O(passes * (V + E))` even on deep adversarial DAGs.
const MAX_CYCLE_CHECK_STEPS: usize = 256;

struct CycleGuardState {
    stamp: Vec<u32>,
    cur_stamp: u32,
    dfs_stack: Vec<usize>,
}

/// Extracts a strictly acyclic [`ExtractedDag`] accounting for shared
/// subexpressions at `0` marginal reuse cost, guaranteeing
/// `total_dag_cost <= total_tree_cost`.
pub fn extract_dag_aware<M: CostModel>(
    eg: &EGraph,
    root: EClassId,
    model: &M,
    config: ExtractConfig,
) -> Result<ExtractedDag, ExtractError> {
    let snap = build_snapshot(eg, root, model, config)?;
    let sol = run_knuth_dijkstra(&snap, model);
    if !sol.settled[snap.root_dense] {
        return Err(ExtractError::NoAcyclicRepresentative {
            root: snap.live_classes[snap.root_dense],
        });
    }
    let base_dag = materialize_dag(&snap, &sol.best_node, model, config)?;
    if config.dag_refine_passes == 0 {
        return Ok(base_dag);
    }

    let num_live = snap.live_classes.len();
    let mut selected = sol.best_node.clone();
    let mut guard = CycleGuardState {
        stamp: vec![0u32; num_live],
        cur_stamp: 0,
        dfs_stack: Vec::new(),
    };
    let mut any_swap = false;

    for _ in 0..config.dag_refine_passes {
        if !run_dag_refine_pass(&snap, &sol, &mut selected, &mut guard) {
            break;
        }
        any_swap = true;
    }

    if !any_swap {
        return Ok(base_dag);
    }
    match materialize_dag(&snap, &selected, model, config) {
        Ok(refined) if refined.total_dag_cost <= base_dag.total_dag_cost => Ok(refined),
        _ => Ok(base_dag),
    }
}

fn run_dag_refine_pass(
    snap: &ExtractSnapshot,
    sol: &KnuthSolution,
    selected: &mut [usize],
    guard: &mut CycleGuardState,
) -> bool {
    let (active_order, d_root, mut ref_count) = collect_active_dag(snap, selected);
    let mut pass_swapped = false;
    let mut non_monotone_swapped = false;

    for &c_idx in &active_order {
        let cur_n = selected[c_idx];
        let (start, end) = snap.class_node_ranges[c_idx];
        if end - start <= 1 {
            continue;
        }
        let cur_marginal = marginal_cost_current(snap, cur_n, &ref_count, &sol.best_cost);
        let mut best_alt = cur_n;
        let mut best_marginal = cur_marginal;
        let mut best_strictly_deeper = true;

        for alt_n in start..end {
            if alt_n == cur_n
                || !all_children_settled(snap, alt_n, &sol.settled)
                || snap.node_unique_children[alt_n].contains(&c_idx)
            {
                continue;
            }
            let alt_marginal =
                marginal_cost_candidate(snap, cur_n, alt_n, &ref_count, &sol.best_cost);
            if alt_marginal >= best_marginal {
                continue;
            }
            // If `non_monotone_swapped` is false and every child `ch` is active with
            // `d_root[ch] > d_root[c_idx]`, adding `c_idx -> ch` strictly preserves the
            // topological ordering `d_root`, guaranteeing acyclicity in O(arity) with zero DFS.
            let strictly_deeper = snap.node_unique_children[alt_n]
                .iter()
                .all(|&ch| d_root[ch] != u32::MAX && d_root[ch] > d_root[c_idx]);
            if (non_monotone_swapped || !strictly_deeper)
                && !can_swap_without_cycle(snap, selected, c_idx, alt_n, guard)
            {
                continue;
            }
            best_marginal = alt_marginal;
            best_alt = alt_n;
            best_strictly_deeper = strictly_deeper;
        }

        if best_alt != cur_n {
            apply_swap_ref_counts(snap, cur_n, best_alt, &mut ref_count);
            selected[c_idx] = best_alt;
            pass_swapped = true;
            if !best_strictly_deeper {
                non_monotone_swapped = true;
            }
        }
    }
    pass_swapped
}

fn collect_active_dag(
    snap: &ExtractSnapshot,
    selected: &[usize],
) -> (Vec<usize>, Vec<u32>, Vec<u32>) {
    let num_live = snap.live_classes.len();
    let mut visited = vec![false; num_live];
    let mut done = vec![false; num_live];
    let mut ref_count = vec![0u32; num_live];
    let mut order = Vec::new();
    let mut stack: Vec<(usize, bool)> = vec![(snap.root_dense, false)];
    ref_count[snap.root_dense] = 1;

    while let Some((c_idx, ready)) = stack.pop() {
        if done[c_idx] {
            continue;
        }
        let n_idx = selected[c_idx];
        if !ready {
            if visited[c_idx] {
                continue;
            }
            visited[c_idx] = true;
            stack.push((c_idx, true));
            for &ch in snap.node_unique_children[n_idx].iter().rev() {
                ref_count[ch] = ref_count[ch].saturating_add(1);
                if !visited[ch] {
                    stack.push((ch, false));
                }
            }
            continue;
        }
        done[c_idx] = true;
        order.push(c_idx);
    }
    // Longest directed path from root (strictly increasing along every active edge u -> ch).
    let mut d_root = vec![u32::MAX; num_live];
    d_root[snap.root_dense] = 0;
    for &u in order.iter().rev() {
        let next_d = d_root[u].saturating_add(1);
        for &ch in &snap.node_unique_children[selected[u]] {
            if d_root[ch] == u32::MAX || next_d > d_root[ch] {
                d_root[ch] = next_d;
            }
        }
    }
    (order, d_root, ref_count)
}

fn all_children_settled(snap: &ExtractSnapshot, n_idx: usize, settled: &[bool]) -> bool {
    snap.node_unique_children[n_idx]
        .iter()
        .all(|&ch| settled[ch])
}

fn marginal_cost_current(
    snap: &ExtractSnapshot,
    cur_n: usize,
    ref_count: &[u32],
    best_cost: &[u64],
) -> u64 {
    let mut cost = snap.node_op_cost[cur_n];
    for &ch in &snap.node_unique_children[cur_n] {
        if ref_count[ch] == 1 {
            cost = cost.saturating_add(best_cost[ch]);
        }
    }
    cost
}

fn marginal_cost_candidate(
    snap: &ExtractSnapshot,
    cur_n: usize,
    alt_n: usize,
    ref_count: &[u32],
    best_cost: &[u64],
) -> u64 {
    let cur_children = &snap.node_unique_children[cur_n];
    let mut cost = snap.node_op_cost[alt_n];
    for &ch in &snap.node_unique_children[alt_n] {
        let external_refs = if cur_children.binary_search(&ch).is_ok() {
            ref_count[ch].saturating_sub(1)
        } else {
            ref_count[ch]
        };
        if external_refs == 0 {
            cost = cost.saturating_add(best_cost[ch]);
        }
    }
    cost
}

fn apply_swap_ref_counts(
    snap: &ExtractSnapshot,
    old_n: usize,
    new_n: usize,
    ref_count: &mut [u32],
) {
    for &ch in &snap.node_unique_children[old_n] {
        ref_count[ch] = ref_count[ch].saturating_sub(1);
    }
    for &ch in &snap.node_unique_children[new_n] {
        ref_count[ch] = ref_count[ch].saturating_add(1);
    }
}

fn can_swap_without_cycle(
    snap: &ExtractSnapshot,
    selected: &[usize],
    target_class: usize,
    alt_n: usize,
    guard: &mut CycleGuardState,
) -> bool {
    guard.cur_stamp = guard.cur_stamp.wrapping_add(1);
    if guard.cur_stamp == 0 {
        guard.stamp.fill(0);
        guard.cur_stamp = 1;
    }
    let mark = guard.cur_stamp;
    guard.dfs_stack.clear();
    for &ch in &snap.node_unique_children[alt_n] {
        guard.stamp[ch] = mark;
        guard.dfs_stack.push(ch);
    }
    let mut steps = 0usize;
    while let Some(u) = guard.dfs_stack.pop() {
        steps += 1;
        if steps > MAX_CYCLE_CHECK_STEPS {
            return false;
        }
        let n_idx = selected[u];
        for &ch in &snap.node_unique_children[n_idx] {
            if ch == target_class {
                return false;
            }
            if guard.stamp[ch] != mark {
                guard.stamp[ch] = mark;
                guard.dfs_stack.push(ch);
            }
        }
    }
    true
}
