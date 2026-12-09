//! Topological DAG coarsening, bitset transitive reduction, and communication-aware
//! HEFT list scheduling for a bounded number of chunks.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

use zed_zir::{
    DagChunkEdge, ForkMode, MAX_TRANSITIVE_REDUCE_CHUNKS, WorkQuantum,
    validate_dag_acyclic_and_transitive_reduced,
};

use super::ForkPlanError;
use super::quantum::MIN_TAU_FORK_US;

/// One fine-grained task node fed into [`coarsen_and_schedule_dag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagTaskNode {
    /// Stable user/IR task identifier.
    pub id: u32,
    /// Post-fusion/post-vectorization work quantum of this task.
    pub quantum: WorkQuantum,
    /// Communication/synchronization cost paid if scheduled on a different worker (`us`).
    pub comm_cost_us: u32,
}

/// Fine-grained task DAG input to [`coarsen_and_schedule_dag`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DagTaskGraph {
    /// Fine-grained task nodes (`0..tasks.len()`).
    pub tasks: Vec<DagTaskNode>,
    /// Directed dependency edges `(producer_idx, consumer_idx)`.
    pub edges: Vec<(usize, usize)>,
}

/// One coarsened chunk produced by [`coarsen_and_schedule_dag`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoarsenedChunk {
    /// Original fine-grained task indices (`0..tasks.len()`) packed in topological order.
    pub task_indices: Vec<usize>,
    /// Aggregated work quantum of this chunk.
    pub quantum: WorkQuantum,
    /// Deterministic HEFT upward critical-path rank (`us`).
    pub heft_rank: u64,
    /// Deterministic LPT work rank (`us`).
    pub lpt_rank: u64,
    /// Assigned HEFT virtual worker lane (`0..worker_count`).
    pub heft_lane: u32,
    /// Estimated earliest finish time under HEFT (`us`).
    pub est_finish_us: u64,
}

/// Complete coarsened & transitive-reduced DAG schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoarsenedDagSchedule {
    /// Coarsened chunks (`len <= max_dag_chunks <= 256`).
    pub chunks: Vec<CoarsenedChunk>,
    /// Minimal transitive-reduced partial-order edges between chunks.
    pub edges: Vec<DagChunkEdge>,
    /// Mapping `original_task_idx -> coarsened_chunk_idx`.
    pub task_to_chunk: Vec<usize>,
    /// Recommended execution mode (`Always`, `Guarded`, or `Inline`).
    pub fork_mode: ForkMode,
    /// Total work across all chunks (`us`).
    pub total_work_us: u64,
    /// Critical-path span (`max heft_rank`, `us`).
    pub critical_path_us: u64,
}

/// Packs small tasks in topological order, prioritizing long remaining paths.
/// Computes the transitive reduction for execution and schedules the original
/// quotient dependencies, charging transfers between distinct lanes. At most
/// one virtual worker per chunk (and at most 256 chunks) is needed.
pub fn coarsen_and_schedule_dag(
    graph: &DagTaskGraph,
    tau_fork_us: u32,
    worker_count: u32,
    max_dag_chunks: usize,
) -> Result<CoarsenedDagSchedule, ForkPlanError> {
    let n = graph.tasks.len();
    if n == 0 {
        return Err(ForkPlanError::InvalidDagInput("empty DAG task graph"));
    }
    let max_chunks = max_dag_chunks.clamp(1, MAX_TRANSITIVE_REDUCE_CHUNKS);
    let thresh = tau_fork_us.max(MIN_TAU_FORK_US);

    let (adj, preds, mut topo) = build_and_topo_sort(n, &graph.edges)?;
    let b_level = compute_upward_levels(&graph.tasks, &adj, &topo);

    // A predecessor has at least its successor's rank. Stable ties retain
    // the original topological order even for zero-cost edges and tasks.
    topo.sort_by_key(|&u| Reverse(b_level[u]));
    let (mut task_to_chunk, mut chunk_tasks, mut chunk_quanta) =
        coarsen_chains_and_levels(&graph.tasks, &adj, &preds, &topo, thresh);

    if chunk_tasks.len() > max_chunks {
        compress_chunks_to_cap(
            &graph.tasks,
            &mut task_to_chunk,
            &mut chunk_tasks,
            &mut chunk_quanta,
            &topo,
            max_chunks,
        );
    }

    let c_count = chunk_tasks.len();
    // Phase 2: Minimal transitive-reduced quotient DAG (`O(C + E)` via `[u64; 4]` bitsets).
    let (c_adj, reduced_edges) = build_reduced_chunk_dag(c_count, graph, &task_to_chunk)?;
    debug_assert!(validate_dag_acyclic_and_transitive_reduced(0, c_count, &reduced_edges).is_ok());

    // Phase 3: Deterministic HEFT upward ranks, LPT ranks, and virtual lane assignment.
    let (heft_rank, lpt_rank, heft_lane, est_finish) = compute_heft_lpt_schedule(
        &chunk_quanta,
        &c_adj,
        (worker_count as usize).clamp(1, c_count),
    );

    let mut total_work_us = 0u64;
    let mut critical_path_us = 0u64;
    let mut chunks = Vec::with_capacity(c_count);
    for i in 0..c_count {
        total_work_us = total_work_us.saturating_add(u64::from(chunk_quanta[i].work_ub_us));
        critical_path_us = critical_path_us.max(heft_rank[i]);
        chunks.push(CoarsenedChunk {
            task_indices: std::mem::take(&mut chunk_tasks[i]),
            quantum: chunk_quanta[i],
            heft_rank: heft_rank[i],
            lpt_rank: lpt_rank[i],
            heft_lane: heft_lane[i],
            est_finish_us: est_finish[i],
        });
    }
    let fork_mode = choose_dag_fork_mode(&chunks, total_work_us, critical_path_us, thresh);
    Ok(CoarsenedDagSchedule {
        chunks,
        edges: reduced_edges,
        task_to_chunk,
        fork_mode,
        total_work_us,
        critical_path_us,
    })
}

type TopoAdj = (Vec<Vec<usize>>, Vec<Vec<usize>>, Vec<usize>);

fn build_and_topo_sort(n: usize, edges: &[(usize, usize)]) -> Result<TopoAdj, ForkPlanError> {
    let mut adj = vec![Vec::new(); n];
    let mut preds = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    for &(u, v) in edges {
        if u >= n || v >= n || u == v {
            return Err(ForkPlanError::InvalidDagInput(
                "edge endpoint out of bounds or self-loop",
            ));
        }
        adj[u].push(v);
        preds[v].push(u);
        indeg[v] += 1;
    }
    let mut heap: BinaryHeap<Reverse<usize>> =
        (0..n).filter(|&i| indeg[i] == 0).map(Reverse).collect();
    let mut topo = Vec::with_capacity(n);
    while let Some(Reverse(u)) = heap.pop() {
        topo.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                heap.push(Reverse(v));
            }
        }
    }
    if topo.len() != n {
        return Err(ForkPlanError::InvalidDagInput("cycle detected in task DAG"));
    }
    Ok((adj, preds, topo))
}

fn compute_upward_levels(tasks: &[DagTaskNode], adj: &[Vec<usize>], topo: &[usize]) -> Vec<u64> {
    let mut b_level = vec![0u64; tasks.len()];
    for &u in topo.iter().rev() {
        let mut max_succ = 0u64;
        for &v in &adj[u] {
            let cand = u64::from(tasks[u].comm_cost_us).saturating_add(b_level[v]);
            max_succ = max_succ.max(cand);
        }
        b_level[u] = u64::from(tasks[u].quantum.work_ub_us).saturating_add(max_succ);
    }
    b_level
}

/// Coarsens sub-quantum sequential chains (`outdeg(u)==1 && indeg(v)==1`) and
/// adjacent topological-level leaves into chunks of work `>= thresh`, strictly
/// preserving acyclicity because every merged group is a contiguous interval
/// in topological order or a single-entry/single-exit chain!
fn coarsen_chains_and_levels(
    tasks: &[DagTaskNode],
    adj: &[Vec<usize>],
    preds: &[Vec<usize>],
    topo: &[usize],
    thresh: u32,
) -> (Vec<usize>, Vec<Vec<usize>>, Vec<WorkQuantum>) {
    let n = tasks.len();
    let mut task_to_chunk = vec![usize::MAX; n];
    let mut chunk_tasks: Vec<Vec<usize>> = Vec::new();
    let mut chunk_quanta: Vec<WorkQuantum> = Vec::new();
    // Compute topological layer `depth[v] = max_{u in preds[v]} (depth[u] + 1)`
    // so horizontal sibling merges inside the SAME depth layer NEVER introduce cycles!
    let mut depth = vec![0u32; n];
    for &u in topo {
        let d = depth[u] + 1;
        for &v in &adj[u] {
            depth[v] = depth[v].max(d);
        }
    }
    let mut open_layer_chunk: Vec<Option<usize>> = Vec::new();
    let mut chunk_is_horiz: Vec<bool> = Vec::new();

    for &u in topo {
        let q = tasks[u].quantum;
        // 1. Vertical merge along strict 1-to-1 single-entry/single-exit chains below quantum.
        if preds[u].len() == 1 {
            let p = preds[u][0];
            let pc = task_to_chunk[p];
            if adj[p].len() == 1
                && pc != usize::MAX
                && !chunk_is_horiz[pc]
                && chunk_quanta[pc].work_ub_us < thresh
            {
                task_to_chunk[u] = pc;
                chunk_tasks[pc].push(u);
                chunk_quanta[pc] = chunk_quanta[pc].saturating_add(q);
                // Close layer slot if `p` was previously open for horizontal merging.
                let pd = depth[p] as usize;
                if open_layer_chunk.get(pd).copied().flatten() == Some(pc) {
                    open_layer_chunk[pd] = None;
                }
                continue;
            }
        }
        // 2. Horizontal merge of sub-quantum independent siblings at the SAME topological layer.
        let d = depth[u] as usize;
        if d >= open_layer_chunk.len() {
            open_layer_chunk.resize(d + 1, None);
        }
        let allow_horiz = q.work_ub_us < thresh && !q.super_constant;
        if allow_horiz
            && let Some(cid) = open_layer_chunk[d]
            && chunk_quanta[cid].work_ub_us < thresh
        {
            task_to_chunk[u] = cid;
            chunk_tasks[cid].push(u);
            chunk_quanta[cid] = chunk_quanta[cid].saturating_add(q);
            chunk_is_horiz[cid] = true;
            if chunk_quanta[cid].work_ub_us >= thresh {
                open_layer_chunk[d] = None;
            }
            continue;
        }
        let cid = chunk_tasks.len();
        task_to_chunk[u] = cid;
        chunk_tasks.push(vec![u]);
        chunk_quanta.push(q);
        chunk_is_horiz.push(false);
        if allow_horiz {
            open_layer_chunk[d] = Some(cid);
        }
    }
    (task_to_chunk, chunk_tasks, chunk_quanta)
}

/// Deterministically compresses `> max_chunks` chunks into `<= max_chunks`
/// contiguous topological buckets in `O(V)` time, guaranteeing strict acyclicity.
fn compress_chunks_to_cap(
    tasks: &[DagTaskNode],
    task_to_chunk: &mut [usize],
    chunk_tasks: &mut Vec<Vec<usize>>,
    chunk_quanta: &mut Vec<WorkQuantum>,
    topo: &[usize],
    max_chunks: usize,
) {
    let total_tasks = topo.len();
    let bucket_size = total_tasks.div_ceil(max_chunks).max(1);
    let mut new_tasks: Vec<Vec<usize>> = Vec::with_capacity(max_chunks);
    let mut new_quanta: Vec<WorkQuantum> = Vec::with_capacity(max_chunks);
    for (pos, &t) in topo.iter().enumerate() {
        let b = (pos / bucket_size).min(max_chunks - 1);
        while new_tasks.len() <= b {
            new_tasks.push(Vec::new());
            new_quanta.push(WorkQuantum::ZERO);
        }
        task_to_chunk[t] = b;
        new_tasks[b].push(t);
        new_quanta[b] = new_quanta[b].saturating_add(tasks[t].quantum);
    }
    *chunk_tasks = new_tasks;
    *chunk_quanta = new_quanta;
}

/// Maximum transfer latency per direct quotient edge.
type Transfers = Vec<BTreeMap<usize, u32>>;

/// Removes transitive precedence constraints while retaining all data transfers.
fn build_reduced_chunk_dag(
    c_count: usize,
    graph: &DagTaskGraph,
    task_to_chunk: &[usize],
) -> Result<(Transfers, Vec<DagChunkEdge>), ForkPlanError> {
    let mut transfers: Transfers = vec![BTreeMap::new(); c_count];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); c_count];
    let mut indeg = vec![0usize; c_count];

    for &(u, v) in &graph.edges {
        let cu = task_to_chunk[u];
        let cv = task_to_chunk[v];
        if cu == cv {
            continue;
        }
        let cost = graph.tasks[u].comm_cost_us;
        let entry = transfers[cu].entry(cv);
        if let std::collections::btree_map::Entry::Occupied(mut prior) = entry {
            *prior.get_mut() = cost.max(*prior.get());
        } else {
            entry.or_insert(cost);
            preds[cv].push(cu);
            indeg[cv] += 1;
        }
    }
    for list in &mut preds {
        list.sort_unstable();
    }
    // Kahn topological order of coarsened chunks.
    let mut heap: BinaryHeap<Reverse<usize>> = (0..c_count)
        .filter(|&i| indeg[i] == 0)
        .map(Reverse)
        .collect();
    let mut topo = Vec::with_capacity(c_count);
    while let Some(Reverse(u)) = heap.pop() {
        topo.push(u);
        for &v in transfers[u].keys() {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                heap.push(Reverse(v));
            }
        }
    }
    if topo.len() != c_count {
        return Err(ForkPlanError::InvalidDagInput(
            "coarsened chunk graph contains a cycle",
        ));
    }

    let mut reach = vec![[0u64; 4]; c_count];
    let mut indir = vec![[0u64; 4]; c_count];
    let mut reduced_edges = Vec::new();
    for &v in &topo {
        for &u in &preds[v] {
            let ru = reach[u];
            bitset_or(&mut indir[v], &ru);
            reach[v][u >> 6] |= 1u64 << (u & 63);
            bitset_or(&mut reach[v], &ru);
        }
        for &u in &preds[v] {
            if (indir[v][u >> 6] & (1u64 << (u & 63))) == 0 {
                reduced_edges.push(DagChunkEdge {
                    from_chunk: u as u32,
                    to_chunk: v as u32,
                });
            }
        }
    }
    reduced_edges.sort_unstable_by_key(|e| (e.from_chunk, e.to_chunk));
    Ok((transfers, reduced_edges))
}

type HeftResult = (Vec<u64>, Vec<u64>, Vec<u32>, Vec<u64>);

fn compute_heft_lpt_schedule(
    quanta: &[WorkQuantum],
    transfers: &Transfers,
    workers: usize,
) -> HeftResult {
    let c_count = quanta.len();
    let mut indeg = vec![0usize; c_count];
    let mut preds = vec![Vec::new(); c_count];
    for (u, outgoing) in transfers.iter().enumerate() {
        for (&v, &cost) in outgoing {
            preds[v].push((u, u64::from(cost)));
            indeg[v] += 1;
        }
    }
    let mut queue: Vec<usize> = (0..c_count).filter(|&i| indeg[i] == 0).collect();
    let mut topo = Vec::with_capacity(c_count);
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        topo.push(u);
        for &v in transfers[u].keys() {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push(v);
            }
        }
    }
    let mut heft_rank = vec![0u64; c_count];
    let mut lpt_rank = vec![0u64; c_count];
    for &u in topo.iter().rev() {
        let w = u64::from(quanta[u].work_ub_us.max(1));
        lpt_rank[u] = w;
        let max_succ = transfers[u]
            .iter()
            .map(|(&v, &cost)| heft_rank[v] + u64::from(cost))
            .max()
            .unwrap_or(0);
        heft_rank[u] = w.saturating_add(max_succ);
    }
    // Deterministic HEFT list scheduling in descending `(heft_rank, lpt_rank, Reverse(chunk_id))`.
    let mut order: Vec<usize> = (0..c_count).collect();
    order.sort_unstable_by(|&a, &b| {
        heft_rank[b]
            .cmp(&heft_rank[a])
            .then_with(|| lpt_rank[b].cmp(&lpt_rank[a]))
            .then_with(|| a.cmp(&b))
    });
    let mut lane_avail = vec![0u64; workers];
    let mut heft_lane = vec![0u32; c_count];
    let mut est_finish = vec![0u64; c_count];
    for u in order {
        let w = u64::from(quanta[u].work_ub_us.max(1));
        let mut best_lane = 0usize;
        let mut best_eft = u64::MAX;
        for (lane, &avail) in lane_avail.iter().enumerate() {
            let ready_t = preds[u]
                .iter()
                .map(|&(p, cost)| {
                    est_finish[p]
                        + if heft_lane[p] as usize == lane {
                            0
                        } else {
                            cost
                        }
                })
                .max()
                .unwrap_or(0);
            let eft = avail.max(ready_t).saturating_add(w);
            if eft < best_eft {
                best_eft = eft;
                best_lane = lane;
            }
        }
        lane_avail[best_lane] = best_eft;
        heft_lane[u] = best_lane as u32;
        est_finish[u] = best_eft;
    }
    (heft_rank, lpt_rank, heft_lane, est_finish)
}

fn choose_dag_fork_mode(
    chunks: &[CoarsenedChunk],
    total_work_us: u64,
    critical_path_us: u64,
    thresh: u32,
) -> ForkMode {
    if chunks.len() < 2 || total_work_us <= critical_path_us {
        return ForkMode::Inline;
    }
    let off_critical_work = total_work_us.saturating_sub(critical_path_us);
    if off_critical_work < u64::from(thresh) {
        return ForkMode::Inline;
    }
    let always_heavy = chunks
        .iter()
        .filter(|c| c.quantum.work_lb_us >= thresh)
        .count();
    if always_heavy >= 2 {
        ForkMode::Always
    } else {
        ForkMode::Guarded
    }
}

#[inline]
fn bitset_or(dst: &mut [u64; 4], src: &[u64; 4]) {
    for (d, s) in dst.iter_mut().zip(src) {
        *d |= *s;
    }
}
