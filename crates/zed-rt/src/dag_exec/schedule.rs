//! Zero-allocation readiness-counter partial-order DAG executor with exact
//! DAG-postorder output reclamation (`R7-02b/par-fork-plan`, `design/05-05 §3.5(4)`).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicU32, Ordering};

use super::DagExecError;
pub use super::schedule_par::execute_dag_parallel;

/// Outcome of executing a single DAG chunk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DagChunkOutcome<E> {
    /// Chunk completed normally; downstream successors may decrement readiness.
    Ok,
    /// Chunk failed with error/atom `E`; remaining unstarted chunks cancel cooperatively.
    Err(E),
    /// Chunk observed cancellation before completing.
    Cancelled,
}

/// Terminal non-success outcome of a `DagSchedule` execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DagExecFailure<E> {
    /// Deterministic lowest-index failing chunk error `E`.
    Chunk(E),
    /// Execution halted due to cooperative cancellation before all chunks completed.
    Cancelled,
}

/// Pre-compiled CSR partial-order execution plan for a `NodeKind::DagSchedule`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagExecPlan {
    pub(super) chunk_count: usize,
    pub(super) heft_ranks: Vec<u64>,
    succ_offsets: Vec<usize>,
    succ_flat: Vec<usize>,
    pred_offsets: Vec<usize>,
    pred_flat: Vec<usize>,
    pub(super) init_in_degree: Vec<u32>,
    pub(super) init_consumers: Vec<u32>,
    pub(super) initial_ready: Vec<usize>,
    output_chunks: Vec<usize>,
}

impl DagExecPlan {
    /// Builds and validates a CSR partial-order DAG execution plan in `O(V + E)` time.
    pub fn new(
        chunk_count: usize,
        heft_ranks: Vec<u64>,
        edges: &[(u32, u32)],
        output_chunks: Vec<usize>,
    ) -> Result<Self, DagExecError> {
        if chunk_count == 0 {
            return Err(DagExecError::EmptySchedule);
        }
        if heft_ranks.len() != chunk_count {
            return Err(DagExecError::LengthMismatch);
        }
        for &oc in &output_chunks {
            if oc >= chunk_count {
                return Err(DagExecError::InvalidOutput);
            }
        }
        let mut out_deg = vec![0usize; chunk_count];
        let mut in_deg = vec![0u32; chunk_count];
        for &(u_raw, v_raw) in edges {
            let (u, v) = (u_raw as usize, v_raw as usize);
            if u >= chunk_count || v >= chunk_count || u == v {
                return Err(DagExecError::InvalidEdge);
            }
            out_deg[u] += 1;
            in_deg[v] = in_deg[v].saturating_add(1);
        }
        let (succ_offsets, succ_flat) = build_csr(chunk_count, &out_deg, edges, false);
        let in_deg_usize: Vec<usize> = in_deg.iter().map(|&d| d as usize).collect();
        let (pred_offsets, pred_flat) = build_csr(chunk_count, &in_deg_usize, edges, true);

        // Verify strict acyclicity via Kahn's algorithm.
        verify_acyclic(chunk_count, &succ_offsets, &succ_flat, &in_deg)?;

        let mut init_consumers: Vec<u32> = out_deg
            .iter()
            .map(|&d| u32::try_from(d).unwrap_or(u32::MAX))
            .collect();
        for &oc in &output_chunks {
            init_consumers[oc] = init_consumers[oc].saturating_add(1);
        }
        let mut initial_ready: Vec<usize> = (0..chunk_count).filter(|&i| in_deg[i] == 0).collect();
        initial_ready
            .sort_unstable_by(|&a, &b| heft_ranks[b].cmp(&heft_ranks[a]).then_with(|| a.cmp(&b)));

        Ok(Self {
            chunk_count,
            heft_ranks,
            succ_offsets,
            succ_flat,
            pred_offsets,
            pred_flat,
            init_in_degree: in_deg,
            init_consumers,
            initial_ready,
            output_chunks,
        })
    }

    /// Builds a CSR partial-order DAG execution plan from borrowed slices in `O(V + E)`.
    pub fn from_slices(
        chunk_count: usize,
        heft_ranks: &[u64],
        edges: &[(u32, u32)],
        output_chunks: &[usize],
    ) -> Result<Self, DagExecError> {
        Self::new(
            chunk_count,
            heft_ranks.to_vec(),
            edges,
            output_chunks.to_vec(),
        )
    }

    /// Number of chunks.
    #[inline]
    #[must_use]
    pub const fn chunk_count(&self) -> usize {
        self.chunk_count
    }
    /// Successor slice of chunk `u` in `O(1)`.
    #[inline]
    #[must_use]
    pub fn successors(&self, u: usize) -> &[usize] {
        &self.succ_flat[self.succ_offsets[u]..self.succ_offsets[u + 1]]
    }
    /// Predecessor slice of chunk `v` in `O(1)`.
    #[inline]
    #[must_use]
    pub fn predecessors(&self, v: usize) -> &[usize] {
        &self.pred_flat[self.pred_offsets[v]..self.pred_offsets[v + 1]]
    }
    /// Output chunk indices retained until schedule return.
    #[inline]
    #[must_use]
    pub fn output_chunks(&self) -> &[usize] {
        &self.output_chunks
    }
    /// HEFT upward rank of chunk `u`.
    #[inline]
    #[must_use]
    pub fn heft_rank(&self, u: usize) -> u64 {
        self.heft_ranks[u]
    }
}

/// Reusable pre-allocated readiness-counter and postorder-reclamation scratch
/// state enabling strictly zero-allocation (`0 -> 0 B`) DAG execution.
pub struct DagExecScratch {
    remaining_preds: Vec<AtomicU32>,
    remaining_consumers: Vec<AtomicU32>,
    ready_heap: Vec<usize>,
}

impl DagExecScratch {
    /// Pre-allocates scratch buffers sized for `plan`.
    #[must_use]
    pub fn for_plan(plan: &DagExecPlan) -> Self {
        let n = plan.chunk_count;
        Self {
            remaining_preds: (0..n).map(|_| AtomicU32::new(0)).collect(),
            remaining_consumers: (0..n).map(|_| AtomicU32::new(0)).collect(),
            ready_heap: Vec::with_capacity(n),
        }
    }

    /// Resets readiness/consumer counters and seeds roots with zero allocations when sized.
    fn reset_from(&mut self, plan: &DagExecPlan) {
        let n = plan.chunk_count;
        if self.remaining_preds.len() < n {
            self.remaining_preds.resize_with(n, || AtomicU32::new(0));
        }
        if self.remaining_consumers.len() < n {
            self.remaining_consumers
                .resize_with(n, || AtomicU32::new(0));
        }
        for i in 0..n {
            self.remaining_preds[i].store(plan.init_in_degree[i], Ordering::Relaxed);
            self.remaining_consumers[i].store(plan.init_consumers[i], Ordering::Relaxed);
        }
        self.ready_heap.clear();
        if self.ready_heap.capacity() < n {
            self.ready_heap.reserve(n - self.ready_heap.capacity());
        }
        for &r in &plan.initial_ready {
            heap_push(&mut self.ready_heap, r, &plan.heft_ranks);
        }
    }
}

/// Zero-allocation deterministic single-threaded partial-order DAG executor.
pub fn execute_dag_serial_with_scratch<E>(
    plan: &DagExecPlan,
    scratch: &mut DagExecScratch,
    mut run_chunk: impl FnMut(usize) -> DagChunkOutcome<E>,
    mut on_reclaim: impl FnMut(usize),
) -> Result<(), DagExecFailure<E>> {
    execute_dag_serial_state(
        plan,
        scratch,
        &mut (),
        |(), u| run_chunk(u),
        |(), p| on_reclaim(p),
    )
}

pub(crate) fn execute_dag_serial_state<S, E>(
    plan: &DagExecPlan,
    scratch: &mut DagExecScratch,
    state: &mut S,
    mut run_chunk: impl FnMut(&mut S, usize) -> DagChunkOutcome<E>,
    mut on_reclaim: impl FnMut(&mut S, usize),
) -> Result<(), DagExecFailure<E>> {
    scratch.reset_from(plan);
    while let Some(u) = heap_pop(&mut scratch.ready_heap, &plan.heft_ranks) {
        match run_chunk(state, u) {
            DagChunkOutcome::Ok => {
                for &p in plan.predecessors(u) {
                    if scratch.remaining_consumers[p].fetch_sub(1, Ordering::AcqRel) == 1 {
                        on_reclaim(state, p);
                    }
                }
                if plan.init_consumers[u] == 0 {
                    on_reclaim(state, u);
                }
                for &v in plan.successors(u) {
                    if scratch.remaining_preds[v].fetch_sub(1, Ordering::AcqRel) == 1 {
                        heap_push(&mut scratch.ready_heap, v, &plan.heft_ranks);
                    }
                }
            }
            DagChunkOutcome::Err(e) => return Err(DagExecFailure::Chunk(e)),
            DagChunkOutcome::Cancelled => return Err(DagExecFailure::Cancelled),
        }
    }
    Ok(())
}

/// Convenience wrapper allocating a fresh [`DagExecScratch`] for one serial run.
pub fn execute_dag_serial<E>(
    plan: &DagExecPlan,
    run_chunk: impl FnMut(usize) -> DagChunkOutcome<E>,
    on_reclaim: impl FnMut(usize),
) -> Result<(), DagExecFailure<E>> {
    let mut scratch = DagExecScratch::for_plan(plan);
    execute_dag_serial_with_scratch(plan, &mut scratch, run_chunk, on_reclaim)
}

fn build_csr(
    n: usize,
    counts: &[usize],
    edges: &[(u32, u32)],
    reverse: bool,
) -> (Vec<usize>, Vec<usize>) {
    let mut offsets = Vec::with_capacity(n + 1);
    let mut acc = 0usize;
    for &c in counts {
        offsets.push(acc);
        acc += c;
    }
    offsets.push(acc);
    let mut flat = vec![0usize; acc];
    let mut cursor = offsets[..n].to_vec();
    for &(u_raw, v_raw) in edges {
        let (src, dst) = if reverse {
            (v_raw as usize, u_raw as usize)
        } else {
            (u_raw as usize, v_raw as usize)
        };
        flat[cursor[src]] = dst;
        cursor[src] += 1;
    }
    (offsets, flat)
}

fn verify_acyclic(
    n: usize,
    succ_offsets: &[usize],
    succ_flat: &[usize],
    init_in: &[u32],
) -> Result<(), DagExecError> {
    let mut indeg = init_in.to_vec();
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for &v in &succ_flat[succ_offsets[u]..succ_offsets[u + 1]] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push(v);
            }
        }
    }
    if queue.len() != n {
        return Err(DagExecError::CyclicSchedule);
    }
    Ok(())
}

/// Binary max-heap push ordered by `(heft_ranks[u] DESC, u ASC)` — zero allocations
/// when `heap` has sufficient capacity.
#[inline]
pub(super) fn heap_push(heap: &mut Vec<usize>, item: usize, ranks: &[u64]) {
    let mut idx = heap.len();
    heap.push(item);
    while idx > 0 {
        let parent = (idx - 1) >> 1;
        if chunk_higher_prio(heap[idx], heap[parent], ranks) {
            heap.swap(idx, parent);
            idx = parent;
        } else {
            break;
        }
    }
}

#[inline]
pub(super) fn heap_pop(heap: &mut Vec<usize>, ranks: &[u64]) -> Option<usize> {
    if heap.is_empty() {
        return None;
    }
    let top = heap.swap_remove(0);
    let len = heap.len();
    let mut idx = 0usize;
    loop {
        let left = (idx << 1) + 1;
        if left >= len {
            break;
        }
        let right = left + 1;
        let best = if right < len && chunk_higher_prio(heap[right], heap[left], ranks) {
            right
        } else {
            left
        };
        if !chunk_higher_prio(heap[best], heap[idx], ranks) {
            break;
        }
        heap.swap(idx, best);
        idx = best;
    }
    Some(top)
}

#[inline]
fn chunk_higher_prio(a: usize, b: usize, ranks: &[u64]) -> bool {
    ranks[a] > ranks[b] || (ranks[a] == ranks[b] && a < b)
}
