//! Post-hoc Quartz multi-core critical-path profiler and Hollingsworth critical-path analysis.
//!
//! Analyzes `ParFork` and `DagSchedule` work-stealing execution traces in deterministic `O(V + E)`
//! time (linear when trace spans are timestamp-ordered), attributing Quartz `wall`, `alone`,
//! `busy`, `locks`, and normalized `1/P` time per function alongside the exact Hollingsworth
//! critical-path chain and advisory [`UntrustedPgoProfile`] export.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::fmt;

use zed_opt::pgo_profile::UntrustedPgoProfile;

/// Kind of parallel work-stealing task recorded in a [`TraceSpan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraceTaskKind {
    /// Root sequential execution span.
    SerialRoot,
    /// One branch of a `ParFork` parallel fork-join node.
    ParForkBranch,
    /// One scheduled chunk of a `DagSchedule` static/dynamic DAG.
    DagScheduleChunk,
    /// Explicit join or synchronization barrier span.
    JoinBarrier,
}

/// Reason a worker spent `wait_ns` stalled inside a [`TraceSpan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WaitKind {
    /// No blocking wait occurred.
    None,
    /// Contention on a mutex, atomic lock, or shared runtime table.
    LockContention,
    /// Waiting at a `ParFork`/`DagSchedule` join barrier.
    BarrierWait,
    /// Waiting to steal work from another worker deque.
    StealQueueWait,
}

/// One executed task span recorded by the work-stealing runtime.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceSpan {
    /// Unique dense or sparse task identifier (`0..N` preferred for `O(V + E)` indexing).
    pub task_id: u32,
    /// Function identifier attributed for this task.
    pub fn_id: u32,
    /// Worker core/thread index that executed this task.
    pub worker_id: u16,
    /// Structural task kind (`ParForkBranch`, `DagScheduleChunk`, etc.).
    pub kind: TraceTaskKind,
    /// Monotonic start timestamp in nanoseconds.
    pub start_ns: u64,
    /// Monotonic end timestamp in nanoseconds (`>= start_ns`).
    pub end_ns: u64,
    /// Time spent stalled inside `[start_ns, end_ns]` (`<= end_ns - start_ns`).
    pub wait_ns: u64,
    /// Classification of the wait stall.
    pub wait_kind: WaitKind,
}

impl TraceSpan {
    /// Total elapsed wall duration (`end_ns - start_ns`).
    #[must_use]
    pub fn duration_ns(&self) -> u64 {
        self.end_ns.saturating_sub(self.start_ns)
    }

    /// Active non-waiting execution time (`duration_ns - wait_ns`).
    #[must_use]
    pub fn active_ns(&self) -> u64 {
        self.duration_ns().saturating_sub(self.wait_ns)
    }

    /// Lock/barrier contention time attributed to Quartz `locks`.
    #[must_use]
    pub fn lock_wait_ns(&self) -> u64 {
        match self.wait_kind {
            WaitKind::LockContention | WaitKind::BarrierWait => self.wait_ns,
            WaitKind::None | WaitKind::StealQueueWait => 0,
        }
    }
}

/// Directed happens-before dependency edge between two tasks in a work-stealing trace.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TraceEdge {
    /// Predecessor task ID.
    pub from_task: u32,
    /// Successor task ID.
    pub to_task: u32,
    /// Handoff/scheduling latency in nanoseconds between predecessor and successor.
    pub handoff_ns: u64,
}

/// Complete post-hoc work-stealing trace over `ParFork` and `DagSchedule` tasks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkStealingTrace {
    /// Number of configured worker threads (`>= 1`).
    pub num_workers: u16,
    /// Recorded task spans.
    pub spans: Vec<TraceSpan>,
    /// Recorded dependency edges.
    pub edges: Vec<TraceEdge>,
}

/// Fail-closed validation error for malformed or cyclic traces.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QuartzError {
    /// Trace contained zero spans or `num_workers == 0`.
    EmptyTrace,
    /// Duplicate `task_id` encountered.
    DuplicateTaskId(u32),
    /// Span had `end_ns < start_ns` or `wait_ns > duration`.
    InvalidSpanTiming(u32),
    /// Edge referenced an unknown `from_task` or `to_task`.
    UnknownEdgeTask {
        /// Predecessor task ID on the offending edge.
        from_task: u32,
        /// Successor task ID on the offending edge.
        to_task: u32,
    },
    /// Dependency graph contained a cycle (violates DAG invariant).
    CycleDetected,
}

impl fmt::Display for QuartzError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyTrace => write!(f, "empty work-stealing trace or zero workers"),
            Self::DuplicateTaskId(id) => write!(f, "duplicate task_id {id}"),
            Self::InvalidSpanTiming(id) => write!(f, "invalid timing on task_id {id}"),
            Self::UnknownEdgeTask { from_task, to_task } => {
                write!(f, "edge ({from_task} -> {to_task}) references unknown task")
            }
            Self::CycleDetected => write!(f, "cycle detected in work-stealing task DAG"),
        }
    }
}

impl std::error::Error for QuartzError {}

/// Per-function Quartz (`wall`/`alone`/`busy`/`locks`) and Hollingsworth critical-path metrics.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct QuartzFnAttribution {
    /// Function identifier.
    pub fn_id: u32,
    /// Total elapsed wall time summed across spans of this function.
    pub wall_ns: u64,
    /// Serial-bottleneck time when this function's worker was the ONLY active worker (`P == 1`).
    pub alone_ns: u64,
    /// Active non-waiting CPU-busy time across all workers.
    pub busy_ns: u64,
    /// Lock and barrier contention time.
    pub locks_ns: u64,
    /// Quartz normalized processor time (`sum(dt / P)`), summing to total active wall time.
    pub normalized_ns: u64,
    /// Time this function contributed directly to the Hollingsworth critical path.
    pub critical_path_ns: u64,
    /// Number of task spans attributed to this function.
    pub span_count: u64,
}

/// Complete deterministic report produced by [`analyze_quartz_trace`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuartzReport {
    /// Total trace wall span (`max(end_ns) - min(start_ns)`).
    pub total_wall_ns: u64,
    /// Sum of active busy time across all spans.
    pub total_busy_ns: u64,
    /// Sum of lock/barrier contention time across all spans.
    pub total_locks_ns: u64,
    /// Total Hollingsworth critical-path length in nanoseconds.
    pub critical_path_ns: u64,
    /// Ordered sequence of `task_id`s along the critical path from entry to sink.
    pub critical_path_tasks: Vec<u32>,
    /// Per-function Quartz + critical-path attribution keyed by `fn_id`.
    pub per_fn: BTreeMap<u32, QuartzFnAttribution>,
}

/// Indexed dense DAG representation for `O(V + E)` analysis.
struct IndexedDag {
    adj: Vec<Vec<(usize, u64)>>,
    indeg: Vec<u32>,
}

/// Validates spans and builds a dense `task_id -> index` lookup in `O(V)` for dense IDs.
fn index_spans(trace: &WorkStealingTrace) -> Result<(Vec<Option<usize>>, usize), QuartzError> {
    if trace.num_workers == 0 || trace.spans.is_empty() {
        return Err(QuartzError::EmptyTrace);
    }
    let mut max_id = 0usize;
    for s in &trace.spans {
        if s.end_ns < s.start_ns || s.wait_ns > s.duration_ns() {
            return Err(QuartzError::InvalidSpanTiming(s.task_id));
        }
        max_id = max_id.max(s.task_id as usize);
    }
    let table_len = max_id.saturating_add(1);
    let mut id_to_idx = vec![None; table_len];
    for (idx, s) in trace.spans.iter().enumerate() {
        let slot = &mut id_to_idx[s.task_id as usize];
        if slot.is_some() {
            return Err(QuartzError::DuplicateTaskId(s.task_id));
        }
        *slot = Some(idx);
    }
    Ok((id_to_idx, trace.spans.len()))
}

fn build_indexed_dag(
    trace: &WorkStealingTrace,
    id_to_idx: &[Option<usize>],
    n: usize,
) -> Result<IndexedDag, QuartzError> {
    let mut adj: Vec<Vec<(usize, u64)>> = vec![Vec::new(); n];
    let mut indeg = vec![0u32; n];
    for e in &trace.edges {
        let u = id_to_idx.get(e.from_task as usize).and_then(|&x| x).ok_or(
            QuartzError::UnknownEdgeTask {
                from_task: e.from_task,
                to_task: e.to_task,
            },
        )?;
        let v = id_to_idx.get(e.to_task as usize).and_then(|&x| x).ok_or(
            QuartzError::UnknownEdgeTask {
                from_task: e.from_task,
                to_task: e.to_task,
            },
        )?;
        adj[u].push((v, e.handoff_ns));
        indeg[v] = indeg[v].saturating_add(1);
    }
    Ok(IndexedDag { adj, indeg })
}

/// Computes Hollingsworth critical path in strict `O(V + E)` via Kahn's topological DP.
fn compute_critical_path(
    spans: &[TraceSpan],
    dag: &IndexedDag,
) -> Result<(u64, Vec<usize>), QuartzError> {
    let n = spans.len();
    let mut indeg = dag.indeg.clone();
    let mut q = VecDeque::new();
    let mut dist = vec![0u64; n];
    let mut pred: Vec<Option<usize>> = vec![None; n];
    for i in 0..n {
        if indeg[i] == 0 {
            dist[i] = spans[i].duration_ns();
            q.push_back(i);
        }
    }
    let mut visited = 0usize;
    while let Some(u) = q.pop_front() {
        visited += 1;
        for &(v, handoff) in &dag.adj[u] {
            let cand = dist[u]
                .saturating_add(handoff)
                .saturating_add(spans[v].duration_ns());
            if cand > dist[v] || (cand == dist[v] && pred[v].is_none()) {
                dist[v] = cand;
                pred[v] = Some(u);
            }
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push_back(v);
            }
        }
    }
    if visited != n {
        return Err(QuartzError::CycleDetected);
    }
    let (mut best_idx, mut best_len) = (0usize, 0u64);
    for (i, &d) in dist.iter().enumerate() {
        if d > best_len || (d == best_len && spans[i].task_id < spans[best_idx].task_id) {
            best_len = d;
            best_idx = i;
        }
    }
    let mut chain = Vec::new();
    let mut cur = Some(best_idx);
    while let Some(idx) = cur {
        chain.push(idx);
        cur = pred[idx];
    }
    chain.reverse();
    Ok((best_len, chain))
}

/// Computes Quartz `alone` and normalized `1/P` attribution over active intervals.
///
/// Uses a linear `O(V)` fast path when spans are non-overlapping in `start_ns` order, and
/// a deterministic sweep-line for overlapping multi-core intervals.
fn compute_quartz_concurrency(
    spans: &[TraceSpan],
    per_fn: &mut BTreeMap<u32, QuartzFnAttribution>,
) {
    let mut non_overlapping = true;
    for w in spans.windows(2) {
        if w[1].start_ns < w[0].end_ns {
            non_overlapping = false;
            break;
        }
    }
    if non_overlapping {
        for s in spans {
            let active = s.active_ns();
            if let Some(attr) = per_fn.get_mut(&s.fn_id) {
                attr.alone_ns = attr.alone_ns.saturating_add(active);
                attr.normalized_ns = attr.normalized_ns.saturating_add(active);
            }
        }
        return;
    }
    sweep_quartz_intervals(spans, per_fn);
}

fn sweep_quartz_intervals(spans: &[TraceSpan], per_fn: &mut BTreeMap<u32, QuartzFnAttribution>) {
    let mut events: Vec<(u64, i8, usize)> = Vec::with_capacity(spans.len() * 2);
    for (idx, s) in spans.iter().enumerate() {
        if s.end_ns > s.start_ns {
            events.push((s.start_ns, 1, idx));
            events.push((s.end_ns, -1, idx));
        }
    }
    events.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut active: Vec<usize> = Vec::new();
    let mut i = 0usize;
    while i < events.len() {
        let t = events[i].0;
        while i < events.len() && events[i].0 == t {
            let (_, delta, idx) = events[i];
            if delta > 0 {
                active.push(idx);
            } else if let Some(pos) = active.iter().position(|&x| x == idx) {
                active.swap_remove(pos);
            }
            i += 1;
        }
        if i < events.len() && !active.is_empty() {
            let dt = events[i].0.saturating_sub(t);
            let p = active.len() as u64;
            let share = dt / p;
            for &idx in &active {
                let fn_id = spans[idx].fn_id;
                if let Some(attr) = per_fn.get_mut(&fn_id) {
                    if p == 1 {
                        attr.alone_ns = attr.alone_ns.saturating_add(dt);
                    }
                    attr.normalized_ns = attr.normalized_ns.saturating_add(share);
                }
            }
        }
    }
}

/// Analyzes a [`WorkStealingTrace`] computing Quartz attribution and Hollingsworth critical path.
pub fn analyze_quartz_trace(trace: &WorkStealingTrace) -> Result<QuartzReport, QuartzError> {
    let (id_to_idx, n) = index_spans(trace)?;
    let dag = build_indexed_dag(trace, &id_to_idx, n)?;
    let (critical_path_ns, cp_indices) = compute_critical_path(&trace.spans, &dag)?;

    let mut min_start = u64::MAX;
    let mut max_end = 0u64;
    let mut total_busy_ns = 0u64;
    let mut total_locks_ns = 0u64;
    let mut per_fn: BTreeMap<u32, QuartzFnAttribution> = BTreeMap::new();

    for s in &trace.spans {
        min_start = min_start.min(s.start_ns);
        max_end = max_end.max(s.end_ns);
        let dur = s.duration_ns();
        let busy = s.active_ns();
        let locks = s.lock_wait_ns();
        total_busy_ns = total_busy_ns.saturating_add(busy);
        total_locks_ns = total_locks_ns.saturating_add(locks);
        let attr = per_fn
            .entry(s.fn_id)
            .or_insert_with(|| QuartzFnAttribution {
                fn_id: s.fn_id,
                ..QuartzFnAttribution::default()
            });
        attr.wall_ns = attr.wall_ns.saturating_add(dur);
        attr.busy_ns = attr.busy_ns.saturating_add(busy);
        attr.locks_ns = attr.locks_ns.saturating_add(locks);
        attr.span_count = attr.span_count.saturating_add(1);
    }

    compute_quartz_concurrency(&trace.spans, &mut per_fn);

    let mut critical_path_tasks = Vec::with_capacity(cp_indices.len());
    for idx in cp_indices {
        let s = &trace.spans[idx];
        critical_path_tasks.push(s.task_id);
        if let Some(attr) = per_fn.get_mut(&s.fn_id) {
            attr.critical_path_ns = attr.critical_path_ns.saturating_add(s.duration_ns());
        }
    }

    Ok(QuartzReport {
        total_wall_ns: max_end.saturating_sub(min_start),
        total_busy_ns,
        total_locks_ns,
        critical_path_ns,
        critical_path_tasks,
        per_fn,
    })
}

/// Exports a [`QuartzReport`] into an advisory [`UntrustedPgoProfile`] weighted by critical-path
/// contribution and function busy time.
#[must_use]
pub fn quartz_report_to_pgo(report: &QuartzReport) -> UntrustedPgoProfile {
    let mut prof = UntrustedPgoProfile::empty();
    for attr in report.per_fn.values() {
        let weight = attr.critical_path_ns.max(attr.busy_ns).max(1);
        prof.record_entry(attr.fn_id, weight);
        prof.record_call(attr.fn_id, 0, attr.span_count);
    }
    prof
}
