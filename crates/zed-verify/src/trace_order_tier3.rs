#![forbid(unsafe_code)]

//! Tier-3 hyperplane wavefront, frame/theta retention grounding, and independent
//! `O(V + E)` scoped stream-plan Tarjan SCC peeling (`Δ(C) > 0`) for
//! [`crate::trace_order::verify_trace_order_cert`].

use zed_hash::FastHashMap;
use zed_zir::{
    StreamPlan, StreamStage, StreamStageKind, ThetaRetentionSpec, ZirModule, stage_inputs,
};

use crate::trace_order::{HyperplaneWitness, TraceOrderError};

/// Summarized generation lookback coverage across all attached `frame_plans` and `theta_plans`.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct GenRetentionSummary {
    pub(crate) has_full_history: bool,
    pub(crate) max_finite_window: u32,
}

impl GenRetentionSummary {
    pub(crate) const fn covers(self, max_window: u32) -> bool {
        self.has_full_history || (max_window >= 1 && max_window <= self.max_finite_window)
    }

    fn absorb(&mut self, retention: ThetaRetentionSpec) {
        match retention {
            ThetaRetentionSpec::InPlaceZero => {}
            ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
                if cap > self.max_finite_window {
                    self.max_finite_window = cap;
                }
            }
            ThetaRetentionSpec::FullHistory => {
                self.has_full_history = true;
            }
        }
    }
}

/// Computes the aggregate lookback retention envelope across `module.frame_plans` and `module.theta_plans`.
pub(crate) fn summarize_gen_retention(module: &ZirModule) -> GenRetentionSummary {
    let mut summary = GenRetentionSummary::default();
    for fp in &module.frame_plans {
        for var in &fp.vars {
            summary.absorb(var.retention);
        }
    }
    for tp in &module.theta_plans {
        for gv in &tp.gen_vars {
            summary.absorb(gv.retention);
        }
    }
    summary
}

/// Independently verifies every [`HyperplaneWitness`] in `witnesses` (`d >= 1`,
/// non-empty uniform `deps`, exact overflow-checked `i128` dot product `n · d_k >= 1`)
/// and indexes them by unique `schedule_id`.
pub(crate) fn verify_and_index_hyperplanes(
    witnesses: &[HyperplaneWitness],
) -> Result<FastHashMap<u32, &HyperplaneWitness>, TraceOrderError> {
    let mut map: FastHashMap<u32, &HyperplaneWitness> =
        FastHashMap::with_capacity_and_hasher(witnesses.len(), Default::default());
    for w in witnesses {
        if map.insert(w.schedule_id, w).is_some() {
            return Err(TraceOrderError::DuplicateHyperplaneWitness {
                schedule_id: w.schedule_id,
            });
        }
        verify_single_hyperplane(w)?;
    }
    Ok(map)
}

fn verify_single_hyperplane(w: &HyperplaneWitness) -> Result<(), TraceOrderError> {
    let dim = w.normal.len();
    if dim == 0 {
        return Err(TraceOrderError::InvalidHyperplaneWitness {
            schedule_id: w.schedule_id,
            detail: "hyperplane normal vector must be non-empty",
        });
    }
    if w.deps.is_empty() {
        return Err(TraceOrderError::InvalidHyperplaneWitness {
            schedule_id: w.schedule_id,
            detail: "hyperplane witness requires at least one dependence vector",
        });
    }
    for (dep_index, dep) in w.deps.iter().enumerate() {
        if dep.len() != dim {
            return Err(TraceOrderError::InvalidHyperplaneWitness {
                schedule_id: w.schedule_id,
                detail: "hyperplane dependence vector dimension mismatch",
            });
        }
        let mut dot: i128 = 0;
        for (&n_i, &d_i) in w.normal.iter().zip(dep.iter()) {
            let prod = i128::from(n_i) * i128::from(d_i);
            dot = dot
                .checked_add(prod)
                .ok_or(TraceOrderError::InvalidHyperplaneWitness {
                    schedule_id: w.schedule_id,
                    detail: "hyperplane dot product overflowed i128",
                })?;
        }
        if dot < 1 {
            return Err(TraceOrderError::NonPositiveHyperplaneDot {
                schedule_id: w.schedule_id,
                dep_index,
            });
        }
    }
    Ok(())
}

/// Independently verifies every [`StreamPlan`] for balanced `EnterScope`/`LeaveScope`
/// nesting, stage scope invariants, and strictly positive directed-cycle progress
/// (`Δ(C) > 0` at outermost active scope `m(C)`), returning the maximum verified
/// delay/feedback step per wave scope depth.
pub(crate) fn verify_stream_plans_and_collect_delays(
    plans: &[StreamPlan],
) -> Result<FastHashMap<u16, u32>, TraceOrderError> {
    let mut max_delay_by_scope: FastHashMap<u16, u32> = FastHashMap::default();
    for (plan_index, plan) in plans.iter().enumerate() {
        verify_single_stream_plan(plan_index, plan, &mut max_delay_by_scope)?;
    }
    Ok(max_delay_by_scope)
}

#[inline]
const fn stage_positive_delay(kind: &StreamStageKind) -> Option<u32> {
    match kind {
        StreamStageKind::Delay { depth, .. } if *depth >= 1 => Some(*depth),
        StreamStageKind::NestedFixFeedback { step_inc, .. } if *step_inc >= 1 => Some(*step_inc),
        _ => None,
    }
}

fn verify_single_stream_plan(
    plan_index: usize,
    plan: &StreamPlan,
    max_delay_by_scope: &mut FastHashMap<u16, u32>,
) -> Result<(), TraceOrderError> {
    let n = plan.stages.len();
    let mut has_back_edge = false;
    for (idx, stage) in plan.stages.iter().enumerate() {
        if stage.id.index() != idx {
            return Err(TraceOrderError::InvalidStreamScope {
                plan_index,
                stage: stage.id.0,
                detail: "stage id does not match dense index",
            });
        }
        let delay = stage_positive_delay(&stage.kind);
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            if inp.index() >= n {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: stage.id.0,
                    detail: "stage input index out of bounds",
                });
            }
            if inp.index() >= idx {
                if delay.is_none() {
                    return Err(TraceOrderError::InvalidStreamScope {
                        plan_index,
                        stage: stage.id.0,
                        detail: "non-delay stage carries cyclic back-edge",
                    });
                }
                has_back_edge = true;
            }
        }
    }
    for stage in &plan.stages {
        check_stage_scope(plan_index, stage, &plan.stages)?;
        if let Some(d) = stage_positive_delay(&stage.kind) {
            let entry = max_delay_by_scope.entry(stage.scope.0).or_insert(0);
            if d > *entry {
                *entry = d;
            }
        }
    }
    for out in &plan.outputs {
        if out.index() >= n {
            return Err(TraceOrderError::InvalidStreamScope {
                plan_index,
                stage: out.0,
                detail: "stream plan output stage index out of bounds",
            });
        }
    }
    if has_back_edge {
        check_stream_cycles_delta_positive(plan_index, &plan.stages)?;
    }
    Ok(())
}

fn check_stage_scope(
    plan_index: usize,
    stage: &StreamStage,
    stages: &[StreamStage],
) -> Result<(), TraceOrderError> {
    let sid = stage.id.0;
    match &stage.kind {
        StreamStageKind::EnterScope { input, .. } => {
            if stages[input.index()].scope.0.checked_add(1) != Some(stage.scope.0) {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "EnterScope must increment wave scope depth by exactly 1",
                });
            }
        }
        StreamStageKind::LeaveScope { input } => {
            let in_scope = stages[input.index()].scope.0;
            if in_scope == 0 || in_scope - 1 != stage.scope.0 {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "LeaveScope must decrement non-zero wave scope depth by exactly 1",
                });
            }
        }
        StreamStageKind::StreamJoin { left, right, .. }
        | StreamStageKind::StreamSemijoin { left, right, .. } => {
            if stages[left.index()].scope != stage.scope
                || stages[right.index()].scope != stage.scope
            {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "stream join/semijoin inputs must match stage wave scope depth",
                });
            }
        }
        StreamStageKind::Delay { input, depth } => {
            if *depth == 0 || stages[input.index()].scope != stage.scope {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "Delay requires depth >= 1 and matching input wave scope",
                });
            }
        }
        StreamStageKind::NestedFixFeedback { input, step_inc } => {
            if *step_inc == 0 || stage.scope.0 == 0 || stages[input.index()].scope != stage.scope {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "NestedFixFeedback requires step_inc >= 1 and nested scope >= 1",
                });
            }
        }
        _ => {
            for inp in stage_inputs(&stage.kind).into_iter().flatten() {
                if stage.scope < stages[inp.index()].scope {
                    return Err(TraceOrderError::InvalidStreamScope {
                        plan_index,
                        stage: sid,
                        detail: "wave scope depth cannot decrease without LeaveScope",
                    });
                }
            }
        }
    }
    Ok(())
}

fn check_stream_cycles_delta_positive(
    plan_index: usize,
    stages: &[StreamStage],
) -> Result<(), TraceOrderError> {
    let n = stages.len();
    let (offsets, edges) = build_forward_csr(stages);
    let mut state = PeelTarjan::new(n, plan_index);
    let mut worklist: Vec<Vec<usize>> = vec![(0..n).collect()];
    while let Some(nodes) = worklist.pop() {
        let mut min_depth = u16::MAX;
        for &u in &nodes {
            min_depth = min_depth.min(stages[u].scope.0);
        }
        state.peel_scope_level(stages, &offsets, &edges, &nodes, min_depth, &mut worklist)?;
    }
    Ok(())
}

fn build_forward_csr(stages: &[StreamStage]) -> (Vec<usize>, Vec<usize>) {
    let n = stages.len();
    let mut deg = vec![0usize; n];
    for stage in stages {
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            deg[inp.index()] += 1;
        }
    }
    let mut offsets = vec![0usize; n + 1];
    for i in 0..n {
        offsets[i + 1] = offsets[i] + deg[i];
    }
    let mut edges = vec![0usize; offsets[n]];
    let mut cursor = offsets[..n].to_vec();
    for (dst, stage) in stages.iter().enumerate() {
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            let src = inp.index();
            edges[cursor[src]] = dst;
            cursor[src] += 1;
        }
    }
    (offsets, edges)
}

#[inline]
const fn edge_survives(dst: &StreamStage, min_depth: u16) -> bool {
    !(stage_positive_delay(&dst.kind).is_some() && dst.scope.0 <= min_depth)
}

struct PeelTarjan {
    plan_index: usize,
    epoch: u64,
    member_ep: Vec<u64>,
    visit_ep: Vec<u64>,
    disc: Vec<u32>,
    low: Vec<u32>,
    on_stack: Vec<u64>,
    stack: Vec<usize>,
    frames: Vec<(usize, usize)>,
}

impl PeelTarjan {
    fn new(n: usize, plan_index: usize) -> Self {
        Self {
            plan_index,
            epoch: 0,
            member_ep: vec![0; n],
            visit_ep: vec![0; n],
            disc: vec![0; n],
            low: vec![0; n],
            on_stack: vec![0; n],
            stack: Vec::with_capacity(n),
            frames: Vec::with_capacity(n),
        }
    }

    fn peel_scope_level(
        &mut self,
        stages: &[StreamStage],
        offsets: &[usize],
        edges: &[usize],
        nodes: &[usize],
        min_depth: u16,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), TraceOrderError> {
        self.epoch = self.epoch.wrapping_add(1).max(1);
        let ep = self.epoch;
        for &u in nodes {
            self.member_ep[u] = ep;
        }
        let mut next_disc = 1u32;
        for &start in nodes {
            if self.visit_ep[start] == ep {
                continue;
            }
            self.dfs(
                stages,
                offsets,
                edges,
                start,
                min_depth,
                &mut next_disc,
                worklist,
            )?;
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative Tarjan SCC peeler threads CSR graph, depth, and worklist"
    )]
    fn dfs(
        &mut self,
        stages: &[StreamStage],
        offsets: &[usize],
        edges: &[usize],
        start: usize,
        min_depth: u16,
        next_disc: &mut u32,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), TraceOrderError> {
        let ep = self.epoch;
        self.stack.clear();
        self.frames.clear();
        self.push_node(start, offsets[start], next_disc);
        while let Some((u, ei)) = self.frames.pop() {
            if ei < offsets[u + 1] {
                self.frames.push((u, ei + 1));
                let v = edges[ei];
                if self.member_ep[v] != ep || !edge_survives(&stages[v], min_depth) {
                    continue;
                }
                if self.visit_ep[v] != ep {
                    self.push_node(v, offsets[v], next_disc);
                } else if self.on_stack[v] == ep {
                    self.low[u] = self.low[u].min(self.disc[v]);
                }
                continue;
            }
            if let Some(&(p, _)) = self.frames.last() {
                self.low[p] = self.low[p].min(self.low[u]);
            }
            if self.low[u] == self.disc[u] {
                self.pop_scc(stages, offsets, edges, u, min_depth, worklist)?;
            }
        }
        Ok(())
    }

    #[inline]
    fn push_node(&mut self, u: usize, first_edge: usize, next_disc: &mut u32) {
        let ep = self.epoch;
        self.visit_ep[u] = ep;
        self.disc[u] = *next_disc;
        self.low[u] = *next_disc;
        *next_disc += 1;
        self.on_stack[u] = ep;
        self.stack.push(u);
        self.frames.push((u, first_edge));
    }

    fn pop_scc(
        &mut self,
        stages: &[StreamStage],
        offsets: &[usize],
        edges: &[usize],
        root: usize,
        min_depth: u16,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), TraceOrderError> {
        let mut scc = Vec::new();
        while let Some(w) = self.stack.pop() {
            self.on_stack[w] = 0;
            scc.push(w);
            if w == root {
                break;
            }
        }
        let self_loop = scc.len() == 1
            && edges[offsets[root]..offsets[root + 1]]
                .iter()
                .any(|&v| v == root && edge_survives(&stages[root], min_depth));
        if scc.len() >= 2 || self_loop {
            let mut scc_min = u16::MAX;
            let mut offender = stages[root].id.0;
            for &u in &scc {
                let d = stages[u].scope.0;
                if d < scc_min {
                    scc_min = d;
                    offender = stages[u].id.0;
                }
            }
            if scc_min == min_depth {
                return Err(TraceOrderError::ZeroDelayStreamCycle {
                    plan_index: self.plan_index,
                    stage: offender,
                });
            }
            worklist.push(scc);
        }
        Ok(())
    }
}
