//! Iterative `O(V + E)` top-down Tarjan SCC peeling validator for scoped cyclic
//! [`StreamPlan`] graphs (`design/03-05 §5.2`, `F-16`).
//!
//! Unconditionally verifies that every directed cycle `C` in `plan` advances
//! at least one preserved wave coordinate at or outside its outermost active
//! scope `m(C)` (`Δ(C) > 0`), rejecting both zero-delay cycles and cross-scope
//! cycles whose only delay is an inner `NestedFixFeedback` erased upon leaving
//! the inner scope.

#![forbid(unsafe_code)]

use crate::stream_ir::{StreamIrError, StreamPlan, StreamStage, StreamStageKind, stage_inputs};

/// Returns `true` iff `kind` carries a strictly positive temporal delay or
/// inner fix-step increment at `stage.scope`.
#[inline]
pub(crate) const fn is_positive_delay_stage(kind: &StreamStageKind) -> bool {
    matches!(
        kind,
        StreamStageKind::Delay { depth, .. } if *depth >= 1
    ) || matches!(
        kind,
        StreamStageKind::NestedFixFeedback { step_inc, .. } if *step_inc >= 1
    )
}

/// Verifies via epoch-stamped iterative top-down Tarjan SCC peeling that every
/// directed cycle `C` in `plan` has strictly positive advancement `Δ(C) > 0`
/// at its outermost active scope `m(C)`.
pub(crate) fn validate_stream_cycles(
    plan: &StreamPlan,
    has_back_edge: bool,
) -> Result<(), StreamIrError> {
    if !has_back_edge {
        return Ok(());
    }
    let n = plan.stages.len();
    let (offsets, edges) = build_forward_adj(&plan.stages);
    let mut scratch = TarjanScratch::new(n);
    let mut worklist: Vec<Vec<usize>> = vec![(0..n).collect()];

    while let Some(nodes) = worklist.pop() {
        let min_depth = nodes
            .iter()
            .map(|&u| plan.stages[u].scope.0)
            .min()
            .unwrap_or(0);
        scratch.peel_level(
            &plan.stages,
            &offsets,
            &edges,
            &nodes,
            min_depth,
            &mut worklist,
        )?;
    }
    Ok(())
}

fn build_forward_adj(stages: &[StreamStage]) -> (Vec<usize>, Vec<usize>) {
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
    for (dst_idx, stage) in stages.iter().enumerate() {
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            let src = inp.index();
            edges[cursor[src]] = dst_idx;
            cursor[src] += 1;
        }
    }
    (offsets, edges)
}

#[inline]
const fn edge_survives_filter(dst: &StreamStage, min_depth: u16) -> bool {
    !(is_positive_delay_stage(&dst.kind) && dst.scope.0 <= min_depth)
}

struct TarjanScratch {
    epoch: u64,
    member_epoch: Vec<u64>,
    visit_epoch: Vec<u64>,
    disc: Vec<u32>,
    low: Vec<u32>,
    on_stack: Vec<u64>,
    tarjan_stack: Vec<usize>,
    dfs_frames: Vec<(usize, usize)>,
}

impl TarjanScratch {
    fn new(n: usize) -> Self {
        Self {
            epoch: 0,
            member_epoch: vec![0; n],
            visit_epoch: vec![0; n],
            disc: vec![0; n],
            low: vec![0; n],
            on_stack: vec![0; n],
            tarjan_stack: Vec::with_capacity(n),
            dfs_frames: Vec::with_capacity(n),
        }
    }

    fn peel_level(
        &mut self,
        stages: &[StreamStage],
        offsets: &[usize],
        edges: &[usize],
        nodes: &[usize],
        min_depth: u16,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), StreamIrError> {
        self.epoch = self.epoch.wrapping_add(1).max(1);
        let ep = self.epoch;
        for &u in nodes {
            self.member_epoch[u] = ep;
        }
        let mut next_disc = 1u32;
        for &start in nodes {
            if self.visit_epoch[start] == ep {
                continue;
            }
            self.run_tarjan(
                stages,
                offsets,
                edges,
                start,
                ep,
                min_depth,
                &mut next_disc,
                worklist,
            )?;
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative Tarjan helper threads CSR graph, epoch, scope depth, and worklist"
    )]
    fn run_tarjan(
        &mut self,
        stages: &[StreamStage],
        offsets: &[usize],
        edges: &[usize],
        start: usize,
        ep: u64,
        min_depth: u16,
        next_disc: &mut u32,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), StreamIrError> {
        self.tarjan_stack.clear();
        self.dfs_frames.clear();
        self.visit_node(start, ep, offsets[start], next_disc);

        while let Some((u, edge_idx)) = self.dfs_frames.pop() {
            let end = offsets[u + 1];
            if edge_idx < end {
                self.dfs_frames.push((u, edge_idx + 1));
                let v = edges[edge_idx];
                if self.member_epoch[v] != ep || !edge_survives_filter(&stages[v], min_depth) {
                    continue;
                }
                if self.visit_epoch[v] != ep {
                    self.visit_node(v, ep, offsets[v], next_disc);
                } else if self.on_stack[v] == ep {
                    self.low[u] = self.low[u].min(self.disc[v]);
                }
                continue;
            }
            if let Some(&(parent, _)) = self.dfs_frames.last() {
                self.low[parent] = self.low[parent].min(self.low[u]);
            }
            if self.low[u] == self.disc[u] {
                self.pop_scc(stages, offsets, edges, u, min_depth, worklist)?;
            }
        }
        Ok(())
    }

    #[inline]
    fn visit_node(&mut self, u: usize, ep: u64, first_edge: usize, next_disc: &mut u32) {
        self.visit_epoch[u] = ep;
        self.disc[u] = *next_disc;
        self.low[u] = *next_disc;
        *next_disc += 1;
        self.on_stack[u] = ep;
        self.tarjan_stack.push(u);
        self.dfs_frames.push((u, first_edge));
    }

    fn pop_scc(
        &mut self,
        stages: &[StreamStage],
        offsets: &[usize],
        edges: &[usize],
        root: usize,
        min_depth: u16,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), StreamIrError> {
        let mut scc = Vec::new();
        while let Some(w) = self.tarjan_stack.pop() {
            self.on_stack[w] = 0;
            scc.push(w);
            if w == root {
                break;
            }
        }
        let has_self_loop = scc.len() == 1
            && edges[offsets[root]..offsets[root + 1]]
                .iter()
                .any(|&v| v == root && edge_survives_filter(&stages[root], min_depth));
        if scc.len() >= 2 || has_self_loop {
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
                return Err(StreamIrError::ZeroDelayCycle { stage: offender });
            }
            worklist.push(scc);
        }
        Ok(())
    }
}
