#![forbid(unsafe_code)]

//! Top-down `O((D + 1)(V + E))` Tarjan SCC cycle-progress peeler (`Δ(C) > 0`)
//! for [`crate::trace_order_stream`].

use zed_zir::{StreamStage, stage_inputs};

use crate::trace_order::TraceOrderError;
use crate::trace_order_stream::stage_positive_delay;

pub(crate) fn check_stream_cycles_delta_positive(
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
