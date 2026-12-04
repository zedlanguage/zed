//! Exact iterative top-down Tarjan SCC peeling validating strict positive cycle
//! progress (`Delta(C) > 0` at every cycle's outermost active scope `m(C)`) in
//! [`crate::dbsp_wave::ScopedPathGraph`] (`design/03-05 §5.2`, `R5-03/ddg-rt-wave`).

#![forbid(unsafe_code)]

use crate::dbsp::DbspError;
use crate::dbsp_wave::scoped::ScopedEdgeSummary;

#[derive(Clone, Copy)]
struct ScopedAdj<'a> {
    depths: &'a [usize],
    edges: &'a [Vec<(usize, ScopedEdgeSummary)>],
}

/// Validates via reusable epoch-stamped iterative Tarjan SCC peeling that every
/// directed cycle `C` advances at least one preserved coordinate `<= m(C)`.
pub(super) fn validate_scoped_cycles(
    node_depths: &[usize],
    edges: &[Vec<(usize, ScopedEdgeSummary)>],
) -> Result<(), DbspError> {
    let n = node_depths.len();
    if n == 0 {
        return Ok(());
    }
    let adj = ScopedAdj {
        depths: node_depths,
        edges,
    };
    let mut scratch = TarjanScratch::new(n);
    let mut worklist: Vec<Vec<usize>> = vec![(0..n).collect()];
    while let Some(nodes) = worklist.pop() {
        let min_depth = nodes.iter().map(|&u| adj.depths[u]).min().unwrap_or(0);
        scratch.find_nontrivial_sccs(adj, &nodes, min_depth, &mut worklist)?;
    }
    Ok(())
}

#[inline]
fn edge_survives_filter(edge: ScopedEdgeSummary, min_depth: usize) -> bool {
    !matches!(
        edge,
        ScopedEdgeSummary::Advance { scope_level, delta } if delta >= 1 && scope_level <= min_depth
    )
}

struct TarjanScratch {
    epoch: u64,
    member_epoch: Vec<u64>,
    visit_epoch: Vec<u64>,
    index: Vec<u32>,
    lowlink: Vec<u32>,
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
            index: vec![0; n],
            lowlink: vec![0; n],
            on_stack: vec![0; n],
            tarjan_stack: Vec::new(),
            dfs_frames: Vec::new(),
        }
    }

    fn find_nontrivial_sccs(
        &mut self,
        adj: ScopedAdj<'_>,
        nodes: &[usize],
        min_depth: usize,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), DbspError> {
        self.epoch += 1;
        let ep = self.epoch;
        for &u in nodes {
            self.member_epoch[u] = ep;
        }
        let mut next_idx = 0u32;
        for &start in nodes {
            if self.visit_epoch[start] == ep {
                continue;
            }
            self.run_iterative_tarjan(adj, start, ep, min_depth, &mut next_idx, worklist)?;
        }
        Ok(())
    }

    fn run_iterative_tarjan(
        &mut self,
        adj: ScopedAdj<'_>,
        start: usize,
        ep: u64,
        min_depth: usize,
        next_idx: &mut u32,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), DbspError> {
        self.tarjan_stack.clear();
        self.dfs_frames.clear();
        self.visit_node(start, ep, next_idx);
        while let Some((u, edge_pos)) = self.dfs_frames.pop() {
            let out_edges = &adj.edges[u];
            if edge_pos < out_edges.len() {
                self.dfs_frames.push((u, edge_pos + 1));
                let (v, edge) = out_edges[edge_pos];
                if self.member_epoch[v] != ep || !edge_survives_filter(edge, min_depth) {
                    continue;
                }
                if self.visit_epoch[v] != ep {
                    self.visit_node(v, ep, next_idx);
                } else if self.on_stack[v] == ep {
                    self.lowlink[u] = self.lowlink[u].min(self.index[v]);
                }
                continue;
            }
            if let Some(&(parent, _)) = self.dfs_frames.last() {
                self.lowlink[parent] = self.lowlink[parent].min(self.lowlink[u]);
            }
            if self.lowlink[u] == self.index[u] {
                self.pop_scc(adj, u, min_depth, worklist)?;
            }
        }
        Ok(())
    }

    #[inline]
    fn visit_node(&mut self, u: usize, ep: u64, next_idx: &mut u32) {
        self.visit_epoch[u] = ep;
        self.index[u] = *next_idx;
        self.lowlink[u] = *next_idx;
        *next_idx += 1;
        self.on_stack[u] = ep;
        self.tarjan_stack.push(u);
        self.dfs_frames.push((u, 0));
    }

    fn pop_scc(
        &mut self,
        adj: ScopedAdj<'_>,
        root: usize,
        min_depth: usize,
        worklist: &mut Vec<Vec<usize>>,
    ) -> Result<(), DbspError> {
        let mut scc = Vec::new();
        while let Some(w) = self.tarjan_stack.pop() {
            self.on_stack[w] = 0;
            scc.push(w);
            if w == root {
                break;
            }
        }
        let has_self_loop = scc.len() == 1
            && adj.edges[root]
                .iter()
                .any(|&(v, e)| v == root && edge_survives_filter(e, min_depth));
        if scc.len() >= 2 || has_self_loop {
            let scc_min = scc.iter().map(|&u| adj.depths[u]).min().unwrap_or(0);
            if scc_min == min_depth {
                return Err(DbspError::InvalidWaveOrder {
                    reason: "zero-progress cycle forbidden in scoped streaming path graph",
                });
            }
            worklist.push(scc);
        }
        Ok(())
    }
}
