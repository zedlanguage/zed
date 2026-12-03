//! Exact McKay/nauty individualization-refinement canonicalizer with structural
//! twin collapse and `RegionHasher`-verified automorphism orbit pruning.
//!
//! Each Hopcroft/Paige-Tarjan equitable refinement pass runs in `O((k + E) log k)`
//! time; exact structural twin collapse and stabilizer orbit pruning avoid
//! exploring symmetric subtrees, while worst-case backtracking search remains
//! exact (potentially exponential on adversarial asymmetric high-regularity
//! graphs) with zero output-changing cutoffs or thresholds. Always computes the
//! exact lexicographically minimal `(trace, bodies)` canonical form and exact
//! `Aut(SCC)` orbit partition over the SCC, strictly α-invariant under any
//! `FuncId` permutation.

use std::cmp::Ordering;

use zed_ds::{DenseMap, UnionFind};
use zed_hash::Digest;

use crate::error::ZirError;
use crate::hash::scc::{PeerGraph, TiedSccScratch};
use crate::hash::scc_fast::{
    build_automorphism, check_twin_signatures, emit_orbit_digests, first_divergence,
    hash_perm_bodies,
};
use crate::hash::scc_part::Partition;
use crate::hash_region::RegionHasher;
use crate::ir::{FuncId, RegionId};

struct LeafCert {
    perm: Vec<usize>,
    bodies: Vec<Digest>,
    path: Vec<usize>,
    traces: Vec<Digest>,
}

struct SearchFrame {
    undo_mark: usize,
    choices: Vec<usize>,
    pruned: Vec<bool>,
    cursor: usize,
    explored: Vec<usize>,
    reordered: bool,
    last_gen_count: usize,
    last_explored_len: usize,
}

impl SearchFrame {
    fn new(undo_mark: usize, choices: Vec<usize>) -> Self {
        let n = choices.len();
        Self {
            undo_mark,
            choices,
            pruned: vec![false; n],
            cursor: 0,
            explored: Vec::new(),
            reordered: false,
            last_gen_count: 0,
            last_explored_len: 0,
        }
    }

    fn prune_with_stabilizer(&mut self, gens: &[Vec<usize>], fixed_prefix: &[usize], k: usize) {
        if self.explored.is_empty() || gens.is_empty() {
            return;
        }
        if self.last_gen_count == gens.len() && self.last_explored_len == self.explored.len() {
            return;
        }
        self.last_gen_count = gens.len();
        self.last_explored_len = self.explored.len();
        let mut stab_gens: Vec<&[usize]> = Vec::new();
        for g in gens {
            if fixed_prefix.iter().all(|&f| g[f] == f) {
                stab_gens.push(g);
            }
        }
        if stab_gens.is_empty() {
            return;
        }
        let mut in_orb = vec![false; k];
        let mut queue: Vec<usize> = Vec::with_capacity(self.choices.len());
        for &u in &self.explored {
            if !in_orb[u] {
                in_orb[u] = true;
                queue.push(u);
            }
        }
        let mut head = 0usize;
        while head < queue.len() {
            let x = queue[head];
            head += 1;
            for g in &stab_gens {
                let y = g[x];
                if !in_orb[y] {
                    in_orb[y] = true;
                    queue.push(y);
                }
            }
        }
        for (i, &c) in self.choices.iter().enumerate() {
            if in_orb[c] {
                self.pruned[i] = true;
            }
        }
    }
}

struct CanonSearch<'a, 'b> {
    graph: &'a PeerGraph,
    hasher: &'a mut RegionHasher<'b>,
    digests: &'a DenseMap<FuncId, Digest>,
    scratch: &'a mut TiedSccScratch,
    part: Partition,
    orbits: UnionFind,
    gens: Vec<Vec<usize>>,
    first_leaf: Option<LeafCert>,
    best_leaf: Option<LeafCert>,
    stack: Vec<SearchFrame>,
    cur_path: Vec<usize>,
    cur_traces: Vec<Digest>,
    in_cell_buf: Vec<bool>,
}

/// Computes exact canonical labeling and exact `Aut(SCC)` orbit digests for
/// any multi-edge tied SCC in `graph`.
pub(crate) fn canonicalize_nauty_scc(
    graph: &PeerGraph,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
    round: &mut Vec<(Digest, FuncId, RegionId)>,
) -> Result<(), ZirError> {
    let k = graph.fids.len();
    let mut part = Partition::from_base_ranks(graph);
    let _ = part.equitable_refine(graph);

    let mut search = CanonSearch {
        graph,
        hasher,
        digests,
        scratch,
        part,
        orbits: UnionFind::with_len(k),
        gens: Vec::new(),
        first_leaf: None,
        best_leaf: None,
        stack: Vec::new(),
        cur_path: Vec::new(),
        cur_traces: Vec::new(),
        in_cell_buf: vec![false; k],
    };
    search.collapse_twin_cells();
    if search.part.num_cells == k {
        let bodies = hash_perm_bodies(
            search.graph,
            &search.part.perm,
            search.hasher,
            search.digests,
            search.scratch,
        )?;
        let perm = search.part.perm.clone();
        emit_orbit_digests(search.graph, &perm, &bodies, &mut search.orbits, round);
        return Ok(());
    }
    search.run_dfs()?;
    if let Some(best) = search.best_leaf {
        emit_orbit_digests(
            search.graph,
            &best.perm,
            &best.bodies,
            &mut search.orbits,
            round,
        );
    }
    Ok(())
}

impl CanonSearch<'_, '_> {
    fn run_dfs(&mut self) -> Result<(), ZirError> {
        let k = self.graph.fids.len();
        if let Some(root_cid) = self.part.target_cell() {
            let root_choices = self.part.cell_verts(root_cid).to_vec();
            let mark = self.part.undo_mark();
            self.stack.push(SearchFrame::new(mark, root_choices));
        }
        while !self.stack.is_empty() {
            let depth = self.stack.len() - 1;
            self.maybe_reorder_root_next(depth);
            let next_choice = {
                let prefix = &self.cur_path[..depth.min(self.cur_path.len())];
                let frame = &mut self.stack[depth];
                frame.prune_with_stabilizer(&self.gens, prefix, k);
                while frame.cursor < frame.choices.len() && frame.pruned[frame.cursor] {
                    frame.cursor += 1;
                }
                if frame.cursor < frame.choices.len() {
                    let v = frame.choices[frame.cursor];
                    frame.cursor += 1;
                    frame.explored.push(v);
                    Some(v)
                } else {
                    None
                }
            };
            let Some(choice) = next_choice else {
                let Some(popped) = self.stack.pop() else {
                    break;
                };
                if !self.cur_path.is_empty() {
                    self.cur_path.pop();
                    self.cur_traces.pop();
                }
                self.part.undo_to(popped.undo_mark);
                continue;
            };

            let step_mark = self.part.undo_mark();
            self.part.individualize(choice);
            let step_trace = self.part.equitable_refine(self.graph);
            self.collapse_twin_cells();

            let (matches_first, cmp_best) = self.compare_branch_trace(depth, step_trace);
            if cmp_best == Ordering::Greater && !matches_first {
                self.part.undo_to(step_mark);
                continue;
            }
            if self.part.num_cells < k {
                self.cur_path.push(choice);
                self.cur_traces.push(step_trace);
                if let Some(next_cid) = self.part.target_cell() {
                    let next_choices = self.part.cell_verts(next_cid).to_vec();
                    self.stack.push(SearchFrame::new(step_mark, next_choices));
                }
                continue;
            }
            self.handle_discrete_leaf(depth, choice, step_trace, step_mark, cmp_best)?;
        }
        Ok(())
    }

    fn maybe_reorder_root_next(&mut self, depth: usize) {
        if depth != 0 {
            return;
        }
        let frame = &mut self.stack[0];
        if frame.reordered || frame.cursor != 1 {
            return;
        }
        let Some(first) = &self.first_leaf else {
            return;
        };
        frame.reordered = true;
        // Put the first refinement neighbor of `choices[0]` next so cyclic
        // symmetries immediately discover the +1 rotation generator on leaf 2.
        for &cand in first.perm.iter().skip(1) {
            if let Some(rel) = frame.choices[1..].iter().position(|&x| x == cand) {
                frame.choices.swap(1, 1 + rel);
                frame.pruned.swap(1, 1 + rel);
                break;
            }
        }
    }

    fn compare_branch_trace(&self, depth: usize, step_trace: Digest) -> (bool, Ordering) {
        let matches_first = self.first_leaf.as_ref().is_some_and(|f| {
            depth < f.traces.len()
                && self.cur_traces == f.traces[..depth]
                && step_trace == f.traces[depth]
        });
        let cmp_best = match &self.best_leaf {
            None => Ordering::Less,
            Some(best) => {
                let cmp_len = depth.min(best.traces.len());
                let mut ord = self.cur_traces[..cmp_len].cmp(&best.traces[..cmp_len]);
                if ord == Ordering::Equal {
                    ord = match best.traces.get(depth) {
                        Some(&bt) => step_trace.cmp(&bt),
                        None => Ordering::Greater,
                    };
                }
                ord
            }
        };
        (matches_first, cmp_best)
    }

    fn handle_discrete_leaf(
        &mut self,
        depth: usize,
        choice: usize,
        step_trace: Digest,
        step_mark: usize,
        cmp_best: Ordering,
    ) -> Result<(), ZirError> {
        let bodies = hash_perm_bodies(
            self.graph,
            &self.part.perm,
            self.hasher,
            self.digests,
            self.scratch,
        )?;
        let mut full_path = self.cur_path.clone();
        full_path.push(choice);
        let mut full_traces = self.cur_traces.clone();
        full_traces.push(step_trace);

        if self.first_leaf.is_none() {
            let perm = self.part.perm.clone();
            let cert = LeafCert {
                perm: perm.clone(),
                bodies: bodies.clone(),
                path: full_path.clone(),
                traces: full_traces.clone(),
            };
            self.first_leaf = Some(cert);
            self.best_leaf = Some(LeafCert {
                perm,
                bodies,
                path: full_path,
                traces: full_traces,
            });
            self.part.undo_to(step_mark);
            return Ok(());
        }
        if let Some(first) = &self.first_leaf
            && first.bodies == bodies
        {
            let sigma = build_automorphism(&first.perm, &self.part.perm);
            let fca = first_divergence(&first.path, &full_path).min(depth);
            self.register_automorphism(sigma, fca);
            self.jump_back_to(fca, step_mark);
            return Ok(());
        }
        self.compare_and_update_best(depth, bodies, full_path, full_traces, step_mark, cmp_best);
        Ok(())
    }

    fn compare_and_update_best(
        &mut self,
        depth: usize,
        bodies: Vec<Digest>,
        full_path: Vec<usize>,
        full_traces: Vec<Digest>,
        step_mark: usize,
        cmp_best: Ordering,
    ) {
        let Some(best) = &self.best_leaf else {
            self.part.undo_to(step_mark);
            return;
        };
        let trace_ord = if cmp_best == Ordering::Equal {
            full_traces.len().cmp(&best.traces.len())
        } else {
            cmp_best
        };
        match trace_ord.then_with(|| bodies.cmp(&best.bodies)) {
            Ordering::Less => {
                self.best_leaf = Some(LeafCert {
                    perm: self.part.perm.clone(),
                    bodies,
                    path: full_path,
                    traces: full_traces,
                });
                self.part.undo_to(step_mark);
            }
            Ordering::Equal => {
                let sigma = build_automorphism(&best.perm, &self.part.perm);
                let fca = first_divergence(&best.path, &full_path).min(depth);
                self.register_automorphism(sigma, fca);
                self.jump_back_to(fca, step_mark);
            }
            Ordering::Greater => self.part.undo_to(step_mark),
        }
    }

    fn register_automorphism(&mut self, sigma: Vec<usize>, fca: usize) {
        let k = self.graph.fids.len();
        for (u, &v) in sigma.iter().enumerate() {
            self.orbits.union(
                u32::try_from(u).unwrap_or(u32::MAX),
                u32::try_from(v).unwrap_or(u32::MAX),
            );
        }
        self.gens.push(sigma);
        for lvl in 0..=fca.min(self.stack.len().saturating_sub(1)) {
            let prefix = &self.cur_path[..lvl.min(self.cur_path.len())];
            self.stack[lvl].prune_with_stabilizer(&self.gens, prefix, k);
        }
    }

    fn jump_back_to(&mut self, fca: usize, step_mark: usize) {
        self.part.undo_to(step_mark);
        while self.stack.len() > fca + 1 {
            if let Some(popped) = self.stack.pop() {
                if !self.cur_path.is_empty() {
                    self.cur_path.pop();
                    self.cur_traces.pop();
                }
                self.part.undo_to(popped.undo_mark);
            }
        }
    }

    /// Collapses any current minimum-size target cell whose members are
    /// mathematically proven ZIR-exact structural twins (same `base_rank`,
    /// identical external exact-neighbor signatures, uniform dead-only internal
    /// edge pattern, zero complex dead calls).
    fn collapse_twin_cells(&mut self) {
        if self.graph.has_complex_dead {
            return;
        }
        while let Some(cid) = self.part.target_cell() {
            if !self.is_exact_twin_cell(cid) {
                break;
            }
            let s = self.part.cell_start[cid];
            let len = self.part.cell_len[cid];
            let rep = u32::try_from(self.part.perm[s]).unwrap_or(u32::MAX);
            for pos in s + 1..s + len {
                self.orbits
                    .union(rep, u32::try_from(self.part.perm[pos]).unwrap_or(u32::MAX));
            }
            self.part.split_cell_into_singletons(cid);
        }
    }

    fn is_exact_twin_cell(&mut self, cid: usize) -> bool {
        let s = self.part.cell_start[cid];
        let len = self.part.cell_len[cid];
        if len < 2 {
            return false;
        }
        let verts = &self.part.perm[s..s + len];
        for &v in verts {
            self.in_cell_buf[v] = true;
        }
        let ok = check_twin_signatures(self.graph, verts, &self.in_cell_buf);
        for &v in verts {
            self.in_cell_buf[v] = false;
        }
        ok
    }
}
