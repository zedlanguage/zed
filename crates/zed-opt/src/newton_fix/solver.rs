//! Tarjan-SCC Newtonian fixpoint solver, `O(c^3)` Lehmann Kleene matrix closure,
//! `O((V + E) log V)` Knuth–Dijkstra selective-superior solver, and reference
//! Kleene iteration (`R7-02a/cost-extract`, `[Newton]` / `[KnuthDijkstra]` / `[Kerr]`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};

use super::poly::{NewtonConfig, NewtonError, NewtonReport, PolySystem, PolyVar};
use super::semiring::{IdempotentSemiring, SelectiveSuperiorSemiring};
use super::tropical_exact::{
    kleene_star_matrix_tropical_i128, solve_kleene_naive_tropical_i128, solve_newton_tropical_i128,
};
use super::workspace::{
    NewtonWorkspace, kleene_star_matrix_with_scratch, solve_newton_scc_with_workspace,
};

/// Computes the exact Kleene star closure `A* = I ⊕ A ⊕ A^2 ⊕ ...` of a flat
/// row-major `dim × dim` matrix over any closed [`IdempotentSemiring`] in
/// `O(dim^3)` time (Lehmann's algorithm with alias-free pivot snapshots).
///
/// Fails closed with [`NewtonError::MatrixDimMismatch`] when `mat.len() != dim * dim`.
pub fn kleene_star_matrix<S: IdempotentSemiring>(
    mat: &mut [S],
    dim: usize,
) -> Result<(), NewtonError> {
    if dim.checked_mul(dim) != Some(mat.len()) {
        return Err(NewtonError::MatrixDimMismatch {
            dim,
            len: mat.len(),
        });
    }
    if S::from_tropical_signed_i128(None).is_some() {
        kleene_star_matrix_tropical_i128(mat, dim)?;
    } else {
        let mut row_k = Vec::new();
        let mut col_k = Vec::new();
        kleene_star_matrix_with_scratch(mat, dim, &mut row_k, &mut col_k);
    }
    Ok(())
}

pub(super) fn kleene_star_matrix_valid<S: IdempotentSemiring>(mat: &mut [S], dim: usize) {
    let mut ws = NewtonWorkspace::new();
    kleene_star_matrix_with_scratch(mat, dim, &mut ws.col_k, &mut ws.row_k);
}

/// Solves a polynomial equation system over any [`IdempotentSemiring`] using
/// Tarjan-SCC block-triangular decomposition (`zed_ds::tarjan_scc`) and
/// Esparza–Kiefer–Luttenberger Newtonian fixpoint iteration (`[Newton]`).
///
/// Acyclic singleton SCCs evaluate directly in `O(|eq|)` time; cyclic SCCs of
/// dimension `c <= config.max_scc_dim` converge in `<= c + 1` rounds via
/// `v^(k+1) = v^(k) ⊕ (DF(v^(k)))* · F(v^(k))`.
pub fn solve_newton<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    config: NewtonConfig,
) -> Result<(Vec<S>, NewtonReport), NewtonError> {
    config.validate()?;
    sys.validate()?;
    let n = sys.num_vars();
    if n == 0 {
        return Ok((
            Vec::new(),
            NewtonReport {
                rounds: 0,
                scc_count: 0,
                max_scc_dim: 0,
                converged: true,
            },
        ));
    }

    if S::from_tropical_signed_i128(None).is_some() {
        return solve_newton_tropical_i128(sys, config);
    }

    let (graph, has_self_loop) = build_dep_graph(sys);
    let scc = tarjan_scc(&graph);
    let mut values = vec![S::zero(); n];
    let mut global_to_local = vec![u32::MAX; n];
    let mut ws = NewtonWorkspace::new();
    let mut max_rounds = 0usize;
    let mut max_scc_dim = 0usize;
    let mut converged = true;

    for comp in &scc.components {
        let c = comp.len();
        max_scc_dim = max_scc_dim.max(c);
        if c > config.max_scc_dim {
            return Err(NewtonError::SccDimExceeded {
                dim: c,
                limit: config.max_scc_dim,
            });
        }
        if c == 1 && !has_self_loop[comp[0].index()] {
            let u = comp[0].index();
            values[u] = sys.eval_var_at(u, &values);
            max_rounds = max_rounds.max(1);
            continue;
        }
        let (scc_rounds, scc_conv) = solve_cyclic_scc(
            sys,
            comp,
            &mut global_to_local,
            &mut values,
            config,
            &mut ws,
        );
        max_rounds = max_rounds.max(scc_rounds);
        converged &= scc_conv;
    }

    Ok((
        values,
        NewtonReport {
            rounds: max_rounds,
            scc_count: scc.components.len(),
            max_scc_dim,
            converged,
        },
    ))
}

fn solve_cyclic_scc<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    comp: &[NodeId],
    global_to_local: &mut [u32],
    values: &mut [S],
    config: NewtonConfig,
    ws: &mut NewtonWorkspace<S>,
) -> (usize, bool) {
    ws.comp_vars.clear();
    ws.comp_vars.extend(comp.iter().map(|id| id.index()));
    ws.comp_vars.sort_unstable();
    for (local, &u) in ws.comp_vars.iter().enumerate() {
        global_to_local[u] = u32::try_from(local).unwrap_or(u32::MAX);
    }
    let comp_vars = std::mem::take(&mut ws.comp_vars);
    let res = solve_newton_scc_with_workspace(sys, &comp_vars, global_to_local, values, config, ws);
    for &u in &comp_vars {
        global_to_local[u] = u32::MAX;
    }
    ws.comp_vars = comp_vars;
    res
}

fn build_dep_graph<S: IdempotentSemiring>(sys: &PolySystem<S>) -> (zed_ds::DiGraph, Vec<bool>) {
    let n = sys.num_vars();
    let mut gb = DiGraphBuilder::with_nodes(n);
    let mut has_self_loop = vec![false; n];
    for (u, eq) in sys.equations().iter().enumerate() {
        let u_node = NodeId(u32::try_from(u).unwrap_or(u32::MAX));
        for term in &eq.terms {
            if term.coeff.is_zero() {
                continue;
            }
            for &var in &term.vars {
                let v = var.0 as usize;
                if v == u {
                    has_self_loop[u] = true;
                }
                gb.add_edge(u_node, NodeId(var.0));
            }
        }
    }
    (gb.build(), has_self_loop)
}

struct IndexedMinHeap {
    heap: Vec<usize>,
    pos: Vec<usize>,
}

impl IndexedMinHeap {
    fn new(n: usize) -> Self {
        Self {
            heap: Vec::with_capacity(n),
            pos: vec![usize::MAX; n],
        }
    }

    #[inline]
    fn is_better<S: SelectiveSuperiorSemiring>(best: &[S], a: usize, b: usize) -> bool {
        match best[a].cmp_better(&best[b]) {
            Ordering::Less => true,
            Ordering::Greater => false,
            Ordering::Equal => a < b,
        }
    }

    fn push_or_decrease<S: SelectiveSuperiorSemiring>(&mut self, var: usize, best: &[S]) {
        let mut idx = self.pos[var];
        if idx == usize::MAX {
            idx = self.heap.len();
            self.heap.push(var);
            self.pos[var] = idx;
        }
        while idx > 0 {
            let parent = (idx - 1) / 2;
            let p_var = self.heap[parent];
            if Self::is_better(best, var, p_var) {
                self.heap[idx] = p_var;
                self.pos[p_var] = idx;
                idx = parent;
            } else {
                break;
            }
        }
        self.heap[idx] = var;
        self.pos[var] = idx;
    }

    fn pop<S: SelectiveSuperiorSemiring>(&mut self, best: &[S]) -> Option<usize> {
        let last = self.heap.pop()?;
        if self.heap.is_empty() {
            self.pos[last] = usize::MAX;
            return Some(last);
        }
        let top = self.heap[0];
        self.pos[top] = usize::MAX;
        let len = self.heap.len();
        let mut idx = 0;
        loop {
            let left = idx * 2 + 1;
            if left >= len {
                break;
            }
            let right = left + 1;
            let child = if right < len && Self::is_better(best, self.heap[right], self.heap[left]) {
                right
            } else {
                left
            };
            let c_var = self.heap[child];
            if Self::is_better(best, c_var, last) {
                self.heap[idx] = c_var;
                self.pos[c_var] = idx;
                idx = child;
            } else {
                break;
            }
        }
        self.heap[idx] = last;
        self.pos[last] = idx;
        Some(top)
    }
}

struct SelectiveWaiters {
    term_owner: Vec<usize>,
    term_idx_in_eq: Vec<usize>,
    term_rem: Vec<usize>,
    offsets: Vec<usize>,
    targets: Vec<usize>,
}

fn for_each_unique_var(vars: &[PolyVar], scratch: &mut Vec<usize>, mut f: impl FnMut(usize)) {
    if vars.len() == 1 {
        f(vars[0].0 as usize);
    } else if vars.len() == 2 {
        f(vars[0].0 as usize);
        if vars[1] != vars[0] {
            f(vars[1].0 as usize);
        }
    } else {
        scratch.clear();
        scratch.extend(vars.iter().map(|v| v.0 as usize));
        scratch.sort_unstable();
        scratch.dedup();
        for &v in scratch.iter() {
            f(v);
        }
    }
}

/// Solves a polynomial equation system over any [`SelectiveSuperiorSemiring`]
/// in strictly `O((V + E) log V)` time via Knuth–Dijkstra single-settle
/// best-first propagation (`[KnuthDijkstra]`) with an indexed decrease-key
/// min-heap (`O(V)` queue space, zero stale entries) and 2-pass flat CSR waiters.
pub fn solve_selective_superior<S: SelectiveSuperiorSemiring>(
    sys: &PolySystem<S>,
) -> Result<Vec<S>, NewtonError> {
    sys.validate()?;
    let n = sys.num_vars();
    let mut best = vec![S::zero(); n];
    let mut settled = vec![false; n];
    let mut heap = IndexedMinHeap::new(n);
    let mut w = build_selective_waiters(sys, &mut best, &mut heap);

    while let Some(u) = heap.pop(&best) {
        settled[u] = true;
        for &flat_id in &w.targets[w.offsets[u]..w.offsets[u + 1]] {
            w.term_rem[flat_id] -= 1;
            if w.term_rem[flat_id] == 0 {
                let owner = w.term_owner[flat_id];
                if settled[owner] {
                    continue;
                }
                let term = &sys.equations()[owner].terms[w.term_idx_in_eq[flat_id]];
                let t_val = term.eval_at(&best);
                if !t_val.is_zero() && t_val.cmp_better(&best[owner]) == Ordering::Less {
                    best[owner] = t_val;
                    heap.push_or_decrease(owner, &best);
                }
            }
        }
    }

    Ok(best)
}

fn build_selective_waiters<S: SelectiveSuperiorSemiring>(
    sys: &PolySystem<S>,
    best: &mut [S],
    heap: &mut IndexedMinHeap,
) -> SelectiveWaiters {
    let n = sys.num_vars();
    let total_terms: usize = sys.equations().iter().map(|e| e.terms.len()).sum();
    let mut term_owner = Vec::with_capacity(total_terms);
    let mut term_idx_in_eq = Vec::with_capacity(total_terms);
    let mut term_rem = Vec::with_capacity(total_terms);
    let mut deg = vec![0usize; n];
    let mut scratch: Vec<usize> = Vec::new();

    for (u, eq) in sys.equations().iter().enumerate() {
        for (ti, term) in eq.terms.iter().enumerate() {
            if term.coeff.is_zero() {
                continue;
            }
            if term.vars.is_empty() {
                if term.coeff.cmp_better(&best[u]) == Ordering::Less {
                    best[u] = term.coeff.clone();
                    heap.push_or_decrease(u, best);
                }
                continue;
            }
            term_owner.push(u);
            term_idx_in_eq.push(ti);
            let mut uniq_count = 0usize;
            for_each_unique_var(&term.vars, &mut scratch, |v| {
                deg[v] += 1;
                uniq_count += 1;
            });
            term_rem.push(uniq_count);
        }
    }

    let mut offsets = vec![0usize; n + 1];
    for v in 0..n {
        offsets[v + 1] = offsets[v] + deg[v];
    }
    let mut targets = vec![0usize; offsets[n]];
    deg.copy_from_slice(&offsets[..n]);
    for (flat_id, (&owner, &ti)) in term_owner.iter().zip(&term_idx_in_eq).enumerate() {
        let term = &sys.equations()[owner].terms[ti];
        for_each_unique_var(&term.vars, &mut scratch, |v| {
            targets[deg[v]] = flat_id;
            deg[v] += 1;
        });
    }

    SelectiveWaiters {
        term_owner,
        term_idx_in_eq,
        term_rem,
        offsets,
        targets,
    }
}

/// Reference naive Kleene fixpoint iteration (`v^(k+1) = F(v^(k))`) for
/// differential cross-checking and round-count acceleration verification.
pub fn solve_kleene_naive<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    max_rounds: usize,
) -> Result<(Vec<S>, NewtonReport), NewtonError> {
    if max_rounds == 0 {
        return Err(NewtonError::InvalidConfig {
            field: "max_rounds",
        });
    }
    sys.validate()?;
    let n = sys.num_vars();
    if S::from_tropical_signed_i128(None).is_some() {
        return solve_kleene_naive_tropical_i128(sys, max_rounds);
    }
    let mut values = vec![S::zero(); n];
    let mut rounds = 0usize;
    while rounds < max_rounds {
        rounds += 1;
        let next = sys.eval_at(&values);
        if next == values {
            return Ok((
                values,
                NewtonReport {
                    rounds,
                    scc_count: usize::from(n > 0),
                    max_scc_dim: n,
                    converged: true,
                },
            ));
        }
        values = next;
    }
    let converged = sys.eval_at(&values) == values;
    Ok((
        values,
        NewtonReport {
            rounds,
            scc_count: usize::from(n > 0),
            max_scc_dim: n,
            converged,
        },
    ))
}
