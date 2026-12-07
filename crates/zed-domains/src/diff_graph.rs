//! Exact sparse difference-constraint solver (`x_j - x_i <= c` and unary bounds).
//!
//! Solves systems of difference constraints (`x_j - x_i <= c`) and unary bounds
//! (`lo <= x_i <= hi`) using `zed_ds::{DiGraph, tarjan_scc}`:
//! - Unary bounds are decoupled from binary variable SCCs so per-variable
//!   `[lo, hi]` ranges never merge independent variables into a coupled cycle.
//! - Acyclic (DAG) SCCs: exact `O(V + E)` topological shortest paths.
//! - Simple single-cycle SCCs (`|E_C| == |C|`, including equality chains `x == y`):
//!   exact `O(|C|)` cycle-sum check + 2-pass exact potential propagation.
//! - Non-negative-weight SCCs: exact `O((|C| + |E_C|) log |C|)` Dijkstra.
//! - Multi-cycle negative-weight SCCs: strictly `O(|C| + |E_C|)` non-positive-subgraph
//!   pass certifying negative-cycle freedom (or emitting a verified
//!   [`DiffUnsatWitness::NegativeCycle`]) and computing Johnson potentials so
//!   bound/model passes run in `O((|C| + |E_C|) log |C|)` Dijkstra, or returning
//!   [`DomainRefusal::coupled_dense_system`] when mixed-sign edges remain violated.

use zed_ds::{DiGraph, NodeId, SccResult, tarjan_scc};
use zed_num::Int;

use crate::bound::Bound;
use crate::constraint::{DiffConstraint, VarId};
use crate::diff_scc::{SccFailure, SccSchedule, prepare_sccs, propagate_scc_potentials};
use crate::interval::Interval;
use crate::refusal::DomainRefusal;

/// Concrete witness explaining why a [`DiffGraph`] system is unsatisfiable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DiffUnsatWitness {
    /// A directed cycle of variable vertices `cycle[0] -> cycle[1] -> ... -> cycle[0]`
    /// whose difference-edge weights sum to `total_weight < 0`.
    NegativeCycle {
        /// Ordered vertex sequence along the negative cycle (non-empty).
        cycle: Vec<VarId>,
        /// Strictly negative sum of edge weights around `cycle`.
        total_weight: Int,
    },
    /// Contradictory unary bounds (`lo > hi`) inferred for `var` after propagation
    /// (equivalently a negative cycle through the implicit zero reference node).
    BoundConflict {
        /// Variable whose tightened lower bound exceeds its tightened upper bound.
        var: VarId,
        /// Tightened lower bound.
        lo: Int,
        /// Tightened upper bound.
        hi: Int,
    },
}

/// Outcome of solving a [`DiffGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DiffSolution {
    /// Constraints are mathematically unsatisfiable, carrying a verified witness.
    Unsat(DiffUnsatWitness),
    /// Constraints are satisfiable with canonical integer `model` and tightened
    /// unary [`Interval`] `bounds` for every variable `0..var_count`.
    Sat {
        /// Tightened per-variable integer intervals inferred from the system.
        bounds: Vec<Interval>,
        /// Deterministic canonical satisfying integer assignment (verified).
        model: Vec<Int>,
    },
}

/// Sparse difference-constraint system over `0..var_count`.
#[derive(Clone, Debug, Default)]
pub struct DiffGraph {
    var_count: usize,
    constraints: Vec<DiffConstraint>,
}

/// Decoupled unary bounds and deduplicated binary edges over `0..var_count`.
struct DiffSystem {
    unary_hi: Vec<Option<Int>>,
    unary_neg_lo: Vec<Option<Int>>,
    edges: Vec<(u32, u32, Int)>,
}

/// Flat CSR weighted graph built deterministically from deduplicated edges.
pub(crate) struct WeightedCsr {
    graph: DiGraph,
    offsets: Vec<usize>,
    weights: Vec<Int>,
}

impl WeightedCsr {
    pub(crate) fn outgoing(&self, u: NodeId) -> impl Iterator<Item = (NodeId, &Int)> {
        let idx = u.index();
        let succs = self.graph.successors(u);
        let start = self.offsets[idx];
        let end = self.offsets[idx + 1];
        succs.iter().copied().zip(self.weights[start..end].iter())
    }
}

impl DiffGraph {
    /// Creates an empty difference-constraint system for `var_count` variables.
    #[must_use]
    pub const fn new(var_count: usize) -> Self {
        Self {
            var_count,
            constraints: Vec::new(),
        }
    }

    /// Returns the number of declared variables.
    #[must_use]
    pub const fn var_count(&self) -> usize {
        self.var_count
    }

    /// Appends a constraint, checking that all referenced variables are in bounds.
    pub fn add(&mut self, constraint: DiffConstraint) -> Result<(), DomainRefusal> {
        match &constraint {
            DiffConstraint::Diff { to, from, .. } => {
                self.check_var(to.0)?;
                self.check_var(from.0)?;
            }
            DiffConstraint::Upper { var, .. } | DiffConstraint::Lower { var, .. } => {
                self.check_var(var.0)?;
            }
        }
        self.constraints.push(constraint);
        Ok(())
    }

    /// Appends a constraint whose variable indices have already been validated
    /// to lie within `0..self.var_count`.
    pub(crate) fn push_checked(&mut self, constraint: DiffConstraint) {
        self.constraints.push(constraint);
    }

    fn check_var(&self, raw: u32) -> Result<(), DomainRefusal> {
        if (raw as usize) >= self.var_count {
            Err(DomainRefusal::var_out_of_bounds(raw, self.var_count))
        } else {
            Ok(())
        }
    }

    /// Solves the difference-constraint system exactly, returning either a
    /// verified satisfying model + tightened bounds or an unsatisfiability witness.
    pub fn solve(&self) -> Result<DiffSolution, DomainRefusal> {
        let sys = match extract_system(self.var_count, &self.constraints) {
            Ok(s) => s,
            Err(witness) => return Ok(DiffSolution::Unsat(witness)),
        };
        let fwd = build_weighted_csr(self.var_count, &sys.edges);
        let scc = tarjan_scc(&fwd.graph);
        let schedule = match prepare_sccs(&fwd, &scc, self.var_count) {
            Ok(s) => s,
            Err(SccFailure::Witness(witness)) => return Ok(DiffSolution::Unsat(witness)),
            Err(SccFailure::Refused(refusal)) => return Err(refusal),
        };
        let rev_edges: Vec<(u32, u32, Int)> = sys
            .edges
            .iter()
            .map(|(u, v, w)| (*v, *u, w.clone()))
            .collect();
        let rev = build_weighted_csr(self.var_count, &rev_edges);

        // Pass 1 & 2: exact tight upper (`hi*`) and lower (`lo*`) bounds.
        let mut dist_hi = sys.unary_hi;
        propagate_scc_potentials(&fwd, &scc, &schedule, true, &mut dist_hi);
        let mut dist_neg_lo = sys.unary_neg_lo;
        propagate_scc_potentials(&rev, &scc, &schedule, false, &mut dist_neg_lo);

        let mut bounds = Vec::with_capacity(self.var_count);
        for v in 0..self.var_count {
            let lo = dist_neg_lo[v]
                .as_ref()
                .map_or(Bound::NegInf, |d| Bound::Finite(d.neg()));
            let hi = dist_hi[v]
                .as_ref()
                .map_or(Bound::PosInf, |d| Bound::Finite(d.clone()));
            if let (Bound::Finite(lo_i), Bound::Finite(hi_i)) = (&lo, &hi)
                && lo_i > hi_i
            {
                return Ok(DiffSolution::Unsat(DiffUnsatWitness::BoundConflict {
                    var: VarId(u32::try_from(v).unwrap_or(u32::MAX)),
                    lo: lo_i.clone(),
                    hi: hi_i.clone(),
                }));
            }
            bounds.push(Interval::closed(lo, hi));
        }

        // Pass 3 & 4: exact integer model satisfying all unary + binary constraints.
        let model = extract_model(&fwd, &rev, &scc, &schedule, &dist_hi, &dist_neg_lo);
        Ok(DiffSolution::Sat { bounds, model })
    }
}

fn extract_system(
    var_count: usize,
    constraints: &[DiffConstraint],
) -> Result<DiffSystem, DiffUnsatWitness> {
    let mut unary_hi: Vec<Option<Int>> = vec![None; var_count];
    let mut unary_neg_lo: Vec<Option<Int>> = vec![None; var_count];
    let mut raw: Vec<(u32, u32, Int)> = Vec::with_capacity(constraints.len());
    for c in constraints {
        match c {
            DiffConstraint::Diff { to, from, bound } => {
                raw.push((from.0, to.0, bound.clone()));
            }
            DiffConstraint::Upper { var, bound } => {
                relax_edge(&mut unary_hi, var.0 as usize, bound.clone());
            }
            DiffConstraint::Lower { var, bound } => {
                relax_edge(&mut unary_neg_lo, var.0 as usize, bound.neg());
            }
        }
    }
    raw.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut edges: Vec<(u32, u32, Int)> = Vec::with_capacity(raw.len());
    for (u, v, w) in raw {
        if u == v {
            if w.is_negative() {
                return Err(DiffUnsatWitness::NegativeCycle {
                    cycle: vec![VarId(u)],
                    total_weight: w,
                });
            }
            continue;
        }
        if let Some((lu, lv, _)) = edges.last()
            && *lu == u
            && *lv == v
        {
            continue;
        }
        edges.push((u, v, w));
    }
    Ok(DiffSystem {
        unary_hi,
        unary_neg_lo,
        edges,
    })
}

fn extract_model(
    fwd: &WeightedCsr,
    rev: &WeightedCsr,
    scc: &SccResult,
    schedule: &SccSchedule,
    dist_hi: &[Option<Int>],
    dist_neg_lo: &[Option<Int>],
) -> Vec<Int> {
    let n = dist_hi.len();
    let mut neg_m: Vec<Option<Int>> = Vec::with_capacity(n);
    for v in 0..n {
        let seed = match &dist_hi[v] {
            Some(hi) => Some(hi.neg()),
            None => dist_neg_lo[v].clone(),
        };
        neg_m.push(seed);
    }
    propagate_scc_potentials(rev, scc, schedule, false, &mut neg_m);

    let mut m: Vec<Option<Int>> = neg_m
        .into_iter()
        .map(|entry| Some(entry.map_or_else(Int::zero, |d| d.neg())))
        .collect();
    propagate_scc_potentials(fwd, scc, schedule, true, &mut m);
    m.into_iter()
        .map(|entry| entry.unwrap_or_else(Int::zero))
        .collect()
}

pub(crate) fn build_weighted_csr(node_count: usize, edges: &[(u32, u32, Int)]) -> WeightedCsr {
    let pairs: Vec<(NodeId, NodeId)> = edges
        .iter()
        .map(|&(u, v, _)| (NodeId(u), NodeId(v)))
        .collect();
    let graph = DiGraph::from_edges(node_count, &pairs);
    let mut offsets = vec![0usize; node_count + 1];
    for &(u, _, _) in edges {
        offsets[u as usize + 1] += 1;
    }
    for i in 1..=node_count {
        offsets[i] += offsets[i - 1];
    }
    let mut cursor = offsets[..node_count].to_vec();
    let mut weights = vec![Int::zero(); edges.len()];
    for (u, _, w) in edges {
        let slot = cursor[*u as usize];
        cursor[*u as usize] += 1;
        weights[slot] = w.clone();
    }
    WeightedCsr {
        graph,
        offsets,
        weights,
    }
}

pub(crate) fn relax_edge(dist: &mut [Option<Int>], target: usize, cand: Int) -> bool {
    match &dist[target] {
        Some(cur) if *cur <= cand => false,
        _ => {
            dist[target] = Some(cand);
            true
        }
    }
}
