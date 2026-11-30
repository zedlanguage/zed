//! Same-pair integer pre-tightening (`O(m log m)`) and exact `O(V + E)` 2-SAT
//! half-integral rounding for [`crate::utvpi`].

use zed_ds::{DiGraph, Id, NodeId, tarjan_scc};
use zed_num::{Int, floor_div};

use crate::constraint::UtvpiConstraint;
use crate::interval::Interval;

#[derive(Clone, Copy, PartialEq, Eq)]
enum PairEdgeKind {
    Sum,
    NegSum,
    DiffAb,
    DiffBa,
}

/// Derives exact `2x <= c` and `-2x <= c` bounds from pairs of constraints over
/// the same unordered variable pair `{a, b}` using linear-time bucketed grouping.
pub(crate) fn tighten_same_pair_bounds(
    constraints: &[UtvpiConstraint],
    self_bounds: &mut [Interval],
) {
    let var_count = self_bounds.len();
    let mut counts = vec![0usize; var_count + 1];
    let mut has_sum_or_neg = false;
    let mut has_diff = false;
    for c in constraints {
        if let Some((a, _)) = ordered_pair_key(c) {
            counts[a + 1] += 1;
            match c {
                UtvpiConstraint::Diff { .. } => has_diff = true,
                _ => has_sum_or_neg = true,
            }
        }
    }
    if !has_diff || !has_sum_or_neg {
        return;
    }
    for i in 1..=var_count {
        counts[i] += counts[i - 1];
    }
    let total = counts[var_count];
    let mut cursor = counts[..var_count].to_vec();
    let mut entries: Vec<(u32, PairEdgeKind, &Int)> =
        vec![(0, PairEdgeKind::Sum, &ZERO_INT); total];
    for c in constraints {
        if let Some((a, b, kind, bound)) = pair_entry(c) {
            let slot = cursor[a];
            cursor[a] += 1;
            entries[slot] = (b, kind, bound);
        }
    }

    let two = Int::from(2);
    for a in 0..var_count {
        let bucket = &mut entries[counts[a]..counts[a + 1]];
        if bucket.len() < 2 {
            continue;
        }
        bucket.sort_unstable_by_key(|e| e.0);
        let mut i = 0;
        while i < bucket.len() {
            let b = bucket[i].0;
            let (mut min_s, mut min_n, mut min_ab, mut min_ba): (
                Option<&Int>,
                Option<&Int>,
                Option<&Int>,
                Option<&Int>,
            ) = (None, None, None, None);
            while i < bucket.len() && bucket[i].0 == b {
                let slot = match bucket[i].1 {
                    PairEdgeKind::Sum => &mut min_s,
                    PairEdgeKind::NegSum => &mut min_n,
                    PairEdgeKind::DiffAb => &mut min_ab,
                    PairEdgeKind::DiffBa => &mut min_ba,
                };
                if slot.is_none_or(|cur| bucket[i].2 < cur) {
                    *slot = Some(bucket[i].2);
                }
                i += 1;
            }
            apply_pair_tightening(
                a,
                b as usize,
                &two,
                (min_s, min_n, min_ab, min_ba),
                self_bounds,
            );
        }
    }
}

static ZERO_INT: Int = Int::zero();

fn ordered_pair_key(c: &UtvpiConstraint) -> Option<(usize, u32)> {
    match c {
        UtvpiConstraint::Sum { x, y, .. }
        | UtvpiConstraint::NegSum { x, y, .. }
        | UtvpiConstraint::Diff { x, y, .. }
            if x != y =>
        {
            if x.0 < y.0 {
                Some((x.0 as usize, y.0))
            } else {
                Some((y.0 as usize, x.0))
            }
        }
        _ => None,
    }
}

fn pair_entry(c: &UtvpiConstraint) -> Option<(usize, u32, PairEdgeKind, &Int)> {
    match c {
        UtvpiConstraint::Sum { x, y, bound } if x != y => {
            let (a, b) = if x.0 < y.0 { (x.0, y.0) } else { (y.0, x.0) };
            Some((a as usize, b, PairEdgeKind::Sum, bound))
        }
        UtvpiConstraint::NegSum { x, y, bound } if x != y => {
            let (a, b) = if x.0 < y.0 { (x.0, y.0) } else { (y.0, x.0) };
            Some((a as usize, b, PairEdgeKind::NegSum, bound))
        }
        UtvpiConstraint::Diff { x, y, bound } if x != y => {
            if x.0 < y.0 {
                Some((x.0 as usize, y.0, PairEdgeKind::DiffAb, bound))
            } else {
                Some((y.0 as usize, x.0, PairEdgeKind::DiffBa, bound))
            }
        }
        _ => None,
    }
}

pub(crate) fn update_min(slot: &mut Option<Int>, val: &Int) {
    if slot.as_ref().is_none_or(|cur| val < cur) {
        *slot = Some(val.clone());
    }
}

fn apply_pair_tightening(
    a: usize,
    b: usize,
    two: &Int,
    mins: (Option<&Int>, Option<&Int>, Option<&Int>, Option<&Int>),
    self_bounds: &mut [Interval],
) {
    let (min_s, min_n, min_ab, min_ba) = mins;
    if let (Some(s), Some(d)) = (min_s, min_ab) {
        let hi = floor_div(&s.add(d), two).unwrap_or_default();
        self_bounds[a] = self_bounds[a].meet(&Interval::at_most(hi));
    }
    if let (Some(s), Some(d)) = (min_s, min_ba) {
        let hi = floor_div(&s.add(d), two).unwrap_or_default();
        self_bounds[b] = self_bounds[b].meet(&Interval::at_most(hi));
    }
    if let (Some(n), Some(d)) = (min_n, min_ba) {
        let lo = floor_div(&n.add(d), two).unwrap_or_default().neg();
        self_bounds[a] = self_bounds[a].meet(&Interval::at_least(lo));
    }
    if let (Some(n), Some(d)) = (min_n, min_ab) {
        let lo = floor_div(&n.add(d), two).unwrap_or_default().neg();
        self_bounds[b] = self_bounds[b].meet(&Interval::at_least(lo));
    }
}

/// Constructs an exact integer model from doubled potentials `p` via `O(V + E)`
/// 2-SAT over tight constraints between half-integral (`odd q_i`) variables.
///
/// Soundness & completeness theorem:
/// - Any 2-SAT assignment yields `x_i = floor(q_i / 2) + b_i` satisfying every
///   UTVPI constraint.
/// - Any 2-SAT contradiction yields tight paths `b_v ->* !b_v` and `!b_v ->* b_v`
///   proving `2 x_v <= 2 m_v + 1` and `-2 x_v <= -(2 m_v + 1)` over `Z^n`, hence
///   the UTVPI system has zero integer solutions (`None` -> `UtvpiSolution::Unsat`).
pub(crate) fn solve_integer_model_2sat(
    var_count: usize,
    constraints: &[UtvpiConstraint],
    potentials: &[Int],
) -> Option<Vec<Int>> {
    let two = Int::from(2);
    let mut q: Vec<Int> = Vec::with_capacity(var_count);
    let mut model: Vec<Int> = Vec::with_capacity(var_count);
    let mut odd_slot: Vec<Option<u32>> = vec![None; var_count];
    let mut odd_vars: Vec<usize> = Vec::new();

    for i in 0..var_count {
        let qi = potentials[2 * i].sub(&potentials[2 * i + 1]);
        let fi = floor_div(&qi, &two).unwrap_or_default();
        if qi.rem_positive(&two).is_ok_and(|r| !r.is_zero()) {
            let slot = u32::try_from(odd_vars.len()).unwrap_or(u32::MAX);
            odd_slot[i] = Some(slot);
            odd_vars.push(i);
        }
        q.push(qi);
        model.push(fi);
    }
    if odd_vars.is_empty() {
        return Some(model);
    }

    let mut imp_edges: Vec<(NodeId, NodeId)> = Vec::new();
    for c in constraints {
        push_tight_2sat_edges(c, &q, &odd_slot, &two, &mut imp_edges);
    }
    let graph = DiGraph::from_edges(odd_vars.len() * 2, &imp_edges);
    let scc = tarjan_scc(&graph);

    for (slot, &var_idx) in odd_vars.iter().enumerate() {
        let comp_true = scc.component_of[2 * slot];
        let comp_false = scc.component_of[2 * slot + 1];
        if comp_true == comp_false {
            return None;
        }
        if comp_true < comp_false {
            model[var_idx] = model[var_idx].add(&Int::one());
        }
    }
    Some(model)
}

fn push_tight_2sat_edges(
    c: &UtvpiConstraint,
    q: &[Int],
    odd_slot: &[Option<u32>],
    two: &Int,
    edges: &mut Vec<(NodeId, NodeId)>,
) {
    match c {
        UtvpiConstraint::Diff { x, y, bound } => {
            if let (Some(sx), Some(sy)) = (odd_slot[x.index()], odd_slot[y.index()])
                && q[x.index()].sub(&q[y.index()]) == bound.mul(two)
            {
                edges.push((NodeId(2 * sx), NodeId(2 * sy)));
                edges.push((NodeId(2 * sy + 1), NodeId(2 * sx + 1)));
            }
        }
        UtvpiConstraint::Sum { x, y, bound } => {
            if let (Some(sx), Some(sy)) = (odd_slot[x.index()], odd_slot[y.index()])
                && q[x.index()].add(&q[y.index()]) == bound.mul(two)
            {
                edges.push((NodeId(2 * sx), NodeId(2 * sy + 1)));
                edges.push((NodeId(2 * sy), NodeId(2 * sx + 1)));
            }
        }
        UtvpiConstraint::NegSum { x, y, bound } => {
            if let (Some(sx), Some(sy)) = (odd_slot[x.index()], odd_slot[y.index()])
                && q[x.index()].neg().sub(&q[y.index()]) == bound.mul(two)
            {
                edges.push((NodeId(2 * sx + 1), NodeId(2 * sy)));
                edges.push((NodeId(2 * sy + 1), NodeId(2 * sx)));
            }
        }
        UtvpiConstraint::Upper { .. } | UtvpiConstraint::Lower { .. } => {}
    }
}
