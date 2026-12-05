//! Deterministic content-addressed `Reduction(E, R, V)` fixpoint engine
//! (`design/04-04 §2.2`).
//!
//! Reductions always execute in canonical ascending [`ReductionId`] digest
//! order — 100% independent of declaration or registration order — with an
//! exact finite-lattice descending-chain convergence proof and fail-closed
//! non-monotone / non-reductive refusal.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_types::{FacetId, FacetRegistry, FiniteLattice, ReductionDef, ReductionId};

use super::E_FACET_REDUCTION_NON_MONOTONE;

/// Output of [`apply_reductions`] containing the converged per-facet lattice
/// state, pass count, exact applied reduction trace, and proven descent bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReductionReport {
    /// Converged lattice element index for each active facet.
    pub state: FastHashMap<FacetId, u16>,
    /// Number of sweep iterations performed until stabilization.
    pub iterations: usize,
    /// Exact sequence of [`ReductionId`]s that produced a strict downward refinement.
    pub applied: Vec<ReductionId>,
    /// Exact theoretical upper bound `sum(|E_f| - 1)` on strict lattice descents.
    pub max_possible_descents: usize,
}

/// Checks `reduceMono` on `red` against `of_lat` and `from_lat`:
/// `(of_lat.le(e, e2) && from_lat.le(r, r2)) => of_lat.le(reduce(e, r), reduce(e2, r2))`.
#[must_use]
pub fn is_reduction_monotone(
    red: &ReductionDef,
    of_lat: &FiniteLattice,
    from_lat: &FiniteLattice,
) -> bool {
    let e_n = of_lat.len() as u16;
    let r_n = from_lat.len() as u16;
    if red.of_len != e_n || red.from_len != r_n {
        return false;
    }
    for e in 0..e_n {
        for e2 in 0..e_n {
            if !of_lat.le(e, e2) {
                continue;
            }
            for r in 0..r_n {
                for r2 in 0..r_n {
                    if !from_lat.le(r, r2) {
                        continue;
                    }
                    let (Some(o1), Some(o2)) = (red.apply(e, r), red.apply(e2, r2)) else {
                        return false;
                    };
                    if !of_lat.le(o1, o2) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Runs all active [`ReductionDef`]s in canonical ascending [`ReductionId`]
/// content-address order until fixpoint stabilization (`design/04-04 §2.2`).
///
/// Refuses with [`E_FACET_REDUCTION_NON_MONOTONE`] if any active reduction
/// violates `reduceMono` or fails to be reductive (`!of.le(reduce(e, r), e)`),
/// guaranteeing exact convergence in at most `sum(|E_f| - 1)` strict descents.
pub fn apply_reductions(
    reg: &FacetRegistry,
    initial: &FastHashMap<FacetId, u16>,
    span: Span,
) -> Result<ReductionReport, Box<DiagDoc>> {
    let max_possible_descents = validate_initial_state(reg, initial, span)?;
    let active = collect_verified_active_reductions(reg, initial, span)?;
    let mut state = initial.clone();
    let mut applied = Vec::new();
    let mut iterations = 0usize;
    loop {
        iterations += 1;
        if !run_reduction_sweep(&active, &mut state, &mut applied, span)? {
            break;
        }
    }
    Ok(ReductionReport {
        state,
        iterations,
        applied,
        max_possible_descents,
    })
}

fn validate_initial_state(
    reg: &FacetRegistry,
    initial: &FastHashMap<FacetId, u16>,
    span: Span,
) -> Result<usize, Box<DiagDoc>> {
    let mut max_descents = 0usize;
    for (&fid, &elem) in initial {
        let Some(def) = reg.get_by_id(fid) else {
            return Err(Box::new(DiagDoc::error(
                E_FACET_REDUCTION_NON_MONOTONE,
                span,
                format!("unknown facet `{fid}` in reduction state"),
            )));
        };
        if usize::from(elem) >= def.lattice.len() {
            return Err(Box::new(DiagDoc::error(
                E_FACET_REDUCTION_NON_MONOTONE,
                span,
                format!(
                    "facet `{}` element index {elem} out of range 0..{}",
                    def.name,
                    def.lattice.len()
                ),
            )));
        }
        max_descents += def.lattice.len().saturating_sub(1);
    }
    Ok(max_descents)
}

fn collect_verified_active_reductions<'a>(
    reg: &'a FacetRegistry,
    initial: &FastHashMap<FacetId, u16>,
    span: Span,
) -> Result<Vec<(&'a ReductionDef, &'a FiniteLattice)>, Box<DiagDoc>> {
    let mut active = Vec::new();
    for red in reg.ordered_reductions() {
        if !initial.contains_key(&red.of) || !initial.contains_key(&red.from) {
            continue;
        }
        if let (Some(of_def), Some(from_def)) = (reg.get_by_id(red.of), reg.get_by_id(red.from)) {
            if !is_reduction_monotone(red, &of_def.lattice, &from_def.lattice) {
                return Err(Box::new(
                    DiagDoc::error(
                        E_FACET_REDUCTION_NON_MONOTONE,
                        span,
                        format!("reduction `{}` violates `reduceMono`", red.name),
                    )
                    .with_note(
                        "every reduction must be monotone in both its `of` and `from` lattices",
                    ),
                ));
            }
            active.push((red, &of_def.lattice));
        }
    }
    Ok(active)
}

fn run_reduction_sweep(
    active: &[(&ReductionDef, &FiniteLattice)],
    state: &mut FastHashMap<FacetId, u16>,
    applied: &mut Vec<ReductionId>,
    span: Span,
) -> Result<bool, Box<DiagDoc>> {
    let mut changed = false;
    for &(red, of_lat) in active {
        if let (Some(&cur_e), Some(&cur_r)) = (state.get(&red.of), state.get(&red.from))
            && let Some(next_e) = red.apply(cur_e, cur_r)
        {
            if !of_lat.le(next_e, cur_e) {
                return Err(Box::new(
                    DiagDoc::error(
                        E_FACET_REDUCTION_NON_MONOTONE,
                        span,
                        format!(
                            "reduction `{}` is non-reductive: reduce({cur_e}, {cur_r})={next_e} is not <= {cur_e}",
                            red.name
                        ),
                    )
                    .with_note(
                        "reductions must monotonically refine down the finite lattice (`le(next, cur)`) to guarantee convergence",
                    ),
                ));
            }
            if next_e != cur_e {
                state.insert(red.of, next_e);
                applied.push(red.id);
                changed = true;
            }
        }
    }
    Ok(changed)
}
