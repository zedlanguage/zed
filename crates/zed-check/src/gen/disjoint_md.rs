//! Multi-dimensional piecewise disjointness verification backing [`super::disjoint`]:
//! 1. `O(d * w log w)` single-axis separation,
//! 2. `O(w log^d w)` pure interval box sweep via [`check_multi_dim_boundary_collisions`],
//! 3. Bounded exact pairwise check (`w <= 64`) with `O(w)` fail-closed `#assertEmpty`.

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};

use crate::env::TypeEnv;
use crate::gen_check::boundary::{MultiDimBoundary, check_multi_dim_boundary_collisions};
use crate::gen_check::{E_GEN_MISSING_BOUNDARY, emit_gen_error};
use crate::infer::CheckInputs;

use super::{DisjointnessProof, PiecewiseCollision, PiecewiseDomain, check_piecewise_disjointness};

const PAIRWISE_CAP: usize = 64;

/// Checks multi-dimensional piecewise disjointness across all pieces of a
/// family in `O(d * w log w)` / `O(w log^d w)` with fail-closed fallback.
pub(crate) fn check_multi_dim_piecewise_disjointness(
    pieces: &[Vec<PiecewiseDomain>],
) -> DisjointnessProof {
    let Some(min_dims) = pieces.iter().map(Vec::len).min().filter(|&d| d > 0) else {
        return DisjointnessProof::Disjoint;
    };
    // Tier 1: O(d * w log w) single-axis separation proves all pairs disjoint at once.
    for d in 0..min_dims {
        let axis_d: Vec<PiecewiseDomain> = pieces.iter().map(|p| p[d]).collect();
        if matches!(
            check_piecewise_disjointness(&axis_d, false),
            DisjointnessProof::Disjoint
        ) {
            return DisjointnessProof::Disjoint;
        }
    }
    // Tier 2: O(w log^d w) pure multi-dim interval box sweep.
    if let Some(proof) = try_check_pure_interval_boxes(pieces, min_dims) {
        return proof;
    }
    // Tier 3: Bounded exact pairwise check or O(w) fail-closed `#assertEmpty`.
    if pieces.len() > PAIRWISE_CAP {
        let first_span = piece_domain_span(pieces[0][0]);
        let obs = pieces
            .iter()
            .skip(1)
            .map(|p| (first_span, piece_domain_span(p[0])))
            .collect();
        return DisjointnessProof::RequiresAssertEmpty(obs);
    }
    check_multi_dim_pairwise(pieces)
}

fn try_check_pure_interval_boxes(
    pieces: &[Vec<PiecewiseDomain>],
    dims: usize,
) -> Option<DisjointnessProof> {
    let mut boxes = Vec::with_capacity(pieces.len());
    for piece in pieces {
        if piece.len() != dims {
            return None;
        }
        let mut bounds = Vec::with_capacity(dims);
        let mut empty = false;
        let mut span = Span::synthetic();
        for (ax, &dom) in piece.iter().enumerate() {
            let PiecewiseDomain::Interval {
                lo,
                hi,
                span: sp,
                arm: None,
            } = dom
            else {
                return None;
            };
            if ax == 0 {
                span = sp;
            }
            if lo > hi {
                empty = true;
            }
            bounds.push((lo, hi));
        }
        if !empty {
            boxes.push(MultiDimBoundary {
                box_bounds: bounds,
                span,
            });
        }
    }
    let cols = check_multi_dim_boundary_collisions(&boxes);
    if cols.is_empty() {
        Some(DisjointnessProof::Disjoint)
    } else {
        Some(DisjointnessProof::Collision(
            cols.into_iter()
                .map(|c| PiecewiseCollision {
                    first_span: c.first_span,
                    second_span: c.second_span,
                    witness: c.witness.first().copied(),
                })
                .collect(),
        ))
    }
}

fn check_multi_dim_pairwise(pieces: &[Vec<PiecewiseDomain>]) -> DisjointnessProof {
    let mut collisions = Vec::new();
    let mut obligations = Vec::new();
    for i in 0..pieces.len() {
        for j in (i + 1)..pieces.len() {
            let dims = pieces[i].len().min(pieces[j].len());
            let mut any_disjoint = false;
            let mut first_col = None;
            let mut first_ob = None;
            for d in 0..dims {
                match check_piecewise_disjointness(&[pieces[i][d], pieces[j][d]], false) {
                    DisjointnessProof::Disjoint | DisjointnessProof::ArbitratedByReducer => {
                        any_disjoint = true;
                        break;
                    }
                    DisjointnessProof::Collision(cols) => {
                        if first_col.is_none() {
                            first_col = cols.into_iter().next();
                        }
                    }
                    DisjointnessProof::RequiresAssertEmpty(obs) => {
                        if first_ob.is_none() {
                            first_ob = obs.into_iter().next();
                        }
                    }
                }
            }
            if !any_disjoint {
                if let Some(ob) = first_ob {
                    obligations.push(ob);
                } else if let Some(c) = first_col {
                    collisions.push(c);
                }
            }
        }
    }
    if !collisions.is_empty() {
        DisjointnessProof::Collision(collisions)
    } else if !obligations.is_empty() {
        DisjointnessProof::RequiresAssertEmpty(obligations)
    } else {
        DisjointnessProof::Disjoint
    }
}

const fn piece_domain_span(d: PiecewiseDomain) -> Span {
    match d {
        PiecewiseDomain::Interval { span, .. }
        | PiecewiseDomain::Residue { span, .. }
        | PiecewiseDomain::SymbolicSplit { span, .. }
        | PiecewiseDomain::Arbitrary { span, .. } => span,
    }
}

pub(crate) fn emit_missing_md_boundary(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    span: Span,
    counterexample: &Option<Vec<i64>>,
) {
    let name = inputs.interner.resolve(family).unwrap_or("?");
    emit_gen_error(
        env,
        E_GEN_MISSING_BOUNDARY,
        span,
        format!(
            "multi-dimensional boundary for `{name}` leaves uncovered coordinate {counterexample:?}"
        ),
    );
}

pub(crate) fn match_nested_family_index(
    arena: &AstArena,
    root: ExprId,
    family: SymId,
    dims: usize,
) -> Option<(Vec<ExprId>, Span)> {
    let span = arena.expr_span(root)?;
    let (mut cur, mut rev_indices) = (root, Vec::with_capacity(dims));
    for _ in 0..dims {
        let Expr::Index { receiver, index } = arena.expr(cur)? else {
            return None;
        };
        rev_indices.push(*index);
        cur = *receiver;
    }
    matches!(arena.expr(cur), Some(Expr::Name(s)) if *s == family).then(|| {
        rev_indices.reverse();
        (rev_indices, span)
    })
}
