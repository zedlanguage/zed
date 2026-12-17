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

#[cfg(test)]
mod slice_d4_cov_tests {
    use super::*;
    use crate::gen_check::disjoint::PiecewiseDomain;

    fn sp(n: u32) -> Span {
        Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(n),
            zed_span::BytePos(n + 1),
        )
    }

    #[test]
    fn md_disjoint_all_tiers_and_fallbacks() {
        // Empty pieces / zero-dim pieces
        assert_eq!(
            check_multi_dim_piecewise_disjointness(&[]),
            DisjointnessProof::Disjoint
        );
        assert_eq!(
            check_multi_dim_piecewise_disjointness(&[vec![]]),
            DisjointnessProof::Disjoint
        );

        // Tier 2: pure interval boxes (disjoint + empty box + collision)
        let b1 = vec![
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 5,
                span: sp(1),
                arm: None,
            },
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 5,
                span: sp(2),
                arm: None,
            },
        ];
        let b2 = vec![
            PiecewiseDomain::Interval {
                lo: 3,
                hi: 8,
                span: sp(3),
                arm: None,
            },
            PiecewiseDomain::Interval {
                lo: 6,
                hi: 10,
                span: sp(4),
                arm: None,
            },
        ];
        let b_empty = vec![
            PiecewiseDomain::Interval {
                lo: 10,
                hi: 2,
                span: sp(5),
                arm: None,
            },
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 5,
                span: sp(6),
                arm: None,
            },
        ];
        assert_eq!(
            check_multi_dim_piecewise_disjointness(&[b1.clone(), b2.clone(), b_empty]),
            DisjointnessProof::Disjoint
        );

        // Tier 2 bailout (mismatched dims) -> Tier 3 pairwise
        let b_3d = vec![
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 5,
                span: sp(7),
                arm: None,
            },
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 5,
                span: sp(8),
                arm: None,
            },
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 5,
                span: sp(9),
                arm: None,
            },
        ];
        assert!(matches!(
            check_multi_dim_piecewise_disjointness(&[b1.clone(), b_3d]),
            DisjointnessProof::Collision(_)
        ));

        // Tier 3 pairwise: residue disjoint on axis 1, arbitrary obligation, and collision
        let r1 = vec![
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 10,
                span: sp(10),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 0,
                lo: Some(0),
                hi: Some(10),
                span: sp(11),
                arm: None,
            },
        ];
        let r2 = vec![
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 10,
                span: sp(12),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 1,
                lo: Some(0),
                hi: Some(10),
                span: sp(13),
                arm: None,
            },
        ];
        let r3 = vec![
            PiecewiseDomain::Interval {
                lo: 0,
                hi: 10,
                span: sp(14),
                arm: None,
            },
            PiecewiseDomain::Arbitrary {
                span: sp(15),
                arm: None,
            },
        ];
        assert_eq!(
            check_multi_dim_piecewise_disjointness(&[r1.clone(), r2.clone()]),
            DisjointnessProof::Disjoint
        );
        assert!(matches!(
            check_multi_dim_piecewise_disjointness(&[r1.clone(), r3]),
            DisjointnessProof::RequiresAssertEmpty(_)
        ));

        // Tier 3 > PAIRWISE_CAP (65 pieces with Arbitrary) -> O(w) RequiresAssertEmpty
        let many: Vec<Vec<PiecewiseDomain>> = (0..66)
            .map(|i| {
                vec![
                    PiecewiseDomain::Arbitrary {
                        span: sp(100 + i),
                        arm: None,
                    },
                    PiecewiseDomain::Interval {
                        lo: 0,
                        hi: 10,
                        span: sp(200 + i),
                        arm: None,
                    },
                ]
            })
            .collect();
        assert!(matches!(
            check_multi_dim_piecewise_disjointness(&many),
            DisjointnessProof::RequiresAssertEmpty(obs) if obs.len() == 65
        ));
    }

    #[test]
    fn d4_boundary_boxes_radix_sort_and_2d_sweeps() {
        use crate::gen_check::boundary::MultiDimBoundary;
        use crate::gen_check::boundary::check_multi_dim_boundary_collisions;
        use zed_span::{BytePos, FileId, Span};

        let sp = |i: u32| Span::new(FileId(0), BytePos(i), BytePos(i + 1));
        // 75 2D boxes -> exceeds RADIX_SORT_THRESHOLD (64), hitting both radix_sort_by_u64 closures
        let mut boxes = Vec::new();
        for i in 0..75i64 {
            boxes.push(MultiDimBoundary {
                box_bounds: vec![(i * 2, i * 2 + 3), (i % 5, (i % 5) + 2)],
                span: sp(i as u32),
            });
        }
        let cols = check_multi_dim_boundary_collisions(&boxes);
        assert!(!cols.is_empty());
    }

    #[test]
    fn d4_disjoint_horizon_crt_prefix_max_and_branch_exclusive() {
        use crate::gen_check::disjoint::{
            ExclusiveArm, PiecewiseDomain, check_piecewise_disjointness,
        };
        use crate::gen_check::disjoint_cross::branch_paths_exclusive;
        use zed_span::{BytePos, FileId, Span};

        let sp = |n: u32| Span::new(FileId(0), BytePos(n), BytePos(n + 1));
        let res = |modulus, rem, lo, hi, s| PiecewiseDomain::Residue {
            modulus,
            rem,
            lo: Some(lo),
            hi: Some(hi),
            span: sp(s),
            arm: None,
        };
        let p1 = vec![ExclusiveArm {
            branch_id: 1,
            arm_idx: 0,
        }];
        let p2 = vec![ExclusiveArm {
            branch_id: 1,
            arm_idx: 1,
        }];
        let p3 = vec![ExclusiveArm {
            branch_id: 2,
            arm_idx: 0,
        }];
        assert!(branch_paths_exclusive(&p1, &p2));
        assert!(!branch_paths_exclusive(&p1, &p3));

        let doms_pmax = vec![
            res(4, 0, 0, 18, 8),
            res(4, 1, 1, 5, 9),
            res(4, 1, 2, 18, 10),
            res(4, 0, 10, 30, 11),
            res(6, 1, 12, 18, 12),
            res(6, 2, 12, 14, 13),
        ];
        let proof_pmax = check_piecewise_disjointness(&doms_pmax, false);
        assert!(!matches!(
            proof_pmax,
            crate::gen_check::disjoint::DisjointnessProof::Disjoint
        ));

        let doms_swapped = vec![
            res(4, 1, 0, 18, 20),
            res(6, 1, 0, 18, 21),
            res(6, 3, 1, 20, 22),
        ];
        let _ = check_piecewise_disjointness(&doms_swapped, false);

        let doms = vec![
            res(4, 1, 0, 12, 1),
            res(4, 0, 0, 20, 2),
            res(6, 3, 1, 15, 3),
        ];
        let proof = check_piecewise_disjointness(&doms, false);
        assert!(!matches!(
            proof,
            crate::gen_check::disjoint::DisjointnessProof::Disjoint
        ));
    }
}
