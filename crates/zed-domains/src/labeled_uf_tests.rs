//! Exhaustive unit tests for PLDI 2025 labeled union-find (`x = y + c`).

use crate::constraint::VarId;
use crate::labeled_uf::{LabeledUf, UfContradiction, UnionOutcome};

#[test]
fn basic_offset_chain_compression_and_canonical_repr() {
    let mut uf = LabeledUf::new(6);
    assert_eq!(uf.var_count(), 6);
    assert!(!uf.is_bottom());
    assert_eq!(uf.contradiction(), None);

    // v1 = v0 + 3, v2 = v1 + 5, v3 = v2 - 2 => v3 = v0 + 6
    assert_eq!(uf.union_offset(VarId(1), VarId(0), 3), UnionOutcome::Merged);
    assert_eq!(uf.union_offset(VarId(2), VarId(1), 5), UnionOutcome::Merged);
    assert_eq!(
        uf.union_offset(VarId(3), VarId(2), -2),
        UnionOutcome::Merged
    );
    // Redundant assertions succeed without mutating classes.
    assert_eq!(
        uf.union_offset(VarId(3), VarId(0), 6),
        UnionOutcome::Redundant
    );
    assert_eq!(uf.diff(VarId(3), VarId(0)), Some(6));
    assert_eq!(uf.diff(VarId(0), VarId(3)), Some(-6));
    assert_eq!(uf.diff(VarId(2), VarId(1)), Some(5));
    assert_eq!(uf.diff(VarId(4), VarId(0)), None);

    // Exact equality shorthand.
    assert_eq!(uf.union_eq(VarId(4), VarId(2)), UnionOutcome::Merged);
    assert!(uf.are_equal(VarId(4), VarId(2)));
    assert_eq!(uf.diff(VarId(4), VarId(0)), Some(8));

    // Canonical representatives share the same root and match pairwise diff.
    let (r3, o3) = uf.canonical_repr(VarId(3)).expect("repr v3");
    let (r4, o4) = uf.canonical_repr(VarId(4)).expect("repr v4");
    assert_eq!(r3, r4);
    assert_eq!(o4 - o3, 2);

    // Out-of-bounds variable returns None on queries and auto-grows on union.
    assert_eq!(uf.canonical_repr(VarId(99)), None);
    assert_eq!(uf.diff(VarId(99), VarId(0)), None);
    assert_eq!(uf.bounds_of(VarId(99)), None);
    assert_eq!(
        uf.union_offset(VarId(8), VarId(0), 10),
        UnionOutcome::Merged
    );
    assert_eq!(uf.var_count(), 9);
    assert_eq!(uf.diff(VarId(8), VarId(3)), Some(4));

    // In-place reset clears all relations without reallocating.
    uf.reset();
    assert_eq!(uf.var_count(), 9);
    assert_eq!(uf.diff(VarId(3), VarId(0)), None);
    assert!(!uf.is_bottom());
}

#[test]
fn rank_merging_both_directions_and_deep_chain_iterative_compression() {
    let mut uf = LabeledUf::new(4_096);
    for i in 0..4_095u32 {
        assert_eq!(
            uf.union_offset(VarId(i + 1), VarId(i), 2),
            UnionOutcome::Merged
        );
    }
    assert_eq!(uf.diff(VarId(4_095), VarId(0)), Some(8_190));
    assert_eq!(uf.diff(VarId(0), VarId(4_095)), Some(-8_190));

    // Exercise smaller-rank-under-larger-rank merge direction explicitly.
    let mut uf2 = LabeledUf::new(6);
    assert_eq!(
        uf2.union_offset(VarId(1), VarId(0), 5),
        UnionOutcome::Merged
    );
    assert_eq!(
        uf2.union_offset(VarId(2), VarId(1), 7),
        UnionOutcome::Merged
    );
    // rank(root(0..2)) >= 1 while rank(3) == 0 -> lhs=3 has lower rank than rhs=2.
    assert_eq!(
        uf2.union_offset(VarId(3), VarId(2), 4),
        UnionOutcome::Merged
    );
    assert_eq!(uf2.diff(VarId(3), VarId(0)), Some(16));
    // And larger-rank lhs merged with smaller-rank rhs.
    assert_eq!(
        uf2.union_offset(VarId(0), VarId(4), 1),
        UnionOutcome::Merged
    );
    assert_eq!(uf2.diff(VarId(3), VarId(4)), Some(17));
}

#[test]
fn contradiction_detection_offset_and_bounds_goes_to_bottom() {
    let mut uf = LabeledUf::new(4);
    assert_eq!(uf.union_offset(VarId(1), VarId(0), 5), UnionOutcome::Merged);
    assert_eq!(uf.union_offset(VarId(2), VarId(1), 3), UnionOutcome::Merged);
    let outcome = uf.union_offset(VarId(2), VarId(0), 9);
    assert_eq!(
        outcome,
        UnionOutcome::Contradiction(UfContradiction::OffsetMismatch {
            lhs: VarId(2),
            rhs: VarId(0),
            existing_offset: 8,
            new_offset: 9,
        })
    );
    assert!(uf.is_bottom());
    assert_eq!(
        uf.contradiction(),
        Some(UfContradiction::OffsetMismatch {
            lhs: VarId(2),
            rhs: VarId(0),
            existing_offset: 8,
            new_offset: 9,
        })
    );
    // Subsequent operations stay bottom and proofs hold vacuously.
    assert_eq!(uf.union_offset(VarId(3), VarId(0), 0), outcome);
    assert_eq!(uf.constrain_bounds(VarId(0), Some(0), Some(10)), outcome);
    assert_eq!(uf.canonical_repr(VarId(0)), None);
    assert_eq!(uf.diff(VarId(1), VarId(0)), None);
    assert_eq!(uf.bounds_of(VarId(0)), None);
    assert_eq!(uf.const_of(VarId(0)), None);
    assert!(uf.are_equal(VarId(0), VarId(3)));
    assert!(uf.prove_le(VarId(0), VarId(3)));
    assert!(uf.prove_lt(VarId(0), VarId(3)));
    assert!(uf.prove_in_bounds(VarId(0), VarId(3)));

    // Bound conflict on direct constrain_bounds.
    let mut uf_b = LabeledUf::new(3);
    assert_eq!(
        uf_b.constrain_bounds(VarId(0), Some(10), Some(20)),
        UnionOutcome::Merged
    );
    assert_eq!(
        uf_b.constrain_bounds(VarId(0), Some(5), Some(30)),
        UnionOutcome::Redundant
    );
    assert!(matches!(
        uf_b.constrain_bounds(VarId(0), Some(25), None),
        UnionOutcome::Contradiction(UfContradiction::BoundConflict {
            var: VarId(0),
            lo: 25,
            hi: 20
        })
    ));

    // Bound conflict discovered upon merging two classes.
    let mut uf_m = LabeledUf::new(2);
    assert_eq!(uf_m.bind_const(VarId(0), 10), UnionOutcome::Merged);
    assert_eq!(uf_m.bind_const(VarId(1), 20), UnionOutcome::Merged);
    assert!(matches!(
        uf_m.union_offset(VarId(1), VarId(0), 5),
        UnionOutcome::Contradiction(UfContradiction::BoundConflict { .. })
    ));
}

#[test]
fn bce_propagation_constants_and_cross_class_queries() {
    // Model: 0 <= i, j = i + 1, k = j + 2, len = k + 1 => 0 <= i, j, k < len.
    let mut uf = LabeledUf::new(6);
    let (i, j, k, len, a, b) = (VarId(0), VarId(1), VarId(2), VarId(3), VarId(4), VarId(5));
    assert_eq!(uf.constrain_bounds(i, Some(0), None), UnionOutcome::Merged);
    assert_eq!(uf.union_offset(j, i, 1), UnionOutcome::Merged);
    assert_eq!(uf.union_offset(k, j, 2), UnionOutcome::Merged);
    assert_eq!(uf.union_offset(len, k, 1), UnionOutcome::Merged);

    assert_eq!(uf.bounds_of(k), Some((Some(3), None)));
    assert!(uf.prove_le(i, j));
    assert!(uf.prove_lt(i, j));
    assert!(!uf.prove_lt(j, i));
    assert!(uf.prove_in_bounds(i, len));
    assert!(uf.prove_in_bounds(j, len));
    assert!(uf.prove_in_bounds(k, len));
    assert!(!uf.prove_in_bounds(len, len));

    // Separate classes with scalar bounds and exact constants.
    assert_eq!(uf.bind_const(a, 10), UnionOutcome::Merged);
    assert_eq!(uf.bind_const(b, 15), UnionOutcome::Merged);
    assert_eq!(uf.const_of(a), Some(10));
    assert_eq!(uf.const_of(i), None);
    assert_eq!(uf.diff(b, a), Some(5));
    assert!(uf.prove_lt(a, b));
    assert!(uf.prove_le(a, b));
    assert!(uf.prove_in_bounds(a, b));
}

#[test]
fn overflow_guards_fail_closed_without_corrupting_state() {
    let mut uf = LabeledUf::new(4);
    assert_eq!(
        uf.union_offset(VarId(1), VarId(0), i128::MAX),
        UnionOutcome::Merged
    );
    // v2 = v0 - 2 implies v2 - v1 = -i128::MAX - 2, which overflows i128 -> fail closed.
    assert_eq!(
        uf.union_offset(VarId(2), VarId(0), -2),
        UnionOutcome::Overflow
    );
    assert!(!uf.is_bottom());
    assert_eq!(uf.diff(VarId(1), VarId(0)), Some(i128::MAX));
    assert_eq!(uf.diff(VarId(2), VarId(0)), None);
    // v2 = v1 + 1 succeeds relative to root v1, and diff(v2, v0) overflows cleanly to None.
    assert_eq!(uf.union_offset(VarId(2), VarId(1), 1), UnionOutcome::Merged);
    assert_eq!(uf.diff(VarId(2), VarId(0)), None);
    assert_eq!(
        uf.union_offset(VarId(2), VarId(0), 0),
        UnionOutcome::Overflow
    );

    // Negating i128::MIN overflows cleanly.
    let mut uf_min = LabeledUf::new(3);
    assert_eq!(
        uf_min.union_offset(VarId(1), VarId(0), i128::MIN),
        UnionOutcome::Overflow
    );
    assert!(!uf_min.is_bottom());

    // Bound shift overflow fails closed.
    let mut uf_b = LabeledUf::new(2);
    assert_eq!(
        uf_b.union_offset(VarId(1), VarId(0), i128::MAX),
        UnionOutcome::Merged
    );
    assert_eq!(
        uf_b.constrain_bounds(VarId(0), Some(10), None),
        UnionOutcome::Overflow
    );
    assert!(!uf_b.is_bottom());

    // checked_delta fallback order handles (i128::MAX + 10) - 10 == i128::MAX without overflow.
    let mut uf_d = LabeledUf::new(4);
    assert_eq!(
        uf_d.union_offset(VarId(1), VarId(0), 10),
        UnionOutcome::Merged
    );
    assert_eq!(
        uf_d.union_offset(VarId(3), VarId(2), 10),
        UnionOutcome::Merged
    );
    assert_eq!(
        uf_d.union_offset(VarId(1), VarId(3), i128::MAX),
        UnionOutcome::Merged
    );
    assert_eq!(uf_d.diff(VarId(1), VarId(3)), Some(i128::MAX));
}

#[test]
fn lattice_meet_and_join_preserve_exact_shared_offsets_and_bounds() {
    // Branch 1: x1 = x0 + 2, x2 = x1 + 3, x0 in [0, 10]
    let mut b1 = LabeledUf::new(4);
    assert_eq!(b1.union_offset(VarId(1), VarId(0), 2), UnionOutcome::Merged);
    assert_eq!(b1.union_offset(VarId(2), VarId(1), 3), UnionOutcome::Merged);
    assert_eq!(
        b1.constrain_bounds(VarId(0), Some(0), Some(10)),
        UnionOutcome::Merged
    );

    // Branch 2: x1 = x0 + 2 (preserved!), x2 = x1 + 9 (diverges!), x0 in [4, 20]
    let mut b2 = LabeledUf::new(5);
    assert_eq!(b2.union_offset(VarId(1), VarId(0), 2), UnionOutcome::Merged);
    assert_eq!(b2.union_offset(VarId(2), VarId(1), 9), UnionOutcome::Merged);
    assert_eq!(
        b2.constrain_bounds(VarId(0), Some(4), Some(20)),
        UnionOutcome::Merged
    );

    // Join keeps x1 = x0 + 2 and widens x0 to [0, 20], dropping divergent x2 relation.
    let mut joined = b1.join(&b2);
    assert!(!joined.is_bottom());
    assert_eq!(joined.diff(VarId(1), VarId(0)), Some(2));
    assert_eq!(joined.diff(VarId(2), VarId(1)), None);
    assert_eq!(joined.bounds_of(VarId(0)), Some((Some(0), Some(20))));
    assert_eq!(joined.bounds_of(VarId(1)), Some((Some(2), Some(22))));

    // Meet detects contradiction between x2 = x1 + 3 and x2 = x1 + 9 -> bottom!
    let met_conflict = b1.meet(&b2);
    assert!(met_conflict.is_bottom());

    // Compatible meet combines disjoint equalities and intersects bounds -> [4, 10].
    let mut b3 = LabeledUf::new(5);
    assert_eq!(b3.union_offset(VarId(3), VarId(2), 1), UnionOutcome::Merged);
    assert_eq!(
        b3.constrain_bounds(VarId(0), Some(4), Some(20)),
        UnionOutcome::Merged
    );
    let mut met_ok = b1.meet(&b3);
    assert!(!met_ok.is_bottom());
    assert_eq!(met_ok.diff(VarId(3), VarId(0)), Some(6));
    assert_eq!(met_ok.bounds_of(VarId(0)), Some((Some(4), Some(10))));

    // Bottom identities for join & meet.
    assert_eq!(met_conflict.join(&b1).diff(VarId(1), VarId(0)), Some(2));
    assert_eq!(b1.join(&met_conflict).diff(VarId(1), VarId(0)), Some(2));
    assert!(met_conflict.meet(&b1).is_bottom());
    assert!(b1.meet(&met_conflict).is_bottom());
}

#[test]
fn cross_class_order_proofs_and_edge_branches() {
    // 1. Cross-class prove_le / prove_lt via scalar bounds.
    let mut uf = LabeledUf::new(4);
    assert_eq!(
        uf.constrain_bounds(VarId(0), None, Some(10)),
        UnionOutcome::Merged
    );
    assert_eq!(
        uf.constrain_bounds(VarId(1), Some(10), None),
        UnionOutcome::Merged
    );
    assert!(uf.prove_le(VarId(0), VarId(1)));
    assert!(!uf.prove_lt(VarId(0), VarId(1)));
    assert!(!uf.prove_le(VarId(1), VarId(0)));
    assert_eq!(
        uf.constrain_bounds(VarId(2), Some(11), None),
        UnionOutcome::Merged
    );
    assert!(uf.prove_lt(VarId(0), VarId(2)));
    assert!(!uf.prove_lt(VarId(2), VarId(0)));
    // Out-of-bounds rhs returns None on diff and false on prove_le/prove_lt.
    assert_eq!(uf.diff(VarId(0), VarId(99)), None);
    assert!(!uf.prove_le(VarId(0), VarId(99)));
    assert!(!uf.prove_lt(VarId(0), VarId(99)));

    // 2. Overflow on delta.checked_neg() (i128::MIN) and upper-bound shift overflow.
    let mut ov = LabeledUf::new(4);
    assert_eq!(
        ov.union_offset(VarId(1), VarId(0), i128::MIN),
        UnionOutcome::Overflow
    );
    assert_eq!(
        ov.union_offset(VarId(1), VarId(0), i128::MAX),
        UnionOutcome::Merged
    );
    // Shifting hi = i128::MAX by -(-i128::MAX) overflows i128.
    assert_eq!(
        ov.constrain_bounds(VarId(0), None, Some(i128::MAX)),
        UnionOutcome::Overflow
    );
    // Root bound shift overflow on constrain_bounds(lo) and bounds_of(var).
    let mut ov2 = LabeledUf::new(3);
    assert_eq!(
        ov2.union_offset(VarId(1), VarId(0), 5),
        UnionOutcome::Merged
    );
    // v1 is root, v0 = v1 - 5: shifting lo = i128::MAX by -(-5) overflows.
    assert_eq!(
        ov2.constrain_bounds(VarId(0), Some(i128::MAX), None),
        UnionOutcome::Overflow
    );
    // Constraining root v1 >= i128::MIN causes bounds_of(v0) shift to fail closed with None.
    assert_eq!(
        ov2.constrain_bounds(VarId(1), Some(i128::MIN), None),
        UnionOutcome::Merged
    );
    assert_eq!(ov2.bounds_of(VarId(0)), None);
    assert_eq!(
        ov2.constrain_bounds(VarId(1), Some(i128::MAX), Some(i128::MAX)),
        UnionOutcome::Merged
    );
    assert_eq!(ov2.const_of(VarId(1)), Some(i128::MAX));
    assert_eq!(ov2.const_of(VarId(0)), Some(i128::MAX - 5));

    // 3. Meet when `other` has more variables than `self`, and join with unmatched bounds.
    let small = LabeledUf::new(2);
    let mut big = LabeledUf::new(6);
    assert_eq!(
        big.union_offset(VarId(5), VarId(4), 7),
        UnionOutcome::Merged
    );
    assert_eq!(
        big.constrain_bounds(VarId(4), Some(1), Some(3)),
        UnionOutcome::Merged
    );
    let mut met = small.meet(&big);
    assert_eq!(met.var_count(), 6);
    assert_eq!(met.diff(VarId(5), VarId(4)), Some(7));
    assert_eq!(met.bounds_of(VarId(5)), Some((Some(8), Some(10))));

    // Join when one side has bounds and the other does not (j_lo/j_hi both None).
    let mut joined = small.join(&big);
    assert_eq!(joined.var_count(), 6);
    assert_eq!(joined.bounds_of(VarId(0)), Some((None, None)));
}
