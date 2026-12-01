//! Soundness and digest-integrity regression tests for `zed_check::join`:
//! - 2-element keyed union order propagation never fabricates `Trivial`,
//! - Interval overlap join order propagation rejects `(Unknown|Desc, Trivial)` and preserves custom `key_id`,
//! - One-sided keep order propagation degrades `Trivial` under `!keyed_unique` multi-match,
//! - Digest tamper detection for `IntervalOverlapPlan::overlap_envelope` (including `Bound::NegInf`)
//!   and `Join3DomainBounds` region domains (`p_left`/`p_both`/`p_right`/`g_left`/`g_both`/`g_right`).

use zed_check::join::{
    DiffCheckOutcome, DiffMode, IntervalJoinInput, IntervalOverlapOutcome, Join3CheckOutcome,
    Join3Policy, JoinInput, NWayCheckOutcome, NWayJoinKind, NWayJoinShape, check_binary_join3,
    check_diff, check_interval_overlap_join, check_nway_join, propagate_binary_join_order,
    propagate_interval_join_order,
};
use zed_check::order::{OrderDir, OrderKeyId, OrderRelation, SeqOrderFact};
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_types::{TypeArena, TypeId};

fn sp(lo: u32, hi: u32) -> Span {
    Span::new(FileId(0), BytePos(lo), BytePos(hi))
}

fn singleton_ty(arena: &mut TypeArena, v: i64) -> TypeId {
    arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(v)),
        Bound::Finite(Int::from(v)),
    ))
}

#[test]
fn keyed_union_of_two_singletons_never_fabricates_trivial_order() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let k1 = singleton_ty(&mut arena, 1);
    let k2 = singleton_ty(&mut arena, 2);
    let a_ty = arena.bounded_morphism(k1, k1, arena.int_ty, true);
    let b_ty = arena.bounded_morphism(k2, k2, arena.int_ty, true);
    let in_a = JoinInput::new(a_ty, SeqOrderFact::Trivial, sp(0, 1));
    let in_b = JoinInput::new(b_ty, SeqOrderFact::Trivial, sp(2, 3));

    for pol in [
        Join3Policy::outer_join(),
        Join3Policy::disjoint_union(),
        Join3Policy::symmetric_diff(),
    ] {
        let out = check_binary_join3(&mut arena, &mut interner, &in_a, &in_b, pol, sp(0, 4));
        assert!(matches!(
            out,
            Join3CheckOutcome::Checked(p) if p.output_order == SeqOrderFact::Unknown
        ));
    }
    for kind in [NWayJoinKind::FullOuter, NWayJoinKind::DisjointUnion] {
        let out = check_nway_join(
            &mut arena,
            &mut interner,
            &[in_a.clone(), in_b.clone()],
            kind,
            NWayJoinShape::Flat,
            sp(0, 4),
        );
        assert!(matches!(
            out,
            NWayCheckOutcome::Checked(p) if p.output_order == SeqOrderFact::Unknown
        ));
    }
    let diff_out = check_diff(
        &mut arena,
        &mut interner,
        &in_a,
        &in_b,
        DiffMode::Symmetric,
        sp(0, 4),
    );
    assert!(matches!(
        diff_out,
        DiffCheckOutcome::Checked(p) if p.output_order == SeqOrderFact::Unknown
    ));
}

#[test]
fn interval_and_one_sided_order_propagation_are_sound() {
    let custom_key = OrderKeyId::from_canonical("field:start");
    let custom_asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(custom_key.clone()));
    let custom_non_strict = SeqOrderFact::Ordered(OrderRelation::new(
        custom_key.clone(),
        OrderDir::Asc,
        false,
        true,
    ));
    let desc = SeqOrderFact::Ordered(OrderRelation::strict_desc(OrderKeyId::identity()));

    // Interval overlap join order soundness + custom key preservation.
    assert_eq!(
        propagate_interval_join_order(&SeqOrderFact::Trivial, &SeqOrderFact::Trivial, false),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_interval_join_order(&SeqOrderFact::Unknown, &SeqOrderFact::Trivial, false),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_interval_join_order(&SeqOrderFact::Trivial, &SeqOrderFact::Unknown, false),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_interval_join_order(&desc, &SeqOrderFact::Trivial, false),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_interval_join_order(&SeqOrderFact::Trivial, &desc, false),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_interval_join_order(&custom_asc, &SeqOrderFact::Trivial, false),
        custom_asc
    );
    assert_eq!(
        propagate_interval_join_order(&SeqOrderFact::Trivial, &custom_asc, false),
        custom_non_strict
    );

    // One-sided keep under `!keyed_unique` multi-match must not fabricate `Trivial`.
    let non_strict_id = SeqOrderFact::Ordered(OrderRelation::stable_asc(OrderKeyId::identity()));
    let strict_id = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::left_join(),
            &SeqOrderFact::Trivial,
            &SeqOrderFact::Unknown,
            false,
            false
        ),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::left_join(),
            &SeqOrderFact::Trivial,
            &non_strict_id,
            false,
            false
        ),
        non_strict_id
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::left_join(),
            &SeqOrderFact::Trivial,
            &strict_id,
            false,
            false
        ),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::left_join(),
            &SeqOrderFact::Trivial,
            &SeqOrderFact::Trivial,
            false,
            false
        ),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::left_join(),
            &SeqOrderFact::Trivial,
            &SeqOrderFact::Unknown,
            false,
            true
        ),
        SeqOrderFact::Trivial
    );
}

#[test]
fn digest_covers_overlap_envelope_neginf_and_join3_region_bounds() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));

    // Two interval overlap plans with identical endpoint_ty/pair_val_ty/order but distinct envelopes.
    let make_iv = |lo: Bound, hi: Bound| {
        IntervalJoinInput::new(
            arena.int_ty,
            arena.int_ty,
            arena.int_ty,
            Some(Interval::closed(lo, hi)),
            asc.clone(),
            sp(0, 1),
        )
    };
    let a1 = make_iv(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(5)));
    let b1 = make_iv(Bound::Finite(Int::from(3)), Bound::Finite(Int::from(8)));
    let b2 = make_iv(Bound::Finite(Int::from(4)), Bound::Finite(Int::from(8)));
    let neg_a = make_iv(Bound::NegInf, Bound::Finite(Int::from(5)));
    let neg_b = make_iv(Bound::NegInf, Bound::Finite(Int::from(10)));

    let o1 = check_interval_overlap_join(&mut arena, &interner, &a1, &b1, false, sp(0, 4));
    let o2 = check_interval_overlap_join(&mut arena, &interner, &a1, &b2, false, sp(0, 4));
    assert!(matches!(o1, IntervalOverlapOutcome::Checked(_)));
    assert!(matches!(o2, IntervalOverlapOutcome::Checked(_)));
    if let (IntervalOverlapOutcome::Checked(p1), IntervalOverlapOutcome::Checked(p2)) = (o1, o2) {
        assert!(p1.verify_digest());
        assert!(p2.verify_digest());
        assert_ne!(p1.digest, p2.digest);

        // Mutating `overlap_envelope` must invalidate `verify_digest()`.
        let mut tampered_iv = p1;
        tampered_iv.overlap_envelope = None;
        assert!(!tampered_iv.verify_digest());
        tampered_iv.overlap_envelope = Some(Interval::closed(
            Bound::Finite(Int::from(3)),
            Bound::Finite(Int::from(6)),
        ));
        assert!(!tampered_iv.verify_digest());
    }

    // Cover `Bound::NegInf` in `write_bound`.
    let neg_out =
        check_interval_overlap_join(&mut arena, &interner, &neg_a, &neg_b, false, sp(0, 4));
    assert!(matches!(
        neg_out,
        IntervalOverlapOutcome::Checked(p)
            if p.verify_digest()
                && p.overlap_envelope == Some(Interval::closed(Bound::NegInf, Bound::Finite(Int::from(5))))
    ));

    // Mutating any of the 6 region domains in `Join3Plan` must invalidate `verify_digest()`.
    let k1 = singleton_ty(&mut arena, 1);
    let k2 = singleton_ty(&mut arena, 2);
    let a_in = JoinInput::new(
        arena.bounded_morphism(k1, k1, arena.int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let b_in = JoinInput::new(
        arena.bounded_morphism(k2, k2, arena.bool_ty, true),
        asc,
        sp(2, 3),
    );
    let j_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &a_in,
        &b_in,
        Join3Policy::outer_join(),
        sp(0, 4),
    );
    assert!(matches!(j_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(j_plan) = j_out {
        assert!(j_plan.verify_digest());
        let bogus = arena.str_ty;
        for mutate in [
            |p: &mut zed_check::join::Join3Plan, t| p.bounds.p_left = t,
            |p: &mut zed_check::join::Join3Plan, t| p.bounds.p_both = t,
            |p: &mut zed_check::join::Join3Plan, t| p.bounds.p_right = t,
            |p: &mut zed_check::join::Join3Plan, t| p.bounds.g_left = t,
            |p: &mut zed_check::join::Join3Plan, t| p.bounds.g_both = t,
            |p: &mut zed_check::join::Join3Plan, t| p.bounds.g_right = t,
        ] {
            let mut t = j_plan.clone();
            mutate(&mut t, bogus);
            assert!(!t.verify_digest());
        }
    }
}
