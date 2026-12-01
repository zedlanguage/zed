//! Static typing tests for `zed_check::join` N-way joins, structural `diff`,
//! range-algebra / interval-overlap domains, order propagation, and diagnostics.

use zed_check::join::{
    AbsenceTag, DiffCheckOutcome, DiffMode, E_JOIN_ASSERT_EMPTY_VIOLATED, E_JOIN_INCOMPATIBLE_KEYS,
    E_JOIN_INVALID_INTERVAL, E_JOIN_INVALID_KEY, E_JOIN_NON_COLLECTION, E_JOIN_NWAY_TOO_FEW,
    IntervalJoinInput, IntervalOverlapOutcome, Join3CheckOutcome, Join3Policy, JoinInput,
    JoinRegion, NWayCheckOutcome, NWayJoinKind, NWayJoinShape, RangeAlgebraOutcome,
    canonical_keyed_order, check_binary_join3, check_diff, check_interval_overlap_join,
    check_nway_join, check_range_algebra_join, extract_int_intervals, propagate_binary_join_order,
    propagate_diff_order, propagate_interval_join_order, propagate_nway_join_order,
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

fn iv_ty(arena: &mut TypeArena, lo: i64, hi: i64) -> TypeId {
    arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(lo)),
        Bound::Finite(Int::from(hi)),
    ))
}

fn bounded(arena: &mut TypeArena, l: TypeId, u: TypeId, v: TypeId, finite: bool) -> TypeId {
    arena.bounded_morphism(l, u, v, finite)
}

#[test]
fn nway_join_diff_and_range_algebra_cover_all_modes_and_diagnostics() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let (int_ty, bool_ty, str_ty) = (arena.int_ty, arena.bool_ty, arena.str_ty);
    let k_0_5 = iv_ty(&mut arena, 0, 5);
    let k_0_10 = iv_ty(&mut arena, 0, 10);
    let k_3_8 = iv_ty(&mut arena, 3, 8);
    let k_6_10 = iv_ty(&mut arena, 6, 10);
    let k_11_15 = iv_ty(&mut arena, 11, 15);
    let asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));

    let m0 = bounded(&mut arena, k_0_5, k_0_10, int_ty, true);
    let m1 = bounded(&mut arena, k_3_8, k_3_8, bool_ty, true);
    let m2 = bounded(&mut arena, k_0_10, k_0_10, str_ty, true);

    let in0 = JoinInput::new(m0, asc.clone(), sp(0, 1));
    let in1 = JoinInput::new(m1, asc.clone(), sp(2, 3));
    let in2 = JoinInput::new(m2, asc.clone(), sp(4, 5));

    // Flat vs NestedRight tuple layouts.
    let flat_out = check_nway_join(
        &mut arena,
        &mut interner,
        &[in0.clone(), in1.clone(), in2.clone()],
        NWayJoinKind::Inner,
        NWayJoinShape::Flat,
        sp(0, 6),
    );
    assert!(matches!(flat_out, NWayCheckOutcome::Checked(_)));
    if let NWayCheckOutcome::Checked(flat) = flat_out {
        assert!(flat.verify_digest());
        let exp_flat = arena.tuple([arena.int_ty, arena.bool_ty, arena.str_ty]);
        assert_eq!(flat.val_ty, exp_flat);
    }

    let nested_out = check_nway_join(
        &mut arena,
        &mut interner,
        &[in0.clone(), in1.clone(), in2.clone()],
        NWayJoinKind::Inner,
        NWayJoinShape::NestedRight,
        sp(0, 6),
    );
    assert!(matches!(nested_out, NWayCheckOutcome::Checked(_)));
    if let NWayCheckOutcome::Checked(nested) = nested_out {
        let inner_pair = arena.tuple([arena.bool_ty, arena.str_ty]);
        let exp_nested = arena.tuple([arena.int_ty, inner_pair]);
        assert_eq!(nested.val_ty, exp_nested);
    }

    let lo_out = check_nway_join(
        &mut arena,
        &mut interner,
        &[in0.clone(), in1.clone(), in2.clone()],
        NWayJoinKind::LeftOuter,
        NWayJoinShape::Flat,
        sp(0, 6),
    );
    assert!(matches!(
        lo_out,
        NWayCheckOutcome::Checked(p)
            if p.slot_absences == vec![AbsenceTag::Omitted, AbsenceTag::NoneAtom, AbsenceTag::Omitted]
    ));

    let fo_out = check_nway_join(
        &mut arena,
        &mut interner,
        &[in0.clone(), in1.clone(), in2],
        NWayJoinKind::FullOuter,
        NWayJoinShape::Flat,
        sp(0, 6),
    );
    assert!(matches!(fo_out, NWayCheckOutcome::Checked(p) if p.verify_digest()));

    let eq_a = JoinInput::new(
        bounded(&mut arena, k_0_5, k_0_5, int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let eq_b = JoinInput::new(
        bounded(&mut arena, k_0_5, k_0_5, bool_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    let nzip_out = check_nway_join(
        &mut arena,
        &mut interner,
        &[eq_a.clone(), eq_b],
        NWayJoinKind::Zip,
        NWayJoinShape::Flat,
        sp(0, 4),
    );
    assert!(matches!(
        nzip_out,
        NWayCheckOutcome::Checked(p) if !p.needs_runtime_assert_empty
    ));

    let dj1 = JoinInput::new(
        bounded(&mut arena, k_6_10, k_6_10, bool_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    let dj2 = JoinInput::new(
        bounded(&mut arena, k_11_15, k_11_15, str_ty, true),
        asc.clone(),
        sp(4, 5),
    );
    let ndj_out = check_nway_join(
        &mut arena,
        &mut interner,
        &[eq_a.clone(), dj1.clone(), dj2],
        NWayJoinKind::DisjointUnion,
        NWayJoinShape::Flat,
        sp(0, 6),
    );
    assert!(matches!(
        ndj_out,
        NWayCheckOutcome::Checked(p) if !p.needs_runtime_assert_empty
    ));

    // Structural diff across all 4 modes + variant pruning when disjoint.
    for mode in [
        DiffMode::Symmetric,
        DiffMode::LeftOnly,
        DiffMode::RightOnly,
        DiffMode::AddedOrChanged,
    ] {
        let out = check_diff(&mut arena, &mut interner, &in0, &in1, mode, sp(0, 4));
        assert!(matches!(out, DiffCheckOutcome::Checked(dp) if dp.verify_digest()));
    }
    let disj_diff_out = check_diff(
        &mut arena,
        &mut interner,
        &eq_a,
        &dj1,
        DiffMode::Symmetric,
        sp(0, 4),
    );
    assert!(matches!(
        disj_diff_out,
        DiffCheckOutcome::Checked(d)
            if d.may_have_removed && !d.may_have_changed && d.may_have_added
    ));

    // Range-algebra join domains.
    let ra_in_a = JoinInput::new(
        bounded(&mut arena, k_0_10, k_0_10, int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let ra_in_b = JoinInput::new(
        bounded(&mut arena, k_3_8, k_3_8, bool_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    let ra_inner = check_range_algebra_join(
        &mut arena,
        &mut interner,
        &ra_in_a,
        &ra_in_b,
        Join3Policy::inner_join(),
        sp(0, 4),
    );
    assert!(matches!(
        ra_inner,
        RangeAlgebraOutcome::Checked(p)
            if p.exact_contiguous_range
                && p.permission_intervals
                    == Some(vec![Interval::closed(
                        Bound::Finite(Int::from(3)),
                        Bound::Finite(Int::from(8)),
                    )])
    ));
    let ra_diff = check_range_algebra_join(
        &mut arena,
        &mut interner,
        &ra_in_a,
        &ra_in_b,
        Join3Policy::left_anti_join(),
        sp(0, 4),
    );
    assert!(matches!(
        ra_diff,
        RangeAlgebraOutcome::Checked(p)
            if !p.exact_contiguous_range
                && p.permission_intervals
                    == Some(vec![
                        Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(2))),
                        Interval::closed(Bound::Finite(Int::from(9)), Bound::Finite(Int::from(10))),
                    ])
    ));
    assert_eq!(extract_int_intervals(&arena, arena.str_ty), None);

    // Interval overlap join: half-open [0, 5) vs [5, 10) disjoint; closed [0, 5] vs [5, 10] hits 5.
    let iv_a = IntervalJoinInput::new(
        k_0_5,
        k_0_5,
        arena.int_ty,
        Some(Interval::closed(
            Bound::Finite(Int::from(0)),
            Bound::Finite(Int::from(5)),
        )),
        asc.clone(),
        sp(0, 1),
    );
    let iv_b = IntervalJoinInput::new(
        k_6_10,
        k_6_10,
        arena.bool_ty,
        Some(Interval::closed(
            Bound::Finite(Int::from(5)),
            Bound::Finite(Int::from(10)),
        )),
        asc.clone(),
        sp(2, 3),
    );
    let ho_out = check_interval_overlap_join(&mut arena, &interner, &iv_a, &iv_b, true, sp(0, 4));
    assert!(matches!(
        ho_out,
        IntervalOverlapOutcome::Checked(ho)
            if ho.verify_digest() && ho.provably_empty && ho.output_order == SeqOrderFact::Trivial
    ));
    let cl_out = check_interval_overlap_join(&mut arena, &interner, &iv_a, &iv_b, false, sp(0, 4));
    assert!(matches!(
        cl_out,
        IntervalOverlapOutcome::Checked(cl)
            if !cl.provably_empty
                && cl.overlap_envelope
                    == Some(Interval::closed(
                        Bound::Finite(Int::from(5)),
                        Bound::Finite(Int::from(5)),
                    ))
    ));

    // All 6 error codes.
    let non_coll = JoinInput::new(arena.int_ty, SeqOrderFact::Unknown, sp(0, 1));
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &non_coll,
            &in0,
            Join3Policy::inner_join(),
            sp(0, 4),
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_NON_COLLECTION
    ));
    let nan_map = arena.map(arena.f64_ty, arena.int_ty);
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &JoinInput::new(nan_map, SeqOrderFact::Unknown, sp(0, 1)),
            &in0,
            Join3Policy::inner_join(),
            sp(0, 4),
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_INVALID_KEY
    ));
    let str_map = arena.map(arena.str_ty, arena.int_ty);
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &in0,
            &JoinInput::new(str_map, SeqOrderFact::Unknown, sp(2, 3)),
            Join3Policy::inner_join(),
            sp(0, 4),
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_INCOMPATIBLE_KEYS
    ));
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &eq_a,
            &dj1,
            Join3Policy::zip(),
            sp(0, 4),
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_ASSERT_EMPTY_VIOLATED
    ));
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &eq_a,
            &eq_a,
            Join3Policy::disjoint_union(),
            sp(0, 4),
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_ASSERT_EMPTY_VIOLATED
    ));
    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[in0],
            NWayJoinKind::Inner,
            NWayJoinShape::Flat,
            sp(0, 2),
        ),
        NWayCheckOutcome::Rejected(d) if d.code == E_JOIN_NWAY_TOO_FEW
    ));
    let bad_iv = IntervalJoinInput::new(
        arena.int_ty,
        arena.str_ty,
        arena.unit,
        None,
        SeqOrderFact::Unknown,
        sp(0, 1),
    );
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &bad_iv, &iv_b, false, sp(0, 4)),
        IntervalOverlapOutcome::Rejected(d) if d.code == E_JOIN_INVALID_INTERVAL
    ));
    let str_iv = IntervalJoinInput::new(
        arena.str_ty,
        arena.str_ty,
        arena.unit,
        None,
        SeqOrderFact::Unknown,
        sp(2, 3),
    );
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_a, &str_iv, false, sp(0, 4)),
        IntervalOverlapOutcome::Rejected(d) if d.code == E_JOIN_INCOMPATIBLE_KEYS
    ));

    // Order propagation edge cases.
    let desc = SeqOrderFact::Ordered(OrderRelation::strict_desc(OrderKeyId::identity()));
    assert_eq!(
        propagate_binary_join_order(Join3Policy::inner_join(), &asc, &desc, false, true),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_binary_join_order(Join3Policy::inner_join(), &asc, &asc, true, true),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_nway_join_order(NWayJoinKind::Inner, &[], false, true),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_diff_order(
            DiffMode::LeftOnly,
            &asc,
            &SeqOrderFact::Unknown,
            false,
            true
        ),
        asc
    );
    assert_eq!(
        propagate_interval_join_order(&asc, &desc, false),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        canonical_keyed_order(OrderKeyId::identity(), false),
        SeqOrderFact::Ordered(OrderRelation::new(
            OrderKeyId::identity(),
            OrderDir::Asc,
            true,
            true
        ))
    );
    assert_eq!(
        canonical_keyed_order(OrderKeyId::identity(), true),
        SeqOrderFact::Trivial
    );
    assert_eq!(JoinRegion::LeftOnly.label(), "left-only (dom(A) \\ dom(B))");
    assert_eq!(JoinRegion::Both.label(), "both (dom(A) & dom(B))");
    assert_eq!(
        JoinRegion::RightOnly.label(),
        "right-only (dom(B) \\ dom(A))"
    );
}
