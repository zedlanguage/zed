//! Edge-case coverage tests for `zed_check::join` (`nway`, `diff`, `range`, `order`).

use zed_check::join::{
    DiffCheckOutcome, DiffMode, E_JOIN_ASSERT_EMPTY_VIOLATED, E_JOIN_INCOMPATIBLE_KEYS,
    E_JOIN_INVALID_KEY, E_JOIN_NON_COLLECTION, IntervalJoinInput, IntervalOverlapOutcome,
    Join3Policy, JoinInput, NWayCheckOutcome, NWayJoinKind, NWayJoinShape, RangeAlgebraOutcome,
    RegionPolicy, check_diff, check_interval_overlap_join, check_nway_join,
    check_range_algebra_join, extract_int_intervals, propagate_binary_join_order,
    propagate_diff_order, propagate_interval_join_order, propagate_nway_join_order,
};
use zed_check::order::{OrderKeyId, OrderRelation, SeqOrderFact};
use zed_domains::{Bound, Congruence, Interval};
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
fn nway_diff_range_and_order_edge_cases() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let (int_ty, bool_ty, str_ty, never) = (arena.int_ty, arena.bool_ty, arena.str_ty, arena.never);
    let asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));
    let non_strict = SeqOrderFact::Ordered(OrderRelation::stable_asc(OrderKeyId::identity()));
    let k_0_5 = iv_ty(&mut arena, 0, 5);
    let k_3_8 = iv_ty(&mut arena, 3, 8);
    let k_6_10 = iv_ty(&mut arena, 6, 10);

    // 1. N-way error paths & runtime #assertEmpty & non-finite str keys.
    let non_coll = JoinInput::new(int_ty, SeqOrderFact::Unknown, sp(0, 1));
    let exact_a = JoinInput::new(
        bounded(&mut arena, k_0_5, k_0_5, int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let exact_b = JoinInput::new(
        bounded(&mut arena, k_6_10, k_6_10, bool_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    let partial_a = JoinInput::new(
        bounded(&mut arena, never, k_0_5, int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let partial_b = JoinInput::new(
        bounded(&mut arena, never, k_3_8, bool_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    let str_fin = JoinInput::new(
        bounded(&mut arena, never, str_ty, int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let str_inf = JoinInput::new(
        bounded(&mut arena, never, str_ty, bool_ty, false),
        asc.clone(),
        sp(2, 3),
    );

    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[non_coll.clone(), exact_a.clone()],
            NWayJoinKind::Inner,
            NWayJoinShape::Flat,
            sp(0, 4)
        ),
        NWayCheckOutcome::Rejected(d) if d.code == E_JOIN_NON_COLLECTION
    ));
    let nan_in = JoinInput::new(arena.map(arena.f64_ty, int_ty), asc.clone(), sp(2, 3));
    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[exact_a.clone(), nan_in],
            NWayJoinKind::Inner,
            NWayJoinShape::Flat,
            sp(0, 4)
        ),
        NWayCheckOutcome::Rejected(d) if d.code == E_JOIN_INVALID_KEY
    ));
    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[exact_a.clone(), str_fin.clone()],
            NWayJoinKind::Inner,
            NWayJoinShape::Flat,
            sp(0, 4)
        ),
        NWayCheckOutcome::Rejected(d) if d.code == E_JOIN_INCOMPATIBLE_KEYS
    ));
    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[exact_a.clone(), exact_b.clone()],
            NWayJoinKind::Zip,
            NWayJoinShape::Flat,
            sp(0, 4)
        ),
        NWayCheckOutcome::Rejected(d) if d.code == E_JOIN_ASSERT_EMPTY_VIOLATED
    ));
    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[exact_a.clone(), exact_a.clone()],
            NWayJoinKind::DisjointUnion,
            NWayJoinShape::Flat,
            sp(0, 4)
        ),
        NWayCheckOutcome::Rejected(d) if d.code == E_JOIN_ASSERT_EMPTY_VIOLATED
    ));
    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[partial_a.clone(), partial_b.clone()],
            NWayJoinKind::Zip,
            NWayJoinShape::Flat,
            sp(0, 4)
        ),
        NWayCheckOutcome::Checked(p) if p.needs_runtime_assert_empty
    ));
    assert!(matches!(
        check_nway_join(
            &mut arena,
            &mut interner,
            &[partial_a, partial_b],
            NWayJoinKind::DisjointUnion,
            NWayJoinShape::Flat,
            sp(0, 4)
        ),
        NWayCheckOutcome::Checked(p) if p.needs_runtime_assert_empty
    ));
    for kind in [
        NWayJoinKind::Inner,
        NWayJoinKind::LeftOuter,
        NWayJoinKind::FullOuter,
    ] {
        assert!(matches!(
            check_nway_join(
                &mut arena,
                &mut interner,
                &[str_fin.clone(), str_inf.clone()],
                kind,
                NWayJoinShape::Flat,
                sp(0, 4)
            ),
            NWayCheckOutcome::Checked(_)
        ));
    }

    // 2. Structural `diff` edges: invalid input, arrays, infinite keys, pruned empty modes.
    assert!(matches!(
        check_diff(
            &mut arena,
            &mut interner,
            &non_coll,
            &exact_a,
            DiffMode::Symmetric,
            sp(0, 4)
        ),
        DiffCheckOutcome::Rejected(d) if d.code == E_JOIN_NON_COLLECTION
    ));
    let arr_a = JoinInput::new(arena.array(int_ty), asc.clone(), sp(0, 1));
    let arr_b = JoinInput::new(arena.array(int_ty), asc.clone(), sp(2, 3));
    assert!(matches!(
        check_diff(
            &mut arena,
            &mut interner,
            &arr_a,
            &arr_b,
            DiffMode::Symmetric,
            sp(0, 4)
        ),
        DiffCheckOutcome::Checked(_)
    ));
    for mode in [
        DiffMode::Symmetric,
        DiffMode::LeftOnly,
        DiffMode::RightOnly,
        DiffMode::AddedOrChanged,
    ] {
        assert!(matches!(
            check_diff(
                &mut arena,
                &mut interner,
                &str_fin,
                &str_inf,
                mode,
                sp(0, 4)
            ),
            DiffCheckOutcome::Checked(_)
        ));
    }
    let empty_map = JoinInput::new(
        bounded(&mut arena, never, never, int_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    assert!(matches!(
        check_diff(
            &mut arena,
            &mut interner,
            &exact_a,
            &exact_a,
            DiffMode::LeftOnly,
            sp(0, 4)
        ),
        DiffCheckOutcome::Checked(d) if !d.may_have_removed
    ));
    assert!(matches!(
        check_diff(
            &mut arena,
            &mut interner,
            &exact_a,
            &exact_a,
            DiffMode::RightOnly,
            sp(0, 4)
        ),
        DiffCheckOutcome::Checked(d) if !d.may_have_added
    ));
    assert!(matches!(
        check_diff(
            &mut arena,
            &mut interner,
            &exact_a,
            &empty_map,
            DiffMode::AddedOrChanged,
            sp(0, 4)
        ),
        DiffCheckOutcome::Checked(d) if !d.may_have_added && !d.may_have_changed
    ));

    // 3. Range-algebra & interval overlap edge cases.
    assert!(matches!(
        check_range_algebra_join(
            &mut arena,
            &mut interner,
            &non_coll,
            &exact_a,
            Join3Policy::inner_join(),
            sp(0, 4)
        ),
        RangeAlgebraOutcome::Rejected(d) if d.code == E_JOIN_NON_COLLECTION
    ));
    assert_eq!(extract_int_intervals(&arena, never), Some(Vec::new()));
    let even_ints = arena.int_congruence(Congruence::new(Int::from(2), Int::from(0)));
    assert_eq!(extract_int_intervals(&arena, even_ints), None);

    // Inferred envelopes (`envelope: None`) + right invalid + f64 invalid + empty/unbounded half-open.
    let iv_inf_l = IntervalJoinInput::new(k_3_8, k_6_10, int_ty, None, asc.clone(), sp(0, 1));
    let iv_inf_r = IntervalJoinInput::new(k_0_5, k_3_8, bool_ty, None, asc.clone(), sp(2, 3));
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_inf_l, &iv_inf_r, true, sp(0, 4)),
        IntervalOverlapOutcome::Checked(p) if !p.provably_empty && p.overlap_envelope.is_some()
    ));
    let iv_unb_l = IntervalJoinInput::new(
        int_ty,
        int_ty,
        int_ty,
        Some(Interval::closed(Bound::Finite(Int::from(0)), Bound::PosInf)),
        asc.clone(),
        sp(0, 1),
    );
    let iv_unb_r = IntervalJoinInput::new(
        int_ty,
        int_ty,
        bool_ty,
        Some(Interval::closed(Bound::Finite(Int::from(5)), Bound::PosInf)),
        asc.clone(),
        sp(2, 3),
    );
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_unb_l, &iv_unb_r, true, sp(0, 4)),
        IntervalOverlapOutcome::Checked(p) if !p.provably_empty
    ));
    let iv_empty = IntervalJoinInput::new(
        k_0_5,
        k_0_5,
        int_ty,
        Some(Interval::Empty),
        asc.clone(),
        sp(0, 1),
    );
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_empty, &iv_inf_r, false, sp(0, 4)),
        IntervalOverlapOutcome::Checked(p) if p.provably_empty
    ));
    let iv_str = IntervalJoinInput::new(str_ty, str_ty, int_ty, None, asc.clone(), sp(0, 1));
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_str, &iv_str, false, sp(0, 4)),
        IntervalOverlapOutcome::Checked(p) if !p.provably_empty && p.overlap_envelope.is_none()
    ));
    let iv_bad_r = IntervalJoinInput::new(int_ty, str_ty, int_ty, None, asc.clone(), sp(2, 3));
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_inf_l, &iv_bad_r, false, sp(0, 4)),
        IntervalOverlapOutcome::Rejected(_)
    ));
    let iv_f64 = IntervalJoinInput::new(
        arena.f64_ty,
        arena.f64_ty,
        int_ty,
        None,
        asc.clone(),
        sp(0, 1),
    );
    assert!(matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_f64, &iv_f64, false, sp(0, 4)),
        IntervalOverlapOutcome::Rejected(d) if d.code == E_JOIN_INVALID_KEY
    ));
    let iv_never_lo = IntervalJoinInput::new(never, k_0_5, int_ty, None, asc.clone(), sp(0, 1));
    let iv_never_hi = IntervalJoinInput::new(k_0_5, never, int_ty, None, asc.clone(), sp(2, 3));
    assert!(matches!(
        check_interval_overlap_join(
            &mut arena,
            &interner,
            &iv_never_lo,
            &iv_never_hi,
            false,
            sp(0, 4)
        ),
        IntervalOverlapOutcome::Checked(_)
    ));

    // 4. Exhaustive `order.rs` branches (`Trivial`, `Unknown`, `keyed_unique = false`, `Degenerate`).
    let deg = Join3Policy::new(RegionPolicy::Drop, RegionPolicy::Drop, RegionPolicy::Drop);
    assert_eq!(
        propagate_binary_join_order(deg, &asc, &asc, false, true),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::inner_join(),
            &SeqOrderFact::Trivial,
            &asc,
            false,
            false
        ),
        asc
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::outer_join(),
            &SeqOrderFact::Trivial,
            &asc,
            false,
            false
        ),
        non_strict
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::outer_join(),
            &SeqOrderFact::Trivial,
            &SeqOrderFact::Trivial,
            false,
            false
        ),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::outer_join(),
            &SeqOrderFact::Trivial,
            &SeqOrderFact::Unknown,
            false,
            false
        ),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_binary_join_order(
            Join3Policy::outer_join(),
            &SeqOrderFact::Trivial,
            &asc,
            false,
            true
        ),
        asc
    );
    assert_eq!(
        propagate_binary_join_order(Join3Policy::outer_join(), &asc, &non_strict, false, false),
        non_strict
    );
    assert_eq!(
        propagate_nway_join_order(NWayJoinKind::Inner, std::slice::from_ref(&asc), true, true),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_nway_join_order(
            NWayJoinKind::LeftOuter,
            &[SeqOrderFact::Trivial, asc.clone()],
            false,
            true
        ),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_nway_join_order(
            NWayJoinKind::LeftOuter,
            &[SeqOrderFact::Unknown, asc.clone()],
            false,
            true
        ),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        propagate_nway_join_order(
            NWayJoinKind::LeftOuter,
            &[asc.clone(), SeqOrderFact::Unknown],
            false,
            false
        ),
        non_strict
    );
    assert_eq!(
        propagate_diff_order(
            DiffMode::RightOnly,
            &SeqOrderFact::Unknown,
            &asc,
            false,
            true
        ),
        asc
    );
    assert_eq!(
        propagate_diff_order(DiffMode::Symmetric, &asc, &asc, true, true),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_interval_join_order(&SeqOrderFact::Trivial, &asc, false),
        non_strict
    );
    assert_eq!(
        propagate_interval_join_order(&SeqOrderFact::Unknown, &asc, false),
        SeqOrderFact::Unknown
    );
}
