//! Static typing tests for `zed_check::join` binary 3-region joins:
//! - All 15 meaningful 3-region binary join forms + `Degenerate` against `design/04-01 §3.2`,
//! - Static region deletion (`#none` & `#assertEmpty` elimination) and stored `#none` vs `#notFound`.

use zed_check::join::{
    AbsenceTag, E_JOIN_ASSERT_EMPTY_VIOLATED, E_JOIN_INVALID_KEY, E_JOIN_NON_COLLECTION,
    Join3CheckOutcome, Join3Kind, Join3Policy, JoinInput, RegionPolicy, RegionPresence,
    check_binary_join3,
};
use zed_check::order::{OrderKeyId, OrderRelation, SeqOrderFact};
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_types::{TypeArena, TypeId, is_equiv};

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
fn binary_join3_normative_table_static_region_deletion_and_absence_distinction() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let (int_ty, bool_ty, str_ty, never) = (arena.int_ty, arena.bool_ty, arena.str_ty, arena.never);
    let k_0_5 = iv_ty(&mut arena, 0, 5);
    let k_0_10 = iv_ty(&mut arena, 0, 10);
    let k_3_8 = iv_ty(&mut arena, 3, 8);
    let k_3_12 = iv_ty(&mut arena, 3, 12);
    let k_6_10 = iv_ty(&mut arena, 6, 10);

    let a_ty = bounded(&mut arena, k_0_5, k_0_10, int_ty, true);
    let b_ty = bounded(&mut arena, k_3_8, k_3_12, bool_ty, true);
    let asc_id = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));
    let a_in = JoinInput::new(a_ty, asc_id.clone(), sp(0, 1));
    let b_in = JoinInput::new(b_ty, asc_id.clone(), sp(2, 3));

    // 1. Inner join: L' = 3..=5, U' = 3..=10, V' = (int, bool).
    let inner_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &a_in,
        &b_in,
        Join3Policy::inner_join(),
        sp(0, 4),
    );
    assert!(matches!(inner_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(inner) = inner_out {
        assert_eq!(inner.kind, Join3Kind::Inner);
        assert!(inner.verify_digest());
        let exp_l = iv_ty(&mut arena, 3, 5);
        let exp_u = iv_ty(&mut arena, 3, 10);
        let exp_v = arena.tuple([arena.int_ty, arena.bool_ty]);
        assert_eq!(is_equiv(&arena, inner.bounds.guarantee, exp_l), Ok(true));
        assert_eq!(is_equiv(&arena, inner.bounds.permission, exp_u), Ok(true));
        assert_eq!(inner.bounds.val_ty, exp_v);
        assert!(!inner.bounds.needs_runtime_assert_empty);
        assert_eq!(inner.output_order, asc_id);
    }

    // 2. Left join: L' = L_a, U' = U_a, V' = (int, bool | #none).
    let left_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &a_in,
        &b_in,
        Join3Policy::left_join(),
        sp(0, 4),
    );
    assert!(matches!(left_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(left) = left_out {
        assert_eq!(left.kind, Join3Kind::Left);
        assert_eq!(is_equiv(&arena, left.bounds.guarantee, k_0_5), Ok(true));
        assert_eq!(is_equiv(&arena, left.bounds.permission, k_0_10), Ok(true));
        assert_eq!(left.bounds.left_absence, AbsenceTag::Omitted);
        assert_eq!(left.bounds.right_absence, AbsenceTag::NoneAtom);
    }

    // 3. Difference join (LeftAnti): L' = 0..=2, U' = 0..=2 | 9..=10.
    let diff_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &a_in,
        &b_in,
        Join3Policy::left_anti_join(),
        sp(0, 4),
    );
    assert!(matches!(diff_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(diff_j) = diff_out {
        let exp_diff_l = iv_ty(&mut arena, 0, 2);
        let u_part2 = iv_ty(&mut arena, 9, 10);
        let exp_diff_u = arena.union([exp_diff_l, u_part2]);
        assert_eq!(
            is_equiv(&arena, diff_j.bounds.guarantee, exp_diff_l),
            Ok(true)
        );
        assert_eq!(
            is_equiv(&arena, diff_j.bounds.permission, exp_diff_u),
            Ok(true)
        );
        assert_eq!(diff_j.bounds.val_ty, arena.int_ty);
    }

    for pol in [
        Join3Policy::right_join(),
        Join3Policy::outer_join(),
        Join3Policy::right_anti_join(),
        Join3Policy::symmetric_diff(),
    ] {
        let out = check_binary_join3(&mut arena, &mut interner, &a_in, &b_in, pol, sp(0, 4));
        assert!(matches!(out, Join3CheckOutcome::Checked(_)));
        if let Join3CheckOutcome::Checked(plan) = out {
            assert!(plan.verify_digest());
            assert_ne!(plan.kind, Join3Kind::Degenerate);
        }
    }

    // 5. Static region deletion on exact domains.
    let exact_a = bounded(&mut arena, k_0_5, k_0_5, int_ty, true);
    let exact_b = bounded(&mut arena, k_0_5, k_0_5, str_ty, true);
    let zip_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &JoinInput::new(exact_a, asc_id.clone(), sp(0, 1)),
        &JoinInput::new(exact_b, asc_id.clone(), sp(2, 3)),
        Join3Policy::zip(),
        sp(0, 4),
    );
    assert!(matches!(zip_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(zip_ok) = zip_out {
        assert_eq!(zip_ok.kind, Join3Kind::Zip);
        assert!(!zip_ok.bounds.needs_runtime_assert_empty);
        assert_eq!(zip_ok.bounds.left_presence, RegionPresence::Empty);
        assert_eq!(zip_ok.bounds.right_presence, RegionPresence::Empty);
    }

    let exact_right = bounded(&mut arena, k_6_10, k_6_10, str_ty, true);
    let dj_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &JoinInput::new(exact_a, asc_id.clone(), sp(0, 1)),
        &JoinInput::new(exact_right, asc_id.clone(), sp(2, 3)),
        Join3Policy::disjoint_union(),
        sp(0, 4),
    );
    assert!(matches!(dj_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(dj_ok) = dj_out {
        assert!(!dj_ok.bounds.needs_runtime_assert_empty);
        assert_eq!(dj_ok.bounds.both_presence, RegionPresence::Empty);
        assert_eq!(is_equiv(&arena, dj_ok.bounds.guarantee, k_0_10), Ok(true));
        assert_eq!(is_equiv(&arena, dj_ok.bounds.permission, k_0_10), Ok(true));
    }

    let sup_b = bounded(&mut arena, k_0_10, k_0_10, bool_ty, true);
    let left_tight_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &JoinInput::new(exact_a, asc_id.clone(), sp(0, 1)),
        &JoinInput::new(sup_b, asc_id.clone(), sp(2, 3)),
        Join3Policy::left_join(),
        sp(0, 4),
    );
    assert!(matches!(left_tight_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(left_tight) = left_tight_out {
        assert_eq!(left_tight.bounds.right_absence, AbsenceTag::Omitted);
        let exp_tight_v = arena.tuple([int_ty, bool_ty]);
        assert_eq!(left_tight.bounds.val_ty, exp_tight_v);
    }

    let none_atom = arena.atom(interner.intern("none"));
    let nullable_v = arena.union([bool_ty, none_atom]);
    let partial_b = bounded(&mut arena, never, k_0_10, nullable_v, true);
    let left_nf_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &JoinInput::new(exact_a, asc_id.clone(), sp(0, 1)),
        &JoinInput::new(partial_b, asc_id.clone(), sp(2, 3)),
        Join3Policy::left_join(),
        sp(0, 4),
    );
    assert!(matches!(left_nf_out, Join3CheckOutcome::Checked(_)));
    if let Join3CheckOutcome::Checked(left_nf) = left_nf_out {
        assert_eq!(left_nf.bounds.right_absence, AbsenceTag::NotFoundAtom);
    }

    let partial_a = bounded(&mut arena, never, k_0_10, int_ty, true);
    for pol in [
        Join3Policy::foreign_key_inner(),
        Join3Policy::right_foreign_key_inner(),
        Join3Policy::asserted_left_join(),
        Join3Policy::asserted_right_join(),
        Join3Policy::left_diff_subset(),
        Join3Policy::right_diff_subset(),
    ] {
        let out = check_binary_join3(
            &mut arena,
            &mut interner,
            &JoinInput::new(partial_a, asc_id.clone(), sp(0, 1)),
            &JoinInput::new(partial_b, asc_id.clone(), sp(2, 3)),
            pol,
            sp(0, 4),
        );
        assert!(matches!(
            out,
            Join3CheckOutcome::Checked(p) if p.bounds.needs_runtime_assert_empty
        ));
    }

    let deg = Join3Policy::new(RegionPolicy::Drop, RegionPolicy::Drop, RegionPolicy::Drop);
    assert_eq!(deg.classify(), Join3Kind::Degenerate);
    let deg_out = check_binary_join3(
        &mut arena,
        &mut interner,
        &JoinInput::new(partial_a, asc_id.clone(), sp(0, 1)),
        &JoinInput::new(partial_b, asc_id, sp(2, 3)),
        deg,
        sp(0, 4),
    );
    assert!(matches!(
        deg_out,
        Join3CheckOutcome::Checked(p) if p.bounds.val_ty == arena.never
    ));
}

#[test]
fn binary_join3_contradictory_assert_empty_infinite_keys_and_arrays() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let (int_ty, bool_ty, str_ty, never, unit) = (
        arena.int_ty,
        arena.bool_ty,
        arena.str_ty,
        arena.never,
        arena.unit,
    );
    let asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));

    // 1. Multi-region contradiction: LeftOnly=AssertEmpty + Both=AssertEmpty with
    //    L_a=0..=5, U_a=0..=10, L_b=6..=10, U_b=0..=10 passes individual checks,
    //    then fails post-conditioning `L' <: U'` (`first_asserted_region`).
    let k_0_5 = iv_ty(&mut arena, 0, 5);
    let k_0_10 = iv_ty(&mut arena, 0, 10);
    let k_6_10 = iv_ty(&mut arena, 6, 10);
    let contra_a = JoinInput::new(
        bounded(&mut arena, k_0_5, k_0_10, int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let contra_b = JoinInput::new(
        bounded(&mut arena, k_6_10, k_0_10, bool_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    let contra_pol = Join3Policy::new(
        RegionPolicy::AssertEmpty,
        RegionPolicy::AssertEmpty,
        RegionPolicy::Keep,
    );
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &contra_a,
            &contra_b,
            contra_pol,
            sp(0, 4)
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_ASSERT_EMPTY_VIOLATED
    ));

    let contra_pol2 = Join3Policy::new(
        RegionPolicy::Keep,
        RegionPolicy::AssertEmpty,
        RegionPolicy::AssertEmpty,
    );
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &contra_b,
            &contra_a,
            contra_pol2,
            sp(0, 4)
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_ASSERT_EMPTY_VIOLATED
    ));

    // 2. Non-finite (`str`) key carrier exercises every branch of `compute_output_finite`.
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
    for (pol, expect_fin) in [
        (Join3Policy::inner_join(), true),
        (Join3Policy::outer_join(), false),
        (Join3Policy::left_anti_join(), true),
        (Join3Policy::right_anti_join(), false),
        (
            Join3Policy::new(RegionPolicy::Drop, RegionPolicy::Drop, RegionPolicy::Drop),
            true,
        ),
    ] {
        let out = check_binary_join3(&mut arena, &mut interner, &str_fin, &str_inf, pol, sp(0, 4));
        assert!(matches!(
            out,
            Join3CheckOutcome::Checked(p) if p.bounds.finite == expect_fin
        ));
    }

    // 3. Array vs array (`keyed_unique = false`), unit-keyed trivial domain, never-keyed empty domain,
    //    and right-side validation errors.
    let arr_a = JoinInput::new(arena.array(int_ty), asc.clone(), sp(0, 1));
    let arr_b = JoinInput::new(arena.array(bool_ty), asc.clone(), sp(2, 3));
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &arr_a,
            &arr_b,
            Join3Policy::inner_join(),
            sp(0, 4)
        ),
        Join3CheckOutcome::Checked(_)
    ));

    let unit_map = JoinInput::new(
        bounded(&mut arena, unit, unit, int_ty, true),
        asc.clone(),
        sp(0, 1),
    );
    let never_map = JoinInput::new(
        bounded(&mut arena, never, never, int_ty, true),
        asc.clone(),
        sp(2, 3),
    );
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &unit_map,
            &unit_map,
            Join3Policy::inner_join(),
            sp(0, 4)
        ),
        Join3CheckOutcome::Checked(p) if p.output_order == SeqOrderFact::Trivial
    ));
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &never_map,
            &unit_map,
            Join3Policy::disjoint_union(),
            sp(0, 4)
        ),
        Join3CheckOutcome::Checked(p) if !p.bounds.needs_runtime_assert_empty
    ));

    // Right operand non-collection and invalid key.
    let non_coll = JoinInput::new(int_ty, SeqOrderFact::Unknown, sp(2, 3));
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &str_fin,
            &non_coll,
            Join3Policy::inner_join(),
            sp(0, 4)
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_NON_COLLECTION
    ));
    let nan_map = JoinInput::new(arena.map(arena.f64_ty, int_ty), asc, sp(2, 3));
    assert!(matches!(
        check_binary_join3(
            &mut arena,
            &mut interner,
            &str_fin,
            &nan_map,
            Join3Policy::inner_join(),
            sp(0, 4)
        ),
        Join3CheckOutcome::Rejected(d) if d.code == E_JOIN_INVALID_KEY
    ));
}
