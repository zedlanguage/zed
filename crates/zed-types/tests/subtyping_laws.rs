//! Semantic subtyping lattice laws, scalar domains (`IntDomain` intervals,
//! congruences, finite sets; `FloatDomain` `f16`/`bf16`/`f32`/`f64`), and
//! failure-atom / payload algebra tests.

use zed_domains::{
    Bound, Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_types::{
    SubtypeChecker, TypeArena, TypeId, TypeRefusalKind, is_disjoint, is_empty, is_equiv, is_subtype,
};

#[test]
fn boolean_lattice_laws_hold_across_mixed_scalar_types() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let a_err = arena.atom(interner.intern("err"));
    let a_ok = arena.atom(interner.intern("ok"));
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r3_10 = arena.int_interval(Interval::from_i64(3, 10));
    let f0_1 = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        false,
    ));

    let sample = [
        arena.never,
        arena.any,
        arena.unit,
        arena.bool_ty,
        arena.bool_true,
        arena.bool_false,
        arena.int_ty,
        r0_5,
        r3_10,
        arena.rat_ty,
        arena.f64_ty,
        f0_1,
        arena.str_ty,
        arena.bytes_ty,
        arena.any_atom,
        a_err,
        a_ok,
    ];

    let mut checker = SubtypeChecker::new(&arena);
    for &t in &sample {
        assert_eq!(checker.is_subtype(t, t), Ok(true));
        assert_eq!(checker.is_subtype(arena.never, t), Ok(true));
        assert_eq!(checker.is_subtype(t, arena.any), Ok(true));
    }
    for &a in &sample {
        for &b in &sample {
            let ab = checker.is_subtype(a, b).unwrap();
            let ba = checker.is_subtype(b, a).unwrap();
            assert_eq!(checker.is_equiv(a, b), Ok(ab && ba));
            if ab {
                for &c in &sample {
                    if checker.is_subtype(b, c).unwrap() {
                        assert_eq!(checker.is_subtype(a, c), Ok(true));
                    }
                }
            }
        }
    }

    let u = arena.union([r0_5, a_err, arena.bool_true]);
    let v = arena.union([r3_10, a_ok, arena.bool_false]);
    let u_or_v = arena.union([u, v]);
    let not_u_or_v = arena.neg(u_or_v);
    let not_u = arena.neg(u);
    let not_v = arena.neg(v);
    let not_u_and_not_v = arena.inter([not_u, not_v]);
    assert_eq!(is_equiv(&arena, not_u_or_v, not_u_and_not_v), Ok(true));

    let u_and_v = arena.inter([u, v]);
    let not_u_and_v = arena.neg(u_and_v);
    let not_u_or_not_v = arena.union([not_u, not_v]);
    assert_eq!(is_equiv(&arena, not_u_and_v, not_u_or_not_v), Ok(true));

    let u1 = arena.union([r0_5, a_err]);
    let u2 = arena.union([r3_10, a_err]);
    let lhs = arena.inter([u1, u2]);
    let i1 = arena.inter([r0_5, r3_10]);
    let i2 = arena.inter([r0_5, a_err]);
    let i3 = arena.inter([a_err, r3_10]);
    let i4 = arena.inter([a_err, a_err]);
    let rhs = arena.union([i1, i2, i3, i4]);
    assert_eq!(is_equiv(&arena, lhs, rhs), Ok(true));

    let diff_uv = arena.diff(u, v);
    let inter_not_v = arena.inter([u, not_v]);
    assert_eq!(is_equiv(&arena, diff_uv, inter_not_v), Ok(true));

    assert!(!arena.is_subtype(TypeId(9999), arena.int_ty));
    assert!(!arena.is_subtype(arena.int_ty, TypeId(9999)));
}

#[test]
fn refined_int_domain_intervals_congruences_and_finite_sets() {
    let mut arena = TypeArena::new();
    let r1_5 = arena.int_interval(Interval::from_i64(1, 5));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r6_10 = arena.int_interval(Interval::from_i64(6, 10));

    assert_eq!(is_subtype(&arena, r1_5, r0_10), Ok(true));
    assert_eq!(is_subtype(&arena, r0_10, r1_5), Ok(false));
    let split = arena.union([r0_5, r6_10]);
    assert_eq!(is_equiv(&arena, r0_10, split), Ok(true));

    let diff = arena.diff(r0_10, r0_5);
    assert_eq!(is_equiv(&arena, diff, r6_10), Ok(true));

    let even = arena.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let odd = arena.int_congruence(Congruence::new(Int::from(2), Int::one()));
    let r0_4 = arena.int_interval(Interval::from_i64(0, 4));
    let even_0_4 = arena.inter([even, r0_4]);
    let set_024 = arena.int_set(FiniteSet::from_elements([
        Int::from(0),
        Int::from(2),
        Int::from(4),
    ]));
    assert_eq!(is_subtype(&arena, even_0_4, set_024), Ok(true));
    assert_eq!(is_subtype(&arena, set_024, even_0_4), Ok(true));
    assert_eq!(is_equiv(&arena, even_0_4, set_024), Ok(true));

    let even_or_odd = arena.union([even, odd]);
    assert_eq!(is_subtype(&arena, arena.int_ty, even_or_odd), Ok(true));
    assert_eq!(is_disjoint(&arena, even, odd), Ok(true));

    let m4_1 = arena.int_congruence(Congruence::new(Int::from(4), Int::from(1)));
    let m4_3 = arena.int_congruence(Congruence::new(Int::from(4), Int::from(3)));
    let chain_cover = arena.union([even, m4_1, m4_3]);
    assert_eq!(is_subtype(&arena, arena.int_ty, chain_cover), Ok(true));

    let incomplete_chain = arena.union([even, m4_1]);
    assert_eq!(
        is_subtype(&arena, arena.int_ty, incomplete_chain),
        Ok(false)
    );

    let even_0_10 = arena.inter([even, r0_10]);
    let even_6_10 = arena.inter([even, r6_10]);
    let even_split = arena.union([even_0_4, even_6_10]);
    assert_eq!(is_subtype(&arena, even_0_10, even_split), Ok(true));

    let m3_0 = arena.int_congruence(Congruence::new(Int::from(3), Int::zero()));
    let two_or_three = arena.union([even, m3_0]);
    assert_eq!(is_subtype(&arena, arena.int_ty, two_or_three), Ok(false));

    let m3_1 = arena.int_congruence(Congruence::new(Int::from(3), Int::from(1)));
    let m3_2 = arena.int_congruence(Congruence::new(Int::from(3), Int::from(2)));
    let coprime_dense = arena.union([even, m3_0, m3_1]);
    let err = is_subtype(&arena, arena.int_ty, coprime_dense).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::CoprimeCongruenceCover);
    assert!(!err.repair_hint.is_empty());

    let r0_2 = arena.int_interval(Interval::from_i64(0, 2));
    assert_eq!(is_subtype(&arena, r0_2, incomplete_chain), Ok(true));
    let r0_3 = arena.int_interval(Interval::from_i64(0, 3));
    assert_eq!(is_subtype(&arena, r0_3, incomplete_chain), Ok(false));

    let s13 = arena.int_set(FiniteSet::from_elements([Int::from(1), Int::from(3)]));
    assert_eq!(is_subtype(&arena, s13, odd), Ok(true));
    assert_eq!(is_subtype(&arena, s13, even), Ok(false));

    let not_eo = arena.neg(even_or_odd);
    let neither = arena.inter([arena.int_ty, not_eo]);
    assert_eq!(is_empty(&arena, neither), Ok(true));

    let m3_01 = arena.union([m3_0, m3_1]);
    let not_01 = arena.diff(arena.int_ty, m3_01);
    assert_eq!(is_equiv(&arena, not_01, m3_2), Ok(true));
}

#[test]
fn float_interval_total_order_subtyping_across_all_four_precisions() {
    let mut arena = TypeArena::new();

    let both_zeros = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(-0.0),
        CanonF64::new(0.0),
        false,
    ));
    let pos_zero = arena.f64_interval(FloatInterval64::singleton(CanonF64::new(0.0)));
    let neg_zero = arena.f64_interval(FloatInterval64::singleton(CanonF64::new(-0.0)));
    let only_neg = arena.diff(both_zeros, pos_zero);
    assert_eq!(is_empty(&arena, only_neg), Ok(false));
    assert_eq!(is_equiv(&arena, only_neg, neg_zero), Ok(true));

    let neg_part = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(-1.0),
        CanonF64::new(-0.0),
        false,
    ));
    let pos_part = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        false,
    ));
    let full_m1_p1 = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(-1.0),
        CanonF64::new(1.0),
        false,
    ));
    let glued = arena.union([neg_part, pos_part]);
    assert_eq!(is_equiv(&arena, glued, full_m1_p1), Ok(true));

    let non_nan = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(f64::NEG_INFINITY),
        CanonF64::new(f64::INFINITY),
        false,
    ));
    let nan_only = arena.f64_interval(FloatInterval64::nan_only());
    assert_eq!(is_subtype(&arena, full_m1_p1, non_nan), Ok(true));
    assert_eq!(is_subtype(&arena, arena.f64_ty, non_nan), Ok(false));
    let f64_minus_non_nan = arena.diff(arena.f64_ty, non_nan);
    assert_eq!(is_equiv(&arena, f64_minus_non_nan, nan_only), Ok(true));

    let f16_01 = arena.f16_interval(FloatInterval16::closed(
        CanonF16::from_f64(0.0),
        CanonF16::from_f64(1.0),
        false,
    ));
    let bf16_01 = arena.bf16_interval(FloatIntervalBf16::closed(
        CanonBf16::from_f64(0.0),
        CanonBf16::from_f64(1.0),
        false,
    ));
    let f32_01 = arena.f32_interval(FloatInterval32::closed(
        CanonF32::new(0.0),
        CanonF32::new(1.0),
        false,
    ));
    assert_eq!(is_subtype(&arena, f16_01, arena.f16_ty), Ok(true));
    assert_eq!(is_subtype(&arena, bf16_01, arena.bf16_ty), Ok(true));
    assert_eq!(is_subtype(&arena, f32_01, arena.f32_ty), Ok(true));
    assert_eq!(is_disjoint(&arena, f16_01, bf16_01), Ok(true));
    assert_eq!(is_disjoint(&arena, f32_01, arena.f64_ty), Ok(true));
    assert_eq!(is_disjoint(&arena, f16_01, arena.f32_ty), Ok(true));
}

#[test]
fn failure_atoms_payloads_and_cofinite_atom_algebra() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let err = interner.intern("err");
    let warn = interner.intern("warn");
    let bare_err = arena.atom(err);
    let bare_warn = arena.atom(warn);
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let r6_10 = arena.int_interval(Interval::from_i64(6, 10));
    let p_0_5 = arena.atom_payload(err, r0_5);
    let p_0_10 = arena.atom_payload(err, r0_10);
    let p_6_10 = arena.atom_payload(err, r6_10);
    let p_any = arena.atom_any_payload(err);

    assert_eq!(is_subtype(&arena, p_0_5, p_0_10), Ok(true));
    assert_eq!(is_subtype(&arena, p_0_10, p_any), Ok(true));
    assert_eq!(is_subtype(&arena, p_any, arena.any_atom), Ok(true));
    assert_eq!(is_subtype(&arena, bare_err, arena.any_atom), Ok(true));
    assert_eq!(is_disjoint(&arena, bare_err, p_any), Ok(true));
    let err_both = arena.union([bare_err, p_any]);
    assert_eq!(is_subtype(&arena, arena.any_atom, err_both), Ok(false));

    let diff_p = arena.diff(p_0_10, p_0_5);
    assert_eq!(is_equiv(&arena, diff_p, p_6_10), Ok(true));

    let src = arena.union([arena.int_ty, bare_err, p_0_10, bare_warn]);
    let res = arena.diff(src, err_both);
    let expected = arena.union([arena.int_ty, bare_warn]);
    assert_eq!(is_equiv(&arena, res, expected), Ok(true));

    let cofinite = arena.diff(arena.any_atom, bare_err);
    let mut checker = SubtypeChecker::new(&arena);
    assert_eq!(checker.is_inhabited(cofinite), Ok(true));
    assert_eq!(checker.is_subtype(bare_warn, cofinite), Ok(true));
    assert_eq!(checker.is_subtype(bare_err, cofinite), Ok(false));
    assert_eq!(checker.is_subtype(p_0_5, cofinite), Ok(true));
    assert_eq!(checker.arena().len(), arena.len());

    let non_neg = arena.int_interval(Interval::at_least(Int::zero()));
    let neg_ints = arena.int_interval(Interval::closed(
        Bound::NegInf,
        Bound::Finite(Int::from(-1)),
    ));
    let int_minus_non_neg = arena.diff(arena.int_ty, non_neg);
    assert_eq!(is_equiv(&arena, int_minus_non_neg, neg_ints), Ok(true));
}
