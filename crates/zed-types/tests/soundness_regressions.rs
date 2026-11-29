//! Soundness, transitivity, and exponential-blowup refusal regressions.

use zed_domains::{Congruence, FiniteSet, Interval};
use zed_num::Int;
use zed_types::dnf_compound::{CompoundClause, CompoundDnf};
use zed_types::{Carrier, TypeArena, TypeRefusalKind, is_empty, is_equiv, is_subtype};

#[test]
fn int_divisor_chain_with_neg_finite_is_exact() {
    let mut arena = TypeArena::new();
    let even = arena.int_congruence(Congruence::new(Int::from(2), Int::from(0)));
    let m4_1 = arena.int_congruence(Congruence::new(Int::from(4), Int::from(1)));
    let lit1 = arena.int_singleton(Int::from(1));
    let lit3 = arena.int_singleton(Int::from(3));

    // (1a) int[0..=1] <: (0 mod 2 | {1})
    let r0_1 = arena.int_interval(Interval::from_i64(0, 1));
    let even_or_1 = arena.union([even, lit1]);
    assert_eq!(is_subtype(&arena, r0_1, even_or_1), Ok(true));

    // (1b) int[0..=3] <: (0 mod 2 | 1 mod 4 | {3})
    let r0_3 = arena.int_interval(Interval::from_i64(0, 3));
    let cover_3 = arena.union([even, m4_1, lit3]);
    assert_eq!(is_subtype(&arena, r0_3, cover_3), Ok(true));

    // Negative check: int[0..=7] is NOT covered by (0 mod 2 | 1 mod 4 | {3}) (7 is missing).
    let r0_7 = arena.int_interval(Interval::from_i64(0, 7));
    assert_eq!(is_subtype(&arena, r0_7, cover_3), Ok(false));

    // (1c) Short interval [0..=2] <: (0 mod 2 | 1 mod 4) is exact without refusal.
    let r0_2 = arena.int_interval(Interval::from_i64(0, 2));
    let chain = arena.union([even, m4_1]);
    assert_eq!(is_subtype(&arena, r0_2, chain), Ok(true));
    assert_eq!(is_subtype(&arena, r0_3, chain), Ok(false));

    // Huge interval [0..=10^12] covered by complete divisor chain | finite check.
    let huge = arena.int_interval(Interval::from_i64(0, 1_000_000_000_000));
    let m4_3 = arena.int_congruence(Congruence::new(Int::from(4), Int::from(3)));
    let even_or_m4_3 = arena.union([even, m4_3]);
    assert_eq!(is_subtype(&arena, r0_2, even_or_m4_3), Ok(false));
    let full_chain = arena.union([even, m4_1, m4_3]);
    assert_eq!(is_subtype(&arena, huge, full_chain), Ok(true));
    assert_eq!(is_subtype(&arena, huge, cover_3), Ok(false));
}

#[test]
fn multi_way_arrow_intersections_are_sound() {
    let mut arena = TypeArena::new();
    let s01 = arena.int_set(FiniteSet::from_elements([Int::from(0), Int::from(1)]));
    let s12 = arena.int_set(FiniteSet::from_elements([Int::from(1), Int::from(2)]));
    let s02 = arena.int_set(FiniteSet::from_elements([Int::from(0), Int::from(2)]));
    let s012 = arena.int_set(FiniteSet::from_elements([
        Int::from(0),
        Int::from(1),
        Int::from(2),
    ]));

    // 3-way identical domain with empty triple return intersection -> empty!
    let f1 = arena.func([arena.int_ty], s01);
    let f2 = arena.func([arena.int_ty], s12);
    let f3 = arena.func([arena.int_ty], s02);
    let t_empty = arena.inter([f1, f2, f3]);
    assert_eq!(is_empty(&arena, t_empty), Ok(true));
    assert_eq!(is_subtype(&arena, t_empty, arena.never), Ok(true));

    // 3-way overlapping domains sharing point 2 with empty triple return intersection -> empty!
    let d0_2 = arena.int_interval(Interval::from_i64(0, 2));
    let d1_3 = arena.int_interval(Interval::from_i64(1, 3));
    let d2_4 = arena.int_interval(Interval::from_i64(2, 4));
    let g1 = arena.func([d0_2], s01);
    let g2 = arena.func([d1_3], s12);
    let g3 = arena.func([d2_4], s02);
    let g_empty = arena.inter([g1, g2, g3]);
    assert_eq!(is_empty(&arena, g_empty), Ok(true));

    // 3-way pairwise overlapping with empty triple-domain intersection -> inhabited (`Ok(false)`).
    let d0_1 = arena.int_interval(Interval::from_i64(0, 1));
    let d1_2 = arena.int_interval(Interval::from_i64(1, 2));
    let d2_3 = arena.int_interval(Interval::from_i64(2, 3));
    let h1 = arena.func([d0_1], s01);
    let h2 = arena.func([d1_2], s12);
    let h3 = arena.func([d2_3], s02);
    let h_inhabited = arena.inter([h1, h2, h3]);
    assert_eq!(is_empty(&arena, h_inhabited), Ok(false));

    // 4-way with hidden 3-way sub-conflict and empty 4-way domain intersection -> structural refusal!
    let d10_20 = arena.int_interval(Interval::from_i64(10, 20));
    let g4 = arena.func([d10_20], s012);
    let four_way = arena.inter([g1, g2, g3, g4]);
    let err = is_empty(&arena, four_way).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::OverlappingArrowIntersection);

    // 4-way where all returns share a common witness `{1}` -> provably inhabited (`Ok(false)`).
    let k1 = arena.func([d0_2], s01);
    let k2 = arena.func([d1_3], s12);
    let k3 = arena.func([d2_4], s012);
    let k4 = arena.func([d10_20], s012);
    let four_ok = arena.inter([k1, k2, k3, k4]);
    assert_eq!(is_empty(&arena, four_ok), Ok(false));
}

#[test]
fn morphism_empty_value_and_partial_conjunction_preserve_transitivity() {
    let mut arena = TypeArena::new();

    // (3a) `int ->? never` contains only `{}` (equivalent to `never ->? never` and `never -> int`).
    let int_to_never_p = arena.morphism(arena.int_ty, arena.never, true);
    let bool_to_bool_p = arena.morphism(arena.bool_ty, arena.bool_ty, true);
    let never_to_int_t = arena.morphism(arena.never, arena.int_ty, false);
    let never_to_never_p = arena.morphism(arena.never, arena.never, true);
    assert_eq!(is_subtype(&arena, int_to_never_p, bool_to_bool_p), Ok(true));
    assert_eq!(is_subtype(&arena, int_to_never_p, never_to_int_t), Ok(true));
    assert_eq!(is_equiv(&arena, int_to_never_p, never_to_never_p), Ok(true));
    assert_eq!(is_equiv(&arena, int_to_never_p, never_to_int_t), Ok(true));

    // (3b) `(int ->? int) & (bool ->? bool)` has empty key intersection => `{ {} }`.
    let int_to_int_p = arena.morphism(arena.int_ty, arena.int_ty, true);
    let conj_keys_empty = arena.inter([int_to_int_p, bool_to_bool_p]);
    assert_eq!(
        is_equiv(&arena, conj_keys_empty, never_to_never_p),
        Ok(true)
    );
    assert_eq!(
        is_subtype(&arena, conj_keys_empty, never_to_int_t),
        Ok(true)
    );

    // Partial conjunction with empty value intersection also collapses to `{ {} }`.
    let lit1 = arena.int_singleton(Int::from(1));
    let lit2 = arena.int_singleton(Int::from(2));
    let m1 = arena.morphism(arena.int_ty, lit1, true);
    let m2 = arena.morphism(arena.int_ty, lit2, true);
    let conj_vals_empty = arena.inter([m1, m2]);
    assert_eq!(
        is_subtype(&arena, conj_vals_empty, bool_to_bool_p),
        Ok(true)
    );
    assert_eq!(
        is_subtype(&arena, conj_vals_empty, never_to_int_t),
        Ok(true)
    );
    assert_eq!(
        is_equiv(&arena, conj_vals_empty, never_to_never_p),
        Ok(true)
    );
}

#[test]
fn compound_universe_absorption_and_int_clause_complement_refusal() {
    let mut arena = TypeArena::new();

    // (4) `(!int | (int, int)) & (!bool | (bool, bool))` must NOT spuriously refuse!
    let not_int = arena.neg(arena.int_ty);
    let not_bool = arena.neg(arena.bool_ty);
    let tup_ii = arena.tuple([arena.int_ty, arena.int_ty]);
    let tup_bb = arena.tuple([arena.bool_ty, arena.bool_ty]);
    let lhs = arena.union([not_int, tup_ii]);
    let rhs = arena.union([not_bool, tup_bb]);
    let inter_ty = arena.inter([lhs, rhs]);
    assert_eq!(is_empty(&arena, inter_ty), Ok(false));

    // Negating a single empty-pos/empty-neg clause yields `CompoundDnf::Empty`.
    let full_clause = CompoundDnf::Clauses(vec![CompoundClause {
        pos_conj: Vec::new(),
        pos_disj: Vec::new(),
        neg: Vec::new(),
    }]);
    assert!(full_clause.neg(Carrier::Tuple).unwrap().is_empty());

    // (5) Complementing multi-clause integer congruence diffs refuses cleanly instead of 2^k blowup.
    let m2 = arena.int_congruence(Congruence::new(Int::from(2), Int::from(0)));
    let m3 = arena.int_congruence(Congruence::new(Int::from(3), Int::from(0)));
    let m5 = arena.int_congruence(Congruence::new(Int::from(5), Int::from(0)));
    let m7 = arena.int_congruence(Congruence::new(Int::from(7), Int::from(0)));
    let c1 = arena.diff(m2, m3);
    let c2 = arena.diff(m5, m7);
    let multi_cong = arena.union([c1, c2]);
    let neg_multi_cong = arena.neg(multi_cong);
    let err = is_empty(&arena, neg_multi_cong).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::CompoundDnfCrossProduct);
}
