//! Compound carrier semantic subtyping (`Tuple`, function-holding tuples,
//! `Fn`, overloaded arrows, `Array`, `Set`, `Morphism`), structural refusals,
//! and deep stack-safety tests.

#![forbid(unsafe_code)]

use zed_domains::{DomainRefusal, FiniteSet, Interval};
use zed_ds::DsError;
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{
    TypeArena, TypeRefusal, TypeRefusalKind, format_type, is_disjoint, is_empty, is_equiv,
    is_subtype, without_atoms,
};

#[test]
fn tuple_subtyping_factoring_unit_prop_and_function_holding_tuples() {
    let mut arena = TypeArena::new();
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r6_10 = arena.int_interval(Interval::from_i64(6, 10));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));

    let big = arena.tuple([r0_10, arena.bool_ty]);
    let left = arena.tuple([r0_5, arena.bool_ty]);
    let right = arena.tuple([r6_10, arena.bool_ty]);
    let left_or_right = arena.union([left, right]);
    assert_eq!(is_equiv(&arena, big, left_or_right), Ok(true));

    let t1 = arena.tuple([arena.int_ty]);
    let t2 = arena.tuple([arena.int_ty, arena.int_ty]);
    let t1_and_t2 = arena.inter([t1, t2]);
    assert_eq!(is_disjoint(&arena, t1, t2), Ok(true));
    assert_eq!(is_empty(&arena, t1_and_t2), Ok(true));

    let bb = arena.tuple([arena.bool_ty, arena.bool_ty]);
    let tt = arena.tuple([arena.bool_true, arena.bool_true]);
    let tf = arena.tuple([arena.bool_true, arena.bool_false]);
    let ft = arena.tuple([arena.bool_false, arena.bool_true]);
    let ff = arena.tuple([arena.bool_false, arena.bool_false]);
    let all4 = arena.union([tt, tf, ft, ff]);
    assert_eq!(is_equiv(&arena, bb, all4), Ok(true));
    let only3 = arena.union([tt, tf, ft]);
    assert_eq!(is_subtype(&arena, bb, only3), Ok(false));

    let r1_3 = arena.int_interval(Interval::from_i64(1, 3));
    let grid_box = arena.tuple([r1_3, r1_3]);
    let mut cells = Vec::new();
    for x in 1..=3 {
        for y in 1..=3 {
            let tx = arena.int_singleton(Int::from(x));
            let ty = arena.int_singleton(Int::from(y));
            cells.push(arena.tuple([tx, ty]));
        }
    }
    let grid_union = arena.union(cells);
    assert_eq!(is_equiv(&arena, grid_box, grid_union), Ok(true));

    let r6_t = arena.tuple([r6_10, arena.bool_true]);
    let r6_f = arena.tuple([r6_10, arena.bool_false]);
    let cascade = arena.union([left, r6_t, r6_f]);
    assert_eq!(is_equiv(&arena, big, cascade), Ok(true));

    let r0_6 = arena.int_interval(Interval::from_i64(0, 6));
    let r4_10 = arena.int_interval(Interval::from_i64(4, 10));
    let outer_sq = arena.tuple([r0_10, r0_10]);
    let sq_a = arena.tuple([r0_6, r0_6]);
    let sq_b = arena.tuple([r4_10, r4_10]);
    let two_sq = arena.union([sq_a, sq_b]);
    assert_eq!(is_subtype(&arena, outer_sq, two_sq), Ok(false));

    let s01 = arena.int_interval(Interval::from_i64(0, 1));
    let s12 = arena.int_interval(Interval::from_i64(1, 2));
    let s02 = arena.int_set(FiniteSet::from_elements([Int::from(0), Int::from(2)]));
    let r0_2 = arena.int_interval(Interval::from_i64(0, 2));
    let pinwheel_target = arena.tuple([r0_2, r0_2]);
    let p1 = arena.tuple([s01, s01]);
    let p2 = arena.tuple([s12, s12]);
    let p3 = arena.tuple([s02, s02]);
    let pinwheel = arena.union([p1, p2, p3]);
    let refusal = is_subtype(&arena, pinwheel_target, pinwheel).unwrap_err();
    assert_eq!(refusal.kind, TypeRefusalKind::CoupledTupleCover);

    // Function-holding tuple `Diff` soundness.
    let f_wide = arena.func([arena.int_ty], arena.int_ty);
    let f_narrow_dom = arena.func([r0_5], arena.int_ty);
    let ft_bool = arena.tuple([f_wide, arena.bool_ty]);
    let ft_true = arena.tuple([f_wide, arena.bool_true]);
    let ft_false = arena.tuple([f_wide, arena.bool_false]);
    let ft_diff = arena.diff(ft_bool, ft_true);
    let ft_pair_union = arena.union([ft_true, ft_false]);
    assert_eq!(is_equiv(&arena, ft_diff, ft_false), Ok(true));
    assert_eq!(is_subtype(&arena, ft_bool, ft_pair_union), Ok(true));
    let ft_narrow = arena.tuple([f_narrow_dom, arena.bool_ty]);
    let ft_narrow_diff = arena.diff(ft_narrow, ft_bool);
    assert_eq!(is_subtype(&arena, ft_narrow, ft_bool), Ok(false));
    assert_eq!(is_subtype(&arena, ft_bool, ft_narrow), Ok(true));
    assert_eq!(is_empty(&arena, ft_narrow_diff), Ok(false));

    let not_big = arena.neg(big);
    assert_eq!(is_empty(&arena, not_big), Ok(false));
}

#[test]
fn function_subtyping_overloaded_arrows_and_refusals() {
    let mut arena = TypeArena::new();
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r5_10 = arena.int_interval(Interval::from_i64(5, 10));
    let r6_10 = arena.int_interval(Interval::from_i64(6, 10));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let r5_15 = arena.int_interval(Interval::from_i64(5, 15));

    let f_sub = arena.func([arena.int_ty], r0_5);
    let f_sup = arena.func([r0_5], arena.int_ty);
    assert_eq!(is_subtype(&arena, f_sub, f_sup), Ok(true));
    assert_eq!(is_subtype(&arena, f_sup, f_sub), Ok(false));

    let empty_fn = arena.func([arena.int_ty], arena.never);
    let vacuous_fn = arena.func([arena.never], arena.never);
    let never_to_int = arena.func([arena.never], arena.int_ty);
    assert_eq!(is_empty(&arena, empty_fn), Ok(true));
    assert_eq!(is_subtype(&arena, empty_fn, f_sub), Ok(true));
    assert_eq!(is_empty(&arena, vacuous_fn), Ok(false));
    // `f_sub = int .. _ -> int[0..=5]` does NOT subtype `never .. _ -> never` (`R1 <: R2` required).
    assert_eq!(is_subtype(&arena, f_sub, vacuous_fn), Ok(false));
    assert_eq!(is_subtype(&arena, f_sub, never_to_int), Ok(true));
    assert_eq!(is_subtype(&arena, vacuous_fn, never_to_int), Ok(true));
    assert_eq!(is_subtype(&arena, vacuous_fn, f_sub), Ok(false));

    let f2 = arena.func([arena.int_ty, arena.bool_ty], arena.int_ty);
    assert_eq!(is_disjoint(&arena, f_sub, f2), Ok(true));

    let int_to_int = arena.func([arena.int_ty], arena.int_ty);
    let int_to_bool = arena.func([arena.int_ty], arena.bool_ty);
    let conflict = arena.inter([int_to_int, int_to_bool]);
    assert_eq!(is_empty(&arena, conflict), Ok(true));

    let a1 = arena.func([arena.int_ty], r0_5);
    let a2 = arena.func([arena.bool_ty], r6_10);
    let overload = arena.inter([a1, a2]);
    assert_eq!(is_empty(&arena, overload), Ok(false));
    let int_or_bool = arena.union([arena.int_ty, arena.bool_ty]);
    let int_or_str = arena.union([arena.int_ty, arena.str_ty]);
    let target_ok = arena.func([int_or_bool], r0_10);
    let target_bad = arena.func([int_or_bool], r0_5);
    let target_too_wide = arena.func([int_or_str], r0_10);
    assert_eq!(is_subtype(&arena, overload, target_ok), Ok(true));
    assert_eq!(is_subtype(&arena, overload, target_bad), Ok(false));
    assert_eq!(is_subtype(&arena, overload, target_too_wide), Ok(false));

    let ov1 = arena.func([r0_10], r0_10);
    let ov2 = arena.func([r5_15], r5_15);
    let ov_both = arena.inter([ov1, ov2]);
    let target_mid = arena.func([r5_10], r5_10);
    let seven = arena.int_singleton(Int::from(7));
    let target_too_tight = arena.func([r5_10], seven);
    assert_eq!(is_subtype(&arena, ov_both, target_mid), Ok(true));
    assert_eq!(is_subtype(&arena, ov_both, target_too_tight), Ok(false));

    let r0_15 = arena.union([r0_10, r5_15]);
    let target_partial = arena.func([r0_15], r5_10);
    let refusal = is_subtype(&arena, ov_both, target_partial).unwrap_err();
    assert_eq!(refusal.kind, TypeRefusalKind::OverlappingArrowIntersection);

    let m1 = arena.func([r0_5, arena.bool_ty], r0_5);
    let m2 = arena.func([r6_10, arena.bool_ty], r6_10);
    let m_both = arena.inter([m1, m2]);
    let m_target = arena.func([r0_10, arena.bool_ty], r0_10);
    assert_eq!(is_subtype(&arena, m_both, m_target), Ok(true));

    let bool_to_bool = arena.func([arena.bool_ty], arena.bool_ty);
    let bool_to_true = arena.func([arena.bool_ty], arena.bool_true);
    let u1 = arena.union([int_to_int, bool_to_bool]);
    let u2 = arena.union([f_sub, bool_to_true]);
    let cross = arena.inter([u1, u2]);
    assert_eq!(is_subtype(&arena, cross, cross), Ok(true));
    let cross_err = is_empty(&arena, cross).unwrap_err();
    assert_eq!(cross_err.kind, TypeRefusalKind::CompoundDnfCrossProduct);
    assert_recursive_codomain_refusal(&mut arena, cross, cross_err);
}

fn assert_recursive_codomain_refusal(
    arena: &mut TypeArena,
    cross: zed_types::TypeId,
    cross_err: zed_types::TypeRefusal,
) {
    let var = arena.mu_var(0);
    let body = arena.func([var], cross);
    assert_eq!(
        arena.mu(None, body),
        Err(zed_types::MuError::Refusal(cross_err))
    );
}

#[test]
fn collections_morphisms_and_refusal_conversions() {
    let mut arena = TypeArena::new();
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r6_10 = arena.int_interval(Interval::from_i64(6, 10));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));

    let arr_sub = arena.array(r0_5);
    let arr_sup = arena.array(r0_10);
    let arr_hi = arena.array(r6_10);
    let arr_empty = arena.array(arena.never);
    let arr_any = arena.array(arena.any);
    let arr_union = arena.union([arr_sub, arr_hi]);
    let not_arr_any = arena.neg(arr_any);
    let arr_rem = arena.inter([arr_sup, not_arr_any]);
    assert_eq!(is_empty(&arena, arr_empty), Ok(false));
    assert_eq!(is_subtype(&arena, arr_sub, arr_sup), Ok(true));
    assert_eq!(is_subtype(&arena, arr_sup, arr_union), Ok(false));
    assert_eq!(is_empty(&arena, arr_rem), Ok(true));

    let set_sub = arena.set(r0_5);
    let set_sup = arena.set(r0_10);
    let set_any = arena.set(arena.any);
    let not_set_any = arena.neg(set_any);
    let set_rem = arena.inter([set_sup, not_set_any]);
    let set_both = arena.inter([set_sup, set_sub]);
    assert_eq!(is_subtype(&arena, set_sub, set_sup), Ok(true));
    assert_eq!(is_subtype(&arena, set_sup, set_sub), Ok(false));
    assert_eq!(is_empty(&arena, set_rem), Ok(true));
    assert_eq!(is_subtype(&arena, set_both, set_sub), Ok(true));

    let m_exact_small = arena.morphism(r0_5, r0_5, false);
    let m_exact_wide_k = arena.morphism(r0_10, r0_5, false);
    let m_exact_wide_v = arena.morphism(r0_5, r0_10, false);
    let m_partial_wide = arena.morphism(r0_10, r0_10, true);
    let m_exact_empty_v = arena.morphism(r0_5, arena.never, false);
    let m_partial_empty_v = arena.morphism(r0_5, arena.never, true);
    let m_empty_k_exact = arena.morphism(arena.never, arena.int_ty, false);
    let m_empty_k_partial = arena.morphism(arena.never, arena.int_ty, true);
    let m_top = arena.morphism(arena.any, arena.any, true);
    let m_conflict = arena.inter([m_exact_small, m_exact_wide_k]);
    let m_compat = arena.inter([m_partial_wide, m_exact_small]);
    let m_part_inter = arena.inter([m_partial_wide, m_top]);

    assert_eq!(is_empty(&arena, m_exact_empty_v), Ok(true));
    assert_eq!(is_empty(&arena, m_partial_empty_v), Ok(false));
    assert_eq!(is_subtype(&arena, m_exact_small, m_exact_wide_v), Ok(true));
    assert_eq!(is_subtype(&arena, m_exact_small, m_exact_wide_k), Ok(false));
    assert_eq!(is_subtype(&arena, m_exact_small, m_partial_wide), Ok(true));
    assert_eq!(
        is_subtype(&arena, m_partial_wide, m_exact_wide_k),
        Ok(false)
    );
    assert_eq!(
        is_subtype(&arena, m_empty_k_partial, m_empty_k_exact),
        Ok(true)
    );
    assert_eq!(is_subtype(&arena, m_exact_small, m_top), Ok(true));
    assert_eq!(is_empty(&arena, m_conflict), Ok(true));
    assert_eq!(is_subtype(&arena, m_compat, m_exact_wide_v), Ok(true));
    assert_eq!(is_subtype(&arena, m_part_inter, m_partial_wide), Ok(true));

    let dref = DomainRefusal::modulus_overflow(256);
    let tref: TypeRefusal = dref.into();
    assert!(matches!(tref.kind, TypeRefusalKind::Domain(_)));
    assert!(tref.to_string().contains("256"));
    let ds_err: TypeRefusal = DsError::CapacityOverflow { what: "types" }.into();
    assert_eq!(ds_err.kind, TypeRefusalKind::CapacityOverflow);
    let cap = TypeRefusal::capacity_overflow("arena");
    assert_eq!(cap.kind, TypeRefusalKind::CapacityOverflow);
}

#[test]
fn deep_nested_types_never_overflow_the_stack() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let tag = interner.intern("wrap");
    let mut a = arena.int_interval(Interval::from_i64(0, 5));
    let mut b = arena.int_interval(Interval::from_i64(0, 10));
    for i in 0..800 {
        match i % 3 {
            0 => {
                a = arena.tuple([a, arena.bool_ty]);
                b = arena.tuple([b, arena.bool_ty]);
            }
            1 => {
                a = arena.atom_payload(tag, a);
                b = arena.atom_payload(tag, b);
            }
            _ => {
                a = arena.array(a);
                b = arena.array(b);
            }
        }
    }
    assert_eq!(is_subtype(&arena, a, b), Ok(true));
    assert_eq!(is_subtype(&arena, b, a), Ok(false));
    assert_eq!(is_empty(&arena, a), Ok(false));
    let stripped = without_atoms(&mut arena, a);
    assert_eq!(stripped, arena.never);
    let printed = format_type(&arena, &interner, a);
    assert!(printed.starts_with("#wrap("));
}
