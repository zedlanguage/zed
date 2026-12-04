//! R3-01 collection type system tests: `Array` with length refinements,
//! two-bound `Morphism` / `Map(K, V)`, `Set(T)`, `Bytes`, `Range(T)`,
//! NaN-free key validation, `finite()` enforcement, lookup miss-atom law,
//! and canonical `TyDoc` printing.

use std::error::Error;

use zed_domains::{Congruence, FloatInterval32, FloatInterval64, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_types::{
    ALL_CARRIERS, Carrier, FloatDomain, FloatKind, KeyValidity, LookupOutcome, MissAtomKind,
    TypeArena, ValueRepr, classify_lookup, format_type, is_empty, is_finite_collection,
    is_finite_type, is_subtype, is_valid_key_type,
};

type TestRes = Result<(), Box<dyn Error>>;

fn dom(lo: i64, hi: i64) -> IntDomain {
    IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top)
}

#[test]
fn carrier_range_and_value_repr_classification() {
    assert!(ALL_CARRIERS.contains(&Carrier::Range));
    assert_eq!(
        Carrier::from_bit(Carrier::Range as u32),
        Some(Carrier::Range)
    );
    assert_eq!(Carrier::Range.name(), "Range");
    assert!(Carrier::Range.is_heap_rc());
    assert!(Carrier::Range.is_compound());

    let mut a = TypeArena::new();
    let arr = a.array_exact_len(a.int_ty, 3);
    let set = a.set(a.int_ty);
    let map = a.map(a.int_ty, a.str_ty);
    let rng = a.finite_range(a.int_ty);
    for t in [arr, set, map, rng, a.bytes_ty] {
        assert_eq!(a.classify_repr(t), ValueRepr::HeapRc);
    }
}

#[test]
fn array_length_refinement_variance_emptiness_and_covers() -> TestRes {
    let mut a = TypeArena::new();
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let arr_any_len = a.array(a.int_ty);
    let arr_3 = a.array_exact_len(a.int_ty, 3);
    let arr_3_sub = a.array_exact_len(i0_5, 3);
    let arr_0 = a.array_exact_len(a.int_ty, 0);
    let arr_0_never = a.array_exact_len(a.never, 0);
    let arr_1_never = a.array_exact_len(a.never, 1);
    let arr_1_3 = a.array_len(a.int_ty, dom(1, 3));
    let arr_0_5 = a.array_len(a.int_ty, dom(0, 5));

    assert!(is_subtype(&a, arr_3, arr_any_len)?);
    assert!(!is_subtype(&a, arr_any_len, arr_3)?);
    assert!(is_subtype(&a, arr_3_sub, arr_3)?);
    assert!(!is_subtype(&a, arr_3, arr_3_sub)?);
    assert!(is_subtype(&a, arr_1_3, arr_0_5)?);
    assert!(!is_subtype(&a, arr_0_5, arr_1_3)?);

    // Empty array `[]` inhabits `[never; 0]` and `[int; 0]` identically, while `[never; 1]` is empty.
    assert!(!is_empty(&a, arr_0_never)?);
    assert!(is_empty(&a, arr_1_never)?);
    assert!(is_subtype(&a, arr_0, arr_0_never)?);
    assert!(is_subtype(&a, arr_0_never, arr_0)?);

    // Partitioning by exact length covers `[int; 0..=1]`.
    let arr_1 = a.array_exact_len(a.int_ty, 1);
    let arr_0_1 = a.array_len(a.int_ty, dom(0, 1));
    let u01 = a.union([arr_0, arr_1]);
    assert!(is_subtype(&a, arr_0_1, u01)?);
    assert!(is_subtype(&a, u01, arr_0_1)?);

    // Difference `[int; 0..=2] \ [int; 0] \ [int; 1]` equals `[int; 2]`.
    let arr_2 = a.array_exact_len(a.int_ty, 2);
    let arr_0_2 = a.array_len(a.int_ty, dom(0, 2));
    let rem = a.diff(arr_0_2, u01);
    assert!(!is_empty(&a, rem)?);
    assert!(is_subtype(&a, rem, arr_2)?);

    // Empty length domain yields empty array type.
    let neg_len = a.array_len(a.int_ty, dom(-5, -1));
    assert!(is_empty(&a, neg_len)?);

    // Intersection of compatible length-refined arrays.
    let arr_2_5 = a.array_len(a.int_ty, dom(2, 5));
    let inter = a.inter([arr_0_2, arr_2_5]);
    assert!(is_subtype(&a, inter, arr_2)?);
    assert!(is_subtype(&a, arr_2, inter)?);

    // Negation over universe of arrays.
    let arr_any = a.array(a.any);
    let not_arr_any = a.neg(arr_any);
    let arr_and_not = a.inter([arr_3, not_arr_any]);
    assert!(is_empty(&a, arr_and_not)?);
    Ok(())
}

#[test]
fn set_and_range_subtyping_and_emptiness() -> TestRes {
    let mut a = TypeArena::new();
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let s_sub = a.set(i0_5);
    let s_int = a.set(a.int_ty);
    let s_empty = a.set(a.never);
    let s_bool = a.set(a.bool_ty);
    let s_true = a.set(a.bool_true);
    let s_false = a.set(a.bool_false);

    assert!(is_subtype(&a, s_sub, s_int)?);
    assert!(!is_subtype(&a, s_int, s_sub)?);
    assert!(!is_empty(&a, s_empty)?);
    assert!(is_subtype(&a, s_empty, s_sub)?);

    // `{true, false}` is in `Set(bool)` but in neither `Set(true)` nor `Set(false)`.
    let s_tf_union = a.union([s_true, s_false]);
    assert!(!is_subtype(&a, s_bool, s_tf_union)?);
    let s_inter = a.inter([s_int, s_sub]);
    assert!(is_subtype(&a, s_inter, s_sub)?);
    let s_diff = a.diff(s_int, s_sub);
    assert!(!is_empty(&a, s_diff)?);

    // Ranges: covariance in element type and monotonicity of `finite`.
    let r_fin_sub = a.finite_range(i0_5);
    let r_fin_int = a.finite_range(a.int_ty);
    let r_open_int = a.range(a.int_ty);
    let r_open_sub = a.range(i0_5);
    let r_never = a.finite_range(a.never);

    assert!(!is_empty(&a, r_never)?);
    assert!(is_subtype(&a, r_fin_sub, r_fin_int)?);
    assert!(is_subtype(&a, r_fin_int, r_open_int)?);
    assert!(!is_subtype(&a, r_open_int, r_fin_int)?);
    assert!(!is_subtype(&a, r_fin_int, r_fin_sub)?);
    // Finite element domain `int[0..=5]` implies every inhabiting range is finite.
    assert!(is_subtype(&a, r_open_sub, r_fin_sub)?);
    let r_inter = a.inter([r_open_int, r_fin_sub]);
    assert!(is_subtype(&a, r_inter, r_fin_sub)?);
    let r_diff = a.diff(r_open_int, r_fin_int);
    assert!(!is_empty(&a, r_diff)?);
    Ok(())
}

#[test]
fn two_bound_morphism_and_map_subtyping_and_emptiness() -> TestRes {
    let mut a = TypeArena::new();
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let i3_5 = a.int_interval(Interval::from_i64(3, 5));

    let map_sub = a.map(i0_2, a.bool_true);
    let map_sup = a.map(i0_5, a.bool_ty);
    let part_int = a.morphism(i0_5, a.bool_ty, true);
    let total_0_5 = a.morphism(i0_5, a.bool_ty, false);
    let bounded = a.bounded_morphism(i0_2, i0_5, a.bool_ty, false);

    assert!(is_subtype(&a, map_sub, map_sup)?);
    assert!(!is_subtype(&a, map_sup, map_sub)?);
    assert!(is_subtype(&a, map_sup, part_int)?);
    // `int[0..=5]` is finite, so `i0_5 ->? bool` is also finite (`Map(i0_5, bool)`).
    assert!(is_subtype(&a, part_int, map_sup)?);

    // Infinite key domain separates finite `Map(int, bool)` from general `int ->? bool`.
    let map_inf = a.map(a.int_ty, a.bool_ty);
    let part_inf = a.morphism(a.int_ty, a.bool_ty, true);
    assert!(is_subtype(&a, map_inf, part_inf)?);
    assert!(!is_subtype(&a, part_inf, map_inf)?);

    // Contravariance in guarantee `L`, covariance in permission `U` and `V`.
    assert!(is_subtype(&a, total_0_5, bounded)?);
    assert!(!is_subtype(&a, bounded, total_0_5)?);
    assert!(is_subtype(&a, bounded, part_int)?);

    // Emptiness edge cases:
    // 1. Guarantee exceeds permission (`i0_5 \ i0_2 != ∅`).
    let bad_bounds = a.bounded_morphism(i0_5, i0_2, a.bool_ty, false);
    assert!(is_empty(&a, bad_bounds)?);
    // 2. Non-empty guarantee with `never` codomain.
    let bad_val = a.bounded_morphism(i0_2, i0_5, a.never, false);
    assert!(is_empty(&a, bad_val)?);
    // 3. Empty guarantee with `never` codomain is inhabited by the empty map.
    let empty_map = a.map(a.int_ty, a.never);
    assert!(!is_empty(&a, empty_map)?);
    // 4. Finite flag with provably infinite guarantee domain (`int`) is uninhabited.
    let inf_fin = a.bounded_morphism(a.int_ty, a.int_ty, a.bool_ty, true);
    assert!(is_empty(&a, inf_fin)?);

    // Intersection of two bounded morphisms joins guarantees and meets permissions/values.
    let m1 = a.bounded_morphism(i0_2, i0_5, a.bool_ty, false);
    let m2 = a.bounded_morphism(i3_5, i0_5, a.bool_true, false);
    let mi = a.inter([m1, m2]);
    let expected = a.bounded_morphism(i0_5, i0_5, a.bool_true, false);
    assert!(is_subtype(&a, mi, expected)?);
    assert!(is_subtype(&a, expected, mi)?);

    // Difference against a strict super-bound is non-empty.
    let md = a.diff(part_inf, map_inf);
    assert!(!is_empty(&a, md)?);
    Ok(())
}

#[test]
fn key_validity_finiteness_lookup_and_canonical_printing() {
    let mut a = TypeArena::new();
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let f64_unit = a.float(FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        false,
    )));
    let f64_nan = a.float(FloatDomain::F64(FloatInterval64::nan_only()));
    let f64_no_nan = a.diff(a.f64_ty, f64_nan);
    let f32_nan = a.float(FloatDomain::F32(FloatInterval32::nan_only()));
    let f32_no_nan = a.diff(a.f32_ty, f32_nan);
    let fn_ty = a.func([a.int_ty], a.int_ty);

    assert_eq!(is_valid_key_type(&a, a.int_ty), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&a, a.str_ty), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&a, a.bytes_ty), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&a, f64_unit), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&a, f64_no_nan), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&a, f32_no_nan), KeyValidity::Valid);
    let tup_ok = a.tuple([a.int_ty, f64_unit]);
    let rec_ok = a.closed_record([(x, f64_no_nan)]);
    let open_rec = a.record([(x, f64_no_nan)]);
    let int_or_f64 = a.union([a.int_ty, a.f64_ty]);
    let narrowed_int = a.inter([int_or_f64, a.int_ty]);
    assert_eq!(is_valid_key_type(&a, tup_ok), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&a, rec_ok), KeyValidity::Valid);
    assert_eq!(
        is_valid_key_type(&a, open_rec),
        KeyValidity::ContainsFunction
    );
    assert_eq!(
        zed_types::coll_rules::is_valid_key_type_declared_fields(&a, open_rec),
        KeyValidity::Valid
    );
    assert_eq!(is_valid_key_type(&a, narrowed_int), KeyValidity::Valid);

    let not_int = a.neg(a.int_ty);
    assert_eq!(
        is_valid_key_type(&a, not_int),
        KeyValidity::ContainsFunction
    );
    assert_eq!(is_valid_key_type(&a, a.any), KeyValidity::ContainsFunction);
    let tup_f64 = a.tuple([a.int_ty, a.f64_ty]);
    let tup_int = a.tuple([a.int_ty, a.int_ty]);
    let bad_tup_diff = a.diff(tup_f64, tup_int);
    assert_eq!(
        is_valid_key_type(&a, bad_tup_diff),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    let atom_f64 = a.atom_payload(x, a.f64_ty);
    let atom_bare = a.atom(x);
    let bad_atom_diff = a.diff(atom_f64, atom_bare);
    assert_eq!(
        is_valid_key_type(&a, bad_atom_diff),
        KeyValidity::MayContainNan(FloatKind::F64)
    );

    assert_eq!(
        is_valid_key_type(&a, a.f64_ty),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    assert_eq!(
        is_valid_key_type(&a, a.f32_ty),
        KeyValidity::MayContainNan(FloatKind::F32)
    );
    assert_eq!(
        is_valid_key_type(&a, a.f16_ty),
        KeyValidity::MayContainNan(FloatKind::F16)
    );
    assert_eq!(
        is_valid_key_type(&a, a.bf16_ty),
        KeyValidity::MayContainNan(FloatKind::Bf16)
    );
    assert_eq!(is_valid_key_type(&a, fn_ty), KeyValidity::ContainsFunction);
    let bad_tup = a.tuple([a.int_ty, a.f64_ty]);
    assert_eq!(
        is_valid_key_type(&a, bad_tup),
        KeyValidity::MayContainNan(FloatKind::F64)
    );

    // Finiteness checks.
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    assert!(is_finite_type(&a, a.bool_ty));
    assert!(is_finite_type(&a, i0_5));
    assert!(!is_finite_type(&a, a.int_ty));
    assert!(!is_finite_type(&a, a.str_ty));
    let m_fin = a.map(a.int_ty, a.str_ty);
    let m_inf = a.morphism(a.int_ty, a.str_ty, true);
    let r_fin = a.finite_range(a.int_ty);
    let r_open = a.range(a.int_ty);
    let r_bounded_elem = a.range(i0_5);
    assert!(is_finite_collection(&a, m_fin));
    assert!(!is_finite_collection(&a, m_inf));
    assert!(is_finite_collection(&a, r_fin));
    assert!(!is_finite_collection(&a, r_open));
    assert!(is_finite_collection(&a, r_bounded_elem));
    assert!(!is_finite_collection(&a, fn_ty));

    // Lookup miss-atom law.
    let (int_ty, str_ty, bytes_ty, bool_ty) = (a.int_ty, a.str_ty, a.bytes_ty, a.bool_ty);
    let arr3 = a.array_exact_len(str_ty, 3);
    let k0_2 = a.int_interval(Interval::from_i64(0, 2));
    let k5 = a.int_singleton(Int::from(5));
    let k_neg = a.int_singleton(Int::from(-1));
    assert_eq!(
        classify_lookup(&mut a, arr3, k0_2),
        LookupOutcome::Total(str_ty)
    );
    assert_eq!(
        classify_lookup(&mut a, arr3, int_ty),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    assert_eq!(classify_lookup(&mut a, arr3, k5), LookupOutcome::AlwaysMiss);
    assert_eq!(
        classify_lookup(&mut a, arr3, k_neg),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut a, bytes_ty, int_ty),
        LookupOutcome::Fallible {
            val: a.int_interval(Interval::from_i64(0, 255)),
            miss: MissAtomKind::OutOfBounds,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, r_bounded_elem, k0_2),
        LookupOutcome::Fallible {
            val: i0_5,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, r_bounded_elem, k_neg),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut a, m_fin, int_ty),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::NotFound,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, m_fin, str_ty),
        LookupOutcome::AlwaysMiss
    );
    let bm = a.bounded_morphism(k0_2, i0_5, str_ty, false);
    assert_eq!(
        classify_lookup(&mut a, bm, k0_2),
        LookupOutcome::Total(str_ty)
    );
    assert_eq!(
        classify_lookup(&mut a, bm, k5),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::NotFound,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, bm, k_neg),
        LookupOutcome::AlwaysMiss
    );
    let set_i = a.set(int_ty);
    assert_eq!(
        classify_lookup(&mut a, set_i, k0_2),
        LookupOutcome::Fallible {
            val: int_ty,
            miss: MissAtomKind::NotFound,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, set_i, str_ty),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut a, bool_ty, k0_2),
        LookupOutcome::InvalidReceiver
    );

    // Canonical surface printing.
    assert_eq!(format_type(&a, &interner, arr3), "[Utf8String; 3]");
    assert_eq!(format_type(&a, &interner, m_fin), "Map(int, Utf8String)");
    assert_eq!(format_type(&a, &interner, m_inf), "int ->? Utf8String");
    assert_eq!(format_type(&a, &interner, r_open), "Range(int)");
    assert_eq!(format_type(&a, &interner, r_fin), "Range(int)[finite]");
    assert_eq!(format_type(&a, &interner, set_i), "Set(int)");
    let tot_m = a.morphism(a.int_ty, a.str_ty, false);
    assert_eq!(
        format_type(&a, &interner, tot_m),
        "int .. int -> Utf8String"
    );
    assert_eq!(
        format_type(&a, &interner, bm),
        "int[0..=2] .. int[0..=5] -> Utf8String"
    );
}
