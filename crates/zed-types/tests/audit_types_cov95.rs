//! Soundness regression and branch-coverage suite for the `crates/zed-types`
//! pre-`v0.0.1` audit:
//! - BiMap soundness fixes (`empty_map.rs`, `mu_check.rs`)
//! - BiMap support across arena, DNF, printing, key validity, and `mu` analyses
//! - Float/invalid printing, payload DNF algebra, `mu`, and `unfold_mu`

#![forbid(unsafe_code)]

use zed_domains::{FloatInterval, Interval};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64};
use zed_types::{
    FloatDomain, FloatKind, KeyValidity, LookupOutcome, MissAtomKind, TypeArena, TypeId, TypeNode,
    classify_lookup, format_type, has_negative_recursive_occurrence, is_empty, is_fold_eligible,
    is_subtype, is_valid_key_type, normalize_diff_dnf, normalize_dnf, shift_mu_vars,
    substitute_mu_var, unfold_mu, validate_mu,
};

#[test]
fn bimap_soundness_infinite_codomain_total_is_empty() {
    let mut arena = TypeArena::new();
    let finite_k = arena.int_interval(Interval::from_i64(0, 2));
    let total_inf_val = arena.bimap(finite_k, arena.int_ty, true);
    assert!(
        is_empty(&arena, total_inf_val).unwrap(),
        "total BiMap int[0..=2] <-> int has finite domain and infinite codomain, so no bijection exists"
    );

    let total_inf_key = arena.bimap(arena.int_ty, finite_k, true);
    assert!(
        is_empty(&arena, total_inf_key).unwrap(),
        "total BiMap int <-> int[0..=2] has infinite domain and finite codomain, so no bijection exists"
    );

    let partial_inf_val = arena.bimap(finite_k, arena.int_ty, false);
    assert!(
        !is_empty(&arena, partial_inf_val).unwrap(),
        "partial BiMap int[0..=2] <->? int is inhabited by the empty bijection"
    );

    let finite_v = arena.int_interval(Interval::from_i64(10, 12));
    let total_finite = arena.bimap(finite_k, finite_v, true);
    assert!(
        !is_empty(&arena, total_finite).unwrap(),
        "total BiMap between finite domains is inhabited"
    );

    let total_empty_val = arena.bimap(finite_k, arena.never, true);
    assert!(
        is_empty(&arena, total_empty_val).unwrap(),
        "total BiMap with non-empty domain and empty codomain is empty"
    );

    let total_empty_key = arena.bimap(arena.never, finite_v, true);
    assert!(
        is_empty(&arena, total_empty_key).unwrap(),
        "total BiMap with empty domain and non-empty codomain is empty"
    );
}

#[test]
fn bimap_soundness_multi_morphism_conjunction_and_subtyping() {
    let mut arena = TypeArena::new();
    let k1 = arena.int_interval(Interval::from_i64(0, 1));
    let k2 = arena.int_interval(Interval::from_i64(0, 2));
    let v1 = arena.int_interval(Interval::from_i64(10, 11));
    let v2 = arena.int_interval(Interval::from_i64(10, 12));

    // A single Map is not a subtype of a BiMap.
    let m1 = arena.map(k1, v1);
    let m2 = arena.map(k2, v2);
    let bm1 = arena.bimap(k1, v1, true);
    let bm_partial = arena.bimap(k2, v2, false);

    assert!(!is_subtype(&arena, m1, bm1).unwrap());
    assert!(is_subtype(&arena, bm1, m1).unwrap());

    // Intersection of >= 2 non-BiMap Maps must NOT be a subtype of a BiMap.
    let m_inter = arena.inter([m1, m2]);
    assert!(
        !is_subtype(&arena, m_inter, bm1).unwrap(),
        "intersection of plain Maps does not imply injectivity/BiMap"
    );
    assert!(
        !is_subtype(&arena, m_inter, bm_partial).unwrap(),
        "intersection of plain Maps must not be a subtype of partial BiMap"
    );

    // BiMap & BiMap checks inv_guarantee against negative BiMap.
    let bm_inter = arena.inter([bm1, bm_partial]);
    assert!(!is_empty(&arena, bm_inter).unwrap());
    let v_wide = arena.int_interval(Interval::from_i64(10, 15));
    let bm_wider_val = arena.bimap(k1, v_wide, true);
    assert!(
        !is_subtype(&arena, bm_inter, bm_wider_val).unwrap(),
        "total BiMap with larger inv_guarantee is not a supertype"
    );
    assert!(
        is_subtype(&arena, bm_inter, bm1).unwrap(),
        "BiMap1 & BiMap2 <: BiMap1"
    );
    assert!(
        is_subtype(&arena, bm1, bm_partial).unwrap(),
        "total BiMap(k1, v1) <: partial BiMap(k2, v2)"
    );

    // Multi-BiMap intersection with infinite codomain is empty.
    let bm_inf = arena.bimap(k1, arena.int_ty, true);
    let bm_inf_inter = arena.inter([bm_inf, bm_partial]);
    assert!(is_empty(&arena, bm_inf_inter).unwrap());

    // Multi-negative morphism disjunction cover in map_conj_goal:
    // (k1 -> v1) & (k2 -> v2) \ ((k1 -> v1) | (k2 -> v2)) is empty.
    let neg_union = arena.union([m1, m2]);
    let diff = arena.diff(m_inter, neg_union);
    assert!(is_empty(&arena, diff).unwrap());
}

#[test]
fn bimap_soundness_mu_monotonicity_and_recursive_analyses() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let x_sym = interner.intern("X");
    let x = arena.mu_var(0);
    let small = arena.int_interval(Interval::from_i64(0, 1));

    // Total BiMap has contravariant val (inv_guarantee), so `mu X. (int[0..=1] <-> X)`
    // is non-monotone and MUST be rejected.
    let body_bad_val = arena.bimap(small, x, true);
    assert!(
        validate_mu(&arena, body_bad_val).is_err(),
        "total BiMap with mu var in val position must be rejected as non-monotone"
    );
    assert!(arena.mu(Some(x_sym), body_bad_val).is_err());

    // Total BiMap with mu var in key position is also non-monotone.
    let body_bad_key = arena.bimap(x, small, true);
    assert!(
        validate_mu(&arena, body_bad_key).is_err(),
        "total BiMap with mu var in key position must be rejected as non-monotone"
    );

    // Partial BiMap has empty guarantee/inv_guarantee, so `mu X. (int[0..=1] <->? X)`
    // is strictly positive and contractive — MUST be accepted.
    let body_ok = arena.bimap(small, x, false);
    assert!(validate_mu(&arena, body_ok).is_ok());
    let mu_ok = arena.mu(Some(x_sym), body_ok).unwrap();

    // Exercise has_negative_recursive_occurrence & is_fold_eligible on total and partial BiMaps.
    assert!(!has_negative_recursive_occurrence(&arena, mu_ok));
    assert!(!is_fold_eligible(&arena, mu_ok));
    let bm_const_tot = arena.bimap(small, arena.str_ty, true);
    let rec_with_const_bm = arena.tuple([bm_const_tot, x]);
    let mu_const_bm = arena.mu(Some(x_sym), rec_with_const_bm).unwrap();
    assert!(!has_negative_recursive_occurrence(&arena, mu_const_bm));
    assert!(is_fold_eligible(&arena, mu_const_bm));

    // Exercise unfold_mu, substitute_mu_var, shift_mu_vars on BiMap inside mu.
    let unfolded = unfold_mu(&mut arena, mu_ok).unwrap();
    assert!(matches!(
        arena.get(unfolded),
        Some(TypeNode::BiMap { total: false, .. })
    ));

    let shifted = shift_mu_vars(&mut arena, body_ok, 1, 0).unwrap();
    let int_ty = arena.int_ty;
    let subst = substitute_mu_var(&mut arena, body_ok, 0, int_ty).unwrap();
    assert_eq!(subst, arena.bimap(small, arena.int_ty, false));
    assert_ne!(shifted, body_ok);

    // Unused mu binder collapses directly to the shifted body.
    let unused_mu = arena.mu(Some(x_sym), arena.int_ty).unwrap();
    assert_eq!(unused_mu, arena.int_ty);

    // Nested mu with outer var inside BiMap exercises bound-var reachability + substitution.
    let y_sym = interner.intern("Y");
    let outer_x = arena.mu_var(1);
    let inner_y = arena.mu_var(0);
    let inner_body = arena.bimap(outer_x, inner_y, false);
    let inner_mu = arena.mu(Some(y_sym), inner_body).unwrap();
    let outer_mu = arena.mu(Some(x_sym), inner_mu).unwrap();
    let outer_unfolded = unfold_mu(&mut arena, outer_mu).unwrap();
    assert!(arena.contains_mu(outer_unfolded));
}

#[test]
fn bimap_arena_inv_print_dnf_and_coll_rules() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let k = arena.int_interval(Interval::from_i64(0, 3));
    let v = arena.str_ty;

    let bm_total = arena.bimap(k, v, true);
    let bm_partial = arena.bimap(k, v, false);

    // bimap_inv round-trips by hash-consing and returns None on non-BiMap.
    let inv = arena.bimap_inv(bm_total).unwrap();
    assert_eq!(arena.bimap_inv(inv), Some(bm_total));
    assert_eq!(arena.bimap_inv(arena.int_ty), None);

    // Print total and partial BiMap (including precedence wrapping on union key).
    let s_total = format_type(&arena, &interner, bm_total);
    assert!(s_total.contains(" <-> "), "got: {s_total}");
    let union_k = arena.union([k, arena.bool_ty]);
    let bm_wrapped = arena.bimap(union_k, v, false);
    let s_wrapped = format_type(&arena, &interner, bm_wrapped);
    assert!(s_wrapped.contains(" <->? "), "got: {s_wrapped}");
    assert!(
        s_wrapped.starts_with('('),
        "union key should be parenthesized: {s_wrapped}"
    );

    // DNF normalization of BiMap and diff with BiMap.
    let dnf = normalize_dnf(&arena, bm_total).unwrap();
    assert!(!dnf.maps.is_empty());
    let diff_dnf = normalize_diff_dnf(&arena, bm_total, bm_partial).unwrap();
    assert!(!diff_dnf.maps.is_empty());

    // Key validity traverses BiMap key and val (valid vs NaN/function invalid).
    assert_eq!(is_valid_key_type(&arena, bm_total), KeyValidity::Valid);
    let bm_nan = arena.bimap(arena.f64_ty, k, false);
    assert_eq!(
        is_valid_key_type(&arena, bm_nan),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    let fn_ty = arena.func([arena.int_ty], arena.int_ty);
    let bm_fn = arena.bimap(k, fn_ty, false);
    assert_eq!(
        is_valid_key_type(&arena, bm_fn),
        KeyValidity::ContainsFunction
    );

    // Lookup classification on BiMap.
    let ok = classify_lookup(&mut arena, bm_total, k);
    assert_eq!(ok, LookupOutcome::Total(v));
    let str_ty = arena.str_ty;
    let miss = classify_lookup(&mut arena, bm_total, str_ty);
    assert_eq!(miss, LookupOutcome::AlwaysMiss);
    let fallible = classify_lookup(&mut arena, bm_partial, k);
    assert_eq!(
        fallible,
        LookupOutcome::Fallible {
            val: v,
            miss: MissAtomKind::NotFound,
        }
    );

    // Carrier computation on Morphism, MuVar, Diff, Inter, Neg.
    let morph = arena.morphism(k, v, true);
    assert!(!arena.carriers(morph).is_empty());
    let mv = arena.mu_var(0);
    assert!(!arena.carriers(mv).is_empty());
    let u_is = arena.union([arena.int_ty, arena.str_ty]);
    let d = arena.diff(u_is, arena.str_ty);
    assert!(!arena.full_carriers(d).is_empty());
    let neg_int = arena.neg(arena.int_ty);
    assert!(!arena.full_carriers(neg_int).is_empty());
    let _ = interner.intern("unused");
}

#[test]
fn print_doc_float_finite_invalid_and_dnf_payload_algebra() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();

    // Exact finite float domains print as `f64[finite]` / `f32[finite]`.
    let f64_fin = arena.float(FloatDomain::F64(FloatInterval::closed(
        CanonF64::new(-f64::MAX),
        CanonF64::new(f64::MAX),
        false,
    )));
    assert_eq!(format_type(&arena, &interner, f64_fin), "f64[finite]");
    let f32_fin = arena.float(FloatDomain::F32(FloatInterval::closed(
        CanonF32::new(-f32::MAX),
        CanonF32::new(f32::MAX),
        false,
    )));
    assert_eq!(format_type(&arena, &interner, f32_fin), "f32[finite]");
    let f64_nan_only = arena.float(FloatDomain::F64(FloatInterval::nan_only()));
    assert!(format_type(&arena, &interner, f64_nan_only).contains("f64"));

    // Invalid TypeId prints `<invalid-type>`.
    let invalid = TypeId(999_999);
    assert_eq!(format_type(&arena, &interner, invalid), "<invalid-type>");

    // PayloadExpr evaluation across Empty, Any, Pos, Not, Or, And, and Diff in dnf_eval.
    let err = interner.intern("err");
    let err_int = arena.atom_payload(err, arena.int_ty);
    let err_str = arena.atom_payload(err, arena.str_ty);
    let err_any = arena.atom_any_payload(err);
    let err_union = arena.union([err_int, err_str]);
    let err_diff = arena.diff(err_union, err_int);
    assert!(!is_empty(&arena, err_diff).unwrap());
    assert!(is_subtype(&arena, err_diff, err_str).unwrap());

    let neg_err_int = arena.neg(err_int);
    let inter_neg = arena.inter([err_any, neg_err_int]);
    assert!(!is_empty(&arena, inter_neg).unwrap());
    assert!(!is_subtype(&arena, err_int, inter_neg).unwrap());

    // Function negation in key validity triggers the empty pos_conj/pos_disj branch.
    let fn_ty = arena.func([arena.int_ty], arena.int_ty);
    let neg_fn = arena.neg(fn_ty);
    assert_eq!(
        is_valid_key_type(&arena, neg_fn),
        KeyValidity::ContainsFunction
    );
}
