//! Regression tests for mutual `Mu` collection/key unfolding invariance and
//! `O(N)` repeated-hint `Mu` binder printing (`print_mu.rs` + `coll_rules.rs`).

use zed_domains::Interval;
use zed_intern::Interner;
use zed_types::coll_rules::is_finite_iterable;
use zed_types::{
    KeyValidity, SubtypeChecker, TypeArena, format_type, is_finite_collection, is_valid_key_type,
};

#[test]
fn mutual_mu_array_open_range_invariant_under_one_step_unfolding() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sym_a = interner.intern("A");
    let sym_b = interner.intern("B");
    let tag = interner.intern("tag");

    // A = Array(B), B = Range(int, finite=false) | #tag(A).
    let var_a = arena.mu_var(0);
    let var_b = arena.mu_var(1);
    let body_a = arena.array(var_b);
    let open_range = arena.range(arena.int_ty);
    let tag_a = arena.atom_payload(tag, var_a);
    let body_b = arena.union([open_range, tag_a]);
    let group = arena
        .mu_group(&[(Some(sym_a), body_a), (Some(sym_b), body_b)])
        .unwrap();
    let ty_a = group[0];
    let ty_b = group[1];

    let unfolded_a = arena.unfold_mu(ty_a).unwrap();
    let unfolded_b = arena.unfold_mu(ty_b).unwrap();

    let mut checker = SubtypeChecker::new(&arena);
    assert!(checker.is_equiv(ty_a, unfolded_a).unwrap());
    assert!(checker.is_equiv(ty_b, unfolded_b).unwrap());

    // `A` unfolds to `Array(B)` (container-level finite iterable), while `B` contains an
    // open range so neither `B` nor deep `is_finite_collection(A)` is finite.
    assert!(is_finite_iterable(&arena, ty_a));
    assert_eq!(
        is_finite_iterable(&arena, ty_a),
        is_finite_iterable(&arena, unfolded_a)
    );
    assert!(!is_finite_iterable(&arena, ty_b));
    assert_eq!(
        is_finite_iterable(&arena, ty_b),
        is_finite_iterable(&arena, unfolded_b)
    );
    assert!(!is_finite_collection(&arena, ty_a));
    assert_eq!(
        is_finite_collection(&arena, ty_a),
        is_finite_collection(&arena, unfolded_a)
    );
    assert!(!is_finite_collection(&arena, ty_b));
    assert_eq!(
        is_finite_collection(&arena, ty_b),
        is_finite_collection(&arena, unfolded_b)
    );
}

#[test]
fn mutual_mu_finite_cycle_gfp_and_key_validity_unfolding_parity() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sym_a = interner.intern("A");
    let sym_b = interner.intern("B");
    let tag = interner.intern("tag");

    // Purely finite cyclic mutual SCC: A = Array(B), B = int | #tag(A).
    let var_a = arena.mu_var(0);
    let var_b = arena.mu_var(1);
    let body_a = arena.array(var_b);
    let tag_a = arena.atom_payload(tag, var_a);
    let body_b = arena.union([arena.int_ty, tag_a]);
    let fin_group = arena
        .mu_group(&[(Some(sym_a), body_a), (Some(sym_b), body_b)])
        .unwrap();
    let a_fin = fin_group[0];
    let b_fin = fin_group[1];
    let u_a_fin = arena.unfold_mu(a_fin).unwrap();
    let u_b_fin = arena.unfold_mu(b_fin).unwrap();

    assert!(is_finite_collection(&arena, a_fin));
    assert!(is_finite_collection(&arena, u_a_fin));
    assert!(is_finite_collection(&arena, b_fin));
    assert!(is_finite_collection(&arena, u_b_fin));
    assert!(is_finite_iterable(&arena, a_fin));
    assert!(is_finite_iterable(&arena, b_fin));
    assert_eq!(is_valid_key_type(&arena, a_fin), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&arena, u_a_fin), KeyValidity::Valid);

    // Intersection (`Any` GFP node) combining non-finite mutual cycle with finite `int`
    // and with another non-finite type (exercises both `Any` true-short-circuit and `rem == 0`).
    let open_range = arena.range(arena.int_ty);
    let bad_body_b = arena.union([open_range, tag_a]);
    let bad_group = arena
        .mu_group(&[(Some(sym_a), body_a), (Some(sym_b), bad_body_b)])
        .unwrap();
    let a_bad = bad_group[0];
    let inter_ok = arena.inter([a_bad, arena.int_ty]);
    assert!(is_finite_collection(&arena, inter_ok));
    let any_arr = arena.array(arena.any);
    let inter_bad = arena.inter([a_bad, any_arr]);
    assert!(!is_finite_collection(&arena, inter_bad));

    // Mutual cycle containing a NaN-bearing float rejects key validity identically across unfolding.
    let nan_body_b = arena.union([arena.f64_ty, tag_a]);
    let nan_group = arena
        .mu_group(&[(Some(sym_a), body_a), (Some(sym_b), nan_body_b)])
        .unwrap();
    let u_nan_a = arena.unfold_mu(nan_group[0]).unwrap();
    assert_eq!(
        is_valid_key_type(&arena, nan_group[0]),
        is_valid_key_type(&arena, u_nan_a)
    );
    assert!(matches!(
        is_valid_key_type(&arena, nan_group[0]),
        KeyValidity::MayContainNan(_)
    ));

    // Nested open inner `Mu` (where `unfolded_mu(inner)` is `None`) exercises fallback cleanly.
    let pair = arena.tuple([var_a, var_b]);
    let inner_body = arena.atom_payload(tag, pair);
    let inner_open = arena.mu(None, inner_body).unwrap();
    assert!(arena.unfolded_mu(inner_open).is_none());
    assert!(is_finite_collection(&arena, inner_open));
    assert_eq!(is_valid_key_type(&arena, inner_open), KeyValidity::Valid);

    // Bounded int vs unbounded int check in `is_finite_type` / `is_finite_collection`.
    let bounded = arena.int_interval(Interval::from_i64(7, 7));
    let bounded_range = arena.range(bounded);
    assert!(is_finite_collection(&arena, bounded_range));
}

#[test]
fn print_mu_repeated_hint_collision_skip_and_sibling_undo_restoration() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sym_a = interner.intern("A");
    let sym_a1 = interner.intern("A_1");
    let nil = arena.atom(interner.intern("nil"));
    let t0 = interner.intern("t0");
    let t1 = interner.intern("t1");
    let t2 = interner.intern("t2");

    // 3-member SCC with hints `[Some("A"), Some("A_1"), Some("A")]`:
    // member 2 must skip occupied `"A_1"` and pick `"A_2"`.
    let v0 = arena.mu_var(0);
    let v1 = arena.mu_var(1);
    let v2 = arena.mu_var(2);
    let p0 = arena.atom_payload(t0, v1);
    let b0 = arena.union([nil, p0]);
    let b1 = arena.atom_payload(t1, v2);
    let b2 = arena.atom_payload(t2, v0);
    let g1 = arena
        .mu_group(&[(Some(sym_a), b0), (Some(sym_a1), b1), (Some(sym_a), b2)])
        .unwrap();

    // Sibling 2-member SCC with hints `[Some("A"), Some("A")]` inside a tuple:
    // after `g1` finishes, `next_suffix["A"]` must be restored so `g2` gets `A` and `A_1`!
    let q0 = arena.atom_payload(t0, v1);
    let c0 = arena.union([nil, q0]);
    let c1 = arena.atom_payload(t1, v0);
    let g2 = arena
        .mu_group(&[(Some(sym_a), c0), (Some(sym_a), c1)])
        .unwrap();

    let pair = arena.tuple([g1[0], g2[0]]);
    let rendered = format_type(&arena, &interner, pair);
    assert!(rendered.contains("A_2 = "), "got: {rendered}");
    let second_half = rendered.split(", mu ").nth(1).unwrap_or("");
    assert!(
        second_half.contains("A_1 = "),
        "sibling group must restore suffix counter to A_1, got: {rendered}"
    );
}
