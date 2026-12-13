//! Regression tests for `zed-types` audit findings.

#![forbid(unsafe_code)]

use zed_domains::IntDomain;
use zed_num::Int;
use zed_types::{TypeArena, is_subtype};

/// Bug 5: Subtyping an intersection of 3+ arrows against an empty-domain arrow
/// `(never -> R)` must account for overlapping arrow subsets (e.g., overlapping
/// pairs and jointly overlapping triples), preserving subtyping transitivity.
#[test]
fn three_overlapping_arrows_subtype_empty_domain_arrow() {
    let mut arena = TypeArena::new();
    let i1 = arena.int_domain(IntDomain::singleton(Int::from(1i64)));
    let i2 = arena.int_domain(IntDomain::singleton(Int::from(2i64)));
    let i3 = arena.int_domain(IntDomain::singleton(Int::from(3i64)));
    let u12 = arena.union(vec![i1, i2]);
    let u23 = arena.union(vec![i2, i3]);
    let any = arena.any;
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let str_ty = arena.str_ty;
    let bytes_ty = arena.bytes_ty;
    let never = arena.never;

    // Case A: 2 overlapping arrows + 1 disjoint arrow.
    // `(int -> (1|2)) & (int -> (2|3)) & (bool -> bool) <: (never -> 2)`
    let a1 = arena.func(vec![int_ty], u12);
    let a2 = arena.func(vec![int_ty], u23);
    let a3 = arena.func(vec![bool_ty], bool_ty);
    let lhs_pair = arena.inter(vec![a1, a2, a3]);
    let rhs_two = arena.func(vec![never], i2);
    assert_eq!(
        is_subtype(&arena, lhs_pair, rhs_two),
        Ok(true),
        "2 overlapping arrows + 1 disjoint arrow must be <: (never -> 2)"
    );

    // Case B: 3 jointly overlapping arrows whose triple return intersection is `int`.
    // `(any -> (int|bool)) & (any -> (int|str)) & (any -> (int|bytes)) <: (never -> int)`
    let u_ib = arena.union(vec![int_ty, bool_ty]);
    let u_is = arena.union(vec![int_ty, str_ty]);
    let u_iy = arena.union(vec![int_ty, bytes_ty]);
    let b1 = arena.func(vec![any], u_ib);
    let b2 = arena.func(vec![any], u_is);
    let b3 = arena.func(vec![any], u_iy);
    let lhs_triple = arena.inter(vec![b1, b2, b3]);
    let rhs_int = arena.func(vec![never], int_ty);
    assert_eq!(
        is_subtype(&arena, lhs_triple, rhs_int),
        Ok(true),
        "3 jointly overlapping arrows with return intersection `int` must be <: (never -> int)"
    );

    // Negative control: 3 pairwise-disjoint arrows must NOT combine their return types.
    let c1 = arena.func(vec![int_ty], u12);
    let c2 = arena.func(vec![bool_ty], u23);
    let c3 = arena.func(vec![str_ty], u12);
    let lhs_disjoint = arena.inter(vec![c1, c2, c3]);
    assert_eq!(
        is_subtype(&arena, lhs_disjoint, rhs_two),
        Ok(false),
        "disjoint arrows must not intersect their codomains"
    );
}
