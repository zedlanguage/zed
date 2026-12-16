//! Failing-first adversarial soundness tests for `Array` x `Fn` emptiness and subtyping.

use zed_domains::{Bound, Interval};
use zed_num::Int;
use zed_types::{TypeArena, TypeId, is_empty, is_subtype};

fn int_range(arena: &mut TypeArena, lo: i64, hi: i64) -> TypeId {
    arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(lo)),
        Bound::Finite(Int::from(hi)),
    ))
}

#[test]
fn pos_fn_subset_domain_must_not_narrow_unindexed_array_elements() {
    let mut a = TypeArena::new();
    let int_or_bool = a.union([a.int_ty, a.bool_ty]);
    let arr_mixed_2 = a.array_exact_len(int_or_bool, 2);
    let idx_zero = int_range(&mut a, 0, 0);
    let fn_zero_bool = a.func([idx_zero], a.bool_ty);
    let lhs = a.inter([arr_mixed_2, fn_zero_bool]);
    let rhs = a.array_exact_len(a.bool_ty, 2);

    // [true, 42] inhabits `lhs` (a[0] = true : Bool, a[1] = 42 : Int | Bool) but not `rhs`.
    assert_eq!(is_subtype(&a, lhs, rhs), Ok(false));
}

#[test]
fn pos_fn_never_param_must_not_make_array_empty() {
    let mut a = TypeArena::new();
    let arr_int_2 = a.array_exact_len(a.int_ty, 2);
    let fn_never_bool = a.func([a.never], a.bool_ty);
    let inter = a.inter([arr_int_2, fn_never_bool]);

    // [1, 2] inhabits both `Array(Int; 2)` and `Fn([never], Bool)`.
    assert_eq!(is_empty(&a, inter), Ok(false));
}

#[test]
fn pos_fn_disjoint_index_domains_can_have_disjoint_returns() {
    let mut a = TypeArena::new();
    let bit = int_range(&mut a, 0, 1);
    let zero = int_range(&mut a, 0, 0);
    let one = int_range(&mut a, 1, 1);
    let arr_bit_2 = a.array_exact_len(bit, 2);
    let fn_0 = a.func([zero], zero);
    let fn_1 = a.func([one], one);
    let inter = a.inter([arr_bit_2, fn_0, fn_1]);

    // [0, 1] inhabits all three conjuncts.
    assert_eq!(is_empty(&a, inter), Ok(false));
}

#[test]
fn pos_fn_inhabited_index_with_disjoint_return_is_empty() {
    let mut a = TypeArena::new();
    let arr_int_2 = a.array_exact_len(a.int_ty, 2);
    let idx_zero = int_range(&mut a, 0, 0);
    let fn_zero_bool = a.func([idx_zero], a.bool_ty);
    let inter = a.inter([arr_int_2, fn_zero_bool]);

    // Index 0 must be both Int and Bool -> empty.
    assert_eq!(is_empty(&a, inter), Ok(true));
}

#[test]
fn neg_fn_never_param_covers_every_array_and_preserves_contravariance() {
    let mut a = TypeArena::new();
    let fn_never_bool = a.func([a.never], a.bool_ty);
    for len in [1usize, 2usize] {
        let arr = a.array_exact_len(a.int_ty, len);
        let diff = a.diff(arr, fn_never_bool);
        assert_eq!(is_empty(&a, diff), Ok(true));
        let contra = a.func([diff], a.never);
        assert_eq!(is_empty(&a, contra), Ok(false));
        assert_eq!(is_subtype(&a, contra, a.never), Ok(false));
    }
}
