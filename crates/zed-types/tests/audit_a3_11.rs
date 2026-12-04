#![forbid(unsafe_code)]
//! Dedicated `#1077` soundness regression suite for `A3-11`:
//! open structural records (`rec.open == true`) admit arbitrary extra fields
//! of type `_` (`NaN`, `Fn`, infinite `Range`), so `is_valid_key_type` and
//! `is_finite_collection` MUST reject open records while accepting closed
//! records (`rec.open == false`) with valid/finite fields.

use zed_domains::{Bound, FloatInterval64, Interval};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_types::coll_rules::{is_finite_iterable, is_valid_key_type_declared_fields};
use zed_types::{
    FloatDomain, FloatKind, KeyValidity, TypeArena, is_finite_collection, is_finite_type,
    is_subtype, is_valid_key_type,
};

#[test]
fn a3_11_strict_open_record_rejection_and_closed_record_acceptance() {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let cb = interner.intern("cb");
    let r = interner.intern("r");

    let int_ty = a.int_ty;
    let str_ty = a.str_ty;
    let fn_ty = a.func([int_ty], int_ty);
    let inf_range = a.range(int_ty);
    let fin_range = a.finite_range(int_ty);
    let f64_no_nan = a.float(FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(10.0),
        false,
    )));

    // 1. Open structural records `{ x: int, .. }` MUST be rejected by BOTH
    //    strict `is_valid_key_type` and strict `is_finite_collection` (matching `is_finite_type`).
    let open_xy = a.record([(x, int_ty), (y, str_ty)]);
    let closed_xy = a.closed_record([(x, int_ty), (y, str_ty)]);
    assert_eq!(
        is_valid_key_type(&a, open_xy),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&a, open_xy));
    assert!(!is_finite_type(&a, open_xy));

    // 2. Closed structural records `{| x: int, y: Utf8String |}` MUST be accepted
    //    and width-subtype into open `{ x: int, y: Utf8String }`.
    assert_eq!(is_valid_key_type(&a, closed_xy), KeyValidity::Valid);
    assert!(is_finite_collection(&a, closed_xy));
    assert_eq!(is_subtype(&a, closed_xy, open_xy), Ok(true));
    assert_eq!(is_subtype(&a, open_xy, closed_xy), Ok(false));

    // 3. Closed records carrying `Fn`, `NaN`-admitting `f64`, or infinite `Range`
    //    MUST still be rejected by `is_valid_key_type` / `is_finite_collection`.
    let closed_fn = a.closed_record([(x, int_ty), (cb, fn_ty)]);
    let closed_nan = a.closed_record([(x, int_ty), (y, a.f64_ty)]);
    let closed_safe_f64 = a.closed_record([(x, int_ty), (y, f64_no_nan)]);
    let closed_inf_rng = a.closed_record([(x, int_ty), (r, inf_range)]);
    let closed_fin_rng = a.closed_record([(x, int_ty), (r, fin_range)]);
    assert_eq!(
        is_valid_key_type(&a, closed_fn),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&a, closed_fn));
    assert_eq!(
        is_valid_key_type(&a, closed_nan),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    assert_eq!(is_valid_key_type(&a, closed_safe_f64), KeyValidity::Valid);
    assert!(is_finite_collection(&a, closed_safe_f64));
    assert!(!is_finite_collection(&a, closed_inf_rng));
    assert!(is_finite_collection(&a, closed_fin_rng));

    // 4. Nested containers holding open records MUST be rejected for deep key validity
    //    and deep structural equality (`is_finite_collection`), while container-level
    //    `is_finite_iterable` still accepts finite containers (`[open]`, `Set(open)`, `Map(int, open)`)
    //    and rejects infinite ranges / non-finite morphisms / bare open records.
    let arr_open = a.array(open_xy);
    let set_open = a.set(open_xy);
    let map_int_open = a.map(int_ty, open_xy);
    let tup_open = a.tuple([int_ty, open_xy]);
    assert_eq!(
        is_valid_key_type(&a, tup_open),
        KeyValidity::ContainsFunction
    );
    assert_eq!(
        is_valid_key_type(&a, arr_open),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&a, arr_open));
    assert!(!is_finite_collection(&a, set_open));
    assert!(!is_finite_collection(&a, map_int_open));
    assert!(!is_finite_collection(&a, tup_open));

    assert!(is_finite_iterable(&a, arr_open));
    assert!(is_finite_iterable(&a, set_open));
    assert!(is_finite_iterable(&a, map_int_open));
    let empty_map = a.map(a.never, a.never);
    let map_or_empty = a.union([map_int_open, empty_map]);
    assert!(is_finite_iterable(&a, map_or_empty));
    assert!(!is_finite_iterable(&a, open_xy));
    assert!(!is_finite_iterable(&a, inf_range));
    assert!(is_finite_iterable(&a, fin_range));
    let non_fin_morph = a.morphism(int_ty, int_ty, true);
    let non_fin_total_morph = a.morphism(int_ty, int_ty, false);
    assert!(!is_finite_iterable(&a, non_fin_morph));
    assert!(!is_finite_iterable(&a, non_fin_total_morph));
    let small_int = a.int_interval(Interval::closed(
        Bound::Finite(Int::from(0)),
        Bound::Finite(Int::from(4)),
    ));
    let fin_dom_morph = a.morphism(small_int, open_xy, true);
    assert!(is_finite_iterable(&a, fin_dom_morph));
    assert!(!is_finite_iterable(&a, a.any));
    assert!(!is_finite_iterable(&a, a.any_atom));
    assert!(!is_finite_iterable(&a, a.any_struct));

    // 5. Boolean combinations (`Inter` / `Diff` / `Neg`) over open records MUST NOT
    //    bypass strict `is_valid_key_type` or `is_finite_collection`.
    let extra_y = a.record([(y, str_ty)]);
    let open_inter = a.inter([open_xy, extra_y]);
    let open_diff = a.diff(open_xy, closed_fn);
    assert_eq!(
        is_valid_key_type(&a, open_inter),
        KeyValidity::ContainsFunction
    );
    assert_eq!(
        is_valid_key_type(&a, open_diff),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&a, open_inter));
    assert!(!is_finite_collection(&a, open_diff));

    // 6. Declared-field surface-annotation helper validates `struct` annotations
    //    (`Set(User)`) while still rejecting `{..}`, `Any`, `Fn`, and `NaN` fields.
    assert_eq!(
        is_valid_key_type_declared_fields(&a, open_xy),
        KeyValidity::Valid
    );
    assert_eq!(
        is_valid_key_type_declared_fields(&a, a.any_struct),
        KeyValidity::ContainsFunction
    );
    let open_bad_fn = a.record([(x, int_ty), (cb, fn_ty)]);
    let open_bad_nan = a.record([(x, int_ty), (y, a.f64_ty)]);
    assert_eq!(
        is_valid_key_type_declared_fields(&a, open_bad_fn),
        KeyValidity::ContainsFunction
    );
    assert_eq!(
        is_valid_key_type_declared_fields(&a, open_bad_nan),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    let nested_open_bad = a.tuple([int_ty, open_bad_nan]);
    assert_eq!(
        is_valid_key_type_declared_fields(&a, nested_open_bad),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
}
