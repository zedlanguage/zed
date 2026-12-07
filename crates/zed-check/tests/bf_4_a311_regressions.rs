#![forbid(unsafe_code)]
//! Dedicated `#1077` soundness and surface-ergonomics regression suite for `A3-11`:
//! - Exact record displays `{ x: 1, y: 2 }` and struct constructors `Point(x: 1, y: 2)`
//!   lower to closed structural records (`!rec.open`), enabling sound `==`, `Set`, and `Map`
//!   keys while preserving width subtyping (`ColoredPoint <: Point`).
//! - Hidden non-keyable/non-finite extra fields (`Fn`, `NaN`-admitting `f64`, infinite `Range`)
//!   are rejected in `Set(...)`, `Map(...)`, and `==` (both on exact records AND on open
//!   `struct`-typed parameters where callers may supply width-subtyped values with extra fields).
//! - Valid surface `Set(User)` / `Map(User, V)` parameter annotations and container iteration
//!   (`.rekey`, `.sortBy`, `.group`, `.keys`, `.orderedValues`) continue to check cleanly.

use std::error::Error;

use zed_check::check_module_source;
use zed_check::diag::{E_INVALID_KEY_TYPE, E_NON_FINITE_OP};
use zed_check::elab::elaborate_module_source;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{plan_module_rc, validate_module, verify_rc_balance};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn a3_11_closed_displays_ctors_width_subtyping_and_surface_set_user() -> TestRes {
    let src = r#"
@unique(id, #transactional)
struct User {
    id: int,
    email: Utf8String,
}

struct Point {
    x: int,
    y: int,
}

struct ColoredPoint {
    import Point,
    color: #red | #blue,
}

sum_point(p: Point) -> int = p.x + p.y;

rekey_users(users: Set(User)) -> Map(int, User) | #collision = users.rekey(u -> u.id);

sort_points(ps: [Point]) -> [Point] = ps.sortBy(p -> p.x);

main() -> (int, int, int, int, int) = {
    local p1 = Point(x: 1, y: 2);
    local p2 = Point(x: 1, y: 2);
    local cp = ColoredPoint(x: 3, y: 4, color: #red);
    local r1 = { x: 1, y: 2 };
    local eq_rec = if r1 == { x: 1, y: 2 } { 1 } else { 0 };
    local eq_ctor = if p1 == p2 { 1 } else { 0 };
    local eq_cp = if cp == ColoredPoint(x: 3, y: 4, color: #blue) { 1 } else { 0 };
    local u = User(id: 7, email: "a@b.c");
    local us = Set(u);
    local by_id = rekey_users(us) else #collision -> Map();
    local found_id = (by_id[7] else #notFound -> u).id;
    local sorted = sort_points([Point(x: 5, y: 0), p1]);
    local first_x = (sorted[0] else #outOfBounds -> p1).x;
    (
        eq_rec + eq_ctor + eq_cp,
        sum_point(p1),
        sum_point(cp),
        found_id,
        first_x,
    )
};
"#;
    let mut interner = Interner::new();
    let (p, r, t, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags.as_slice());
    validate_module(&elab.module)?;
    let rc_plan = plan_module_rc(&elab.module)?;
    verify_rc_balance(&elab.module, &rc_plan)?;

    let main_sym = interner.intern("main");
    let got = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    assert_eq!(
        got,
        Value::Tuple(vec![
            Value::Int(Int::from(2)),
            Value::Int(Int::from(3)),
            Value::Int(Int::from(7)),
            Value::Int(Int::from(7)),
            Value::Int(Int::from(1)),
        ])
    );
    Ok(())
}

#[test]
fn a3_11_rejects_hidden_fn_nan_infinite_and_open_record_keys_or_eq() -> TestRes {
    let invalid_key_cases = [
        // 1. Exact record display containing a closure `Fn` in `Set(...)` / `Map(...)`.
        (
            "set_closed_with_fn",
            "f() = Set({ x: 1, cb: (y: int) -> y + 1 });\n",
        ),
        (
            "map_closed_with_fn",
            "f() = Map(({ x: 1, cb: (y: int) -> y + 1 }, 10));\n",
        ),
        // 2. Width-subtyped `Admin` struct carrying hidden `cb: int -> int` into `Set(...)`.
        (
            "set_admin_with_fn",
            r#"
struct User { id: int }
struct Admin { import User, cb: int -> int }
take(s: Set(User)) -> int = s.len;
bad() -> int = take(Set(Admin(id: 1, cb: (y: int) -> y)));
"#,
        ),
        // 3. Exact record carrying `NaN`-admitting `f64` as `Set`/`Map` key.
        ("set_closed_with_f64", "f(v: f64) = Set({ x: 1, v: v });\n"),
        (
            "map_closed_with_f64",
            "f(v: f64) = Map(({ x: 1, v: v }, 1));\n",
        ),
        // 4. Open `struct` parameter passed into `Set(u)` / `Map((u, 1))`: caller could pass
        //    a width-subtyped record with hidden `Fn` or `NaN` fields!
        (
            "set_open_param",
            "struct User { id: int }\nbad(u: User) = Set(u);\n",
        ),
        (
            "map_open_param",
            "struct User { id: int }\nbad(u: User) = Map((u, 1));\n",
        ),
        // 5. Surface type annotation `Set(BadStruct)` whose declared field is `Fn` or `f64`.
        (
            "annot_set_bad_fn_struct",
            "struct Bad { x: int, cb: int -> int }\nf(s: Set(Bad)) -> int = s.len;\n",
        ),
        (
            "annot_map_bad_f64_struct",
            "struct Bad { x: int, v: f64 }\nf(m: Map(Bad, int)) -> int = m.len;\n",
        ),
    ];

    for (name, src) in invalid_key_cases {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
        assert!(p.errors.is_empty(), "{name} parse: {:?}", p.errors);
        assert!(r.errors.is_empty(), "{name} resolve: {:?}", r.errors);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_INVALID_KEY_TYPE),
            "{name} MUST emit E_INVALID_KEY_TYPE, got: {:?}",
            t.diags.as_slice()
        );
    }

    let non_finite_eq_cases = [
        // 1. Exact record carrying a closure `Fn` compared with `==`.
        (
            "eq_closed_with_fn",
            "f() -> bool = { x: 1, cb: (y: int) -> y } == { x: 1, cb: (y: int) -> y };\n",
        ),
        // 2. Exact record carrying an infinite open range `0..` compared with `==`.
        (
            "eq_closed_with_inf_range",
            "f() -> bool = { x: 1, r: (0..) } == { x: 1, r: (0..) };\n",
        ),
        // 3. Open `struct` parameters compared with `==`: width-subtyped callers can pass
        //    hidden `Fn` or infinite `Range` fields!
        (
            "eq_open_struct_params",
            "struct User { id: int }\nbad(a: User, b: User) -> bool = a == b;\n",
        ),
        // 4. Container-level `is_finite_iterable` rejects open `Range(int)` and
        //    non-finite `int -> int` morphisms on `.len` / `.keys`.
        ("len_open_range", "bad() -> int = (0..).len;\n"),
        (
            "keys_non_finite_morphism",
            "bad(m: int ->? int) = m.keys;\n",
        ),
    ];

    for (name, src) in non_finite_eq_cases {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
        assert!(p.errors.is_empty(), "{name} parse: {:?}", p.errors);
        assert!(r.errors.is_empty(), "{name} resolve: {:?}", r.errors);
        assert!(
            t.diags.as_slice().iter().any(|d| d.code == E_NON_FINITE_OP),
            "{name} MUST emit E_NON_FINITE_OP, got: {:?}",
            t.diags.as_slice()
        );
    }

    Ok(())
}

#[test]
fn a3_11_coll_seq_union_len_and_slice_arity_paths() {
    // Homogeneous union of distinct `Set` types checks cleanly via `.len` and `len(...)`.
    let ok_src = r#"
set_union_len(b: bool) -> int = {
    local s = if b { Set(1, 2) } else { Set("a") };
    s.len + len(s)
};
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), ok_src, &mut interner);
    assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags.as_slice());

    // Heterogeneous collection unions (array|int, range|int) via `len(...)` and wrong slice arity fail cleanly.
    for (name, src) in [
        (
            "hetero_array_int_len",
            "f(b: bool) = len(if b { [1, 2] } else { 42 });\n",
        ),
        (
            "hetero_range_int_len",
            "f(b: bool) = len(if b { 0..<3 } else { 42 });\n",
        ),
        ("bytes_slice_bad_arity", "f() = Bytes(1, 2).slice(0);\n"),
    ] {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
        assert!(p.errors.is_empty(), "{name} parse: {:?}", p.errors);
        assert!(r.errors.is_empty(), "{name} resolve: {:?}", r.errors);
        assert!(
            t.has_errors(),
            "{name} MUST report a type/arity diagnostic, got none"
        );
    }
}
