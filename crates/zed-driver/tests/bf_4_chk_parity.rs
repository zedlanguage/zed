//! Permanent 4-way differential parity suite for `BF-4-CHK`:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB, 0 leaks)`
//! covering:
//! - `C4-21(2)`: mixed `#a | #a(int)` (`is`, `match`, `else`) and nested binder
//!   `Pat::Or` / `Pat::Is` (including `nested_is_rec`),
//! - `R2-C04`: 2-fallible-operand `#errs(Set(...))` across range, `Bytes`, indexing,
//!   and collection methods,
//! - `S4-06`: runtime `0.1f32` match pattern discrimination (`0.1f32` vs `0.2f32`),
//! - `S4-22`: shared multi-tag `else` handler thunks (bare + payload + owned captures).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(name: &str, src: &str, expected_canonical: &str) -> TestRes {
    let rep = verify_differential(name, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, expected_canonical,
        "{name}: kernel mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, expected_canonical,
        "{name}: Pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected_canonical,
        "{name}: Post-PE JIT mismatch"
    );
    assert_eq!(
        rep.aot_canonical, expected_canonical,
        "{name}: AOT mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{name}: AOT size {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(())
}

#[test]
fn c4_21_mixed_bare_and_payload_atoms_and_nested_or_is_4way_parity() -> TestRes {
    let src = r#"
mk_mix(flag: int) -> #a | #a(int) = if flag == 0 { #a } else { #a(flag) };

mix_match(x: #a | #a(int)) -> int = match x {
    #a -> 100,
    #a(v) -> v + 1,
};

mix_is(x: #a | #a(int) | int) -> int =
    if x is #a { 10 } else { x + 20 };

mix_else(flag: int) -> int =
    (if flag == 0 { #a } else if flag == 1 { #a(42) } else { 7 })
        else #a -> 500;

nested_or(p: (#a(int) | #b(int), int)) -> int = match p {
    ((#a(x) | #b(x)), 1) -> x,
    _ -> 0,
};

nested_or_multi(p: (#a(int, int) | #b(int, int), int)) -> int = match p {
    ((#a(x, y) | #b(y, x)), 1) -> x * 10 + y,
    _ -> 0,
};

nested_is(p: (int | #err, int)) -> int = match p {
    ((n is int), y) -> n + y,
    ((is #err), _) -> 0,
};

nested_is_rec(r: { tag: #a, v: int | #err } | { tag: #b, v: bool | #err }) -> int = match r {
    { tag: #a, v: (n is int) } -> n,
    { tag: #a, v: (is #err) } -> -1,
    { tag: #b, v: (b is bool) } -> if b { 1 } else { 0 },
    { tag: #b, v: (is #err) } -> -2,
};

nested_is_atom(a: #wrap(int | #err)) -> int = match a {
    #wrap((n is int)) -> n,
    #wrap((is #err)) -> -1,
};

main() -> (int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int) = (
    mix_match(mk_mix(0)),
    mix_match(mk_mix(41)),
    mix_is(mk_mix(0)),
    mix_is(mk_mix(5)),
    mix_is(7),
    mix_else(0),
    mix_else(1),
    mix_else(2),
    nested_or((#a(7), 1)),
    nested_or((#b(9), 1)),
    nested_or_multi((#b(3, 8), 1)),
    nested_is((4, 5)),
    nested_is((#err, 5)),
    nested_is_rec({ tag: #a, v: 33 }),
    nested_is_rec({ tag: #a, v: #err }),
    nested_is_rec({ tag: #b, v: true }),
    nested_is_rec({ tag: #b, v: #err }) + nested_is_atom(#wrap(12)) + nested_is_atom(#wrap(#err)),
);
"#;
    assert_4way(
        "c4_21_mixed_and_nested_or_is",
        src,
        "tuple:(int:100,int:42,int:10,int:10,int:27,int:500,int:500,int:7,int:7,int:9,int:83,int:9,int:0,int:33,int:-1,int:1,int:9)",
    )
}

#[test]
fn r2_c04_two_operand_errs_all_four_sites_4way_parity() -> TestRes {
    let src = r#"
rng_case(a: int | #e1, b: int | #e2) -> int = {
    local r = (a..=b) else (#e1 | #e2) -> (0..=0) else #errs(s) -> (1..=(s.len * 10));
    r.len
};

bytes_case(a: int[0..=255] | #e1, b: int[0..=255] | #e2) -> int = {
    local bs = Bytes(a, b) else (#e1 | #e2) -> Bytes(9) else #errs(s) -> if s.len == 2 { Bytes(1, 2, 3, 4) } else { Bytes(0) };
    bs.len
};

arr_idx_case(xs: [int] | #e1, i: int | #e2) -> int =
    xs[i] else (#e1 | #e2 | #outOfBounds) -> -1 else #errs(s) -> s.len * 100;

tup_idx_case(t: (int, int) | #e1, i: 0 | #e2) -> int =
    t[i] else (#e1 | #e2) -> -2 else #errs(s) -> s.len * 50;

method_case(xs: [int] | #e1, i: int | #e2) -> int = {
    local ys: [int] = xs.set(i, 77) else (#e1 | #e2 | #outOfBounds) -> [-3] else #errs(s) -> [s.len * 7];
    ys[ys.len - 1] else #outOfBounds -> -9
};

main() -> (int, int, int, int, int, int, int, int, int, int) = (
    rng_case(1, 5),
    rng_case(#e1, #e2),
    bytes_case(65, 66),
    bytes_case(#e1, #e2),
    arr_idx_case([10, 20], 1),
    arr_idx_case(#e1, #e2),
    tup_idx_case((44, 55), 0),
    tup_idx_case(#e1, #e2),
    method_case([10, 20], 1),
    method_case(#e1, #e2),
);
"#;
    assert_4way(
        "r2_c04_all_four_merge_sites",
        src,
        "tuple:(int:5,int:20,int:2,int:4,int:20,int:200,int:44,int:100,int:77,int:14)",
    )
}

#[test]
fn s4_06_f32_0_1_pattern_4way_parity() -> TestRes {
    let src = r#"
check_f32(x: f32) -> int = match x {
    0.1f32 -> 1,
    _ -> 0,
};

main() -> (int, int) = (check_f32(0.1f32), check_f32(0.2f32));
"#;
    assert_4way("s4_06_f32_0_1_pattern", src, "tuple:(int:1,int:0)")
}

#[test]
fn s4_22_shared_multi_tag_else_thunk_4way_parity() -> TestRes {
    let src = r#"
fail4(k: int) -> int | #e0 | #e1 | #e2 | #e3 =
    if k == 0 { #e0 } else if k == 1 { #e1 } else if k == 2 { #e2 } else if k == 3 { #e3 } else { k };

fail_str(k: int) -> int | #p0(Utf8String) | #p1(Utf8String) | #p2(Utf8String) =
    if k == 0 { #p0("alpha") } else if k == 1 { #p1("beta-two") } else if k == 2 { #p2("c") } else { k };

run_bare(k: int, tag: Utf8String) -> int =
    fail4(k) else (#e0 | #e1 | #e2 | #e3) -> len(tag) + k + 10;

run_pay(k: int, pref: Utf8String) -> int =
    fail_str(k) else (#p0(s) | #p1(s) | #p2(s)) -> len(pref ++ s);

run_nested(a: int, b: int) -> int =
    fail4(a) else (#e0 | #e1 | #e2 | #e3) ->
        (fail4(b) else (#e0 | #e1 | #e2 | #e3) -> 123);

main() -> (int, int, int, int, int) = (
    run_bare(2, "hello"),
    run_bare(9, "hello"),
    run_pay(1, "pre:"),
    run_pay(7, "pre:"),
    run_nested(0, 3),
);
"#;
    assert_4way(
        "s4_22_shared_multi_tag_else_thunk",
        src,
        "tuple:(int:17,int:9,int:12,int:7,int:123)",
    )
}
