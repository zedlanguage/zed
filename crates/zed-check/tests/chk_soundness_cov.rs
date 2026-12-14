//! Targeted edge-case coverage for the `zed-check` soundness fixes.

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_intern::Interner;
use zed_span::FileId;

fn check(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, _res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    (interner, typed)
}

#[test]
fn ops_num_and_lit_range_pow_and_const_overflow_edges() {
    let src = r#"
pow_zero_corner(a: int[0..=2], b: int[0..=2]) -> int = a ^ b;
pow_sing(a: int[2..=2], b: int[3..=3]) -> int = a ^ b;
where_float_bound(a: (x: f64 where x >= 0.0 && x <= 1.0)) -> f64 = a;
where_int_bound(a: (n: int where n >= 0 && n <= 10)) -> int = a;
cmp_int(x: int[>= 0]) -> int = x;
cmp_flt(x: f64[>= 0.0]) -> f64 = x;
big_base = 2 ^ 600;
big_sq = big_base * big_base;
use_add(x: int[0..=(big_sq + big_sq)]) -> int = x;
use_sub(x: int[0..=(big_sq - 1)]) -> int = x;
use_mul(x: int[0..=(big_sq * big_base)]) -> int = x;
"#;
    let (_interner, typed) = check(src);
    assert!(typed.diags.error_count() >= 1);
}

#[test]
fn witness_display_opaque_and_block_return_edges() {
    let display_src = r#"
rekey_display_set(m: Map(int[0..=4], int)) = m.rekey(k -> ({k, 1}));
rekey_display_map(m: Map(int[0..=4], int)) = m.rekey(k -> ({k -> k}));
rekey_display_empty(m: Map(int[0..=4], int)) = m.rekey(k -> ({}));
"#;
    let mut interner = Interner::new();
    let (_, _, typed_disp) = check_module_source(FileId(0), display_src, &mut interner);
    let _ = typed_disp.diags.error_count();

    let src = r#"
rekey_match_opaque(m: Map(int[0..=4], int)) = m.rekey(k -> match k { _ -> k });
rekey_block_lambda(m: Map(int[0..=4], int)) = m.rekey(k -> {
    f = (x: int) -> x;
    k
});
rekey_block_empty_ret(m: Map(int[0..=4], int)) = m.rekey(k -> {
    return;
    k
});
rekey_block_bind_ret(m: Map(int[0..=4], int)) = m.rekey(k -> {
    x = if k == 0 { return 1; } else { k };
    x
});
rekey_block_tail_ret(m: Map(int[0..=4], int)) = m.rekey(k -> {
    y = k + 1;
    if k == 0 { return y; } else { k }
});
"#;
    let (_interner, typed) = check(src);
    assert!(typed.diags.error_count() >= 1);
}

#[test]
fn ad_wire_rules_vjp_pullback_hvp_applied_and_ufcs_callee_kink() {
    let src = r#"
@diff
sq(x: f64) -> f64 = x * x;

@diff
use_vjp_pb(x: f64) = vjp(sq, x);

@diff
use_hvp_app(x: f64, v: f64) = hvp(sq, x, v);

kinky_method(x: f64) -> f64 = if x > 0.0 { x } else { -x };

@diff
calls_kinky_ufcs(x: f64) -> f64 = x.kinky_method();

@diff
use_jvp_ufcs_kink(x: f64, dx: f64) = jvp(calls_kinky_ufcs, x, dx);
"#;
    let (_interner, typed) = check(src);
    let _ = typed.diags.error_count();
}

#[test]
fn theories_model_carrier_refined_tuple_array_and_unknown_edges() {
    let src = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}

@model(Semi)
struct F64Refined {
    op: (f64[0.0..=1.0], f64[0.0..=1.0]) -> f64[0.0..=2.0] = (x, y) -> x + y,
}

@model(Semi)
struct F64Tuple {
    op: ((f64, f64), (f64, f64)) -> (f64, f64) = (x, y) -> x,
}

@model(Semi)
struct F64Arr {
    op: ([f64], [f64]) -> [f64] = (x, y) -> x,
}

@model(Semi)
struct StrModel {
    op: (str, str) -> str = (x, y) -> x ++ y,
}
"#;
    let mut interner = Interner::new();
    let (_, _, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(typed.diags.error_count() >= 1);
}

#[test]
fn remap_expr_law_bool_reducers_and_binder_walk_edges() {
    let src = r#"
reduce_and(m: Map(int[0..=2], Map(int[0..=2], bool))) =
    m as k -> j -> v into k -> v >< (&&);

reduce_or(m: Map(int[0..=2], Map(int[0..=2], bool))) =
    m as k -> j -> v into k -> v >< (||);

unreduced_binder_shapes(m: Map(int[0..=2], Map(int[0..=2], int))) =
    m as k -> j -> v into -(k + 1) -> [j] -> v;

unreduced_annot_binder(m: Map(int[0..=2], Map(int[0..=2], int))) =
    m as k -> j -> v into (@note k) -> (j, k) -> v;

unreduced_truncate_non_prefix(m: Map(int[0..=2], Map(int[0..=2], int))) =
    m as k -> j -> v into (k + 1) -> v;

unreduced_truncate_prefix_ok(m: Map(int[0..=2], Map(int[0..=2], int))) =
    m as k -> j -> v into k -> v;
"#;
    let (_interner, typed) = check(src);
    let _ = typed.diags.error_count();
}
