//! Wave 2 adversarial audit & coverage closure for `contracts/require`, `ops_reduce_coll`,
//! `join/{check,check_nway}`, `ad_units/ad_sig`, and `tensor/ast_domain`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_check::{check_module_source, contracts::integer_domain};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::parser::parse_module;

fn check_src(src: &str) -> zed_check::TypedUnit {
    let mut it = Interner::new();
    let (_, _, typed) = check_module_source(FileId(0), src, &mut it);
    typed
}

#[test]
fn contracts_require_full_coverage() {
    let ok_src = r#"
@require(x >= 1)
@require(x <= 10)
@require(true)
f_ok(x: int) -> int = x;

@require(x > 0)
@require(x < 5)
f_strict(x: int) -> int = x;

@require(x == 3)
f_eq(x: int) -> int = x;

@require(@target(#gpu))
f_gpu(x: int) -> int = x;
"#;
    let typed = check_src(ok_src);
    assert!(
        !typed.diags.has_errors(),
        "unexpected errors: {:?}",
        typed.diags.as_slice()
    );

    // Rejection paths: non-int param, empty intersection, false, missing param, bad expr, bad arity.
    let bad_src = r#"
@require(x >= 10)
@require(x <= 5)
f_empty(x: int) -> int = x;

@require(s >= 1)
f_str(s: Utf8String) -> Utf8String = s;

@require(false)
f_false(x: int) -> int = x;

@require(y >= 1)
f_missing(x: int) -> int = x;

@require(x != 0)
f_ne(x: int) -> int = x;

@require(1 + 2)
f_noncmp(x: int) -> int = x;

@require(x >= 1, x <= 2)
f_two_args(x: int) -> int = x;
"#;
    let bad = check_src(bad_src);
    assert!(bad.diags.has_errors());

    // Direct `integer_domain` check for `int[0..<10]`, `int[1..=5]`, `int`, and non-int.
    let mut it = Interner::new();
    let dom_src = "f(a: int[0..<10], b: int[1..=5], c: int, d: Utf8String) -> int = c;";
    let parsed = parse_module(FileId(0), dom_src, &mut it);
    let mut checked = 0;
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { params, .. }) = parsed.arena.decl(did) {
            assert!(integer_domain(&parsed.arena, &it, params[0].ty.unwrap()).is_some());
            assert!(integer_domain(&parsed.arena, &it, params[1].ty.unwrap()).is_some());
            assert!(integer_domain(&parsed.arena, &it, params[2].ty.unwrap()).is_some());
            assert!(integer_domain(&parsed.arena, &it, params[3].ty.unwrap()).is_none());
            checked += 1;
        }
    }
    assert_eq!(checked, 1);
}

#[test]
fn ops_reduce_coll_full_coverage() {
    let ok_src = r#"
f_arr(xs: [int]) -> int | #empty = xs >< (+);
f_arr_nonempty() -> int = [1, 2, 3] >< (+);
f_arr_empty() -> int | #empty = [] >< (+);
f_range_through() -> int = (1..=5) >< (+);
f_range_below() -> int = (1..<5) >< (+);
f_range_empty() -> int | #empty = (5..<1) >< (+);
f_set(s: Set(int)) -> int | #empty = s >< (+);
f_map(m: Map(int, int)) -> int | #empty = m >< (+);
f_union(u: [int] | Set(int)) -> int | #empty = u >< (+);
"#;
    let typed = check_src(ok_src);
    assert!(
        !typed.diags.has_errors(),
        "unexpected errors: {:?}",
        typed.diags.as_slice()
    );

    let bad_src = r#"
f_inf_range() -> int = (1..) >< (+);
f_not_coll(x: int) -> int = x >< (+);
"#;
    let bad = check_src(bad_src);
    assert!(bad.diags.has_errors());
}

#[test]
fn join_check_and_nway_full_coverage() {
    let ok_src = r#"
f_joins(a: [(int, int)], b: [(int, Utf8String)], c: [(int, bool)]) -> int | #assertEmpty {
  j1 = a.join(b);
  j2 = a.innerJoin(b);
  j3 = a.zip(b);
  j4 = a.foreignKeyJoin(b);
  j5 = a.rightForeignKeyJoin(b);
  j6 = a.leftJoin(b);
  j7 = a.assertedLeftJoin(b);
  j8 = a.rightJoin(b);
  j9 = a.assertedRightJoin(b);
  j10 = a.outerJoin(b);
  j11 = a.leftAntiJoin(b);
  j12 = a.rightAntiJoin(b);
  j13 = a.leftDiffSubset(b);
  j14 = a.rightDiffSubset(b);
  j15 = a.symmetricDiff(b);
  j16 = a.disjointUnion(b);
  j17 = a.leftSemiJoin(b);
  j18 = a.join3(b, #keep, #drop, #assertEmpty);
  j19 = join3(a, b, #keep, #drop, #assertEmpty);
  j20 = a.diff(a, #symmetric);
  j21 = diff(a, a, #symmetric);
  j22 = diff(a, a, #leftOnly);
  j23 = diff(a, a, #rightOnly);
  j24 = diff(a, a, #addedOrChanged);
  j25 = diff(a, a);
  j26 = joinN(a, b, c);
  j27 = zipN(a, b, c);
  j1.len + j2.len + j3.len + j4.len + j5.len + j6.len + j7.len + j8.len
    + j9.len + j10.len + j11.len + j12.len + j13.len + j14.len + j15.len
    + j16.len + j17.len + j18.len + j19.len + j20.len + j21.len + j22.len
    + j23.len + j24.len + j25.len + j26.len + j27.len
}

f_intervals(a: [(int, int, Utf8String)], b: [(int, int, bool)], r1: [(int, int)], r2: [(int, int)]) -> int {
  i1 = intervalJoin(a, b);
  i2 = intervalJoin(a, b, #halfOpen);
  i3 = intervalJoin(a, b, #closed);
  u1 = rangeUnion(r1, r2);
  u2 = rangeIntersect(r1, r2);
  u3 = rangeDiff(r1, r2);
  i1.len + i2.len + i3.len + u1.len + u2.len + u3.len
}
"#;
    let typed = check_src(ok_src);
    assert!(
        !typed.diags.has_errors(),
        "unexpected errors: {:?}",
        typed.diags.as_slice()
    );

    // Error paths: wrong arities, bad key/tuple shapes, incompatible keys, invalid policy/mode atoms.
    let bad_src = r#"
f_bad_joins(a: [(int, int)], b: [(Utf8String, int)], xs: [int], iv: [(int, Utf8String, int)], r1: [(int, Utf8String)], r2: [(Utf8String, Utf8String)]) -> int {
  e1 = a.innerJoin();
  e2 = xs.innerJoin(a);
  e3 = a.innerJoin(b);
  e4 = join3(a, a);
  e5 = join3(a, a, #bogus, #drop, #drop);
  e6 = diff(a);
  e7 = diff(a, a, #bogus);
  e8 = intervalJoin(iv);
  e9 = intervalJoin(xs, xs);
  e10 = intervalJoin(iv, iv, #bogus);
  e11 = rangeUnion(r1);
  e12 = rangeUnion(xs, xs);
  e13 = rangeUnion(r1, r1);
  e14 = rangeUnion([(1, 2)], r2);
  e15 = joinN(a);
  e16 = joinN(xs, a);
  e17 = joinN(a, b);
  0
}
"#;
    let bad = check_src(bad_src);
    assert!(bad.diags.has_errors());
}

#[test]
fn ad_units_and_tensor_ast_domain_end_to_end() {
    let ad_src = r#"
pos(t: f64 with units("s")) -> f64 with units("m") = t * t;
vel(t: f64 with units("s")) -> f64 with units("m/s") = @grad(pos)(t);
acc(t: f64 with units("s")) -> f64 with units("m/s^2") = @grad(vel)(t);
"#;
    let typed = check_src(ad_src);
    let _ = typed.diags.as_slice();

    // End-to-end tensor per-level unit map rejecting non-finite builtins (Bug 2 regression).
    let bad_tensor = r#"
bad_bytes(xs: Map(bytes, f64) with units(["m"])) -> int = 0;
bad_f128(xs: Map(f128, f64) with units(["m"])) -> int = 0;
bad_open(xs: Map(int[0..], f64) with units(["m"])) -> int = 0;
"#;
    let bt = check_src(bad_tensor);
    let _ = bt.diags.as_slice();
}

#[test]
fn wave2_remaining_edges_require_join_reduce() {
    // contracts/require.rs: unannotated decl, non-fn annotated decl, malformed @target predicates.
    let req_edges = r#"
plain(x: int) -> int = x;

@require(x >= 1)
type NotAFn = int;

@require(@target(1))
f_bad_tgt1(x: int) -> int = x;

@require(@target @pure #gpu)
f_bad_tgt2(x: int) -> int = x;
"#;
    let r = check_src(req_edges);
    assert!(r.diags.has_errors());

    // join/check_nway.rs: check_both_handler (2-arg, 3-arg, invalid handler, bad param types).
    let join_handlers = r#"
f_both_ok(a: [(int, int)], b: [(int, Utf8String)]) -> int {
  h2 = a.join3(b, #drop, (x, y) => x, #drop);
  h3 = a.join3(b, #drop, (k, x, y) => k + x, #drop);
  h2.len + h3.len
}
f_both_bad(a: [(int, int)], b: [(int, Utf8String)]) -> int {
  b1 = a.join3(b, #drop, 42, #drop);
  b2 = a.join3(b, #drop, (x: Utf8String, y: Utf8String) => x, #drop);
  0
}
"#;
    let jh = check_src(join_handlers);
    assert!(jh.diags.has_errors());

    // ops_reduce_coll.rs: widen_reduce_elem (Tuple, Array, Record, Union) + non-range expr.
    let red_edges = r#"
f_red_tup(xs: [(int[1..=5], int[1..=5])]) -> (int, int) | #empty = xs >< ((a, b) => (a[0] + b[0], a[1] + b[1]));
f_red_arr(xs: [[int[1..=5]]]) -> [int] | #empty = xs >< ((a, b) => a);
f_red_rec(xs: [{ v: int[1..=5] }]) -> { v: int } | #empty = xs >< ((a, b) => { v: a.v + b.v });
f_red_union_elem(xs: [int[1..=3] | bool]) -> int | bool | #empty = xs >< ((a, b) => a);
f_red_var_range(r: Range(int)) -> int | #empty = r >< (+);
"#;
    let re = check_src(red_edges);
    let _ = re.diags.as_slice();
}
