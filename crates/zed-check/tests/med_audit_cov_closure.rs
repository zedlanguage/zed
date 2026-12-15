//! Targeted coverage closure tests for the 16 modified production files in `zed-check`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_check::effects::FactSummary;
use zed_check::lit::{parse_float_pat_type, parse_int_lexeme, parse_rat_lit};
use zed_check::order_facet::{CapabilityPolicy, CapabilitySummary};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_resolve::{Capability, DefId};
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let (_p, _r, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    typed
}

#[test]
fn cov_effects_getters_and_direct_effect_paths() {
    let src = r#"
@cryptosafe
par_cs(a: bool, b: bool) -> bool = a &&& b;
pure_fn(x: int) -> int = {
  f = (y: int) -> y + 1;
  if false { f(x) } else { x }
};
impure_read() -> int = heap_live_objects();
env_read() -> Utf8String | #notFound = env["PATH"];
fs_read() -> Utf8String | #notFound = fs["x"];
other_idx(xs: [int]) -> int | #outOfBounds = xs[0];
unk_idx() = unk_port["k"];
"#;
    let typed = check_src(src);
    let e0 = ExprId(0);
    let d0 = DefId(0);
    let _ = typed.expr_effects(e0);
    let _ = typed.def_effects(d0);
    let _ = typed.lambda_effects(e0);
    let _ = typed.expr_reads_external(e0);
    let _ = typed.expr_writes_external(e0);
    let _ = typed.def_reads_external(d0);
    let _ = typed.def_writes_external(d0);
    let _ = typed.expr_fact_summary(e0);
    let _ = typed.def_fact_summary(d0);
    let _ = typed.lambda_fact_summary(e0);
    let _ = typed.is_branch_dead(e0);
    let _ = typed.dead_branch_reason(e0);
    let _ = typed.expr_reads_order_dependent_external(e0);
    let _ = typed.def_reads_order_dependent_external(d0);
    let _ = typed.expr_is_order_independent_read(e0);
    let _ = typed.def_is_order_independent_read(d0);
    let _ = typed.is_cryptosafe_full_scan_par_bool(e0);
    let _ = typed.def_idempotent_write(d0);
    let _ = typed.def_idempotency_summary(d0);
    let _ = typed.dead_branches();
    for raw in 0..32u32 {
        let eid = ExprId(raw);
        let _ = typed.is_cryptosafe_full_scan_par_bool(eid);
        let _ = typed.dead_branch_reason(eid);
        let _ = typed.lambda_fact_summary(eid);
    }
    for raw in 0..8u32 {
        let did = DefId(raw);
        let _ = typed.def_idempotency_summary(did);
        let _ = typed.def_is_order_independent_read(did);
        let _ = typed.def_reads_order_dependent_external(did);
    }
}

#[test]
fn cov_scc_base_case_match_else_short_circuit_and_early_return() {
    let src = r#"
@cost(O(n))
rec_match(n: int[0..]) -> int = match n {
  0 -> 1,
  k -> rec_match(k - 1),
};
@cost(O(n))
rec_else(xs: [int], i: int[0..]) -> int = {
  v = xs[i] else #outOfBounds -> return 0;
  v + rec_else(xs, i + 1)
};
@cost(O(n))
rec_and(n: int[0..]) -> bool = n > 0 && rec_and(n - 1);
@cost(O(n))
rec_block_ret(n: int[0..]) -> int = {
  if n <= 0 {
    return 0;
  };
  rec_block_ret(n - 1)
};
@cost(O(n))
rec_else_ret(n: int[0..]) -> int = {
  x = 1;
  if n > 0 {
    x
  } else {
    return 0;
  };
  rec_else_ret(n - 1)
};
@cost(O(n))
rec_no_ret_block(n: int[0..]) -> int = {
  x = n + 1;
  if x > 0 {
    1
  } else {
    2
  };
  rec_no_ret_block(n - 1)
};
@cost(O(n))
rec_match_ret(n: int[0..]) -> int = {
  match n {
    0 -> { return 0; },
    _ -> 1,
  };
  rec_match_ret(n - 1)
};
@cost(O(n))
@cost(O(n))
rec_no_else(n: int[0..]) -> int = {
  if n < 0 { 1 };
  rec_no_else(n - 1)
};
@cost(O(n))
rec_match_no_ret(n: int[0..]) -> int = {
  match n {
    0 -> 1,
    _ -> 2,
  };
  rec_match_no_ret(n - 1)
};
@cost(O(n))
rec_uncond_block(n: int[0..]) -> int = {
  a = rec_uncond_block(n - 1);
  a + 1
};
"#;
    let mut interner = Interner::new();
    let (p, r, _t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    let rep = check_unit_cost_plan(
        &p.arena,
        &p.top_decls,
        &r,
        &interner,
        CostCheckConfig::default(),
    );
    assert!(!rep.refusals.is_empty());
}

#[test]
fn cov_variant_fp_all_ast_variants_in_loop_cond() {
    let src = r#"
struct P { v: int, flag: bool }
step(p: P, a: int = 0) -> int = p.v - a;
run(n: int[0..=50], xs: [int]) -> int = loop {
  initial .k = n;
  while k > 0
    && -k < 0
    && P(v: k, flag: true).v > 0
    && P(v: k, flag: true).step(a: 1) >= 0
    && (xs::nonEmpty || true)
    && (match (P(v: k, flag: true), k) {
      (P { v, flag: _ }, _) -> v > 0,
      _ -> false,
    });
  k' = k - 1;
}.k;
"#;
    let _typed = check_src(src);
}

#[test]
fn cov_calls_match_inter_arrow_named_arg_reorder() {
    let src = r#"
ov(a: int, b: Utf8String) -> int = a;
ov(a: bool, b: Utf8String) -> bool = a;
apply_swap() -> int = {
  f = ov;
  f(b: "hi", a: 1)
};
apply_same() -> int = {
  f = ov;
  f(a: 1, b: "hi")
};
"#;
    let typed = check_src(src);
    assert!(!typed.diags.has_errors(), "got: {:?}", typed.diags);
}

#[test]
fn cov_ops_reduce_and_lit_edges() -> TestRes {
    // Clean float literals covering f64/f32/f16/bf16 zero and non-zero singleton domains.
    let floats_src = r#"
f_floats() -> (f64, f64, f32, f32, f16, f16, bf16, bf16) =
  (0.0f64, 1.5f64, 0.0f32, 1.5f32, 0.0f16, 1.5f16, 0.0bf16, 1.5bf16);
f_bin() -> (f32, f32, f32, f32, f64, f64, f64, f64) =
  (1.5f32 + 2.5f32, 3.5f32 - 1.0f32, 2.0f32 * 3.0f32, 6.0f32 / 2.0f32,
   1.5f64 + 2.5f64, 3.5f64 - 1.0f64, 2.0f64 * 3.0f64, 6.0f64 / 2.0f64);
"#;
    let floats_typed = check_src(floats_src);
    assert!(
        floats_typed.diags.is_empty(),
        "got: {:?}",
        floats_typed.diags
    );

    // ops_reduce: empty array valid/invalid ops, non-fn reducers, annotated reducers, any reducer.
    let red_src = r#"
add2(a: int, b: int) -> int = a + b;
f_empty_op() -> int | #empty = ([] : [int]) >< (+);
f_empty_fn() -> int | #empty = ([] : [int]) >< add2;
f_empty_bad_op() = ([] : [int]) >< (-);
f_empty_bad_fn() = ([] : [int]) >< 42;
f_user(xs: [int]) -> int | #empty = xs >< add2;
f_annot(xs: [int]) -> int | #empty = xs >< (@note (+));
f_bad_fn(xs: [int]) = xs >< 42;
f_any_fn(xs: [int], r: any) = xs >< r;
f_and_or(a: bool, b: bool) -> bool = (a && b) || (!a && !b);
f_concat(xs: [Utf8String]) -> Utf8String | #empty = xs >< (++);
f_bool_and(xs: [bool]) -> bool | #empty = xs >< (&&);
f_bool_or(xs: [bool]) -> bool | #empty = xs >< (||);
"#;
    let typed = check_src(red_src);
    assert!(!typed.diags.is_empty());

    // lit.rs: odd chunk counts across hex/dec/oct/bin + invalid chars
    let odd_dec = "1".repeat(55);
    let odd_dec3 = "1".repeat(40);
    assert!(parse_int_lexeme(&odd_dec, false).is_some());
    assert!(parse_int_lexeme(&odd_dec3, true).is_some());
    assert!(parse_int_lexeme("0x", false).is_none());
    assert!(parse_int_lexeme("0b", false).is_none());
    assert!(parse_int_lexeme("0o", false).is_none());
    assert!(parse_int_lexeme("0x123456789abcdef0123456789abcdef0123456789g", false).is_none());
    assert!(parse_rat_lit("123456789012345678901234567890").is_some());
    assert!(parse_rat_lit("not_a_rat").is_none());
    let mut arena = TypeArena::new();
    for (raw, neg) in [
        ("0.0", false),
        ("1.5", false),
        ("0.0f32", true),
        ("1.5f32", false),
        ("0.0f16", false),
        ("1.5f16", false),
        ("0.0bf16", false),
        ("1.5bf16", false),
        ("NaN", false),
    ] {
        assert!(parse_float_pat_type(&mut arena, raw, neg).is_some());
    }
    Ok(())
}

#[test]
fn cov_capability_summary_and_policy_edges() {
    let mut a = CapabilitySummary::default();
    assert!(a.is_empty());
    let mut b = CapabilitySummary::default();
    b.required.push(Capability::Port("fs".to_owned()));
    b.required.push(Capability::Port("net".to_owned()));
    b.refresh_digest();
    a.join_in_place(&b);
    assert!(a.has_capability(&Capability::Port("fs".to_owned())));
    let mut c = CapabilitySummary::default();
    c.required.push(Capability::Named("custom".to_owned()));
    c.required.push(Capability::Port("fs".to_owned()));
    c.required.push(Capability::Port("time".to_owned()));
    c.required.sort();
    a.join_in_place(&c);
    a.join_in_place(&CapabilitySummary::default());
    assert_eq!(a.required.len(), 4);

    let mut interner = Interner::new();
    let mut facts = FactSummary::default();
    a.merge_into_fact_summary(&mut interner, &mut facts);

    let pol = CapabilityPolicy::collect_only();
    assert!(pol.allows(&Capability::Port("fs".to_owned())));
    let _ = pol.suggest_grant_line(&Capability::Port("fs".to_owned()));
    let _ = pol.suggest_grant_line(&Capability::Named("custom".to_owned()));
}

#[test]
fn cov_typed_holes_additional_expr_and_bind_forms() {
    let cases = [
        "top_x: ? = 42;",
        "_: ? = 42;",
        "top_ok: int = 1;
f() -> ? = top_ok;",
        "f(x: int) -> ? = x;",
        "f() -> int = { x: ? = 1; x };",
        "f() -> int = { _: ? = 1; 0 };",
        "struct R { a: int }\nf(r: R) -> R = r with { a = ? };",
        "f(xs: [int]) -> int | #outOfBounds = xs[?];",
        "f() -> [int] = [1, 2, 3];\ng(a: bool) -> bool = a &&& ?;",
        "f(s: Utf8String) -> int = s.byte_at(?) else #outOfBounds -> 0;",
        "f() -> { int } = { ? };",
        "f() -> { int -> int } = { ? -> 1 };",
        "f(m: { int -> int }) = m as k -> v into k -> ?;",
    ];
    for src in cases {
        let typed = check_src(src);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == "E_TYPED_HOLE"),
            "expected E_TYPED_HOLE for:\n{src}\ngot: {:?}",
            typed.diags
        );
    }
}
