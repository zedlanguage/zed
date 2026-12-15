//! Coverage closure tests for `stream_ops`, `stream_ops_types`, and
//! `cost_check::scc` (`R5-02a`, `R5-03`, `R6-03`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_module_source};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "parse errors on:\n{src}\n{:?}",
        parsed.errors
    );
    typed
}

#[test]
fn stream_ops_all_19_ops_free_and_ufcs_check_and_elaborate() -> TestRes {
    let src = r#"
run_zset_ops(xs: [int]) -> (ZSet(int, int), int) = {
  z0 = zset(xs);
  z1 = zset_insert(z0, (1, 2, 1));
  z2 = z1.zset_insert((3, 4, -1));
  z3 = zset_add(z1, z2);
  z4 = z3.zset_add(z0);
  z5 = zset_negate(z4);
  z6 = z5.zset_negate();
  z7 = zset_filter(z6, 1, 0);
  z8 = z7.zset_filter(5, 3);
  z9 = zset_map(z8, 1, 2);
  z10 = z9.zset_map(5, 4);
  zj1 = zset_join(z10, z0);
  zj2 = z10.zset_join(z0);
  zd1 = zset_distinct(z10);
  zd2 = zd1.zset_distinct();
  c1 = zset_count(zd2);
  c2 = zd2.zset_count();
  (zd2, c1 + c2 + len(zj1) + len(zj2))
};

run_temporal_and_wave_ops(xs: [int], z: ZSet(int, int), s: [ZSet(int, int)]) -> int = {
  sd1 = delay(s, 1);
  sd2 = sd1.delay(2);
  si1 = integrate(sd2);
  si2 = si1.integrate();
  sdf1 = differentiate(si2);
  sdf2 = sdf1.differentiate();
  sw1 = window(sdf2, 2);
  sw2 = sdf2.window(2);
  sw3 = window(sdf2, 4, 1);
  sw4 = sdf2.window(4, 0);
  ssw1 = sliding_window(sdf2, 3, 1);
  ssw2 = sdf2.sliding_window(4, 2);
  ssj1 = stream_join(sdf2, s);
  ssj2 = sdf2.stream_join(s);
  ssd1 = stream_distinct(sdf2);
  ssd2 = ssd1.stream_distinct();
  nf = nested_fix(z, ssd2, 4) else #boundary -> [];
  wa1 = wave_advance(xs, 1, 0) else #invalid -> [];
  wa2 = xs.wave_advance(2, 1) else #invalid -> [];
  vg = wave_validate_graph(xs, xs) else #invalid -> false;
  tot = len(sw1) + len(sw2) + len(sw3) + len(sw4) + len(ssw1) + len(ssw2)
    + len(ssj1) + len(ssj2) + len(nf) + len(wa1) + len(wa2);
  if vg { tot } else { 0 }
};
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);
    assert!(!elab.module.funcs.is_empty());
    assert!(!elab.module.stream_plans.is_empty());
    Ok(())
}

#[test]
fn stream_ops_atom_bubbling_any_never_union_and_map_lowering() {
    let valid_edges = r#"
use_map_and_zset(m: Map(int, Utf8String), z: ZSet(int, int)) -> int =
  if len(m) >= 0 { z.zset_count() } else { 0 };

bubble_method(tz: ZSet(int, int) | #boom) -> int | #boom = tz.zset_count();
bubble_free(tz: ZSet(int, int) | #boom) -> ZSet(int, int) | #boom = zset_negate(tz);

union_recv(c: bool, z: ZSet(int, int)) -> int =
  (if c { z } else { [] }).zset_count();

any_and_never_entries(
  z: ZSet(int, int),
  s: [ZSet(int, int)],
  nv: never,
) -> ZSet(int, int) = {
  _d = delay(s, nv);
  zset_insert(z, nv)
};

dynamic_and_bigint_params(
  z: ZSet(int, int),
  s: [ZSet(int, int)],
  xs: [int],
  k: int,
) -> int = {
  _f = z.zset_filter(5, k);
  _m = z.zset_map(2, k);
  _d1 = s.delay(k);
  _d2 = delay(s, 99999999999999999999999999999);
  _w1 = s.window(k, 0);
  _w2 = s.window(4, k);
  _sw1 = s.sliding_window(k, 2);
  _sw2 = s.sliding_window(4, k);
  _nf = nested_fix(z, s, k);
  _wa = xs.wave_advance(k, k);
  z.zset_count()
};
"#;
    let typed = check_src(valid_edges);
    assert!(
        !typed.has_errors(),
        "expected clean typecheck on valid stream edge cases, got: {:?}",
        typed.diags
    );
}

#[test]
fn stream_ops_all_error_arity_type_and_domain_guards() {
    let bad_cases = [
        "f(z: ZSet(int, int), e: any) -> ZSet(int, int) = zset_insert(z, e);",
        "f() = (42).zset_count();",
        "f() = (42).delay(1);",
        "f() = zset.bogus();",
        "f() = zset();",
        "f(z: ZSet(int, int)) = zset_count(z, z);",
        "f(z: ZSet(int, int)) = zset_insert(z);",
        "f(z: ZSet(int, int)) = zset_add(z);",
        "f(z: ZSet(int, int)) = zset_join(z);",
        "f(z: ZSet(int, int)) = zset_insert(z, (1, 2));",
        "f() = zset_insert(42, (1, 2));",
        "f() = zset_add(42, 42);",
        "f(z: ZSet(int, int)) = zset_filter(z, 1);",
        "f(z: ZSet(int, int)) = zset_map(z, 1);",
        "f(z: ZSet(int, int)) = zset_filter(z, 5, 0);",
        "f(z: ZSet(int, int)) = zset_map(z, 5, -3);",
        "f(z: ZSet(int, int)) = zset_filter(z, \"bad\", true);",
        "f(s: [ZSet(int, int)]) = delay(s);",
        "f(s: [ZSet(int, int)]) = delay(s, 0);",
        "f(s: [ZSet(int, int)]) = s.delay(-2);",
        "f(s: [ZSet(int, int)]) = delay(s, \"bad\");",
        "f() = integrate();",
        "f(s: [ZSet(int, int)]) = differentiate(s, s);",
        "f() = stream_distinct();",
        "f() = stream_distinct(42);",
        "f(s: [ZSet(int, int)]) = window(s);",
        "f(s: [ZSet(int, int)]) = s.window(1, 2, 3);",
        "f(s: [ZSet(int, int)]) = s.window(0);",
        "f(s: [ZSet(int, int)]) = s.window(-1, 2);",
        "f(s: [ZSet(int, int)]) = s.window(4, -1);",
        "f(s: [ZSet(int, int)]) = s.window(\"bad\", \"bad\");",
        "f(s: [ZSet(int, int)]) = sliding_window(s, 2);",
        "f(s: [ZSet(int, int)]) = s.sliding_window(0, 2);",
        "f(s: [ZSet(int, int)]) = s.sliding_window(4, 0);",
        "f(s: [ZSet(int, int)]) = s.sliding_window(-1, -1);",
        "f(s: [ZSet(int, int)]) = s.sliding_window(\"bad\", true);",
        "f(s: [ZSet(int, int)]) = stream_join(s);",
        "f(s: [ZSet(int, int)]) = stream_join(42, s);",
        "f(z: ZSet(int, int), s: [ZSet(int, int)]) = nested_fix(z, s);",
        "f(z: ZSet(int, int), s: [ZSet(int, int)]) = nested_fix(z, s, 0);",
        "f(z: ZSet(int, int), s: [ZSet(int, int)]) = nested_fix(z, s, -4);",
        "f(z: ZSet(int, int), s: [ZSet(int, int)]) = nested_fix(z, s, \"bad\");",
        "f(xs: [int]) = wave_advance(xs, 1);",
        "f(xs: [int]) = wave_advance(xs, \"bad\", true);",
        "f(xs: [int]) = wave_validate_graph(xs);",
    ];
    for src in bad_cases {
        let typed = check_src(src);
        assert!(
            typed.has_errors(),
            "expected stream/ZSet error diagnostic on:\n{src}"
        );
    }
}

#[test]
fn scc_base_case_else_rhs_wrapped_calls_or_and_lambda() {
    let src = r#"
id_int(x: int) -> int = x;

@cost(O(n))
rec_else_lhs_uncond(n: int[0..]) -> int | #boom =
  rec_else_lhs_uncond(n - 1) else #boom -> 0;

@cost(O(n))
rec_else_all_rec(n: int[0..]) -> int | #boom =
  rec_else_all_rec(n - 1) else #boom -> rec_else_all_rec(n - 1);

@cost(O(n))
rec_wrapped_bad(n: int[0..]) -> int = id_int(rec_wrapped_bad(n - 1));

@cost(O(n))
rec_wrapped_ok(n: int[0..]) -> int =
  if n <= 0 { id_int(0) } else { id_int(rec_wrapped_ok(n - 1)) };

@cost(O(n))
rec_or_ok(n: int[0..]) -> bool = n <= 0 || rec_or_ok(n - 1);

@cost(O(n))
rec_or_bad(n: int[0..]) -> bool = rec_or_bad(n - 1) || true;

@cost(O(n))
rec_lambda_bad(n: int[0..]) -> int = {
  f = (y: int) -> y + 1;
  f(1) + rec_lambda_bad(n - 1)
};
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, _typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let rep = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );
    assert!(rep.ran_analysis);
    assert!(rep.get_fn("rec_wrapped_ok").is_some());
    for bad_fn in ["rec_else_all_rec", "rec_wrapped_bad", "rec_or_bad"] {
        assert!(
            rep.refusals
                .iter()
                .any(|r| format!("{r:?}").contains(bad_fn)),
            "expected cost refusal for `{bad_fn}`, got: {:?}",
            rep.refusals
        );
    }
}

#[test]
fn scc_base_case_return_cond_scrutinee_and_rich_ast_callees() {
    let src = r#"
ov_step(x: int) -> int = x + 1;
ov_step(x: bool) -> bool = !x;

@cost(O(n))
rec_ret_self_bad(n: int[0..]) -> int = {
  return rec_ret_self_bad(n - 1);
};

@cost(O(n))
rec_if_cond_self(n: int[0..]) -> int = {
  if rec_if_cond_self(n - 1) == 0 {
    return 0;
  };
  1
};

@cost(O(n))
rec_match_scrut_self(n: int[0..]) -> int = {
  match rec_match_scrut_self(n - 1) {
    0 -> { return 0; },
    _ -> 1,
  };
  1
};

@cost(O(n))
rec_early_if_ok(n: int[0..]) -> int = {
  if n <= 0 {
    return 0;
  };
  rec_early_if_ok(n - 1)
};

@cost(O(n))
rec_early_match_ok(n: int[0..]) -> int = {
  match n {
    0 -> { return 0; },
    _ -> 0,
  };
  rec_early_match_ok(n - 1)
};

@cost(O(n))
mut_a(n: int[0..]) -> int = if n <= 0 { 0 } else { mut_b(n - 1) };

@cost(O(n))
mut_b(n: int[0..]) -> int = if n <= 0 { 1 } else { mut_a(n - 1) };

@cost(O(n))
rich_ast_callees(xs: [int], mp: Map(int, int), n: int[0..=10]) -> int = {
  @pure
  helper_local(v: int) -> int = v + 1;
  r = { a: ov_step(x: n), b: n.ov_step() };
  r2 = r with { a = helper_local(n) };
  _wf = n with myFacet(ov_step(n));
  _wo = n without myFacet(ov_step(n));
  _pb = (n > 0) &&& (n < 10);
  _an = @note (n + 1);
  _rm = mp as k -> v into k -> v >< (+);
  _tp = (n, ov_step(n));
  _lp = loop { break; };
  _st = { 1, 2 };
  _mp = { 1 -> 2 };
  _s = "n=${n}";
  _rg = 0 ..< n;
  _ys = for x in xs where x > 0 { x + 1 };
  m = match n {
    k where k > 0 -> k,
    _ -> 0,
  };
  if xs::nonEmpty && (n is int) && ov_step(false) { r2.a + m } else { r2.b }
};
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, _typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let rep = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );
    assert!(rep.get_fn("rich_ast_callees").is_some());
    for bad_fn in [
        "rec_ret_self_bad",
        "rec_if_cond_self",
        "rec_match_scrut_self",
    ] {
        assert!(
            rep.refusals
                .iter()
                .any(|r| format!("{r:?}").contains(bad_fn)),
            "expected cost refusal for `{bad_fn}`, got: {:?}",
            rep.refusals
        );
    }
}
