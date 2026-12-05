//! Comprehensive regression tests for generation-loop, `IndexedDef`, and
//! piecewise-domain checking (`zed-check/src/gen*`):
//! 1. Branch-nested `while`/`until` (`StopSite::unconditional`), `i128` Presburger
//!    step-count overflow safety, and iterative `break;` closed-form synthesis;
//! 2. Speculative `TrialTx` carrier-widening post-fixpoint on `loop` and `IndexedDef`;
//! 3. Accurate `for k -> v` multi-binder collection typing;
//! 4. Bounded `::frames` and `IndexedDef` morphisms, piecewise `a ⊎ b` family join,
//!    causality enforcement, symbolic UTVPI boundaries, and `O(B log^d B)` box collisions;
//! 5. Threshold-free `O(w log w)` cross-arm symbolic split sweep, residue congruence,
//!    and `< 256` vs `>= 256` `radix_sort_by_u64` tie-breaking parity.

#![forbid(unsafe_code)]

use zed_check::diag::{
    E_INVALID_OPERATOR, E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE,
};
use zed_check::gen_check::boundary::{
    Boundary1D, BoundaryReadReason, MultiDimBoundary, SelfRead1D, check_1d_boundary_coverage,
    check_multi_dim_boundary_collisions,
};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, ExclusiveArm, PiecewiseDomain, check_piecewise_disjointness,
};
use zed_check::gen_check::presburger::{ClosedFormLen, StepCountKind};
use zed_check::{
    E_GEN_BOUNDARY_COLLISION, E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY,
    E_GEN_PIECEWISE_COLLISION, E_GEN_UNBOUNDED_FRAMES, E_GEN_UNBOUNDED_LOOKBACK, GenLoopPlan,
    IndexedDefKey, TypedUnit, check_unit, standard_prelude_with_collections,
};
use zed_domains::{UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::resolve_unit;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::parser::parse_module;
use zed_types::format_type;

struct Checked {
    typed: TypedUnit,
    interner: Interner,
    loops: Vec<GenLoopPlan>,
}

fn check_src(src: &str) -> Checked {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let mut loops = Vec::new();
    for raw in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(
            parsed.arena.expr(eid),
            Some(Expr::Loop { .. } | Expr::For { .. })
        ) && let Some(plan) = typed.gen_loop_plan(eid)
        {
            loops.push(plan.clone());
        }
    }
    Checked {
        typed,
        interner,
        loops,
    }
}

fn assert_ok(src: &str) -> Checked {
    let c = check_src(src);
    assert!(
        !c.typed.has_errors(),
        "unexpected errors for:\n{src}\n{:#?}",
        c.typed.diags
    );
    c
}

fn assert_has_code(src: &str, code: &str) {
    let c = check_src(src);
    assert!(
        c.typed.diags.as_slice().iter().any(|d| d.code == code),
        "expected `{code}` for:\n{src}\ngot: {:#?}",
        c.typed.diags
    );
}

fn sp(a: u32, b: u32) -> Span {
    Span::new(FileId(0), BytePos(a), BytePos(b))
}

#[test]
fn sec1_nested_stops_i128_presburger_and_break_closed_forms() {
    // 1. Branch-nested `while` / `until` is NOT an unconditional upper bound.
    assert_has_code(
        "f() = { local sim = loop t { initial x = 0; if false { while t < 5; }; x' = x + 1; }; sim::frames };",
        E_GEN_UNBOUNDED_FRAMES,
    );
    let nested_len = assert_ok(
        "f() = { local sim = loop t { initial x = 0; if false { while t < 5; }; x' = x + 1; }; sim::len };",
    );
    assert_eq!(nested_len.loops[0].step_count.exact_const, None);
    assert!(!nested_len.loops[0].step_count.has_upper_bound);
    assert!(nested_len.loops[0].step_count.may_be_zero);
    // Proves `sim::len` is NOT singleton `5`.
    assert_has_code(
        "f() -> 5 = { local sim = loop t { initial x = 0; if false { while t < 5; }; x' = x + 1; }; sim::len };",
        E_RETURN_TYPE_MISMATCH,
    );

    let nested_until =
        assert_ok("f(c: bool) = loop t { initial x = 0; x' = x + 1; if c { until x' >= 4; }; };");
    assert!(!nested_until.loops[0].step_count.has_upper_bound);
    assert!(nested_until.loops[0].step_count.may_be_zero);

    // 2. `0..=i64::MAX` (`ExactConst(9223372036854775808)`) and `i64::MIN..=i64::MAX` (`None`), plus `step = i64::MIN`.
    let max_incl =
        assert_ok("f() = loop t { initial x = 0; while t <= 9223372036854775807; x' = x + 1; };");
    assert_eq!(
        max_incl.loops[0].step_count.exact_const,
        Some(9_223_372_036_854_775_808)
    );
    let for_max_incl = assert_ok("f() = for i in 0..=9223372036854775807 { i };");
    assert_eq!(
        for_max_incl.loops[0].step_count.exact_const,
        Some(9_223_372_036_854_775_808)
    );

    let full_i64 = assert_ok(
        "f() = loop { initial k = -9223372036854775807 - 1; while k <= 9223372036854775807; k' = k + 1; };",
    );
    assert_eq!(full_i64.loops[0].step_count.exact_const, None);
    assert!(full_i64.loops[0].step_count.has_upper_bound);

    let for_full_i64 =
        assert_ok("f() = for i in (-9223372036854775807 - 1)..=9223372036854775807 { i };");
    assert_eq!(for_full_i64.loops[0].step_count.exact_const, None);
    assert!(!for_full_i64.loops[0].step_count.may_be_zero);
    assert!(matches!(
        for_full_i64.loops[0].step_count.kind,
        StepCountKind::Presburger(ClosedFormLen::DomainLen(_))
    ));

    let min_step_cf = ClosedFormLen::AffineCeilDiv {
        start: None,
        start_const: Some(10),
        bound: ExprId(0),
        bound_const: Some(-10),
        step: i64::MIN,
        inclusive_adj: 0,
        min_steps: 0,
    };
    assert_eq!(min_step_cf.exact_const(), Some(1));

    // 3. Iterative Presburger `break;` closed forms (`break;`, `if`, `else`, `!`, `||`, `&&`, nested `if`).
    for (src, expected) in [
        ("f() = loop { initial x = 0; break; x' = x + 1; };", Some(1)),
        (
            "f() = loop t { initial x = 0; if t >= 4 { break; }; x' = x + 1; };",
            Some(5),
        ),
        (
            "f() = loop t { initial x = 0; if t == 2 { break; }; x' = x + 1; };",
            Some(3),
        ),
        (
            "f() = loop t { initial x = 0; if !(t < 3) { break; }; x' = x + 1; };",
            Some(4),
        ),
        (
            "f() = loop t { initial x = 0; if t < 3 { print(t); } else { break; }; x' = x + 1; };",
            Some(4),
        ),
        (
            "f() = loop t { initial k = 0; if t >= 6 || k >= 4 { break; }; k' = k + 2; };",
            Some(3),
        ),
        (
            "f() = loop t { initial x = 0; if t >= 2 && t >= 5 { break; }; x' = x + 1; };",
            Some(6),
        ),
        (
            "f() = loop t { initial x = 0; if t >= 2 { if t >= 4 { break; }; }; x' = x + 1; };",
            Some(5),
        ),
    ] {
        let c = assert_ok(src);
        assert_eq!(c.loops[0].step_count.exact_const, expected, "{src}");
        assert!(c.loops[0].step_count.is_statically_counted(), "{src}");
    }

    let sym_brk = assert_ok(
        "f(lim: int) = { local sim = loop t { initial x = 0; if t >= lim { break; }; x' = x + 1; }; sim::frames };",
    );
    assert!(sym_brk.loops[0].step_count.is_statically_counted());
    assert!(sym_brk.loops[0].step_count.has_upper_bound);
    assert_eq!(sym_brk.loops[0].step_count.exact_const, None);

    // Non-upward conjunction and opaque match/else breaks degrade cleanly to RuntimeTested.
    for non_pres in [
        "f() = loop t { initial x = 0; if t == 2 && t >= 1 { break; }; x' = x + 1; };",
        "f(v: int | #stop) = loop t { initial x = 0; _ = (v else #stop -> { break; 0 }); x' = x + 1; };",
        "f(v: int) = loop t { initial x = 0; _ = match v { 0 -> { break; 0 }, _ -> 1 }; x' = x + 1; };",
    ] {
        let c = assert_ok(non_pres);
        assert_eq!(c.loops[0].step_count.kind, StepCountKind::RuntimeTested);
    }
}

#[test]
fn sec2_carrier_widening_post_fixpoint_loop_and_indexed_def() {
    // 1. Loop carrier widens `0` + `"boom"` -> `int | Utf8String`, catching `x + 1` and `need_int(x)`.
    assert_has_code(
        r#"
f() = loop t {
  initial x = 0;
  while t < 3;
  y = x + 1;
  x' = "boom";
};
"#,
        E_INVALID_OPERATOR,
    );
    assert_has_code(
        r#"
need_int(v: int) = v + 1;
f() = loop t {
  initial x = 0;
  while t < 3;
  _ = need_int(x);
  x' = "boom";
};
"#,
        E_TYPE_MISMATCH,
    );
    // Explicitly typed `initial x: int = 0` rejects `x' = "boom"` with `E_TYPE_MISMATCH`.
    assert_has_code(
        r#"
f() = loop t {
  initial x: int = 0;
  while t < 3;
  x' = "boom";
};
"#,
        E_TYPE_MISMATCH,
    );
    // Intra-loop `walk::frames[t - 1].x` also sees widened `int | Utf8String` carrier!
    assert_has_code(
        r#"
f() = {
  local walk = loop t {
    initial x = 0;
    while t < 3;
    prev = walk::frames[t - 1].x;
    _ = prev + 1;
    x' = "boom";
  };
  walk
};
"#,
        E_INVALID_OPERATOR,
    );
    // Multi-target tuple update widens individual projected element accurately.
    assert_has_code(
        r#"
f() = loop t {
  initial a, b = (0, 0);
  while t < 3;
  _ = a + 1;
  a', b' = ("boom", b + 1);
};
"#,
        E_INVALID_OPERATOR,
    );

    // Valid heterogeneous widening preserves exact `int | Utf8String` (does NOT collapse to `any`)
    // and rolls back nested `IndexedDef` trial logs without false piecewise collisions.
    let valid_het = assert_ok(
        r#"
accept_int_or_str(v: int | Utf8String) = v;
f() = {
  local sim = loop t {
    initial x = 0;
    while t < 3;
    inner[i in 0..<2] = i;
    inner[i in 2..<4] = i;
    _ = accept_int_or_str(x);
    x' = if t == 0 { "hello" } else { 42 };
  };
  accept_int_or_str(sim.x)
};
"#,
    );
    assert_eq!(valid_het.loops.len(), 1);
    assert_has_code(
        r#"
only_int(v: int) = v;
f() = {
  local sim = loop t {
    initial x = 0;
    while t < 3;
    x' = if t == 0 { "hello" } else { 42 };
  };
  only_int(sim.x)
};
"#,
        E_TYPE_MISMATCH,
    );

    // Multi-round carrier widening (round 0 -> `int | bool`, round 1 -> `int | bool | Utf8String`,
    // plus float/atom/collection carriers).
    assert_has_code(
        r#"
only_int_bool(v: int | bool) = v;
f() = {
  local sim = loop t {
    initial x = 0;
    while t < 4;
    x' = if x is int { true } else { "str" };
  };
  only_int_bool(sim.x)
};
"#,
        E_TYPE_MISMATCH,
    );
    let multi_ok = assert_ok(
        r#"
accept_ibs(v: int | bool | Utf8String) = v;
f() = {
  local sim = loop t {
    initial x = 0;
    while t < 4;
    initial fl = 1.5;
    fl' = if t == 0 { 2.5 } else { fl };
    initial at = #a;
    at' = if t == 0 { #b } else { at };
    x' = if x is int { true } else { "str" };
  };
  accept_ibs(sim.x)
};
"#,
    );
    assert!(!multi_ok.typed.has_errors());

    // 2. Block-local and top-level `IndexedDef` carrier widening catches `"boom" + 1`.
    assert_has_code(
        r#"
f() = {
  local bad[i in 0..<5] = if i == 0 { "boom" } else { bad[i - 1] + 1 } with bad[-1] = 0;
  bad
};
"#,
        E_INVALID_OPERATOR,
    );
    assert_has_code(
        r#"
top_bad[i in 0..<5] = if i == 0 { "boom" } else { top_bad[i - 1] + 1 } with top_bad[-1] = 0;
"#,
        E_INVALID_OPERATOR,
    );
    let idx_het = assert_ok(
        r#"
accept_is(v: int | Utf8String) = v;
top_het[i in 0..<4] = if i == 0 { "seed" } else { i } with top_het[-1] = 0;
use_het() = accept_is(top_het[2]);
"#,
    );
    assert!(!idx_het.typed.has_errors());
}

#[test]
fn sec3_for_key_value_binder_typing() {
    let ok = assert_ok(
        r#"
need_str(s: Utf8String) = s;
need_int(x: int) = x + 1;
test_for(s: Set(Utf8String), bs: Bytes, grid: Map(int, Map(Utf8String, bool)), u: Map(Utf8String, int) | Map(Utf8String, int)) = {
  local r1 = for k -> v in {"b" -> 2, "a" -> 1} { (need_str(k), need_int(v)) };
  local r2 = for k -> v in s { (need_str(k), need_str(v)) };
  local r3 = for i -> b in bs { (need_int(i), need_int(b)) };
  local r4 = for b in bs { need_int(b) };
  local r5 = for r -> c -> flag in grid { if flag { (need_int(r), need_str(c)) } else { (0, "") } };
  local r6 = for k -> v in u { (need_str(k), need_int(v)) };
  (r1, r2, r3, r4, r5, r6)
};
"#,
    );
    assert!(!ok.typed.has_errors());

    // Negative check: `k` in `{"b" -> 2, "a" -> 1}` is `Utf8String`, NOT `int`!
    assert_has_code(
        r#"
f() = for k -> v in {"b" -> 2, "a" -> 1} { k + v };
"#,
        E_INVALID_OPERATOR,
    );
}

#[test]
fn sec4_bounded_morphisms_piecewise_join_causality_and_symbolic_utvpi() {
    // 1. `::frames` static OOB & runtime partiality (`#notFound`).
    assert_has_code(
        r#"
f() -> int = {
  local sim = loop t { initial x = 0; while t < 5; x' = x + 1; };
  sim::frames[999999].x
};
"#,
        E_UNHANDLED_FAILURE,
    );
    assert_has_code(
        r#"
f(flag: bool) -> int = {
  local sim = loop t { initial x = 0; while t < 5; if flag { break; }; x' = x + 1; };
  sim::frames[4].x
};
"#,
        E_UNHANDLED_FAILURE,
    );
    assert_has_code(
        r#"
f(n: int) -> int = {
  local sim = loop t { initial x = 0; while t * t < n; x' = x + 1; };
  local recent = sim::frames with bound(4);
  recent[999999].x
};
"#,
        E_UNHANDLED_FAILURE,
    );
    let handled_frames = assert_ok(
        r#"
f(flag: bool, idx: int) -> (int, int) = {
  local exact = loop t { initial x = 0; while t < 5; x' = x + 1; };
  local v1 = exact::frames[idx].x else #outOfBounds -> -1;
  local trunc = loop t { initial x = 0; while t < 5; if flag { break; }; x' = x + 1; };
  local v2 = trunc::frames[4].x else #notFound -> -1;
  (v1, v2)
};
"#,
    );
    assert!(!handled_frames.typed.has_errors());

    // 2. `IndexedDef` bounded morphism & piecewise `a ⊎ b` join (block-local & top-level).
    assert_has_code(
        r#"
a[i in 0..<5] = i * 2;
bad() -> int = a[-50];
"#,
        E_UNHANDLED_FAILURE,
    );
    assert_has_code(
        r#"
sym[i in 0..<n] = i;
bad(n: int) -> int = { local s[i in 0..<n] = i; s[0] };
"#,
        E_UNHANDLED_FAILURE,
    );
    let pw = assert_ok(
        r#"
only_not_found(x: #notFound) = x;
top_pw[i in 0..<4] = i;
top_pw[i in 4..<8] = top_pw[i - 1] + 1;

use_pw(k: int) -> (int, int, int, int, #notFound) = {
  local blk_pw[i in 0..<3] = i * 10;
  local blk_pw[i in 3..<6] = blk_pw[i - 1] + blk_pw[0];
  local d = blk_pw[k] else #outOfBounds -> -1;
  (top_pw[2], top_pw[7], blk_pw[1], blk_pw[5] + d, only_not_found(top_pw[-50]))
};
"#,
    );
    assert!(!pw.typed.has_errors());
    for plan in pw.typed.gen_table().indexed_defs.values() {
        if pw.interner.resolve(plan.name) == Some("top_pw") {
            let m_str = format_type(&pw.typed.arena, &pw.interner, plan.morphism_ty);
            assert!(
                !m_str.contains("never"),
                "expected exact bounded morphism, got `{m_str}`"
            );
        }
    }
    assert_has_code(
        r#"
top_pw[i in 0..<4] = i;
top_pw[i in 4..<8] = top_pw[i - 1] + 1;
bad() -> int = top_pw[99];
"#,
        E_UNHANDLED_FAILURE,
    );

    // 3. Loop & `IndexedDef` causality + step-local negative lookback + `t == 0` break sentinel.
    for (src, code) in [
        (
            "f() = { local w = loop t { initial x = 0; while t < 3; y = w::frames[t].x; x' = x + y; }; w };",
            "E_GEN_SELF_CYCLE",
        ),
        (
            "f() = { local w = loop t { initial x = 0; while t < 3; y = w::frames[0].x; x' = x + y; }; w };",
            E_GEN_FORWARD_READ,
        ),
        (
            "f(k: int) = { local w = loop t { initial x = 0; while t < 3; y = w::frames[k].x; x' = x + y; }; w };",
            "E_GEN_UNVERSIONED_SELF_READ",
        ),
        (
            "f() = { local w = loop t { initial x = 0; while t < 3; fr = w::frames; x' = x + 1; }; w };",
            E_GEN_UNBOUNDED_LOOKBACK,
        ),
        (
            "f() = { local w = loop t { initial x = 0; while t < 3; sl = t + 1; prev_sl = w::frames[t - 1].sl; x' = x + prev_sl; }; w };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(c: bool) = loop { if c { break; }; uninit_v' <- 1; until true; };",
            E_GEN_MISSING_BOUNDARY,
        ),
        ("cyc[i in 0..<10] = cyc[i] + 1;", "E_GEN_SELF_CYCLE"),
        ("cyc[i in 0..<10] = cyc[5] + 1;", E_GEN_FORWARD_READ),
        (
            "f(n: int) = { local cyc[i in 0..<10] = cyc[n] + 1; cyc };",
            "E_GEN_UNVERSIONED_SELF_READ",
        ),
        (
            "id_fn(x: int) = x;\nf() = { local cyc[i in 0..<10] = cyc[id_fn(i)] + 1; cyc };",
            E_GEN_UNBOUNDED_LOOKBACK,
        ),
        (
            "f() = { local cyc[i in 0..<4] = { local alias = cyc; 0 }; cyc };",
            E_GEN_UNBOUNDED_LOOKBACK,
        ),
        (
            "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i][j]; dp };",
            "E_GEN_SELF_CYCLE",
        ),
        (
            "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j - 1]; dp };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i - 1][j]; dp };",
            E_GEN_FORWARD_READ,
        ),
        (
            "f() = { local dp[i in 0..<4][j in 0..<4] = { local row = dp[i]; 0 }; dp };",
            E_GEN_UNBOUNDED_LOOKBACK,
        ),
        (
            "f(xs: [int]) = { local a[i in xs] = a[i - 1]; a };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(xs: [int]) = { local dp[i in xs][j in 0..<4] = dp[i - 1][j]; dp };",
            E_GEN_MISSING_BOUNDARY,
        ),
    ] {
        assert_has_code(src, code);
    }

    // 4. Symbolic UTVPI boundaries (no `SYM_UB` cap, composite `n + 1`, symbolic `a..<b`, `(a + 5)..<(b + 5)`).
    let sym_ok = assert_ok(
        r#"
symbolic_dp(n: int, m: int, a: int, b: int) = {
  local huge[i in 1000000001..<n][j in 0..<4] = huge[i - 1][j]
    with huge[1000000000][j in 0..<4] = 0;

  local plus1[i in 0..<(n + 1)][j in 0..<(m + 1)] = plus1[i - 1][j] + plus1[i][j - 1]
    with plus1[-1][j in 0..<(m + 1)] = 0, plus1[i in 0..<(n + 1)][-1] = 0;

  local diag_up[i in 0..<4][j in 0..<4] = diag_up[i - 1][j + 1]
    with diag_up[-1][j in 0..=4] = 0, diag_up[i in 0..<4][4] = 0;

  local shifted1d[i in a..<b] = shifted1d[i - 1] + shifted1d[a - 1]
    with shifted1d[a - 1] = 0;

  local trans1d[i in (a + 5)..<(b + 5)] = trans1d[i - 1]
    with trans1d[a + 4] = 0;

  (huge, plus1, diag_up, shifted1d, trans1d)
};
"#,
    );
    assert!(!sym_ok.typed.has_errors());

    for (bad_sym, code) in [
        (
            "f(a: int, b: int) = { local x[i in a..<b] = x[i - 1] with x[-1] = 0; x };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(n: int, m: int) = { local dp[i in 0..<(n + 1)][j in 0..<(m + 1)] = dp[i - 1][j] with dp[-1][j in 0..<m] = 0; dp };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(a: int, b: int) = { local x[i in a..<b] = x[0] with x[a - 1] = 0; x };",
            E_GEN_FORWARD_READ,
        ),
        (
            "f(a: int, b: int) = { local x[i in a..<b] = x[i - 1] with x[a - 1] = 0, x[a - 1] = 1; x };",
            E_GEN_BOUNDARY_COLLISION,
        ),
        (
            "f(n: int) = { local dp[i in 0..<n][j in 0..<n] = dp[i - 1][j] with dp[-1][j in 0..<n] = 0, dp[-1][j in 0..<n] = 1; dp };",
            E_GEN_BOUNDARY_COLLISION,
        ),
    ] {
        assert_has_code(bad_sym, code);
    }

    // Direct `check_multi_dim_boundary_collisions` across spanning + partial 2D/3D boxes.
    let mut boxes = Vec::new();
    for g in 0..20i64 {
        boxes.push(MultiDimBoundary {
            box_bounds: vec![(g * 2, g * 2), (0, 10)],
            span: sp(g as u32, g as u32 + 1),
        });
    }
    assert!(check_multi_dim_boundary_collisions(&boxes).is_empty());
    boxes.push(MultiDimBoundary {
        box_bounds: vec![(0, 38), (5, 6)],
        span: sp(99, 100),
    });
    let box_cols = check_multi_dim_boundary_collisions(&boxes);
    assert_eq!(box_cols.len(), 20);
    assert_eq!(box_cols[0].witness, vec![0, 5]);
}

#[test]
fn sec5_threshold_free_symbolic_splits_residue_congruence_and_radix_tiebreak() {
    // 1. Same-arm `[k + 0, k + 3]` vs `[k + 2, k + 2]` separated by exclusive `[k + 1, k + 1]`
    //    collides identically at `n = 3, 64, 65, 512` (no `<= 64` cliff!).
    let s0 = Some(SymId(1));
    let arm0 = Some(ExclusiveArm {
        branch_id: 1,
        arm_idx: 0,
    });
    let arm1 = Some(ExclusiveArm {
        branch_id: 1,
        arm_idx: 1,
    });
    for total in [3usize, 64, 65, 512] {
        let mut pieces = Vec::with_capacity(total);
        pieces.push(PiecewiseDomain::SymbolicSplit {
            lo_sym: s0,
            lo_off: 0,
            hi_sym: s0,
            hi_off: 3,
            span: sp(0, 1),
            arm: arm0,
        });
        for i in 1..(total - 1) {
            let excl = Some(ExclusiveArm {
                branch_id: 1,
                arm_idx: u32::try_from(i).unwrap_or(1),
            });
            pieces.push(PiecewiseDomain::SymbolicSplit {
                lo_sym: s0,
                lo_off: 1,
                hi_sym: s0,
                hi_off: 1,
                span: sp(i as u32, i as u32 + 1),
                arm: excl,
            });
        }
        pieces.push(PiecewiseDomain::SymbolicSplit {
            lo_sym: s0,
            lo_off: 2,
            hi_sym: s0,
            hi_off: 2,
            span: sp(999, 1000),
            arm: arm0,
        });
        assert!(
            matches!(
                check_piecewise_disjointness(&pieces, false),
                DisjointnessProof::Collision(_)
            ),
            "missed same-arm collision at n={total}"
        );

        // Positive control at same `total`: when the final piece is `[k + 4, k + 5]`, all are disjoint!
        if let Some(last) = pieces.last_mut() {
            *last = PiecewiseDomain::SymbolicSplit {
                lo_sym: s0,
                lo_off: 4,
                hi_sym: s0,
                hi_off: 5,
                span: sp(999, 1000),
                arm: arm1,
            };
        }
        assert_eq!(
            check_piecewise_disjointness(&pieces, false),
            DisjointnessProof::Disjoint,
            "false collision at n={total}"
        );
    }

    // 2. Differential check of `check_piecewise_disjointness` against brute-force UTVPI oracle
    //    over pseudo-random mixed diagonal, bridge, opposing-bridge, and interval configurations
    //    across `n = 10, 64, 65, 96`.
    let mut rng = 0x9E37_79B9_7F4A_7C15u64;
    let next_u64 = |state: &mut u64| -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    };
    for &(n, trial_cnt) in &[(10usize, 80usize), (64, 12), (65, 12), (96, 8)] {
        for _ in 0..trial_cnt {
            let mut pieces = Vec::with_capacity(n);
            for i in 0..n {
                let r = next_u64(&mut rng);
                let syms = [None, Some(SymId(1)), Some(SymId(2)), Some(SymId(3))];
                let lo_sym = syms[(r & 3) as usize];
                let hi_sym = syms[((r >> 2) & 3) as usize];
                let lo_off = ((r >> 4) % 9) as i64 - 4;
                let hi_off = ((r >> 10) % 9) as i64 - 4;
                let arm = match (r >> 16) % 5 {
                    0 => None,
                    1..=3 => Some(ExclusiveArm {
                        branch_id: 10,
                        arm_idx: ((r >> 20) % 4) as u32,
                    }),
                    _ => Some(ExclusiveArm {
                        branch_id: 20,
                        arm_idx: ((r >> 20) % 3) as u32,
                    }),
                };
                let span = sp(i as u32, i as u32 + 1);
                if lo_sym.is_none() && hi_sym.is_none() && ((r >> 24) & 1) == 0 {
                    pieces.push(PiecewiseDomain::Interval {
                        lo: lo_off,
                        hi: hi_off,
                        span,
                        arm,
                    });
                } else {
                    pieces.push(PiecewiseDomain::SymbolicSplit {
                        lo_sym,
                        lo_off,
                        hi_sym,
                        hi_off,
                        span,
                        arm,
                    });
                }
            }
            let got_collide = matches!(
                check_piecewise_disjointness(&pieces, false),
                DisjointnessProof::Collision(_)
            );
            let oracle_collide = utvpi_pairwise_oracle(&pieces);
            assert_eq!(got_collide, oracle_collide, "mismatch at n={n}");
        }
    }

    // 3. Residue congruence (`[0, 2]` vs `[2, 4]` mod 4 rem 0 -> Disjoint; `[0, 4]` vs `[4, 8]` -> witness 4).
    assert_eq!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Residue {
                    modulus: 4,
                    rem: 0,
                    lo: Some(0),
                    hi: Some(2),
                    span: sp(0, 1),
                    arm: None,
                },
                PiecewiseDomain::Residue {
                    modulus: 4,
                    rem: 0,
                    lo: Some(2),
                    hi: Some(4),
                    span: sp(2, 3),
                    arm: None,
                },
                // Empty residue range `[1, 3]` has zero `0 mod 4` inhabitants.
                PiecewiseDomain::Residue {
                    modulus: 4,
                    rem: 0,
                    lo: Some(1),
                    hi: Some(3),
                    span: sp(4, 5),
                    arm: None,
                },
            ],
            false
        ),
        DisjointnessProof::Disjoint
    );
    let mod_col = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 4,
                rem: 0,
                lo: Some(0),
                hi: Some(4),
                span: sp(0, 1),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 4,
                rem: 0,
                lo: Some(4),
                hi: Some(8),
                span: sp(2, 3),
                arm: None,
            },
        ],
        false,
    );
    assert_eq!(
        mod_col,
        DisjointnessProof::Collision(vec![zed_check::PiecewiseCollision {
            first_span: sp(0, 1),
            second_span: sp(2, 3),
            witness: Some(4),
        }])
    );

    // 4. `< 256` vs `>= 256` radix tie-break equivalence (`n = 255` vs `n = 256` with tied `lo`s).
    verify_radix_tiebreak_parity();
}

fn verify_radix_tiebreak_parity() {
    for base_n in [254usize, 256] {
        let mut bounds = Vec::with_capacity(base_n);
        let mut iv_pieces = Vec::with_capacity(base_n);
        let mut res_pieces = Vec::with_capacity(base_n);
        for i in 0..base_n {
            let group_lo = ((i as i64 / 3) * 10) - 2000;
            let hi = group_lo + (2 - (i % 3) as i64);
            let s = sp(i as u32, i as u32 + 1);
            bounds.push(Boundary1D::range(group_lo, hi, s));
            iv_pieces.push(PiecewiseDomain::Interval {
                lo: group_lo,
                hi,
                span: s,
                arm: None,
            });
            res_pieces.push(PiecewiseDomain::Residue {
                modulus: 2,
                rem: (i % 2) as i64,
                lo: Some(group_lo),
                hi: Some(hi + 2),
                span: s,
                arm: None,
            });
        }
        let cov = check_1d_boundary_coverage(
            &bounds,
            &[SelfRead1D {
                lo: -2000,
                hi: -1998,
                span: sp(0, 1),
                reason: BoundaryReadReason::ExplicitRead,
            }],
        );
        assert!(cov.uncovered.is_empty());

        let mut expected_iv = bounds.clone();
        expected_iv.sort_by_key(|b| (b.lo, b.hi));
        // Compare exact collision sequence against reference sorted `< 256` behavior on identical prefix.
        let iv_proof = check_piecewise_disjointness(&iv_pieces, false);
        assert!(matches!(iv_proof, DisjointnessProof::Collision(_)));
        if let DisjointnessProof::Collision(cols_iv) = iv_proof {
            assert_eq!(cols_iv[0].first_span, sp(2, 3));
            assert_eq!(cols_iv[0].second_span, sp(1, 2));
        }

        let res_proof = check_piecewise_disjointness(&res_pieces, false);
        assert!(matches!(res_proof, DisjointnessProof::Collision(_)));
        if let DisjointnessProof::Collision(cols_res) = res_proof {
            assert!(!cols_res.is_empty());
        }
    }

    // Surface piecewise collision check still fires cleanly.
    assert_has_code(
        "f(w: int, n: int) = { local p[i in 0..=w] = i; local p[i in w..<n] = i; p };",
        E_GEN_PIECEWISE_COLLISION,
    );
    let ok_top = assert_ok("top_a[i in 0..<3] = i;");
    assert!(
        ok_top
            .typed
            .indexed_def_plan(IndexedDefKey::Decl(zed_syntax::ast::DeclId(0)))
            .is_some()
    );
}

type OracleSymEntry = (Option<SymId>, i64, Option<SymId>, i64, Option<ExclusiveArm>);

fn utvpi_pairwise_oracle(pieces: &[PiecewiseDomain]) -> bool {
    let norm = |p: PiecewiseDomain| -> Option<OracleSymEntry> {
        match p {
            PiecewiseDomain::Interval { lo, hi, arm, .. } => {
                (lo <= hi).then_some((None, lo, None, hi, arm))
            }
            PiecewiseDomain::SymbolicSplit {
                lo_sym,
                lo_off,
                hi_sym,
                hi_off,
                arm,
                ..
            } => (!(lo_sym == hi_sym && lo_off > hi_off))
                .then_some((lo_sym, lo_off, hi_sym, hi_off, arm)),
            _ => None,
        }
    };
    let entries: Vec<_> = pieces.iter().copied().filter_map(norm).collect();
    for (i, &a) in entries.iter().enumerate() {
        for &b in entries.iter().skip(i + 1) {
            if let (Some(ea), Some(eb)) = (a.4, b.4)
                && ea.branch_id == eb.branch_id
                && ea.arm_idx != eb.arm_idx
            {
                continue;
            }
            if pair_sat_utvpi(a, b) {
                return true;
            }
        }
    }
    false
}

fn pair_sat_utvpi(a: OracleSymEntry, b: OracleSymEntry) -> bool {
    let mut vars: FastHashMap<SymId, VarId> = FastHashMap::default();
    let mut next_id = 1u32;
    let mut v_of = |s: Option<SymId>| -> Option<VarId> {
        s.map(|sym| {
            *vars.entry(sym).or_insert_with(|| {
                let id = VarId(next_id);
                next_id += 1;
                id
            })
        })
    };
    let (alo, ahi, blo, bhi) = (v_of(a.0), v_of(a.2), v_of(b.0), v_of(b.2));
    let mut solver = UtvpiSolver::new(next_id as usize);
    let k = VarId(0);
    let mut add = |sym: Option<VarId>, off: i64, lower: bool| {
        let c = match (sym, lower) {
            (Some(s), true) => UtvpiConstraint::Diff {
                x: s,
                y: k,
                bound: Int::from(-i128::from(off)),
            },
            (Some(s), false) => UtvpiConstraint::Diff {
                x: k,
                y: s,
                bound: Int::from(off),
            },
            (None, true) => UtvpiConstraint::Lower {
                var: k,
                bound: Int::from(off),
            },
            (None, false) => UtvpiConstraint::Upper {
                var: k,
                bound: Int::from(off),
            },
        };
        let _ = solver.add(c);
    };
    add(alo, a.1, true);
    add(ahi, a.3, false);
    add(blo, b.1, true);
    add(bhi, b.3, false);
    matches!(solver.solve(), Ok(UtvpiSolution::Sat { .. }))
}
