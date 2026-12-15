#![forbid(unsafe_code)]
//! Soundness and branch-coverage regressions for:
//! 1. Loop-variant termination analysis rejecting step-locals, `step_var`,
//!    shadowed locals, and non-integer carriers (`f64`, `f32`, `rat`) in stop
//!    bounds and `@measure(...)` while certifying genuine outer invariants.
//! 2. `Expr::Remap` traversal across external-effect inference, demand-cone
//!    evaluation, idempotency analysis, `@memoized` purity, and `@erased`
//!    runtime-read / purity / block-origin enforcement.

use std::error::Error;

use zed_check::effects::E_MEMOIZED_IMPURE;
use zed_check::erased::{E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, check_unit_erased};
use zed_check::{
    CheckConfig, E_TOTAL_UNPROVED_TERMINATION, EndingVerdict, TypedUnit, check_module_source,
    check_module_source_with_config,
};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn check_calculus(src: &str) -> (Interner, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (interner, resolved, typed)
}

fn check_default(src: &str) -> (Interner, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (interner, resolved, typed)
}

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("symbol `{name}` not interned"))?;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.name == sym {
            return Ok(def_id);
        }
    }
    Err(format!("def `{name}` not found"))
}

fn count_code(typed: &TypedUnit, code: &str) -> usize {
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == code)
        .count()
}

#[test]
fn loop_variant_rejects_linear_and_nonlinear_step_locals_and_step_var() -> TestRes {
    let bad_cases = [
        // 1. `while` with linear growing step-local `m = x + 1` (diverges forever).
        r#"
@total
diverge_while_linear() -> int = loop {
    initial x = 0;
    local m = x + 1;
    while x < m;
    x' = x + 1;
}.x;
"#,
        // 2. `while` with nonlinear step-local `m = x * x + 1` (diverges forever).
        r#"
@total
diverge_while_nonlinear() -> int = loop {
    initial x = 0;
    local m = x * x + 1;
    while x < m;
    x' = x + 1;
}.x;
"#,
        // 3. `until` with linear step-local `m = x + 2` defined before `until`.
        r#"
@total
diverge_until_linear() -> int = loop {
    initial x = 0;
    local m = x + 2;
    x' = x + 1;
    until x >= m;
}.x;
"#,
        // 4. `until` preceding a step-local binding `m = 2 * x + 10` shadowing outer `m`.
        r#"
@total
diverge_until_post_local(m: int) -> int = loop {
    initial x = 0;
    x' = x + 1;
    until x >= m;
    local m = 2 * x + 10;
    local _ = m;
}.x;
"#,
        // 5. `until` with nonlinear step-local `m = bitXor(x, 7) + x + 2`.
        r#"
@total
diverge_until_nonlinear() -> int = loop {
    initial x = 0;
    local m = bitXor(x, 7) + x + 2;
    x' = x + 1;
    until x >= m;
}.x;
"#,
        // 6. Loop `step_var` (`t`) used as moving upper bound `while x < t + 1`.
        r#"
@total
diverge_step_var() -> int = loop t {
    initial x = 0;
    while x < t + 1;
    x' = x + 1;
}.x;
"#,
        // 7. Inner block shadowing outer invariant `n` with `local n = x + 1`.
        r#"
@total
diverge_shadowed_outer(n: int) -> int = loop {
    initial x = 0;
    while x < n;
    local pad = {
        local n = x + 1;
        n
    };
    x' = pad;
}.x;
"#,
        // 8. Explicit `@measure(m - x)` referencing step-local `m`.
        r#"
@total
diverge_measure_step_local() -> int = @measure(m - x) loop {
    initial x = 0;
    local m = x + 1;
    while x < m;
    x' = x + 1;
}.x;
"#,
    ];

    for src in bad_cases {
        let (_interner, _resolved, typed) = check_calculus(src);
        assert!(
            count_code(&typed, E_TOTAL_UNPROVED_TERMINATION) >= 1,
            "expected E_TOTAL_UNPROVED_TERMINATION for:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
    }
    Ok(())
}

#[test]
fn loop_variant_rejects_float_and_rational_counters_and_accepts_outer_invariants() -> TestRes {
    // Float loop counter (`x + 1.0 == x` at `2^53`) MUST NOT certify as integer descent.
    let bad_float = r#"
@total
float_absorb() -> f64 = loop {
    initial x: f64 = 9007199254740992.0;
    while x < 9007199254740994.0;
    x' = x + 1.0;
}.x;
"#;
    let (_, _, typed_f) = check_calculus(bad_float);
    assert_eq!(count_code(&typed_f, E_TOTAL_UNPROVED_TERMINATION), 1);

    // Rational loop counter (`x + 1/2` or `x < 10r`) MUST NOT certify via integer gap `b - a >= 1`.
    let bad_rat = r#"
@total
rat_loop(step: rat) -> rat = loop {
    initial x: rat = 0r;
    while x < 10r;
    x' = x + 1r;
}.x;
"#;
    let (_, _, typed_r) = check_calculus(bad_rat);
    assert_eq!(count_code(&typed_r, E_TOTAL_UNPROVED_TERMINATION), 1);

    // Float loop counter inside a top-level `IndexedDef` (unchecked during `descent`)
    // MUST still fail closed via syntactic literal rejection.
    let bad_top_idx_float = r#"
@total
bad_top_idx[i in 0..<4] = loop {
    initial x: f64 = 1.0;
    while x < ({ 10.0 });
    x' = x - (-1.0);
};
"#;
    let (_, _, typed_idx_f) = check_calculus(bad_top_idx_float);
    assert_eq!(count_code(&typed_idx_f, E_TOTAL_UNPROVED_TERMINATION), 1);

    // Genuine outer invariant `n` + step-local `next_x` used inside `x' = next_x` MUST still pass!
    let good_src = r#"
@total
good_outer_bound(n: int) -> int = loop {
    initial x = 0;
    while x < n;
    local next_x = x + 1;
    x' = next_x;
}.x;

@total
good_until_bound(n: int) -> int = loop {
    initial x = 0;
    while x < n;
    x' = x + 1;
    until x >= n;
}.x;
"#;
    let (interner, resolved, typed_ok) = check_calculus(good_src);
    assert_eq!(
        typed_ok.diags.error_count(),
        0,
        "unexpected errors on valid outer-invariant loops: {:?}",
        typed_ok.diags.as_slice()
    );
    for fn_name in ["good_outer_bound", "good_until_bound"] {
        let def = find_def(&resolved, &interner, fn_name)?;
        let entry = typed_ok
            .termination_verdict(def)
            .ok_or("missing termination entry")?;
        assert!(matches!(entry.ending, EndingVerdict::AlwaysEnds(_)));
    }
    Ok(())
}

#[test]
fn bound_locals_collector_covers_nested_binders_patterns_for_remap_and_decls() -> TestRes {
    // Exercises every binder form in `bound_locals.rs`: local fn/method, annotated decl,
    // `IndexedDef` with `IndexKey::Bound` and `with` boundary, `For` with `guard`, `Remap`
    // with `reducer`, nested `Loop` with `step_var`, `Else` arm pattern, and `Match` with
    // `Tuple`, `Or`, `List` (empty & non-empty rest), `Record`, `Ctor`, `Atom`, and `Is`.
    let src = r#"
struct PairBox { a: int, b: int }

@total
rich_loop_binders(limit: int, xs: [int], mp: Map(int, int), pb: PairBox) -> int = loop outer_step {
    initial acc = 0;
    while acc < limit;
    @inline
    local helper_fn(v: int) -> int = v + 1;
    local arr[idx in 1..<2] = idx + 1 with arr[0] = 1;
    local comp = for y in xs where y > 0 { y + 1 };
    local rem = (mp as rk -> rv into rk -> (rv + 1));
    local sub = loop inner_step {
        initial s = 0;
        while s < 1;
        local _ = inner_step;
        s' = s + 1;
    }.s;
    local pat_v = match (pb, xs, #tag(1, 2)) {
        (PairBox(a:, b: bv), [], #tag(p0, p1)) -> a + bv + p0 + p1,
        ({ a: ra, b: _ }, [h, ..tl], _) -> ra + h + tl.len(),
        (_, [..all_rest], _) -> all_rest.len(),
        _ -> 0,
    };
    local is_v = match acc {
        (0 | 1) -> 1,
        (n is int) -> n,
    };
    local fallible: int | #oops = acc;
    local recov = fallible else #oops -> 0;
    local sum_a = helper_fn(arr[0]) + comp.len() + rem.len();
    local _ = sum_a + sub + pat_v + is_v + recov + outer_step;
    acc' = acc + 1;
}.acc;
"#;
    let (interner, resolved, typed) = check_calculus(src);
    assert_eq!(
        typed.diags.error_count(),
        0,
        "unexpected errors: {:?}",
        typed.diags.as_slice()
    );
    let def = find_def(&resolved, &interner, "rich_loop_binders")?;
    assert!(matches!(
        typed.termination_verdict(def).map(|e| &e.ending),
        Some(EndingVerdict::AlwaysEnds(_))
    ));
    Ok(())
}

#[test]
fn expr_remap_propagates_effects_idempotency_memoized_and_erased_checks() -> TestRes {
    // 1. Effects, idempotency, and `@memoized` impurity inside `Expr::Remap`.
    let eff_src = r#"
@idempotent
@foreign(writesExternal: true, idempotentWrite: true)
kv_put: (int, int) -> int;

@idempotent
@foreign(writesExternal: true, idempotentWrite: true)
fetch_map: (int) -> Map(int, int);

@foreign(writesExternal: true)
log_append: (int) -> int;

remap_idemp_src(k0: int) -> Map(int, int) =
    fetch_map(k0) as k -> v into k -> (v + 1);

remap_loop_write(m: Map(int, int)) -> Map(int, int) =
    m as k -> v into k -> kv_put(k, v);

remap_non_idemp(m: Map(int, int)) -> Map(int, int) =
    m as k -> v into k -> log_append(v);

@memoized
bad_memo_remap(m: Map(int, int)) -> Map(int, int) =
    m as k -> v into k -> log_append(v);
"#;
    let (interner, resolved, typed) = check_default(eff_src);
    assert!(
        count_code(&typed, E_MEMOIZED_IMPURE) >= 1,
        "expected E_MEMOIZED_IMPURE when Expr::Remap performs external write: {:?}",
        typed.diags.as_slice()
    );
    let idemp_src_def = find_def(&resolved, &interner, "remap_idemp_src")?;
    let loop_write_def = find_def(&resolved, &interner, "remap_loop_write")?;
    let non_idemp_def = find_def(&resolved, &interner, "remap_non_idemp")?;
    assert!(typed.def_writes_external(idemp_src_def));
    assert!(typed.def_idempotent_write(idemp_src_def));
    assert!(typed.def_writes_external(loop_write_def));
    assert!(!typed.def_idempotent_write(loop_write_def));
    assert!(typed.def_writes_external(non_idemp_def));
    assert!(!typed.def_idempotent_write(non_idemp_def));

    // 2. `@erased` runtime field read and `@erased` impurity inside `Expr::Remap`.
    let erased_bad_src = r#"
@erased(ghost)
struct Item {
    ghost: int = 0,
    live: int = 0,
}

leak_via_remap_val(m: Map(int, Item)) -> Map(int, int) =
    m as k -> v into k -> v.ghost;

leak_via_remap_src(it: Item, m: Map(int, int)) -> Map(int, int) =
    m as k -> v into (k + it.ghost) -> v;

@erased
impure_erased_remap(m: Map(int, int)) -> Map(int, int) =
    m as k -> v into k -> {
        print("side effect");
        v
    };
"#;
    let mut er_interner = Interner::new();
    let parsed_bad = parse_module(FileId(0), erased_bad_src, &mut er_interner);
    assert!(parsed_bad.errors.is_empty(), "{:?}", parsed_bad.errors);
    let rep_bad = check_unit_erased(&parsed_bad.arena, &parsed_bad.top_decls, &er_interner);
    let er_codes: Vec<&str> = rep_bad
        .diagnostics()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        er_codes.contains(&E_ERASED_RUNTIME_READ),
        "expected E_ERASED_RUNTIME_READ on remap reading erased field, got {er_codes:?}"
    );
    assert!(
        er_codes.contains(&E_ERASED_IMPURE_EXPR),
        "expected E_ERASED_IMPURE_EXPR on impure @erased remap, got {er_codes:?}"
    );

    // 3. `@erased` spec context (`@ensure` / `@erased` pure fn) reading `v.ghost`
    // via `Expr::Remap` is allowed.
    let erased_ok_src = r#"
@erased(ghost)
struct Item {
    ghost: int = 0,
    live: int = 0,
}

@erased
spec_remap_ok(m: Map(int, Item)) -> Map(int, int) =
    m as k -> v into k -> v.ghost;

runtime_remap_ok(m: Map(int, Item)) -> Map(int, int) =
    m as k -> v into k -> v.live;
"#;
    let mut ok_interner = Interner::new();
    let parsed_ok = parse_module(FileId(0), erased_ok_src, &mut ok_interner);
    assert!(parsed_ok.errors.is_empty(), "{:?}", parsed_ok.errors);
    let rep_ok = check_unit_erased(&parsed_ok.arena, &parsed_ok.top_decls, &ok_interner);
    assert!(
        rep_ok.is_ok(),
        "unexpected @erased refusals on valid spec/live remaps: {:?}",
        rep_ok.refusals
    );
    Ok(())
}
