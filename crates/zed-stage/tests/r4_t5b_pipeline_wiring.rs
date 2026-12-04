#![forbid(unsafe_code)]
//! `#1077` regression tests for end-to-end `compile_unit_interleaved` and
//! `zed_check::check_unit` wiring of `@total`, `@preallocated`, `@fuel(n)`,
//! `@measure`, top-level `IndexedDef`, and fail-closed `zed-verify`
//! `RecEffectsTable` publication (`R4-R1-T5b`).

use std::error::Error;

use zed_check::{
    E_GEN_FORWARD_READ, E_PREALLOCATED_UNBOUNDED, E_TOTAL_UNPROVED_TERMINATION, check_unit,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_stage::{PublishedEndingVerdict, StageLimits, compile_unit_interleaved};
use zed_syntax::parse_module;
use zed_verify::Grade;

type TestRes = Result<(), Box<dyn Error>>;

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing sym `{name}`"))?;
    resolved
        .defs
        .iter_enumerated()
        .find_map(|(id, info)| (info.name == sym).then_some(id))
        .ok_or_else(|| format!("missing def `{name}`"))
}

fn check_source_via_check_unit(source: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(1), source, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(source),
    )
}

#[test]
fn compile_unit_interleaved_and_check_unit_reject_diverging_total() -> TestRes {
    let src = "@total inf(x: int) -> int = inf(x);\nmain() -> int = 0;\n";

    let typed = check_source_via_check_unit(src);
    assert!(
        typed.has_errors(),
        "check_unit must reject diverging @total"
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TOTAL_UNPROVED_TERMINATION),
        "expected {E_TOTAL_UNPROVED_TERMINATION}, got {:?}",
        typed.diags
    );

    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(2), src, &mut interner, StageLimits::default())?;
    assert!(
        staged.typed.has_errors(),
        "compile_unit_interleaved must reject diverging @total"
    );
    let total_err_count = staged
        .typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_TOTAL_UNPROVED_TERMINATION)
        .count();
    assert_eq!(
        total_err_count, 1,
        "expected exactly 1 {E_TOTAL_UNPROVED_TERMINATION} (no duplicate), got {:?}",
        staged.typed.diags
    );
    assert!(staged.elaborated.is_none());
    assert!(staged.residual.is_none());
    let d_inf = find_def(&staged.resolved, &interner, "inf")?;
    assert!(!staged.rec_effects.is_verified_always_ends(d_inf));
    Ok(())
}

#[test]
fn compile_unit_interleaved_and_check_unit_reject_allocating_preallocated() -> TestRes {
    let cases = [
        (
            "bad_tuple",
            "@total @preallocated bad_tuple(x: int) -> (int, int) = (x, x);\n",
        ),
        (
            "bad_lambda",
            "@total @preallocated bad_lambda(x: int) = (y: int) -> x + y;\n",
        ),
        (
            "bad_string",
            "@total @preallocated bad_string(x: int) -> Utf8String = \"hi\";\n",
        ),
        (
            "bad_push",
            "@total @preallocated bad_push(xs: [int], v: int) = xs.push(v);\n",
        ),
        (
            "bad_rec_alloc",
            "@total @preallocated bad_rec_alloc(n: int[0..]) -> [int] = if n == 0 { [] } else { bad_rec_alloc(n - 1).push(n) };\n",
        ),
        (
            "bad_for",
            "@total @preallocated bad_for(n: int[0..]) = for i in 0..<n { i * 2 };\n",
        ),
        (
            "bad_cb",
            "@fuel(16) @preallocated bad_cb(f: (int) -> int, x: int) -> int = f(x);\n",
        ),
    ];

    for (name, src) in cases {
        let mut interner = Interner::new();
        let staged =
            compile_unit_interleaved(FileId(3), src, &mut interner, StageLimits::default())?;
        assert!(
            staged.typed.has_errors(),
            "compile_unit_interleaved must reject allocating @preallocated `{name}`"
        );
        assert!(
            staged
                .typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_PREALLOCATED_UNBOUNDED),
            "`{name}` expected {E_PREALLOCATED_UNBOUNDED}, got {:?}",
            staged.typed.diags
        );
        assert!(staged.elaborated.is_none());
        let d = find_def(&staged.resolved, &interner, name)?;
        assert_eq!(staged.rec_effects.verified_static_bytes(d), None);
    }

    // Recursive heap-allocating @preallocated is also rejected directly in check_unit.
    let rec_typed = check_source_via_check_unit(cases[4].1);
    assert!(
        rec_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_PREALLOCATED_UNBOUNDED),
        "check_unit must emit {E_PREALLOCATED_UNBOUNDED}, got {:?}",
        rec_typed.diags
    );
    Ok(())
}

#[test]
fn compile_unit_interleaved_enforces_independent_verify_rejection_on_fuel_escalation() -> TestRes {
    let src = r#"
@total @fuel(64) collatz(n: int) -> int | #fuelExhausted =
    if n <= 1 { 0 } else if n mod 2 == 0 { collatz(n div 2) } else { collatz(3 * n + 1) };

@total caller_of_fueled(n: int) -> int | #fuelExhausted = collatz(n);

@preallocated prealloc_caller_of_fueled(n: int) -> int | #fuelExhausted = collatz(n);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(4), src, &mut interner, StageLimits::default())?;
    assert!(
        staged.typed.has_errors(),
        "caller of @fuel(n) claiming @total/@preallocated must be rejected fail-closed by zed-verify"
    );
    let total_err_count = staged
        .typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_TOTAL_UNPROVED_TERMINATION)
        .count();
    assert_eq!(
        total_err_count, 1,
        "expected exactly 1 {E_TOTAL_UNPROVED_TERMINATION} (no duplicate), got {:?}",
        staged.typed.diags
    );
    assert!(
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_PREALLOCATED_UNBOUNDED),
        "expected {E_PREALLOCATED_UNBOUNDED}, got {:?}",
        staged.typed.diags
    );
    assert!(staged.elaborated.is_none());
    let d_collatz = find_def(&staged.resolved, &interner, "collatz")?;
    let d_caller = find_def(&staged.resolved, &interner, "caller_of_fueled")?;
    let d_prealloc = find_def(&staged.resolved, &interner, "prealloc_caller_of_fueled")?;
    assert!(matches!(
        staged.rec_effects.get(d_collatz).map(|e| &e.ending),
        Some(PublishedEndingVerdict::FuelBounded { fuel: 64, .. })
    ));
    assert!(!staged.rec_effects.is_verified_always_ends(d_caller));
    assert_eq!(staged.rec_effects.verified_static_bytes(d_prealloc), None);
    Ok(())
}

#[test]
fn compile_unit_interleaved_fails_closed_when_total_lacks_verifiable_cert() -> TestRes {
    let src = r#"
@total @measure(n) log_m(n: int) -> int =
    if n <= 1 { 0 } else { 1 + log_m(n div 2) };

main() -> int = log_m(8);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(8), src, &mut interner, StageLimits::default())?;
    assert!(
        staged.typed.has_errors(),
        "compile_unit_interleaved must fail closed when @total has no synthesized zed-verify cert"
    );
    assert!(
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TOTAL_UNPROVED_TERMINATION),
        "expected {E_TOTAL_UNPROVED_TERMINATION}, got {:?}",
        staged.typed.diags
    );
    assert!(staged.elaborated.is_none());
    assert!(staged.residual.is_none());
    let d_log_m = find_def(&staged.resolved, &interner, "log_m")?;
    assert!(!staged.rec_effects.is_verified_always_ends(d_log_m));
    assert!(matches!(
        staged.rec_effects.get(d_log_m).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            verify_error: None,
            ..
        })
    ));
    Ok(())
}

#[test]
fn compile_unit_interleaved_publishes_verified_rec_effects_and_keeps_valid_code_passing() -> TestRes
{
    let src = r#"
@total @preallocated tail_sum(n: int[0..], acc: int) -> int =
    if n == 0 { acc } else { tail_sum(n - 1, acc + n) };

@total @measure(hi - lo) span_len(lo: int, hi: int) -> int =
    if lo >= hi { 0 } else { 1 + span_len(lo + 1, hi) };

unannotated_rec(n: int) -> int = if n <= 0 { 0 } else { unannotated_rec(n - 1) };

main() -> int = tail_sum(5, 0) + span_len(1, 4) + unannotated_rec(3);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(5), src, &mut interner, StageLimits::default())?;
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(
        staged.resolved.errors.is_empty(),
        "{:?}",
        staged.resolved.errors
    );
    assert!(
        !staged.typed.has_errors(),
        "valid @total/@preallocated/unannotated functions must pass: {:?}",
        staged.typed.diags
    );
    assert!(staged.elaborated.is_some());
    assert!(staged.residual.is_some());
    assert!(staged.metrics.max_check_executions <= 1);

    let d_tail = find_def(&staged.resolved, &interner, "tail_sum")?;
    let e_tail = staged.rec_effects.get(d_tail).ok_or("tail_sum effect")?;
    assert!(staged.rec_effects.is_verified_always_ends(d_tail));
    assert!(e_tail.cert_digest.is_some());
    assert_eq!(
        e_tail.verified_report.as_ref().map(|r| r.grade),
        Some(Grade::Proved)
    );
    assert!(staged.rec_effects.verified_static_bytes(d_tail).is_some());

    let d_span = find_def(&staged.resolved, &interner, "span_len")?;
    assert!(staged.rec_effects.is_verified_always_ends(d_span));
    assert!(
        staged
            .rec_effects
            .get(d_span)
            .and_then(|e| e.cert_digest)
            .is_some()
    );
    Ok(())
}

#[test]
fn compile_unit_interleaved_checks_top_level_indexed_defs() -> TestRes {
    let ok_src = "fib[i in 0..<4] = fib[i - 1] + fib[i - 2] with fib[-1] = 1, fib[-2] = 0;\n";
    let mut int_ok = Interner::new();
    let ok_staged =
        compile_unit_interleaved(FileId(6), ok_src, &mut int_ok, StageLimits::default())?;
    assert!(
        !ok_staged.typed.has_errors(),
        "valid top-level IndexedDef must pass: {:?}",
        ok_staged.typed.diags
    );

    let bad_src = "bad[i in 0..<4] = bad[i + 1] with bad[-1] = 0;\n";
    let mut int_bad = Interner::new();
    let bad_staged =
        compile_unit_interleaved(FileId(7), bad_src, &mut int_bad, StageLimits::default())?;
    assert!(
        bad_staged
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_FORWARD_READ),
        "compile_unit_interleaved must check top-level IndexedDef causality, got {:?}",
        bad_staged.typed.diags
    );
    Ok(())
}
