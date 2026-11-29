//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-check` using
//! `zed_benchkit` (verifying `<= 9.0x` preferred ratio on BOTH
//! `RetiredInstructions` and `CountingAllocator` heap bytes across all 4 core
//! type-checker workloads).

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_check::check_unit;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct PreparedUnit {
    source: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare(source: String) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &source, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    // Pre-intern standard failure tags so `check_unit` scaling reflects pure checking.
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    PreparedUnit {
        source,
        parsed,
        resolved,
        interner,
    }
}

fn run_prepared(prep: &PreparedUnit) {
    let mut interner = prep.interner.clone();
    let typed = check_unit(
        &prep.parsed.arena,
        &prep.parsed.top_decls,
        &prep.resolved,
        &mut interner,
        Some(&prep.source),
    );
    assert!(
        !typed.has_errors(),
        "scaling workload produced unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    black_box((typed.expr_types.len(), typed.arena.len()));
}

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.bytes_ratio.is_some(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn zed_check_o_n_log_n_scaling_suite() {
    // 1. Large R1 module with `n` independent typed functions (range arithmetic + narrowing + else).
    let module_rep = check_scaling(
        "large_r1_module_checking",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 120);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "fn_{i}(x: int[0..=100], y: int) -> int = if y != 0 {{ (x + 1) / y }} else {{ x / (y + 1) else #divByZero -> 0 }};"
                );
            }
            prepare(src)
        },
        run_prepared,
    )
    .unwrap();
    assert_scaling(&module_rep);

    // 2. Deep expression & nested-block chain (`base_n = 256` -> `2048`-deep
    //    left-leaning binary AST tree inside nested blocks — proves iterative
    //    stack safety in `zed-check` AND strict O(n) dual-trail `TrialTx` exit).
    let deep_rep = check_scaling(
        "deep_expr_and_block_chains",
        256,
        3,
        |n| {
            let mut src = String::with_capacity(n * 16 + 128);
            src.push_str("deep(x: int[0..=10]) -> int = ");
            let blocks = (n / 16).min(64);
            for _ in 0..blocks {
                src.push_str("{ ");
            }
            src.push('x');
            for _ in 0..n {
                src.push_str(" + 1");
            }
            for _ in 0..blocks {
                src.push_str(" }");
            }
            src.push(';');
            prepare(src)
        },
        run_prepared,
    )
    .unwrap();
    assert_scaling(&deep_rep);

    // 3. Narrow-and-branch chain (`n` sequential `if` narrowings in one function —
    //    proves `O(branch_edits)` rollback with zero `O(N^2)` state cloning).
    let branch_rep = check_scaling(
        "narrow_and_branch_chains",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 80);
            src.push_str("branches(x: int, y: int) -> int = {\n");
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "    v_{i} = if y != 0 {{ (x + {i}) / y }} else {{ 0 }};"
                );
            }
            src.push_str("    0\n};\n");
            prepare(src)
        },
        run_prepared,
    )
    .unwrap();
    assert_scaling(&branch_rep);

    // 4. Overload & UFCS call resolution batch backed by `TrialTx`.
    let overload_rep = check_scaling(
        "overload_call_resolution_batch",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 64 + 256);
            src.push_str("ov(x: int[0..=10]) -> int = x;\n");
            src.push_str("ov(x: int) -> int = x + 1;\n");
            src.push_str("ov(x: bool) -> int = 0;\n");
            src.push_str("ov(x: Utf8String) -> int = len(x);\n");
            src.push_str("batch(a: int, b: bool) -> int = {\n");
            for i in 0..n {
                let call = match i % 4 {
                    0 => "ov(5)",
                    1 => "ov(a)",
                    2 => "ov(b)",
                    _ => "ov(\"ok\")",
                };
                let _ = writeln!(src, "    r_{i} = {call};");
            }
            src.push_str("    0\n};\n");
            prepare(src)
        },
        run_prepared,
    )
    .unwrap();
    assert_scaling(&overload_rep);
}
