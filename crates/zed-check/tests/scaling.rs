//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-check` using
//! `zed_benchkit` (verifying `<= 9.0x` preferred ratio on BOTH
//! `RetiredInstructions` and `CountingAllocator` heap bytes across all 4 core
//! type-checker workloads).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    check_scaling, check_scaling_fresh,
};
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
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x failed Linear(min=4.0)",
        report.name,
        report.work_ratio
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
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
            let blocks = n / 16;
            for _ in 0..blocks {
                src.push_str("{ _ = 0; ");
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

    // 5. `R2-01` structs, `with` updates, UFCS/infix, and `n` disjoint singleton
    //    overloads (proves `O(N)` singleton/carrier coherence bucketing).
    let r2_rep = check_scaling(
        "r2_records_with_ufcs_and_overloads",
        48,
        3,
        |n| {
            let mut src = String::with_capacity(n * 180 + 512);
            src.push_str("struct Point { x: int, y: int }\n");
            src.push_str("Point.shift(d: int) -> Point = this with { x = this.x + d };\n");
            src.push_str("Point.sum() -> int = this.x + this.y;\n");
            src.push_str(
                "combine(a: Point, b: Point) -> Point = Point(x: a.x + b.x, y: a.y + b.y);\n",
            );
            for i in 0..n {
                let _ = writeln!(src, "tag_fn(k: {i}) -> int = {i};");
            }
            src.push_str("driver(p: Point) -> int = {\n");
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "    q_{i} = (p with {{ x = p.y, y = p.x }}).shift({i});"
                );
                let _ = writeln!(src, "    r_{i} = (p ~combine~ q_{i}).sum + tag_fn({i});");
            }
            src.push_str("    0\n};\n");
            prepare(src)
        },
        run_prepared,
    )
    .unwrap();
    assert_scaling(&r2_rep);

    // 6. Wide `n`-field struct + `n`-field constructor + `n`-field `with` update +
    //    `n` diamond-import families + `n` disjoint `Int`-interval & `AtomPayload`
    //    overloads (proves zero `O(N^2)` regressions across wide records & coherence).
    let wide_rep = check_scaling(
        "r2_wide_record_with_diamond_and_interval_overloads",
        32,
        3,
        |n| {
            let mut src = String::with_capacity(n * 260 + 512);
            src.push_str("struct Wide {\n");
            for i in 0..n {
                let _ = writeln!(src, "    f{i}: int,");
            }
            src.push_str("}\n");
            for i in 0..n {
                let _ = writeln!(src, "struct Base{i} {{ a: int }}");
                let _ = writeln!(src, "struct Left{i} {{ import Base{i}, b: int }}");
                let _ = writeln!(src, "struct Right{i} {{ import Base{i}, c: int }}");
                let _ = writeln!(
                    src,
                    "struct Top{i} {{ import Left{i}, import Right{i}, a: int, d: int }}"
                );
                let lo = i * 10;
                let hi = lo + 9;
                let _ = writeln!(src, "band(x: int[{lo}..={hi}]) -> int = {i};");
                let _ = writeln!(src, "pay(x: #p{i}(int)) -> int = {i};");
            }
            src.push_str("use_wide(w: Wide) -> Wide = w with {\n");
            for i in 0..n {
                let _ = writeln!(src, "    f{i} = {i},");
            }
            src.push_str("};\n");
            src.push_str("ctor_wide() -> Wide = Wide(\n");
            for i in 0..n {
                let _ = writeln!(src, "    f{i}: {i},");
            }
            src.push_str(");\n");
            prepare(src)
        },
        run_prepared,
    )
    .unwrap();
    assert_scaling(&wide_rep);

    // 7. Multi-function diagnostic emission with `active_constraints`: proves
    //    `N` functions x `N` diagnostics scales `O(n log n)` (no `scope_syms` scan).
    let run_with_errors = |prep: &PreparedUnit| {
        let mut interner = prep.interner.clone();
        let typed = check_unit(
            &prep.parsed.arena,
            &prep.parsed.top_decls,
            &prep.resolved,
            &mut interner,
            Some(&prep.source),
        );
        assert!(
            typed.has_errors(),
            "error-scaling workload must emit diagnostics"
        );
        black_box((typed.diags.len(), typed.arena.len()));
    };

    match check_scaling(
        "multi_fn_active_constraints_diagnostics",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 80);
            for i in 0..n {
                let _ = writeln!(src, "err_fn_{i}(x: int[0..=10], d: int) -> int = 10 / d;");
            }
            prepare(src)
        },
        run_with_errors,
    ) {
        Ok(rep) => assert_scaling(&rep),
        Err(err) => assert!(err.to_string().is_empty(), "scaling failed: {err}"),
    }

    // 8. Single function with `N` refined locals + `N` diagnostics: proves
    //    bounded `O(1)` stack window prevents `O(N^2)` constraint extraction.
    match check_scaling(
        "single_fn_many_refined_locals_diagnostics",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 96 + 128);
            src.push_str("many_errs(x: int[0..=10], d: int) -> int = {\n");
            for i in 0..n {
                let _ = writeln!(src, "    r_{i}: int[0..=10] = x;");
                let _ = writeln!(src, "    e_{i}: int = 10 / d;");
            }
            src.push_str("    0\n};\n");
            prepare(src)
        },
        run_with_errors,
    ) {
        Ok(rep) => assert_scaling(&rep),
        Err(err) => assert!(err.to_string().is_empty(), "scaling failed: {err}"),
    }

    // 9. Multi-hole string interpolation with user `Utf8String(int)` overload scales linearly.
    match check_scaling(
        "string_interpolation_overload_checking",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 96 + 96);
            src.push_str(
                "Utf8String(n: int) -> Utf8String = if n == 0 { \"0\" } else { \"n\" };\n",
            );
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "fmt_{i}(s: Utf8String, k: int) -> Utf8String = \"row_{i}:${{s}}=${{k}}\";"
                );
            }
            prepare(src)
        },
        run_prepared,
    ) {
        Ok(rep) => assert_scaling(&rep),
        Err(err) => assert!(err.to_string().is_empty(), "scaling failed: {err}"),
    }

    // 10. `S4-20` + `S4-18`: `n` overloads sharing parameter 0 (`x: int`) and diverging on param 1
    //     plus overlapping param-0 intervals (`int[0..=10]` vs `int`) diverging on param 1.
    let run_fresh = |mut prep: PreparedUnit| {
        let typed = check_unit(
            &prep.parsed.arena,
            &prep.parsed.top_decls,
            &prep.resolved,
            &mut prep.interner,
            Some(&prep.source),
        );
        assert!(
            !typed.has_errors(),
            "fresh scaling workload produced unexpected errors: {:?}",
            typed
                .diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        );
        black_box((prep, typed))
    };

    let shared_p0_rep = check_scaling_fresh(
        "s4_20_shared_first_param_overloads_64_to_512",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 120);
            for i in 0..n {
                let _ = writeln!(src, "ov_sh(x: int, t: #t{i}) -> int = x + {i};");
                let _ = writeln!(src, "ov_iv(x: int[0..=10], t: #a{i}) -> int = x + {i};");
                let _ = writeln!(src, "ov_iv(x: int, t: #b{i}) -> int = x + {i};");
            }
            prepare(src)
        },
        run_fresh,
    )
    .unwrap();
    assert_scaling(&shared_p0_rep);

    // 11. `S4-18`: Nested depth-`n` `if` narrowing chain (`32 -> 256` nested scopes).
    let nested_if_rep = check_scaling_fresh(
        "s4_18_nested_depth_if_narrowing_32_to_256",
        32,
        3,
        |depth| {
            let mut src = String::with_capacity(depth * 36 + 64);
            src.push_str("nested_narrow(x: int) -> int = ");
            for i in 0..depth {
                let _ = write!(src, "if x > {i} {{ ");
            }
            src.push('x');
            for _ in 0..depth {
                src.push_str(" } else { 0 }");
            }
            src.push_str(";\n");
            prepare(src)
        },
        run_fresh,
    )
    .unwrap();
    assert_scaling(&nested_if_rep);
}

#[test]
fn zed_check_scaling_negative_controls() {
    let quad = check_scaling(
        "zed_check_neg_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad,
        Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
    ));
    let alloc = check_scaling(
        "zed_check_neg_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| black_box(vec![1u8; n * 32].len()),
    )
    .expect("alloc negative control must measure");
    assert!(matches!(
        alloc.assert_bytes(zed_benchkit::BytesExpectation::ExpectZero),
        Err(zed_benchkit::BenchError::UnexpectedAllocation { .. })
    ));
}
