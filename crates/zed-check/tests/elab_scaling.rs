//! 1x-vs-8x scaling tests for full `check -> elaborate_checked` (ZIR lowering,
//! structural validation, Perceus RC planning + verification, and kernel oracle
//! bridge) on large R1 modules and closure-heavy programs.

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_check::{check_unit, elaborate_unit_checked, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct Prepared {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare(src: &str) -> Prepared {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    Prepared {
        parsed,
        resolved,
        interner,
    }
}

fn run_check_and_elab(prep: &Prepared) {
    let mut interner = prep.interner.clone();
    let typed = check_unit(
        &prep.parsed.arena,
        &prep.parsed.top_decls,
        &prep.resolved,
        &mut interner,
        None,
    );
    assert!(
        !typed.has_errors(),
        "scaling workload produced check errors"
    );
    let elab = elaborate_unit_checked(
        &prep.parsed.arena,
        &prep.parsed.top_decls,
        &prep.resolved,
        &typed,
        &interner,
    );
    assert!(elab.is_ok(), "elaboration failed: {:?}", elab.err());
    if let Ok(unit) = elab {
        black_box((unit.module.nodes.len(), unit.kernel.arena.len()));
    }
}

fn assert_scaling(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_bytes(zed_benchkit::BytesExpectation::MustAllocate)
            .is_ok()
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

fn build_large_r1_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 190);
    for i in 0..n {
        let _ = writeln!(
            src,
            "fn_{i}(x: int, y: int) -> int = {{\n    local a = (x + {i}) * 2;\n    local b = if a > y && y >= 0 {{ (a div (y + 1)) else #divByZero -> 0 }} else {{ y - a }};\n    local p, q = (b, a + 1);\n    p + q\n}};"
        );
    }
    src
}

fn build_closure_heavy_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 240);
    for i in 0..n {
        let _ = writeln!(
            src,
            "cl_{i}(a: Utf8String, b: Utf8String, c: Utf8String, k: int) -> Utf8String = {{\n    _ = len(b) + len(c);\n    local f = (x: Utf8String) -> a ++ x;\n    local g = (m: int) -> (t: Utf8String) -> if m > 0 {{ f(t) }} else {{ t }};\n    g(k)(\"v{i}\")\n}};"
        );
    }
    src
}

fn build_r2_records_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 220 + 256);
    src.push_str("struct Point { x: int = 0, y: int = 1 }\n");
    src.push_str("Point.sum() -> int = this.x + this.y;\n");
    src.push_str("add_p(a: Point, b: Point) -> Point = Point(x: a.x + b.x, y: a.y + b.y);\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "rec_fn_{i}(a: int, b: int) -> int = {{\n    local p = Point(x: a + {i}, y: b);\n    local q = p with {{ x = p.y, y = p.x }};\n    (p ~add_p~ q).sum\n}};"
        );
    }
    src
}

fn build_r3_collections_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 300);
    for i in 0..n {
        let _ = writeln!(
            src,
            "coll_fn_{i}(x: int) -> int = {{\n    local m = Map((1, x), (2, {i})).set(3, x + 1);\n    local s = Set(1, 2).union(Set(2, 3));\n    local b = Bytes(1, 2) ++ Bytes(3, 4);\n    local r = (0..=10).slice(1, 5);\n    local v = [10, 20, 30];\n    local hit = m[1] else #notFound -> 0;\n    local in_s = if 2 in s {{ 1 }} else {{ 0 }};\n    v[0] + hit + in_s + b.len + r.len\n}};"
        );
    }
    src
}

#[test]
fn elab_scaling_suite() -> Result<(), Box<dyn Error>> {
    let r1 = check_scaling(
        "elab_large_r1_module",
        40,
        3,
        |n| prepare(&build_large_r1_source(n)),
        run_check_and_elab,
    )?;
    assert_scaling(&r1);

    let r2 = check_scaling(
        "elab_closure_heavy_module",
        32,
        3,
        |n| prepare(&build_closure_heavy_source(n)),
        run_check_and_elab,
    )?;
    assert_scaling(&r2);

    let r3 = check_scaling(
        "elab_r2_records_and_with_module",
        32,
        3,
        |n| prepare(&build_r2_records_source(n)),
        run_check_and_elab,
    )?;
    assert_scaling(&r3);

    let r4 = check_scaling(
        "elab_r3_collections_module",
        24,
        3,
        |n| prepare(&build_r3_collections_source(n)),
        run_check_and_elab,
    )?;
    assert_scaling(&r4);
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    let neg_quad = zed_benchkit::check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(zed_benchkit::black_box(i ^ j));
                }
            }
            zed_benchkit::black_box(acc)
        },
    );
    assert!(
        matches!(
            neg_quad,
            Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
        ),
        "expected quadratic negative control to fail WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = zed_benchkit::check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            zed_benchkit::black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(zed_benchkit::BytesExpectation::ExpectZero),
            Err(zed_benchkit::BenchError::UnexpectedAllocation { .. })
        ),
        "expected allocating closure to fail ExpectZero"
    );
    Ok(())
}
