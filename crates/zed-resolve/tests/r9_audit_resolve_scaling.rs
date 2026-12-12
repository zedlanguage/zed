//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`) and
//! negative controls proving `zed-resolve` audit complexity fixes scale:
//! 1. `resolve_unit` + `ScopeGraph` build on `n` same-name overloads in one scope
//!    (`O(n log n)` vs old `O(n^2)` in `build_csr_and_binding_maps`).
//! 2. `ScopeGraphView::lookup_in_scope` `O(1)` zero-allocation fast path (`<= 1.5x`, `ExpectZero`).
//! 3. Negative controls: `WorkLimitExceeded` (`O(n^2)`) & `UnexpectedAllocation` (`ExpectZero`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_intern::StringInterner;
use zed_resolve::{Namespace, PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r9_audit_resolve_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn gen_overload_heavy_unit(n: usize) -> String {
    let mut s = String::with_capacity(n * 48 + 64);
    for i in 0..n {
        let _ = writeln!(s, "struct T{i} {{ v: int }}");
        let _ = writeln!(s, "ov(x: T{i}) -> int = x.v;");
    }
    s
}

#[test]
fn zed_resolve_audit_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Resolving + building ScopeGraph with N same-name overloads in one scope (was O(N^2), now O(N log N)).
    let r_ov = check_scaling_allocating(
        "scope_graph_n_overloads",
        128,
        3,
        |n| {
            let src = gen_overload_heavy_unit(n);
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
            (parsed, interner, prelude)
        },
        |(parsed, interner, prelude)| {
            let resolved = resolve_unit(
                black_box(&parsed.arena),
                black_box(&parsed.top_decls),
                black_box(interner),
                black_box(prelude),
            );
            let _ = black_box(resolved.scope_graph().scope_count());
        },
    )?;
    assert_scaling(
        &r_ov,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. O(1) zero-allocation ScopeGraph lookup across 1x vs 8x overload table size.
    let r_lookup = check_scaling(
        "scope_graph_lookup_o1",
        128,
        5,
        |n| {
            let src = gen_overload_heavy_unit(n);
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let sym = interner.intern("ov");
            (resolved, sym)
        },
        |(resolved, sym)| {
            let sg = resolved.scope_graph();
            let root = sg.root_scope();
            let mut acc = 0u32;
            for _ in 0..256 {
                if let Some(v) =
                    sg.lookup_in_scope(black_box(root), Namespace::Value, black_box(*sym))
                {
                    acc = acc.wrapping_add(v.def_id.0);
                }
            }
            let _ = black_box(acc);
        },
    )?;
    assert_scaling(&r_lookup, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 3. Negative control A: quadratic O(n^2) work must fail closed.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_resolve",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    // 4. Negative control B: ExpectZero must fail closed on heap allocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_resolve",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    Ok(())
}
