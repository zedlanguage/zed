//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`) and
//! negative controls proving `zed-driver` audit complexity fixes scale `<= 9.0x`:
//! 1. `egraph_pass_with_config(skip_cryptosafe = true)` on `n` `@cryptosafe`
//!    functions (`O(n)` vs old `O(n^2)` via `module.is_cryptosafe_func(fid)`).
//! 2. `size_source` on a unit with `n` `@export("c")` functions (`O(n log n)`
//!    exercising `collect_explicit_export_fids` + post-shake `size_compiled_unit`).
//! 3. Negative controls: `WorkLimitExceeded` (`O(n^2)`) & `UnexpectedAllocation` (`ExpectZero`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_driver::middle_end::egraph_pass_with_config;
use zed_driver::{EGraphPassConfig, size_source};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ZirModule, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r9_audit_driver_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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

fn build_cryptosafe_egraph_fixture(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    for i in 0..n {
        if let Ok((fid, body, _)) =
            b.begin_function(interner.intern(&format!("cs_{i}")), &[], true, sp)
            && let Ok((_, c)) =
                b.emit_const(body, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)
        {
            let _ = b.set_region_results(body, &[c]);
            b.record_cryptosafe(fid);
        }
    }
    (b.finish(), interner)
}

fn gen_export_size_program(n: usize) -> String {
    let mut s = String::with_capacity(n * 64 + 64);
    for i in 0..n {
        let _ = writeln!(s, "@export(\"c\")\nexp_{i}(x: i64) -> int = x + {i};");
    }
    s.push_str("dead_unreached(x: int) -> int = x + 99;\nmain() -> int = 1;\n");
    s
}

#[test]
fn zed_driver_audit_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `egraph_pass_with_config(skip_cryptosafe = true)` on N cryptosafe functions (was O(N^2), now O(N)).
    let cfg = EGraphPassConfig {
        skip_cryptosafe: true,
        ..EGraphPassConfig::default()
    };
    let r_eg = check_scaling_allocating(
        "egraph_pass_cryptosafe_mask",
        512,
        3,
        build_cryptosafe_egraph_fixture,
        |(m, interner)| {
            let res = egraph_pass_with_config(black_box(m), black_box(interner), &cfg);
            let skipped = res.map_or(0, |o| o.cryptosafe_skipped);
            let _ = black_box(skipped);
        },
    )?;
    assert_scaling(
        &r_eg,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. `size_source` with N `@export("c")` roots + dead function shaking (O(N log N)).
    let r_sz = check_scaling_allocating(
        "size_source_post_shake_exports",
        16,
        3,
        gen_export_size_program,
        |src| {
            let rep = size_source("scale_exports.zed", black_box(src));
            let count = rep.map_or(0, |r| r.items.len());
            let _ = black_box(count);
        },
    )?;
    assert_scaling(
        &r_sz,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. Negative control A: quadratic O(n^2) work must fail closed.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_driver",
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
        "neg_ctrl_alloc_driver",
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
