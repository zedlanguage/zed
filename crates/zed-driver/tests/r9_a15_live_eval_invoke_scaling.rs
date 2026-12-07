//! Hardware-PMU `1x -> 8x` scaling verification for `P15 P1-4`:
//! Interpreted `LiveCodeTable::live_invoke` of `id(x)` inside a module with `N = 64 -> 512`
//! unrelated helper functions scales `O(1)` (`<= 1.5x` work) thanks to cached per-slot topo order,
//! whereas uncached `interpret_zir` (negative control) recomputes topo orders per call (`~8x`) and
//! fails `WorkExpectation::Sublinear { max_ratio: 1.5 }`!

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_driver::{
    EvalCap, ExecutionTier, FnSlotId, LiveCodeTable, LivePatchCap, LiveTableConfig,
    VerifiedZirArtifact, compile_source_to_zir_named, interpret_zir,
};
use zed_kernel::Value;
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct InvokeFixture {
    eval_cap: EvalCap,
    table: LiveCodeTable,
    slot: FnSlotId,
    zir: VerifiedZirArtifact,
    arg: [Value; 1],
}

fn build_multi_fn_source(n_helpers: usize) -> String {
    let mut src = String::with_capacity(n_helpers * 48 + 64);
    for i in 0..n_helpers {
        let _ = writeln!(src, "h_{i}(a: int) -> int = a + {i};");
    }
    src.push_str("id(x: int) -> int = x;\n");
    src
}

fn build_invoke_fixture(n_helpers: usize) -> Option<InvokeFixture> {
    let eval_cap = EvalCap::pure(700, "a15-p1-4-bench");
    let patch_cap = LivePatchCap::new(700, "a15-p1-4-bench");
    let src = build_multi_fn_source(n_helpers);
    let zir = compile_source_to_zir_named(&eval_cap, &src, "id").ok()?;
    let cfg = LiveTableConfig::default().with_jit_threshold(1_000_000);
    let mut table = LiveCodeTable::new(cfg);
    let slot = table
        .live_add_fn(&patch_cap, zir.clone(), ExecutionTier::InterpretedZir)
        .ok()?;
    Some(InvokeFixture {
        eval_cap,
        table,
        slot,
        zir,
        arg: [Value::Int(Int::from(42))],
    })
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_a15_live_eval_invoke_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn r9_a15_p1_4_cached_topo_invoke_o1() -> BenchRes {
    let mut small_fx = build_invoke_fixture(64).ok_or("small fixture build failed")?;
    let mut large_fx = build_invoke_fixture(512).ok_or("large fixture build failed")?;

    let rep = check_scaling(
        "r9_a15_live_invoke_cached_topo_o1_64_to_512",
        64,
        8,
        |n| n > 64,
        |&is_large| {
            let fx = if is_large {
                &mut large_fx
            } else {
                &mut small_fx
            };
            let mut sum = 0i64;
            for _ in 0..32 {
                let out = fx.table.live_invoke(fx.slot, &fx.arg);
                assert_eq!(out, Ok(Value::Int(Int::from(42))));
                sum += 42;
            }
            black_box(sum)
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.bytes_ratio.is_some_and(|r| r <= 1.5));
    Ok(())
}

#[test]
fn r9_a15_p1_4_uncached_invoke_and_negative_controls() -> BenchRes {
    let small_fx = build_invoke_fixture(64).ok_or("small fixture build failed")?;
    let large_fx = build_invoke_fixture(512).ok_or("large fixture build failed")?;

    let neg_uncached = check_scaling(
        "neg_ctrl_uncached_interpret_zir_64_to_512",
        64,
        8,
        |n| n > 64,
        |&is_large| {
            let fx = if is_large { &large_fx } else { &small_fx };
            let mut sum = 0i64;
            for _ in 0..8 {
                let out = interpret_zir(&fx.eval_cap, &fx.zir, &fx.arg);
                assert_eq!(out, Ok(Value::Int(Int::from(42))));
                sum += 42;
            }
            black_box(sum)
        },
    )?;
    log_rep(&neg_uncached);
    assert!(matches!(
        neg_uncached.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_invoke",
        64,
        6,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i + j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_expect_zero_invoke",
        64,
        6,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
