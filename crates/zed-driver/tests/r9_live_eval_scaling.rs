//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for
//! `R9-00b/eval-splice-core` (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles fixtures outside measured closures (`live_objects() == 0` and
//! `retired_code_pages() == 0`, zero interior mutability) and proves:
//! 1. Linear `O(N)` `interpret_zir` batch execution (`512 -> 4,096`, `MustAllocate`,
//!    `<= 9.0x` work & bytes);
//! 2. Linear `O(N)` `compile_zir_to_native` + `live_remove_fn` + `drain_epochs`
//!    batch (`4 -> 32`, `MustAllocate`, `<= 9.0x` work & bytes, `retired_code_pages() == 0`);
//! 3. Strictly `O(1)` zero-allocation `LiveCodeTable::live_invoke_i64_zero_alloc` +
//!    `slot_snapshot` (`128 -> 1,024` resident slots, `<= 1.5x` work, `0 -> 0 B` `ExpectZero`);
//! 4. Strictly `O(1)` single-function `live_replace_fn` + `drain_epochs` on an `8x`-sized
//!    table (`64 -> 512` resident slots, `<= 1.5x` work & bytes, `retired_code_pages() == 0`);
//! 5. All 3 negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_driver::{
    EvalCap, ExecutionTier, FnSlotId, LiveCodeTable, LivePatchCap, LiveTableConfig,
    ReactivityProfile, VerifiedZirArtifact, compile_source_to_zir, compile_zir_to_native,
    interpret_zir,
};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_stage::StageLimits;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_live_eval_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(
        !rep.above_preferred,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name, rep.work_ratio, PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn build_populated_table(
    patch_cap: &LivePatchCap,
    base_zir: &VerifiedZirArtifact,
    n_slots: usize,
    native_slot_idx: usize,
) -> Result<LiveCodeTable, Box<dyn Error>> {
    let mut tbl = LiveCodeTable::new(LiveTableConfig::for_profile(ReactivityProfile::Playground));
    for i in 0..n_slots {
        let tier = if i == native_slot_idx {
            ExecutionTier::NativeCodePage
        } else {
            ExecutionTier::InterpretedZir
        };
        let _ = tbl.live_add_fn(patch_cap, base_zir.clone(), tier)?;
    }
    Ok(tbl)
}

fn bench_interpret_zir_linear(eval_cap: &EvalCap) -> BenchRes {
    let loop_zir = compile_source_to_zir(
        eval_cap,
        "sum_sq(n: int) -> int = loop i { while i < n; initial .s = 0; s' = s + i * 3 + 1; }.s;",
    )?;
    let rep = check_scaling(
        "r9_live_eval_interpret_zir_linear_512_to_4096",
        512,
        8,
        |n| Value::Int(Int::from(n as i64)),
        |arg| {
            let out = interpret_zir(eval_cap, &loop_zir, std::slice::from_ref(arg));
            let val = match out {
                Ok(Value::Int(ref v)) => v.to_i64().unwrap_or(-1),
                _ => -1,
            };
            assert!(val > 0, "interpret_zir returned non-positive {val}");
            black_box(val)
        },
    )?;
    assert_linear(&rep)
}

fn bench_compile_zir_to_native_batch(eval_cap: &EvalCap, patch_cap: &LivePatchCap) -> BenchRes {
    let zir = compile_source_to_zir(eval_cap, "poly(x: int) -> int = (x * 5 + 3) * 2 + 1;")?;
    let rep = check_scaling(
        "r9_live_eval_compile_zir_to_native_batch_4_to_32",
        4,
        8,
        |n| n,
        |&n| {
            let mut tbl = LiveCodeTable::new(LiveTableConfig::for_profile(ReactivityProfile::Tiny));
            let mut acc = 0i64;
            for _ in 0..n {
                let Ok(h) = compile_zir_to_native(patch_cap, &zir, &mut tbl) else {
                    acc = -1;
                    break;
                };
                acc += i64::from(h.slot().0) + 1;
                let _ = tbl.live_remove_fn(patch_cap, h.slot());
            }
            let _ = tbl.drain_epochs();
            assert_eq!(tbl.retired_code_pages(), 0);
            assert!(acc > 0, "compile_zir_to_native batch failed");
            black_box(acc)
        },
    )?;
    assert_linear(&rep)
}

fn bench_live_invoke_o1_zero_alloc(eval_cap: &EvalCap, patch_cap: &LivePatchCap) -> BenchRes {
    let zir = compile_source_to_zir(eval_cap, "step(x: int) -> int = x * 3 + 7;")?;
    let small_slot = FnSlotId(64);
    let large_slot = FnSlotId(512);
    let small_tbl = build_populated_table(patch_cap, &zir, 128, 64)?;
    let large_tbl = build_populated_table(patch_cap, &zir, 1024, 512)?;
    let mut rt = RtContext::default();
    let arg_w = OwnedWord::int(11);

    let rep = check_scaling(
        "r9_live_eval_invoke_and_lookup_o1_zero_alloc_128_to_1024",
        128,
        8,
        |n| n > 128,
        |&is_large| {
            let (tbl, slot) = if is_large {
                (&large_tbl, large_slot)
            } else {
                (&small_tbl, small_slot)
            };
            let mut acc = 0i64;
            for _ in 0..256 {
                let snap_ver = tbl.slot_snapshot(slot).map_or(0, |s| s.version as i64);
                let out = tbl
                    .live_invoke_i64_zero_alloc(slot, &mut rt, &arg_w)
                    .unwrap_or(-1);
                acc += out + snap_ver;
            }
            assert!(acc > 0);
            assert_eq!(rt.heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn bench_single_fn_replace_o1(eval_cap: &EvalCap, patch_cap: &LivePatchCap) -> BenchRes {
    let zir_a = compile_source_to_zir(eval_cap, "patch_fn(x: int) -> int = x * 2 + 1;")?;
    let zir_b = compile_source_to_zir(eval_cap, "patch_fn(x: int) -> int = x * 3 + 5;")?;
    let small_slot = FnSlotId(32);
    let large_slot = FnSlotId(256);
    let mut small_tbl = build_populated_table(patch_cap, &zir_a, 64, 32)?;
    let mut large_tbl = build_populated_table(patch_cap, &zir_a, 512, 256)?;

    let rep = check_scaling(
        "r9_live_eval_replace_single_fn_o1_64_to_512",
        64,
        8,
        |n| n > 64,
        |&is_large| {
            let (tbl, slot) = if is_large {
                (&mut large_tbl, large_slot)
            } else {
                (&mut small_tbl, small_slot)
            };
            let ver = tbl
                .live_replace_fn(
                    patch_cap,
                    slot,
                    zir_b.clone(),
                    Some(ExecutionTier::NativeCodePage),
                )
                .unwrap_or(0);
            let drained = tbl.drain_epochs();
            assert_eq!(tbl.retired_code_pages(), 0);
            let score = (ver as i64) + (drained as i64);
            assert!(score > 0);
            black_box(score)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        br <= 1.5,
        "single-fn live_replace_fn bytes {:.2}x > O(1) 1.5x",
        br
    );
    Ok(())
}

fn verify_negative_controls(eval_cap: &EvalCap, patch_cap: &LivePatchCap) -> BenchRes {
    // 1. Quadratic loop fails `check_scaling` with `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_live_eval",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 2. Heap allocation fails `BytesExpectation::ExpectZero` with `UnexpectedAllocation`.
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_live_eval",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear scan over all N slots fails `WorkExpectation::Sublinear { max_ratio: 1.5 }`.
    let zir = compile_source_to_zir(eval_cap, "id(x: int) -> int = x;")?;
    let small_tbl = build_populated_table(patch_cap, &zir, 128, 0)?;
    let large_tbl = build_populated_table(patch_cap, &zir, 1024, 0)?;
    let neg_sub = check_scaling(
        "neg_ctrl_linear_slot_scan_r9_live_eval",
        128,
        8,
        |n| n,
        |&n| {
            let tbl = if n > 128 { &large_tbl } else { &small_tbl };
            let mut acc = 0u64;
            for i in 0..n {
                acc += tbl
                    .slot_snapshot(FnSlotId(i as u32))
                    .map_or(0, |s| s.version);
            }
            assert!(acc > 0);
            black_box(acc)
        },
    )?;
    log_report(&neg_sub);
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

fn bench_p0_4_long_loop_4096_to_32768() -> BenchRes {
    let cap = EvalCap::pure(104, "r9-live-eval-p0-4").with_limits(StageLimits {
        work_limit: 5_000_000,
        mem_limit_bytes: 1_048_576,
    });
    let loop_zir = compile_source_to_zir(
        &cap,
        "sum_n(n: int) -> int = loop i { while i < n; initial .s = 0; s' = s + i; }.s;",
    )?;
    let rep = check_scaling(
        "r9_live_eval_p0_4_long_loop_4096_to_32768",
        4_096,
        5,
        |n| Value::Int(Int::from(n as i64)),
        |arg| {
            let out = interpret_zir(&cap, &loop_zir, std::slice::from_ref(arg));
            let val = match out {
                Ok(Value::Int(ref v)) => v.to_i64().unwrap_or(-1),
                _ => -1,
            };
            assert!(val > 0, "P0-4 long loop failed: {out:?}");
            black_box(val)
        },
    )?;
    assert_linear(&rep)?;
    let neg_const = check_scaling(
        "neg_ctrl_p0_4_constant_loop",
        4_096,
        5,
        |n| n,
        |&n| black_box(n as i64),
    )?;
    assert!(matches!(
        neg_const.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    Ok(())
}

#[test]
fn r9_live_eval_all_scaling_and_negative_controls() -> BenchRes {
    let eval_cap = EvalCap::pure(100, "r9-live-eval-bench");
    let patch_cap = LivePatchCap::new(100, "r9-live-eval-bench");
    bench_interpret_zir_linear(&eval_cap)?;
    bench_p0_4_long_loop_4096_to_32768()?;
    bench_compile_zir_to_native_batch(&eval_cap, &patch_cap)?;
    bench_live_invoke_o1_zero_alloc(&eval_cap, &patch_cap)?;
    bench_single_fn_replace_o1(&eval_cap, &patch_cap)?;
    verify_negative_controls(&eval_cap, &patch_cap)
}
