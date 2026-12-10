//! Hardware-PMU `1x -> 8x` scaling verification and fail-closed negative controls
//! for `R5-02a` DBSP (`ZSet`, `Z^-1` delay, `Stream(T)`, `.window(...)`, `stream_fuse`)
//! and `R5-03` incremental state updates (`zed-benchkit`, `WorkMetric::RetiredInstructions`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r5_dbsp_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_rt::{OwnedWord, RtContext, ZArrangement, ZBatch, ZEntry};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const OLOGN_WORK_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn build_batch(
    start_key: i64,
    count: usize,
    weight: i64,
) -> Result<ZBatch<i64, i64>, Box<dyn Error>> {
    let entries = (0..count).map(|i| {
        let k = start_key + i as i64;
        ZEntry::new(k, k.wrapping_mul(3).wrapping_add(1), weight)
    });
    Ok(ZBatch::from_unsorted(entries)?)
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r5_dbsp_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// 1. Incremental DBSP delta step `1x -> 8x` (`|Delta| = 128 -> 1024`) into a fixed
///    large historical arrangement (`H = 8192`): `O(|Delta| log H)`, `<= 9.0x` work
///    and heap bytes, independent of total historical stream length `H`.
#[test]
fn dbsp_incremental_delta_step_1x_to_8x_pmu_scaling() -> BenchRes {
    let history = ZArrangement::from_batch(&build_batch(0, 8_192, 1)?)?;
    let small_delta = build_batch(100_000, 128, 1)?;
    let large_delta = build_batch(100_000, 1_024, 1)?;

    let rep = check_scaling_fresh(
        "r5_dbsp_delta_128_to_1024_on_8192_hist",
        128,
        5,
        |n| {
            let arr = history.share().expect("O(1) persistent root share");
            let is_large = n == 1_024;
            (arr, is_large)
        },
        |(mut arr, is_large)| {
            let delta = if is_large { &large_delta } else { &small_delta };
            arr.integrate(black_box(delta)).expect("integrate delta");
            black_box(arr)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

/// 2. Fixed small delta (`|Delta| = 8`) integrated into `1x -> 8x` accumulated state
///    size (`N = 2048 -> 16384`): true `O(log n)` incremental scaling (`<= 2.0x` work & bytes).
#[test]
fn dbsp_fixed_small_delta_on_8x_accumulated_state_log_n_pmu_scaling() -> BenchRes {
    let small_base = ZArrangement::from_batch(&build_batch(0, 2_048, 1)?)?;
    let large_base = ZArrangement::from_batch(&build_batch(0, 16_384, 1)?)?;
    let fixed_delta = build_batch(500_000, 8, 1)?;

    let rep = check_scaling_fresh(
        "r5_dbsp_fixed_delta8_on_2048_to_16384_state",
        2_048,
        7,
        |n| {
            let base = if n == 16_384 {
                &large_base
            } else {
                &small_base
            };
            base.share().expect("O(1) persistent root share")
        },
        |mut arr| {
            arr.integrate(black_box(&fixed_delta))
                .expect("integrate fixed delta");
            black_box(arr)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: OLOGN_WORK_CAP,
        },
        BytesExpectation::MustAllocate,
        OLOGN_WORK_CAP,
        OLOGN_WORK_CAP,
    )
}

/// 3. Empty-delta fast path on `1x -> 8x` accumulated state (`N = 2048 -> 16384`):
///    strict `O(1)` (`<= 1.5x` work) and `BytesExpectation::ExpectZero` (`0 -> 0 B`).
#[test]
fn dbsp_empty_delta_fast_path_o1_zero_alloc_pmu_scaling() -> BenchRes {
    let small_base = ZArrangement::from_batch(&build_batch(0, 2_048, 1)?)?;
    let large_base = ZArrangement::from_batch(&build_batch(0, 16_384, 1)?)?;
    let empty: ZBatch<i64, i64> = ZBatch::empty();

    let rep = check_scaling_fresh(
        "r5_dbsp_empty_delta_on_2048_to_16384_state",
        2_048,
        9,
        |n| {
            let base = if n == 16_384 {
                &large_base
            } else {
                &small_base
            };
            base.share().expect("O(1) persistent root share")
        },
        |mut arr| {
            arr.integrate(black_box(&empty)).expect("empty delta no-op");
            black_box(arr)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

struct CompiledSample {
    ctx: RtContext,
    arg: OwnedWord,
    expected_len: usize,
}

impl CompiledSample {
    fn new(n: usize) -> Result<Self, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let mut triples = Vec::with_capacity(n);
        let res = (|| -> Result<OwnedWord, Box<dyn Error>> {
            for i in 0..n {
                let k = OwnedWord::int(i as i64);
                let v = OwnedWord::int((i as i64) + 1);
                let w = OwnedWord::int(1);
                triples.push(ctx.heap.alloc_tuple_owned(&[&k, &v, &w])?);
            }
            let refs: Vec<&OwnedWord> = triples.iter().collect();
            Ok(ctx.heap.alloc_pvec_owned(&refs)?)
        })();
        for t in triples {
            let _ = ctx.heap.release(t);
        }
        Ok(Self {
            ctx,
            arg: res?,
            expected_len: n,
        })
    }

    fn call(mut self, jit: &JitModule, entry: FuncId) -> Result<(Self, OwnedWord), Box<dyn Error>> {
        let out = jit.call_func_owned(entry, &mut self.ctx, &[&self.arg])?;
        Ok((self, out))
    }

    fn verify(mut self, out: OwnedWord) -> BenchRes {
        let items = self
            .ctx
            .heap
            .inspect_pvec_items(out.as_ref(&self.ctx.heap)?)?;
        assert_eq!(items.len(), self.expected_len);
        self.ctx.heap.release(out)?;
        self.ctx.heap.release(self.arg)?;
        assert_eq!(self.ctx.heap.live_objects(), 0);
        Ok(())
    }
}

struct CheckedJitOut(Option<Result<(CompiledSample, OwnedWord), Box<dyn Error>>>);

impl Drop for CheckedJitOut {
    fn drop(&mut self) {
        if let Some(res) = self.0.take() {
            let check = res.and_then(|(s, out)| s.verify(out));
            if !std::thread::panicking() {
                assert!(check.is_ok(), "compiled DBSP JIT call failed: {check:?}");
            }
        }
    }
}

/// 4. Compiled `.zed` JIT DBSP pipeline (`filter -> map -> distinct`) scaling `1x -> 8x`
///    (`|Delta| = 128 -> 1024`) through the live `zed_rt_dbsp_apply` C-ABI path.
#[test]
fn compiled_zed_dbsp_pipeline_1x_to_8x_pmu_scaling() -> BenchRes {
    let src = "main(z: ZSet(int, int)) -> ZSet(int, int) = z.zset_filter(1, 0).zset_map(1, 5).zset_distinct();";
    let unit = compile_source("dbsp_jit_scale.zed", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;

    let rep = check_scaling_fresh(
        "r5_dbsp_compiled_jit_pipeline_128_to_1024",
        128,
        3,
        CompiledSample::new,
        |input| CheckedJitOut(Some(black_box(input).and_then(|s| s.call(&jit, entry)))),
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

/// 5. Mandatory fail-closed negative controls proving work-limit, allocation,
///    and sublinear checks catch regressions.
#[test]
fn r5_dbsp_scaling_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "r5_dbsp_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "r5_dbsp_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r5_dbsp_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
