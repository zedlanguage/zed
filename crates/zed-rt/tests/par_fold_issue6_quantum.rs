//! GitHub Issue #6 minimum work-unit quantum regression and `1x -> 8x` scaling
//! suite for the zero-scheduler serial quantum path.
//!
//! Single-test binary so the process-global [`CountingAllocator`] is never
//! perturbed by parallel test threads.
//!
//! 1. A sub-quantum C-ABI fold on a *cold* [`RtContext`] allocates `0` bytes:
//!    no heartbeat scheduler, deque, or worker thread is ever constructed.
//! 2. A super-quantum non-associative `f64` fold is bit-identical across
//!    `1`, `4`, `8`, and `16` workers, the serial C-ABI, and the serial
//!    reference reducer, while an `8`-worker scheduler genuinely fans out.
//! 3. `1x -> 8x` scaling: sub-quantum pooled and serial C-ABI folds stay
//!    linear with `ExpectZero` heap bytes; negative controls prove the
//!    allocation and work measurements are not vacuous.

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    assert_bytes_ratio, assert_work_expectation, check_scaling, measure_with_threads,
};
use zed_rt::abi::{zed_rt_fold_seq_serial, zed_rt_par_fold_seq_canonical};
use zed_rt::{
    F64ReduceOp, HeartbeatConfig, HeartbeatScheduler, PAR_FOLD_MIN_PARALLEL_ELEMS, RtContext, Word,
    fold_canonical_serial, par_fold_carrier, par_fold_map, par_fold_op, par_fold_policy,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const EMPTY_ATOM: u32 = 41;
const TYPE_ERR_ATOM: u32 = 42;

fn flags_for(workers: u32) -> u32 {
    (u32::from(par_fold_policy::CANONICAL_TREE) << 4)
        | (u32::from(par_fold_carrier::AUTO) << 6)
        | ((workers & 0x1FF) << 16)
}

#[expect(unsafe_code, reason = "C-ABI test wrapper")]
fn call_pooled(ctx: &mut RtContext, coll: Word, flags: u32) -> Word {
    // SAFETY: `ctx` is exclusively borrowed and `coll` belongs to `ctx.heap`.
    unsafe {
        zed_rt_par_fold_seq_canonical(
            ctx,
            coll,
            par_fold_op::ADD,
            flags,
            EMPTY_ATOM,
            TYPE_ERR_ATOM,
        )
    }
}

#[expect(unsafe_code, reason = "C-ABI test wrapper")]
fn call_serial(ctx: &mut RtContext, coll: Word, flags: u32) -> Word {
    // SAFETY: `ctx` is exclusively borrowed and `coll` belongs to `ctx.heap`.
    unsafe {
        zed_rt_fold_seq_serial(
            ctx,
            coll,
            par_fold_op::ADD,
            flags,
            EMPTY_ATOM,
            TYPE_ERR_ATOM,
        )
    }
}

/// Catastrophic-cancellation `f64` stream whose sum depends on association order.
fn nonassoc(n: usize) -> Vec<f64> {
    (0..n)
        .map(|i| match i % 3 {
            0 => 1.0e16,
            1 => -1.0e16,
            _ => 1.0 + (i as f64) * 1.0e-7,
        })
        .collect()
}

#[expect(unsafe_code, reason = "RtHeap raw Word Array allocation in setup")]
fn array_ctx(values: &[f64]) -> Result<(RtContext, Word), Box<dyn Error>> {
    let mut ctx = RtContext::default();
    let words: Vec<Word> = values.iter().map(|&v| Word::f64(v)).collect();
    // SAFETY: `words` contains scalar `f64` words only.
    let arr = unsafe { ctx.heap.alloc_array(&words) }?;
    Ok((ctx, arr))
}

fn f64_bits(w: Word) -> u64 {
    w.as_f64().map_or(u64::MAX, f64::to_bits)
}

fn sub_quantum_cold_context_allocates_zero() -> Result<(), Box<dyn Error>> {
    let n = PAR_FOLD_MIN_PARALLEL_ELEMS / 4;
    let (mut ctx, arr) = array_ctx(&nonassoc(n))?;
    let (pooled, sample) = measure_with_threads(|| call_pooled(&mut ctx, arr, flags_for(0)))?;
    assert_eq!(
        sample.bytes, 0,
        "sub-quantum fold on a cold RtContext must construct no scheduler (0 bytes), got {}",
        sample.bytes
    );
    let (serial, s_sample) = measure_with_threads(|| call_serial(&mut ctx, arr, flags_for(0)))?;
    assert_eq!(s_sample.bytes, 0);
    assert_eq!(f64_bits(pooled), f64_bits(serial));

    // Negative control: an explicit 8-worker request on a cold context MUST
    // build the scheduler, proving the zero-byte measurement is not vacuous.
    let (mut cold, arr8) = array_ctx(&nonassoc(n))?;
    let (forced, f_sample) = measure_with_threads(|| call_pooled(&mut cold, arr8, flags_for(8)))?;
    assert!(
        f_sample.bytes > 0,
        "forced 8-worker fold must allocate its scheduler"
    );
    assert_eq!(f64_bits(forced), f64_bits(pooled));
    Ok(())
}

fn super_quantum_bit_identical_and_fans_out() -> Result<(), Box<dyn Error>> {
    let values = nonassoc(100_000);
    let reference = fold_canonical_serial(&values, -0.0, &|a, b| F64ReduceOp::Add.apply(a, b));
    let (mut ctx, arr) = array_ctx(&values)?;
    let serial = f64_bits(call_serial(&mut ctx, arr, flags_for(0)));
    assert_eq!(serial, reference.to_bits());
    for workers in [1u32, 4, 8, 16] {
        let got = f64_bits(call_pooled(&mut ctx, arr, flags_for(workers)));
        assert_eq!(got, serial, "workers={workers} must be bit-identical");
    }
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(8))?;
    let par = par_fold_map(&sched, &values, -0.0, &|&x| x, &|a, b| {
        F64ReduceOp::Add.apply(a, b)
    });
    assert_eq!(par.to_bits(), reference.to_bits());
    let stats = sched.stats();
    sched.shutdown();
    assert!(
        stats.promoted_tasks >= 1,
        "super-quantum 8-worker fold must fan out, got {} promotions",
        stats.promoted_tasks
    );
    Ok(())
}

fn scaling_case(
    name: &str,
    n: usize,
    serial: bool,
) -> Result<zed_benchkit::ScalingReport, BenchError> {
    check_scaling(
        name,
        n,
        3,
        |len| {
            let words: Vec<f64> = (0..len).map(|i| (i % 97) as f64 * 0.5).collect();
            let built = array_ctx(&words).ok();
            RefCell::new(built)
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let Some((ctx, arr)) = guard.as_mut() else {
                return 0u64;
            };
            let coll = *arr;
            let w = if serial {
                call_serial(ctx, black_box(coll), flags_for(0))
            } else {
                call_pooled(ctx, black_box(coll), flags_for(0))
            };
            black_box(f64_bits(w))
        },
    )
}

fn report(r: &zed_benchkit::ScalingReport) -> Result<(), Box<dyn Error>> {
    println!(
        "[issue6_quantum] {}: {:?} work={:.2}x ({}->{}) bytes={}->{}",
        r.name, r.metric, r.work_ratio, r.work_small, r.work_large, r.bytes_small, r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert_bytes_ratio(r, BytesExpectation::ExpectZero)?;
    assert_work_expectation(r, WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(r.work_ratio <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn issue6_quantum_regression_and_scaling_suite() -> Result<(), Box<dyn Error>> {
    sub_quantum_cold_context_allocates_zero()?;
    super_quantum_bit_identical_and_fans_out()?;

    // Sub-quantum pooled C-ABI fold 1x -> 8x (256 -> 2_048 < PAR_FOLD_MIN_PARALLEL_ELEMS):
    // O(1) dispatch + O(n) inline work, ExpectZero heap bytes.
    report(&scaling_case(
        "issue6_sub_quantum_pooled_256_to_2k",
        256,
        false,
    )?)?;
    // Serial C-ABI fold 1x -> 8x (16_384 -> 131_072): super-quantum sizes stay
    // inline with ExpectZero heap bytes on `SerialCooperative` targets.
    report(&scaling_case(
        "issue6_serial_cabi_16k_to_128k",
        16_384,
        true,
    )?)?;

    // Negative control: O(n^2) MUST fail WorkLimitExceeded.
    let neg = check_scaling(
        "issue6_quantum_quadratic_negative_control",
        256,
        2,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0i64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a ^ b));
                }
            }
            acc
        },
    );
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
