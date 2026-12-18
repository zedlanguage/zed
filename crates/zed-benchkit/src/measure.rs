//! Low-level measurement helpers, PMU policy enforcement, and process-global
//! concurrency guard for `zed-benchkit`.

use std::ffi::OsStr;
use std::hint::black_box;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use crate::pmu::PmuSession;
use crate::{
    BenchError, FACTOR, REQUIRE_PMU_ENV, ScalingReport, WorkMetric, allocated_bytes,
    evaluate_measurements,
};

pub(crate) fn validate_scale_size(name: &str, n: usize) -> Result<usize, BenchError> {
    if n == 0 {
        return Err(BenchError::ZeroInputSize {
            name: name.to_owned(),
        });
    }
    n.checked_mul(FACTOR)
        .ok_or_else(|| BenchError::InputOverflow {
            name: name.to_owned(),
            n,
        })
}

pub(crate) fn validate_three_point_sizes(
    name: &str,
    n: usize,
) -> Result<(usize, usize), BenchError> {
    let n2 = validate_scale_size(name, n)?;
    let n3 = n2
        .checked_mul(FACTOR)
        .ok_or_else(|| BenchError::InputOverflow {
            name: name.to_owned(),
            n,
        })?;
    Ok((n2, n3))
}

/// Process-global concurrency lock preventing overlapping scaling measurements
/// from contaminating `ALLOCATED_BYTES` or CPU/PMU counters (`S1-07`).
static MEASUREMENT_ACTIVE: AtomicBool = AtomicBool::new(false);

/// RAII guard ensuring only one scaling measurement executes in the process at a time.
pub(crate) struct MeasurementGuard;

impl MeasurementGuard {
    pub(crate) fn acquire() -> Result<Self, BenchError> {
        if MEASUREMENT_ACTIVE
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err(BenchError::ConcurrentMeasurement);
        }
        Ok(Self)
    }
}

impl Drop for MeasurementGuard {
    fn drop(&mut self) {
        MEASUREMENT_ACTIVE.store(false, Ordering::Release);
    }
}

pub(crate) fn parse_pmu_env_value(val: Option<&OsStr>) -> bool {
    match val {
        Some(v) => v == "1" || v.eq_ignore_ascii_case("true"),
        None => false,
    }
}

pub(crate) fn require_pmu_env() -> bool {
    parse_pmu_env_value(std::env::var_os(REQUIRE_PMU_ENV).as_deref())
}

/// Enforces the PMU availability policy (`S1-06`).
///
/// When `require_pmu` is `true` (e.g. `ZED_BENCH_REQUIRE_PMU=1` in CI), any
/// fallback to [`WorkMetric::WallNanos`] returns [`BenchError::PmuUnavailable`].
pub fn enforce_pmu_policy(
    name: &str,
    metric: WorkMetric,
    require_pmu: bool,
) -> Result<(), BenchError> {
    if require_pmu && metric != WorkMetric::RetiredInstructions {
        return Err(BenchError::PmuUnavailable {
            name: name.to_owned(),
        });
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RawSample {
    pub(crate) instrs: Option<u64>,
    pub(crate) nanos: u64,
    pub(crate) bytes: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct BestSamples {
    pub(crate) instrs: Option<(u64, u64)>,
    pub(crate) nanos: Option<(u64, u64)>,
}

/// Validates a raw hardware PMU sample against kernel multiplexing (`A1-06`).
///
/// Accepts `count` iff `count > 0`, `time_running > 0`, and
/// `time_running == time_enabled` (100% scheduled with zero timesharing).
pub(crate) fn validate_pmu_count_and_time(
    count: u64,
    time_enabled: u64,
    time_running: u64,
) -> Option<u64> {
    if count > 0 && time_running > 0 && time_running == time_enabled {
        Some(count)
    } else {
        None
    }
}

pub(crate) fn accumulate_sample(best: &mut BestSamples, sample: RawSample) {
    if let Some(ins) = sample.instrs
        && ins > 0
        && best.instrs.is_none_or(|(prev, _)| ins < prev)
    {
        best.instrs = Some((ins, sample.bytes));
    }
    if sample.nanos > 0 {
        if best
            .nanos
            .is_none_or(|(prev, _)| prev == 0 || sample.nanos < prev)
        {
            best.nanos = Some((sample.nanos, sample.bytes));
        }
    } else if best.nanos.is_none() {
        best.nanos = Some((0, sample.bytes));
    }
}

/// Coupled `(work, bytes)` measurement pair for one input size.
pub(crate) type WorkBytes = (u64, u64);

/// Resolves a matched `(metric, small, large)` measurement pair.
///
/// Uses [`WorkMetric::RetiredInstructions`] if and only if *both* `small` and
/// `large` recorded valid hardware instruction counts; otherwise falls back to
/// [`WorkMetric::WallNanos`] on *both* sides so incommensurable units are never
/// compared or divided.
pub(crate) fn select_coupled_metric(
    small: BestSamples,
    large: BestSamples,
) -> (WorkMetric, WorkBytes, WorkBytes) {
    if let (Some(s), Some(l)) = (small.instrs, large.instrs) {
        return (WorkMetric::RetiredInstructions, s, l);
    }
    (
        WorkMetric::WallNanos,
        small.nanos.unwrap_or((0, 0)),
        large.nanos.unwrap_or((0, 0)),
    )
}

/// Resolves a matched `(metric, [s1, s2, s3])` triple across `(n, 8n, 64n)`.
pub(crate) fn select_coupled_metric_3(
    s1: BestSamples,
    s2: BestSamples,
    s3: BestSamples,
) -> (WorkMetric, [WorkBytes; 3]) {
    if let (Some(a), Some(b), Some(c)) = (s1.instrs, s2.instrs, s3.instrs) {
        return (WorkMetric::RetiredInstructions, [a, b, c]);
    }
    (
        WorkMetric::WallNanos,
        [
            s1.nanos.unwrap_or((0, 0)),
            s2.nanos.unwrap_or((0, 0)),
            s3.nanos.unwrap_or((0, 0)),
        ],
    )
}

/// Single process-wide multi-thread measurement returned by [`measure_with_threads`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThreadSample {
    /// Active CPU work metric (`RetiredInstructions` summed across live threads, or `WallNanos`).
    pub metric: WorkMetric,
    /// Measured CPU work in units of `metric`.
    pub work: u64,
    /// Elapsed wall-clock nanoseconds.
    pub nanos: u64,
    /// Process heap bytes allocated via [`crate::CountingAllocator`].
    pub bytes: u64,
}

/// Measures one execution of `run`, aggregating Linux hardware PMU retired
/// instructions across the calling thread AND every live sibling OS thread in
/// this process (such as already-running worker pools).
///
/// Returns `(output, sample)` so the caller drops `output` outside measurement.
pub fn measure_with_threads<R>(run: impl FnOnce() -> R) -> Result<(R, ThreadSample), BenchError> {
    let _guard = MeasurementGuard::acquire()?;
    let mut pmu = PmuSession::open(true);
    let enabled = pmu.enable();
    let b0 = allocated_bytes();
    let t0 = Instant::now();
    let out = black_box(run());
    let nanos = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let b1 = allocated_bytes();
    let instrs = enabled.then(|| pmu.stop_and_read()).flatten();
    let bytes = byte_delta(b0, b1);
    drop(pmu);

    let (metric, work) = match instrs {
        Some(ins) => (WorkMetric::RetiredInstructions, ins),
        None => (WorkMetric::WallNanos, nanos),
    };
    enforce_pmu_policy("measure_with_threads", metric, require_pmu_env())?;
    Ok((
        out,
        ThreadSample {
            metric,
            work,
            nanos,
            bytes,
        },
    ))
}

/// Measures `run` on pre-built inputs at `n` and `8 * n`, aggregating Linux
/// hardware PMU retired instructions across the calling thread AND all live
/// sibling OS threads (such as pre-spawned thread pools), enforcing `< 10.5x`
/// on both total retired instructions and allocated bytes.
pub fn check_scaling_with_threads<I, R>(
    name: &str,
    n: usize,
    runs: usize,
    mut setup: impl FnMut(usize) -> I,
    mut run: impl FnMut(&I) -> R,
) -> Result<ScalingReport, BenchError> {
    let _guard = MeasurementGuard::acquire()?;
    let large_n = validate_scale_size(name, n)?;
    let small_input = setup(n);
    let large_input = setup(large_n);
    let reps = runs.max(1);

    let small_samples = best_sample_shared_mode(reps, &small_input, &mut run, true);
    let large_samples = best_sample_shared_mode(reps, &large_input, &mut run, true);
    let (metric, best_small, best_large) = select_coupled_metric(small_samples, large_samples);
    enforce_pmu_policy(name, metric, require_pmu_env())?;

    evaluate_measurements(name, n, large_n, metric, best_small, best_large)
}

pub(crate) fn best_sample_shared<I, R>(
    reps: usize,
    input: &I,
    run: &mut impl FnMut(&I) -> R,
) -> BestSamples {
    best_sample_shared_mode(reps, input, run, false)
}

fn best_sample_shared_mode<I, R>(
    reps: usize,
    input: &I,
    run: &mut impl FnMut(&I) -> R,
    include_process_threads: bool,
) -> BestSamples {
    if reps >= 2 {
        black_box(run(black_box(input)));
    }
    let mut pmu = PmuSession::open(include_process_threads);
    let mut best = BestSamples::default();
    for _ in 0..reps {
        let sample = measure_once_with_session(input, run, &mut pmu);
        accumulate_sample(&mut best, sample);
    }
    drop(pmu);
    best
}

pub(crate) fn best_sample_fresh<I, R>(
    size: usize,
    reps: usize,
    setup: &mut impl FnMut(usize) -> I,
    run: &mut impl FnMut(I) -> R,
) -> BestSamples {
    if reps >= 2 {
        let warmup = setup(size);
        black_box(run(black_box(warmup)));
    }
    let mut pmu = PmuSession::open(false);
    let mut best = BestSamples::default();
    for _ in 0..reps {
        let input = setup(size);
        let sample = measure_once_with_session(input, run, &mut pmu);
        accumulate_sample(&mut best, sample);
    }
    drop(pmu);
    best
}

#[inline]
fn measure_once_with_session<I, R>(
    input: I,
    run: &mut impl FnMut(I) -> R,
    pmu: &mut PmuSession,
) -> RawSample {
    let enabled = pmu.enable();
    let b0 = allocated_bytes();
    let t0 = Instant::now();
    let out = black_box(run(black_box(input)));
    let nanos = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let b1 = allocated_bytes();
    let instrs = enabled.then(|| pmu.stop_and_read()).flatten();
    let bytes = byte_delta(b0, b1);
    // Drop `out` AFTER stopping PMU, wall clock, and byte counters so O(n)
    // destructors never contaminate O(log n) updates (`C1-10`).
    drop(out);

    RawSample {
        instrs,
        nanos,
        bytes,
    }
}

/// Clamps negative or non-finite tolerances (`NaN`, `Inf`) to `0.0` (fail-closed).
#[must_use]
pub(crate) fn sanitize_tolerance(tolerance: f64) -> f64 {
    if tolerance.is_finite() {
        tolerance.max(0.0)
    } else {
        0.0
    }
}

/// Computes modulo-2^64 heap byte delta so `AtomicU64::fetch_add` wraparound
/// never silently saturates to `0`.
#[must_use]
pub(crate) const fn byte_delta(before: u64, after: u64) -> u64 {
    after.wrapping_sub(before)
}
