//! Low-level measurement helpers, PMU policy enforcement, and process-global
//! concurrency guard for `zed-benchkit`.

use std::ffi::OsStr;
use std::hint::black_box;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use crate::{BenchError, FACTOR, REQUIRE_PMU_ENV, WorkMetric, allocated_bytes};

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
    pub(crate) fn acquire(name: &str) -> Result<Self, BenchError> {
        if MEASUREMENT_ACTIVE
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err(BenchError::ConcurrentMeasurement {
                name: name.to_owned(),
            });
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

pub(crate) fn best_sample_shared<I, R>(
    reps: usize,
    input: &I,
    run: &mut impl FnMut(&I) -> R,
) -> BestSamples {
    if reps >= 2 {
        black_box(run(black_box(input)));
    }
    let mut best = BestSamples::default();
    for _ in 0..reps {
        let sample = measure_once_with(input, run);
        accumulate_sample(&mut best, sample);
    }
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
    let mut best = BestSamples::default();
    for _ in 0..reps {
        let input = setup(size);
        let sample = measure_once_with(input, run);
        accumulate_sample(&mut best, sample);
    }
    best
}

fn measure_once_with<I, R>(input: I, run: &mut impl FnMut(I) -> R) -> RawSample {
    #[cfg(target_os = "linux")]
    let mut counter = perf_event::Builder::new(perf_event::events::Hardware::INSTRUCTIONS)
        .inherit(true)
        .read_format(
            perf_event::ReadFormat::TOTAL_TIME_ENABLED | perf_event::ReadFormat::TOTAL_TIME_RUNNING,
        )
        .build()
        .ok();

    let b0 = allocated_bytes();
    #[cfg(target_os = "linux")]
    let enabled = counter.as_mut().is_some_and(|c| c.enable().is_ok());
    let t0 = Instant::now();
    let out = black_box(run(black_box(input)));
    let nanos = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
    #[cfg(target_os = "linux")]
    let instrs = enabled
        .then(|| {
            counter.as_mut().and_then(|c| {
                c.disable().ok()?;
                let ct = c.read_count_and_time().ok()?;
                validate_pmu_count_and_time(ct.count, ct.time_enabled, ct.time_running)
            })
        })
        .flatten();
    #[cfg(not(target_os = "linux"))]
    let instrs = None;
    let bytes = allocated_bytes().saturating_sub(b0);
    // Drop `out` AFTER stopping PMU, wall clock, and byte counters so O(n)
    // return-value destructors never contaminate O(log n) updates (`C1-10`).
    drop(out);

    RawSample {
        instrs,
        nanos,
        bytes,
    }
}
