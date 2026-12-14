//! Strict `O(n log n)` 1x-vs-8x scaling benchmark harness.
//!
//! Enforces Zed's core scaling invariant on every compiler pass and data
//! structure: scaling the input size by [`FACTOR`] (`8x`) must stay strictly
//! below [`HARD_LIMIT_RATIO`] (`10.5x`), with [`PREFERRED_RATIO`] (`9.0x`) as
//! the goal. Deliberately provides **no** `power >= 2` escape hatch.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

mod error;
mod measure;
mod pmu;
mod throughput;

pub use error::BenchError;
use measure::{
    MeasurementGuard, best_sample_fresh, best_sample_shared, require_pmu_env, sanitize_tolerance,
    select_coupled_metric, select_coupled_metric_3, validate_scale_size,
    validate_three_point_sizes,
};
pub use measure::{
    ThreadSample, check_scaling_with_threads, enforce_pmu_policy, measure_with_threads,
};
pub use throughput::{ThroughputReport, ThroughputUnit};

/// Compiler optimization barrier preventing dead-code elimination or constant
/// hoisting of `x` inside scaling closures without using `unsafe`.
#[inline(never)]
pub fn black_box<T>(x: T) -> T {
    std::hint::black_box(x)
}

/// Compiler optimization barrier pinning a borrowed value or buffer `x` so
/// writes and reads inside scaling closures cannot be elided (zero `unsafe`).
#[inline(never)]
pub fn keep<T>(x: &T) {
    let _ = std::hint::black_box(x);
}

/// Input scale factor (`n` vs `8 * n`).
pub const FACTOR: usize = 8;

/// Preferred 8x-to-1x ratio ceiling (`<= 9.0x`).
pub const PREFERRED_RATIO: f64 = 9.0;

/// Hard 8x-to-1x ratio failure ceiling (`< 10.5x`).
pub const HARD_LIMIT_RATIO: f64 = 10.5;

/// Environment variable requiring hardware PMU instruction counters (disallowing
/// silent wall-clock fallback when set to `"1"` or `"true"`).
pub const REQUIRE_PMU_ENV: &str = "ZED_BENCH_REQUIRE_PMU";

/// Global monotonic counter of heap bytes requested through [`CountingAllocator`].
static ALLOCATED_BYTES: AtomicU64 = AtomicU64::new(0);

/// Returns cumulative bytes allocated via [`CountingAllocator`] since process start.
#[must_use]
pub fn allocated_bytes() -> u64 {
    ALLOCATED_BYTES.load(Ordering::Relaxed)
}

/// Thin lock-free counting allocator wrapping [`System`].
///
/// Install with `#[global_allocator] static ALLOC: CountingAllocator = CountingAllocator;`
/// in benchmark binaries to meter allocation scaling alongside work scaling.
/// Allocation counters are process-global: run scaling binaries single-threaded
/// (`--test-threads=1`) without background worker threads allocating during
/// measured regions (inherited PMU events also attach only to threads spawned
/// inside the measured window).
///
/// Explicitly implements `alloc_zeroed` delegating directly to
/// [`GlobalAlloc::alloc_zeroed`] on [`System`] so OS zero-page (`calloc`)
/// behavior is preserved without double-zeroing. `alloc` and `alloc_zeroed`
/// record `layout.size()`; `realloc` records `new_size` as a conservative upper
/// bound on requested heap traffic because a reallocation may copy into a newly
/// allocated `new_size`-byte buffer.
#[derive(Clone, Copy, Debug, Default)]
pub struct CountingAllocator;

#[expect(
    unsafe_code,
    reason = "implementing std::alloc::GlobalAlloc requires an unsafe impl delegating to System"
)]
// SAFETY: Every method delegates directly to `std::alloc::System` with the exact
// incoming arguments and only increments an `AtomicU64` counter.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATED_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: forwarded verbatim to `System::alloc` with caller's layout preconditions.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOCATED_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: forwarded verbatim to `System::alloc_zeroed` with caller's layout preconditions.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: forwarded verbatim to `System::dealloc` with caller's ptr/layout preconditions.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATED_BYTES.fetch_add(new_size as u64, Ordering::Relaxed);
        // SAFETY: forwarded verbatim to `System::realloc` with caller's preconditions.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

/// Measurement source used for CPU work.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WorkMetric {
    /// Hardware retired user-space instructions via Linux `perf_event_open`.
    RetiredInstructions,
    /// Monotonic wall-clock nanoseconds fallback when PMU counters are unavailable.
    WallNanos,
}

/// Expected heap-allocation activity observed by [`CountingAllocator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BytesExpectation {
    /// Workload must allocate observable heap bytes (`bytes_ratio.is_some()`).
    MustAllocate,
    /// Workload must perform zero heap allocations (`bytes_small == 0 && bytes_large == 0`).
    ExpectZero,
}

/// Expected work-scaling regime for [`ScalingReport::assert_work`] (`S1-05`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum WorkExpectation {
    /// Linear or `O(n log n)` workload: work ratio must be at least `min_ratio`
    /// (catches accidentally DCE'd or constant-time benchmarks).
    Linear {
        /// Minimum acceptable `8n / n` work ratio (e.g. `5.0`).
        min_ratio: f64,
    },
    /// Intentionally sublinear (e.g. `O(log n)` persistent lookup/update)
    /// workload: work ratio must stay at or below `max_ratio`.
    Sublinear {
        /// Maximum acceptable `8n / n` work ratio (e.g. `2.5`).
        max_ratio: f64,
    },
}

/// Outcome of a single `n` vs `8n` scaling measurement.
#[derive(Clone, Debug, PartialEq)]
pub struct ScalingReport {
    /// Benchmark name.
    pub name: String,
    /// Small input size `n`.
    pub small_n: usize,
    /// Large input size `8 * n`.
    pub large_n: usize,
    /// Metric used for CPU work (guaranteed identical across `small` and `large`).
    pub metric: WorkMetric,
    /// Measured work at `n`.
    pub work_small: u64,
    /// Measured work at `8 * n`.
    pub work_large: u64,
    /// Work ratio `work_large / work_small`.
    pub work_ratio: f64,
    /// Heap bytes allocated during the minimum-work run at `n`.
    pub bytes_small: u64,
    /// Heap bytes allocated during the minimum-work run at `8 * n`.
    pub bytes_large: u64,
    /// Allocation ratio (when `CountingAllocator` observed allocations).
    pub bytes_ratio: Option<f64>,
    /// True when either CPU work or allocated-bytes ratio exceeded `9.0x`.
    pub above_preferred: bool,
}

impl ScalingReport {
    /// Verifies that observed heap allocations match [`BytesExpectation`].
    pub fn assert_bytes(&self, expected: BytesExpectation) -> Result<(), BenchError> {
        assert_bytes_ratio(self, expected)
    }

    /// Verifies that observed CPU work scaling matches [`WorkExpectation`].
    pub fn assert_work(&self, expected: WorkExpectation) -> Result<(), BenchError> {
        assert_work_expectation(self, expected)
    }
}

/// Outcome of an opt-in 3-point `(n, 8n, 64n)` acceleration check (`S1-04`).
#[derive(Clone, Debug, PartialEq)]
pub struct ThreePointReport {
    /// Benchmark name.
    pub name: String,
    /// First step report (`n -> 8n`).
    pub first: ScalingReport,
    /// Second step report (`8n -> 64n`).
    pub second: ScalingReport,
    /// Superlinear ratio acceleration `second.work_ratio / first.work_ratio.max(FACTOR as f64)`.
    ///
    /// Clamping the denominator at `FACTOR` (`8.0`) prevents fixed-overhead
    /// `c0 + c1 * n` linear workloads (whose step ratio approaches `8.0x` from
    /// below) from falsely tripping superlinear acceleration, while any genuine
    /// `O(n^2)` acceleration above `8.0x` triggers `acceleration > 1.0 + tolerance`.
    pub acceleration: f64,
    /// Maximum allowed acceleration (`1.0 + tolerance`).
    pub max_acceleration: f64,
}

/// Computes the `n`-aware theoretical `8x` ratio ceiling for an exact `O(n log n)`
/// algorithm with relative tolerance `tolerance >= 0.0` (`S1-04`, `design/06-03 §3.4`):
///
/// `8 * log2(8 * n) / log2(n) * (1 + tolerance)`.
///
/// Clamps `n < 2` to `2` so `log2(n) >= 1.0`.
#[must_use]
pub fn nlogn_ratio_limit(n: usize, tolerance: f64) -> f64 {
    let log2_n = (n.max(2) as f64).log2();
    let exact_ratio = (FACTOR as f64) * (1.0 + (FACTOR as f64).log2() / log2_n);
    exact_ratio * (1.0 + sanitize_tolerance(tolerance))
}

/// Verifies that `report` satisfies the caller's [`BytesExpectation`].
pub fn assert_bytes_ratio(
    report: &ScalingReport,
    expected: BytesExpectation,
) -> Result<(), BenchError> {
    match expected {
        BytesExpectation::MustAllocate => {
            if report.bytes_small > 0 && report.bytes_large > 0 && report.bytes_ratio.is_some() {
                Ok(())
            } else {
                Err(BenchError::UnexpectedZeroBytes {
                    name: report.name.clone(),
                })
            }
        }
        BytesExpectation::ExpectZero => {
            if report.bytes_small == 0 && report.bytes_large == 0 {
                Ok(())
            } else {
                Err(BenchError::UnexpectedAllocation {
                    name: report.name.clone(),
                    bytes_small: report.bytes_small,
                    bytes_large: report.bytes_large,
                })
            }
        }
    }
}

/// Verifies that `report` satisfies the caller's [`WorkExpectation`] (`S1-05`).
pub fn assert_work_expectation(
    report: &ScalingReport,
    expected: WorkExpectation,
) -> Result<(), BenchError> {
    match expected {
        WorkExpectation::Linear { min_ratio } => {
            if report.work_ratio >= min_ratio {
                Ok(())
            } else {
                Err(BenchError::WorkBelowMinimum {
                    name: report.name.clone(),
                    work_ratio: report.work_ratio,
                    min_ratio,
                })
            }
        }
        WorkExpectation::Sublinear { max_ratio } => {
            if report.work_ratio <= max_ratio {
                Ok(())
            } else {
                Err(BenchError::SublinearLimitExceeded {
                    name: report.name.clone(),
                    work_ratio: report.work_ratio,
                    max_ratio,
                })
            }
        }
    }
}

/// Evaluates raw `(work_small, bytes_small)` vs `(work_large, bytes_large)`
/// measurements against Zed's strict `< 10.5x` ceiling and `<= 9.0x` goal.
pub fn evaluate_measurements(
    name: &str,
    small_n: usize,
    large_n: usize,
    metric: WorkMetric,
    small: (u64, u64),
    large: (u64, u64),
) -> Result<ScalingReport, BenchError> {
    let (work_small, bytes_small) = small;
    let (work_large, bytes_large) = large;
    if work_small == 0 || work_large == 0 {
        return Err(BenchError::ZeroMeasurement {
            name: name.to_owned(),
            work_small,
            work_large,
        });
    }

    let work_ratio = work_large as f64 / work_small as f64;
    if work_ratio >= HARD_LIMIT_RATIO {
        return Err(BenchError::WorkLimitExceeded {
            name: name.to_owned(),
            work_small,
            work_large,
            ratio: work_ratio,
        });
    }

    let bytes_ratio = match (bytes_small, bytes_large) {
        (0, 0) => None,
        (0, _) => {
            return Err(BenchError::BytesLimitExceeded {
                name: name.to_owned(),
                bytes_small,
                bytes_large,
                ratio: f64::INFINITY,
            });
        }
        (bs, bl) => {
            let br = bl as f64 / bs as f64;
            if br >= HARD_LIMIT_RATIO {
                return Err(BenchError::BytesLimitExceeded {
                    name: name.to_owned(),
                    bytes_small: bs,
                    bytes_large: bl,
                    ratio: br,
                });
            }
            Some(br)
        }
    };

    let above_preferred =
        work_ratio > PREFERRED_RATIO || bytes_ratio.is_some_and(|r| r > PREFERRED_RATIO);

    Ok(ScalingReport {
        name: name.to_owned(),
        small_n,
        large_n,
        metric,
        work_small,
        work_large,
        work_ratio,
        bytes_small,
        bytes_large,
        bytes_ratio,
        above_preferred,
    })
}

/// Evaluates three raw `(work, bytes)` points at `(n, 8n, 64n)` (`S1-04`).
///
/// Both `n -> 8n` and `8n -> 64n` must individually pass [`evaluate_measurements`],
/// and the ratio must not accelerate beyond `1.0 + tolerance`.
pub fn evaluate_three_point(
    name: &str,
    n: usize,
    metric: WorkMetric,
    s1: (u64, u64),
    s2: (u64, u64),
    s3: (u64, u64),
    tolerance: f64,
) -> Result<ThreePointReport, BenchError> {
    let (n2, n3) = validate_three_point_sizes(name, n)?;
    let first = evaluate_measurements(name, n, n2, metric, s1, s2)?;
    let second = evaluate_measurements(name, n2, n3, metric, s2, s3)?;
    let baseline = first.work_ratio.max(FACTOR as f64);
    let acceleration = second.work_ratio / baseline;
    let max_acceleration = 1.0 + sanitize_tolerance(tolerance);
    if acceleration > max_acceleration {
        return Err(BenchError::SuperlinearAcceleration {
            name: name.to_owned(),
            first_ratio: first.work_ratio,
            second_ratio: second.work_ratio,
            acceleration,
            max_acceleration,
        });
    }
    if let (Some(b1), Some(b2)) = (first.bytes_ratio, second.bytes_ratio) {
        let bytes_accel = b2 / b1.max(FACTOR as f64);
        if bytes_accel > max_acceleration {
            return Err(BenchError::SuperlinearBytesAcceleration {
                name: name.to_owned(),
                first_ratio: b1,
                second_ratio: b2,
                acceleration: bytes_accel,
                max_acceleration,
            });
        }
    }
    Ok(ThreePointReport {
        name: name.to_owned(),
        first,
        second,
        acceleration,
        max_acceleration,
    })
}

/// Measures `run` on pre-built inputs at `n` and `8 * n`, taking the coupled
/// `(work, bytes)` pair from the minimum-work run per size, and enforces
/// `< 10.5x` on both CPU work and allocated bytes.
///
/// Inputs are constructed via `setup` *outside* the timed/counted region.
/// When `runs >= 2`, one untimed warmup pass is executed per size before
/// sampling. Both the input and return value of `run` are passed through
/// [`std::hint::black_box`]. Both `n` and `8 * n` are guaranteed to be compared
/// using the exact same [`WorkMetric`].
pub fn check_scaling<I, R>(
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

    let small_samples = best_sample_shared(reps, &small_input, &mut run);
    let large_samples = best_sample_shared(reps, &large_input, &mut run);
    let (metric, best_small, best_large) = select_coupled_metric(small_samples, large_samples);
    enforce_pmu_policy(name, metric, require_pmu_env())?;

    evaluate_measurements(name, n, large_n, metric, best_small, best_large)
}

/// Like [`check_scaling`], and additionally requires [`CountingAllocator`] to
/// observe heap allocations (`BytesExpectation::MustAllocate`).
pub fn check_scaling_allocating<I, R>(
    name: &str,
    n: usize,
    runs: usize,
    setup: impl FnMut(usize) -> I,
    run: impl FnMut(&I) -> R,
) -> Result<ScalingReport, BenchError> {
    let report = check_scaling(name, n, runs, setup, run)?;
    assert_bytes_ratio(&report, BytesExpectation::MustAllocate)?;
    Ok(report)
}

/// Measures a consuming workload `run(I) -> R` by constructing a fresh owned
/// input via `setup(size)` *outside* the timed and counted region for every
/// warmup and measured repetition.
///
/// Use this for APIs that take inputs by value (such as `into_sorted` or
/// in-place Perceus collection updates) so setup cloning never contaminates
/// measured CPU instructions or allocated bytes.
pub fn check_scaling_fresh<I, R>(
    name: &str,
    n: usize,
    runs: usize,
    mut setup: impl FnMut(usize) -> I,
    mut run: impl FnMut(I) -> R,
) -> Result<ScalingReport, BenchError> {
    let _guard = MeasurementGuard::acquire()?;
    let large_n = validate_scale_size(name, n)?;
    let reps = runs.max(1);

    let small_samples = best_sample_fresh(n, reps, &mut setup, &mut run);
    let large_samples = best_sample_fresh(large_n, reps, &mut setup, &mut run);
    let (metric, best_small, best_large) = select_coupled_metric(small_samples, large_samples);
    enforce_pmu_policy(name, metric, require_pmu_env())?;

    evaluate_measurements(name, n, large_n, metric, best_small, best_large)
}

/// Opt-in 3-point `(n, 8n, 64n)` acceleration check (`S1-04`).
///
/// Measures `run` at `n`, `8 * n`, and `64 * n` using one coupled [`WorkMetric`]
/// across all three sizes, verifying both 8x steps stay `< 10.5x` and that the
/// second step does not accelerate beyond `1.0 + tolerance`.
pub fn check_scaling_three_point<I, R>(
    name: &str,
    n: usize,
    runs: usize,
    tolerance: f64,
    mut setup: impl FnMut(usize) -> I,
    mut run: impl FnMut(&I) -> R,
) -> Result<ThreePointReport, BenchError> {
    let _guard = MeasurementGuard::acquire()?;
    let (n2, n3) = validate_three_point_sizes(name, n)?;
    let in1 = setup(n);
    let in2 = setup(n2);
    let in3 = setup(n3);
    let reps = runs.max(1);

    let s1 = best_sample_shared(reps, &in1, &mut run);
    let s2 = best_sample_shared(reps, &in2, &mut run);
    let s3 = best_sample_shared(reps, &in3, &mut run);
    let (metric, [b1, b2, b3]) = select_coupled_metric_3(s1, s2, s3);
    enforce_pmu_policy(name, metric, require_pmu_env())?;

    evaluate_three_point(name, n, metric, b1, b2, b3, tolerance)
}

#[cfg(test)]
mod tests;
