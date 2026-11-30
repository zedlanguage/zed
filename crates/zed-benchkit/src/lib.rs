//! Strict `O(n log n)` 1x-vs-8x scaling benchmark harness.
//!
//! Enforces Zed's core scaling invariant on every compiler pass and data
//! structure: scaling the input size by [`FACTOR`] (`8x`) must stay strictly
//! below [`HARD_LIMIT_RATIO`] (`10.5x`), with [`PREFERRED_RATIO`] (`9.0x`) as
//! the goal. Deliberately provides **no** `power >= 2` escape hatch.

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use thiserror::Error;

/// Input scale factor (`n` vs `8 * n`).
pub const FACTOR: usize = 8;

/// Preferred 8x-to-1x ratio ceiling (`<= 9.0x`).
pub const PREFERRED_RATIO: f64 = 9.0;

/// Hard 8x-to-1x ratio failure ceiling (`< 10.5x`).
pub const HARD_LIMIT_RATIO: f64 = 10.5;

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
///
/// Explicitly implements `alloc_zeroed` delegating directly to
/// [`GlobalAlloc::alloc_zeroed`] on [`System`] so OS zero-page (`calloc`)
/// behavior is preserved without double-zeroing while maintaining exact byte
/// accounting.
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
}

/// Error returned when a benchmark violates the `< 10.5x` scaling invariant or
/// produces an invalid measurement.
#[derive(Clone, Debug, PartialEq, Error)]
pub enum BenchError {
    /// Input size `n` was zero.
    #[error("benchmark `{name}` requires n >= 1")]
    ZeroInputSize {
        /// Benchmark name.
        name: String,
    },
    /// `n * FACTOR` overflowed `usize`.
    #[error("benchmark `{name}` input size {n} overflows `n * {FACTOR}`")]
    InputOverflow {
        /// Benchmark name.
        name: String,
        /// Small input size `n`.
        n: usize,
    },
    /// Measured work was zero, so a scaling ratio cannot be established.
    #[error("benchmark `{name}` recorded zero work ({work_small} at n, {work_large} at 8n)")]
    ZeroMeasurement {
        /// Benchmark name.
        name: String,
        /// Measured work at `n`.
        work_small: u64,
        /// Measured work at `8 * n`.
        work_large: u64,
    },
    /// CPU work ratio met or exceeded [`HARD_LIMIT_RATIO`].
    #[error(
        "benchmark `{name}` failed scaling: {work_large}/{work_small} = {ratio:.2}x at 8n (limit < {HARD_LIMIT_RATIO:.1}x)"
    )]
    WorkLimitExceeded {
        /// Benchmark name.
        name: String,
        /// Work measured at `n`.
        work_small: u64,
        /// Work measured at `8 * n`.
        work_large: u64,
        /// Observed ratio.
        ratio: f64,
    },
    /// Allocated bytes ratio met or exceeded [`HARD_LIMIT_RATIO`].
    #[error(
        "benchmark `{name}` failed byte scaling: {bytes_large}/{bytes_small} = {ratio:.2}x at 8n (limit < {HARD_LIMIT_RATIO:.1}x)"
    )]
    BytesLimitExceeded {
        /// Benchmark name.
        name: String,
        /// Bytes measured at `n`.
        bytes_small: u64,
        /// Bytes measured at `8 * n`.
        bytes_large: u64,
        /// Observed ratio.
        ratio: f64,
    },
    /// Expected heap allocations (`BytesExpectation::MustAllocate`), but observed zero bytes.
    #[error("benchmark `{name}` observed zero heap allocations (expected MustAllocate)")]
    UnexpectedZeroBytes {
        /// Benchmark name.
        name: String,
    },
    /// Expected zero heap allocations (`BytesExpectation::ExpectZero`), but observed allocations.
    #[error(
        "benchmark `{name}` allocated heap bytes ({bytes_small} at n, {bytes_large} at 8n; expected ExpectZero)"
    )]
    UnexpectedAllocation {
        /// Benchmark name.
        name: String,
        /// Bytes measured at `n`.
        bytes_small: u64,
        /// Bytes measured at `8 * n`.
        bytes_large: u64,
    },
}

/// Verifies that `report` satisfies the caller's [`BytesExpectation`].
pub fn assert_bytes_ratio(
    report: &ScalingReport,
    expected: BytesExpectation,
) -> Result<(), BenchError> {
    match expected {
        BytesExpectation::MustAllocate => {
            if report.bytes_ratio.is_some() {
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

    let bytes_ratio = if bytes_small > 0 || bytes_large > 0 {
        let br = bytes_large as f64 / bytes_small.max(1) as f64;
        if br >= HARD_LIMIT_RATIO {
            return Err(BenchError::BytesLimitExceeded {
                name: name.to_owned(),
                bytes_small,
                bytes_large,
                ratio: br,
            });
        }
        Some(br)
    } else {
        None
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

fn validate_scale_size(name: &str, n: usize) -> Result<usize, BenchError> {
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

/// Measures `run` on pre-built inputs at `n` and `8 * n`, taking the coupled
/// `(work, bytes)` pair from the minimum-work run per size, and enforces
/// `< 10.5x` on both CPU work and allocated bytes.
///
/// Inputs are constructed via `setup` *outside* the timed/counted region.
/// When `runs >= 2`, one untimed warmup pass is executed per size before
/// sampling. The return value of `run` is passed to [`std::hint::black_box`].
/// Both `n` and `8 * n` are guaranteed to be compared using the exact same
/// [`WorkMetric`].
pub fn check_scaling<I, R>(
    name: &str,
    n: usize,
    runs: usize,
    mut setup: impl FnMut(usize) -> I,
    mut run: impl FnMut(&I) -> R,
) -> Result<ScalingReport, BenchError> {
    let large_n = validate_scale_size(name, n)?;
    let small_input = setup(n);
    let large_input = setup(large_n);
    let reps = runs.max(1);

    let small_samples = best_sample_shared(reps, &small_input, &mut run);
    let large_samples = best_sample_shared(reps, &large_input, &mut run);
    let (metric, best_small, best_large) = select_coupled_metric(small_samples, large_samples);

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
    let large_n = validate_scale_size(name, n)?;
    let reps = runs.max(1);

    let small_samples = best_sample_fresh(n, reps, &mut setup, &mut run);
    let large_samples = best_sample_fresh(large_n, reps, &mut setup, &mut run);
    let (metric, best_small, best_large) = select_coupled_metric(small_samples, large_samples);

    evaluate_measurements(name, n, large_n, metric, best_small, best_large)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RawSample {
    instrs: Option<u64>,
    nanos: u64,
    bytes: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct BestSamples {
    instrs: Option<(u64, u64)>,
    nanos: Option<(u64, u64)>,
}

fn accumulate_sample(best: &mut BestSamples, sample: RawSample) {
    if let Some(ins) = sample.instrs
        && ins > 0
        && best.instrs.is_none_or(|(prev, _)| ins < prev)
    {
        best.instrs = Some((ins, sample.bytes));
    }
    if best.nanos.is_none_or(|(prev, _)| sample.nanos < prev) {
        best.nanos = Some((sample.nanos, sample.bytes));
    }
}

/// Resolves a matched `(metric, small, large)` measurement pair.
///
/// Uses [`WorkMetric::RetiredInstructions`] if and only if *both* `small` and
/// `large` recorded valid hardware instruction counts; otherwise falls back to
/// [`WorkMetric::WallNanos`] on *both* sides so incommensurable units are never
/// compared or divided.
fn select_coupled_metric(
    small: BestSamples,
    large: BestSamples,
) -> (WorkMetric, (u64, u64), (u64, u64)) {
    if let (Some(s), Some(l)) = (small.instrs, large.instrs) {
        return (WorkMetric::RetiredInstructions, s, l);
    }
    (
        WorkMetric::WallNanos,
        small.nanos.unwrap_or((0, 0)),
        large.nanos.unwrap_or((0, 0)),
    )
}

fn best_sample_shared<I, R>(reps: usize, input: &I, run: &mut impl FnMut(&I) -> R) -> BestSamples {
    if reps >= 2 {
        black_box(run(input));
    }
    let mut best = BestSamples::default();
    for _ in 0..reps {
        let sample = measure_once_with(input, run);
        accumulate_sample(&mut best, sample);
    }
    best
}

fn best_sample_fresh<I, R>(
    size: usize,
    reps: usize,
    setup: &mut impl FnMut(usize) -> I,
    run: &mut impl FnMut(I) -> R,
) -> BestSamples {
    if reps >= 2 {
        let warmup = setup(size);
        black_box(run(warmup));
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
        .build()
        .ok();

    let b0 = allocated_bytes();
    #[cfg(target_os = "linux")]
    let enabled = counter.as_mut().is_some_and(|c| c.enable().is_ok());
    let t0 = Instant::now();
    let out = run(input);
    black_box(out);
    let nanos = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
    #[cfg(target_os = "linux")]
    let instrs = enabled
        .then(|| {
            counter.as_mut().and_then(|c| {
                let _ = c.disable();
                c.read().ok().filter(|&v| v > 0)
            })
        })
        .flatten();
    #[cfg(not(target_os = "linux"))]
    let instrs = None;
    let bytes = allocated_bytes().saturating_sub(b0);

    RawSample {
        instrs,
        nanos,
        bytes,
    }
}

#[cfg(test)]
mod tests;
