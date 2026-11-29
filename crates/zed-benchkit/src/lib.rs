//! Strict `O(n log n)` 1x-vs-8x scaling benchmark harness.
//!
//! Enforces Zed's core scaling invariant on every compiler pass and data
//! structure: scaling the input size by [`FACTOR`] (`8x`) must stay strictly
//! below [`HARD_LIMIT_RATIO`] (`10.5x`), with [`PREFERRED_RATIO`] (`9.0x`) as
//! the goal. Deliberately provides **no** `power >= 2` escape hatch.

use std::alloc::{GlobalAlloc, Layout, System};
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

/// Outcome of a single `n` vs `8n` scaling measurement.
#[derive(Clone, Debug, PartialEq)]
pub struct ScalingReport {
    /// Benchmark name.
    pub name: String,
    /// Small input size `n`.
    pub small_n: usize,
    /// Large input size `8 * n`.
    pub large_n: usize,
    /// Metric used for CPU work.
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

/// Measures `run` on pre-built inputs at `n` and `8 * n`, taking the coupled
/// `(work, bytes)` pair from the minimum-work run per size, and enforces
/// `< 10.5x` on both CPU work and allocated bytes.
///
/// Inputs are constructed via `setup` *outside* the timed/counted region.
pub fn check_scaling<I>(
    name: &str,
    n: usize,
    runs: usize,
    mut setup: impl FnMut(usize) -> I,
    mut run: impl FnMut(&I),
) -> Result<ScalingReport, BenchError> {
    if n == 0 {
        return Err(BenchError::ZeroInputSize {
            name: name.to_owned(),
        });
    }
    let large_n = n
        .checked_mul(FACTOR)
        .ok_or_else(|| BenchError::InputOverflow {
            name: name.to_owned(),
            n,
        })?;
    let small_input = setup(n);
    let large_input = setup(large_n);
    let reps = runs.max(1);

    let (metric, best_small) = best_sample(reps, || run(&small_input));
    let (_, best_large) = best_sample(reps, || run(&large_input));

    evaluate_measurements(name, n, large_n, metric, best_small, best_large)
}

fn best_sample(reps: usize, mut f: impl FnMut()) -> (WorkMetric, (u64, u64)) {
    let mut best_metric = WorkMetric::WallNanos;
    let mut best_work = u64::MAX;
    let mut best_bytes = 0u64;
    for _ in 0..reps {
        let (metric, work, bytes) = measure_once(&mut f);
        if work < best_work {
            best_metric = metric;
            best_work = work;
            best_bytes = bytes;
        }
    }
    (best_metric, (best_work, best_bytes))
}

fn measure_once(mut f: impl FnMut()) -> (WorkMetric, u64, u64) {
    #[cfg(target_os = "linux")]
    if let Ok(mut counter) = perf_event::Builder::new(perf_event::events::Hardware::INSTRUCTIONS)
        .inherit(true)
        .build()
    {
        let b0 = allocated_bytes();
        let t0 = Instant::now();
        if counter.enable().is_ok() {
            f();
            let _ = counter.disable();
            let dt = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
            let b1 = allocated_bytes();
            let bytes = b1.saturating_sub(b0);
            if let Ok(instrs) = counter.read()
                && instrs > 0
            {
                return (WorkMetric::RetiredInstructions, instrs, bytes);
            }
            return (WorkMetric::WallNanos, dt, bytes);
        }
    }

    let b0 = allocated_bytes();
    let t0 = Instant::now();
    f();
    let dt = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let b1 = allocated_bytes();
    (WorkMetric::WallNanos, dt, b1.saturating_sub(b0))
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use super::*;

    #[test]
    fn linear_workload_passes_and_quadratic_control_fails() {
        let ok = check_scaling(
            "linear_sum",
            4_000,
            3,
            |n| (0..n as u64).collect::<Vec<_>>(),
            |xs| {
                let mut acc = 0u64;
                for &x in xs {
                    acc = acc.wrapping_add(x);
                }
                black_box(acc);
            },
        )
        .unwrap();
        assert!(ok.work_ratio < HARD_LIMIT_RATIO);

        let bad = check_scaling(
            "quadratic_negative_control",
            200,
            2,
            |n| (0..n as u64).collect::<Vec<_>>(),
            |xs| {
                let mut acc = 0u64;
                for &x in xs {
                    for &y in xs {
                        acc = acc.wrapping_add(x ^ y);
                    }
                }
                black_box(acc);
            },
        );
        assert!(matches!(bad, Err(BenchError::WorkLimitExceeded { .. })));
    }

    #[test]
    fn rejects_zero_input_overflow_zero_measurement_and_byte_blowup() {
        let zero_n = check_scaling("z", 0, 1, |n| n, |_| {});
        assert_eq!(
            zero_n,
            Err(BenchError::ZeroInputSize {
                name: "z".to_owned()
            })
        );

        let ovf = check_scaling("ovf", usize::MAX, 1, |n| n, |_| {});
        assert_eq!(
            ovf,
            Err(BenchError::InputOverflow {
                name: "ovf".to_owned(),
                n: usize::MAX,
            })
        );

        let zero_work = evaluate_measurements(
            "zw",
            10,
            80,
            WorkMetric::RetiredInstructions,
            (0, 0),
            (0, 0),
        );
        assert!(matches!(zero_work, Err(BenchError::ZeroMeasurement { .. })));

        let bytes_bad = evaluate_measurements(
            "b",
            10,
            80,
            WorkMetric::RetiredInstructions,
            (100, 100),
            (800, 1_100),
        );
        assert!(matches!(
            bytes_bad,
            Err(BenchError::BytesLimitExceeded { .. })
        ));

        let near = evaluate_measurements(
            "near",
            10,
            80,
            WorkMetric::RetiredInstructions,
            (100, 100),
            (800, 950),
        )
        .unwrap();
        assert!(near.above_preferred);
        assert_eq!(near.bytes_ratio, Some(9.5));
    }
}
