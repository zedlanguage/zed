//! Error types for `zed-benchkit` scaling measurements and policy checks.

use thiserror::Error;

use crate::HARD_LIMIT_RATIO;

/// Error returned when a benchmark violates a scaling invariant or produces an
/// invalid measurement.
#[derive(Clone, Debug, PartialEq, Error)]
pub enum BenchError {
    /// Input size `n` was zero.
    #[error("benchmark `{name}` requires n >= 1")]
    ZeroInputSize {
        /// Benchmark name.
        name: String,
    },
    /// `n * FACTOR` (or `n * FACTOR * FACTOR`) overflowed `usize`.
    #[error("benchmark `{name}` input size {n} overflows scaled size")]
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
    /// Allocated bytes ratio met or exceeded [`HARD_LIMIT_RATIO`] (or jumped from 0 to >0).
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
        /// Observed ratio (`f64::INFINITY` if `bytes_small == 0 && bytes_large > 0`).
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
    /// Linear workload fell below its minimum expected work ratio (`S1-05`).
    #[error(
        "benchmark `{name}` work ratio {work_ratio:.2}x fell below minimum {min_ratio:.2}x (possible DCE or constant-time workload)"
    )]
    WorkBelowMinimum {
        /// Benchmark name.
        name: String,
        /// Observed `8n / n` work ratio.
        work_ratio: f64,
        /// Minimum expected ratio.
        min_ratio: f64,
    },
    /// Sublinear workload exceeded its maximum expected work ratio (`S1-05`).
    #[error(
        "benchmark `{name}` sublinear work ratio {work_ratio:.2}x exceeded limit {max_ratio:.2}x"
    )]
    SublinearLimitExceeded {
        /// Benchmark name.
        name: String,
        /// Observed `8n / n` work ratio.
        work_ratio: f64,
        /// Maximum expected ratio.
        max_ratio: f64,
    },
    /// 3-point `(n, 8n, 64n)` check detected accelerating superlinear work growth (`S1-04`).
    #[error(
        "benchmark `{name}` accelerated superlinearly: {first_ratio:.2}x -> {second_ratio:.2}x (accel {acceleration:.2}x > {max_acceleration:.2}x)"
    )]
    SuperlinearAcceleration {
        /// Benchmark name.
        name: String,
        /// First step ratio (`8n / n`).
        first_ratio: f64,
        /// Second step ratio (`64n / 8n`).
        second_ratio: f64,
        /// Ratio `second_ratio / first_ratio.max(FACTOR)`.
        acceleration: f64,
        /// Maximum allowed acceleration `1.0 + tolerance`.
        max_acceleration: f64,
    },
    /// 3-point `(n, 8n, 64n)` check detected accelerating superlinear heap-byte growth (`A1-22`/`C1-10`).
    #[error(
        "benchmark `{name}` heap bytes accelerated superlinearly: {first_ratio:.2}x -> {second_ratio:.2}x (accel {acceleration:.2}x > {max_acceleration:.2}x)"
    )]
    SuperlinearBytesAcceleration {
        /// Benchmark name.
        name: String,
        /// First step byte ratio (`8n / n`).
        first_ratio: f64,
        /// Second step byte ratio (`64n / 8n`).
        second_ratio: f64,
        /// Ratio `second_ratio / first_ratio.max(FACTOR)`.
        acceleration: f64,
        /// Maximum allowed acceleration `1.0 + tolerance`.
        max_acceleration: f64,
    },
    /// Hardware PMU counters were required (`ZED_BENCH_REQUIRE_PMU=1`) but unavailable (`S1-06`).
    #[error(
        "benchmark `{name}` requires hardware PMU retired-instruction counters (ZED_BENCH_REQUIRE_PMU=1)"
    )]
    PmuUnavailable {
        /// Benchmark name.
        name: String,
    },
    /// Another scaling measurement is already running concurrently in this process (`S1-07`).
    #[error(
        "benchmark `{name}` detected concurrent measurement in the same process (run scaling tests with --test-threads=1)"
    )]
    ConcurrentMeasurement {
        /// Benchmark name.
        name: String,
    },
    /// Throughput logical unit count (`count_small` or `count_large`) was zero.
    #[error(
        "benchmark `{name}` throughput requires positive unit counts (got small={count_small}, large={count_large})"
    )]
    InvalidSize {
        /// Benchmark name.
        name: String,
        /// Small-run logical unit count.
        count_small: u64,
        /// Large-run logical unit count.
        count_large: u64,
    },
}
