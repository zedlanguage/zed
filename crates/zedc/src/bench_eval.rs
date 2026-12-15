//! Scaling classification, `1x -> 8x` hardware-PMU & heap-allocation verdict
//! evaluation, and plain-text / JSON (`zedc.bench.v1`) reporting for `zedc bench`
//! and `zedc test --bench [--require-pmu]` (`R9-05/pmu-bench-cli`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use anyhow::{Result, bail};
use zed_driver::JsonWriter;

/// Scale factor (`n` vs `8 * n`).
pub(crate) const BENCH_FACTOR: usize = 8;
/// Preferred `1x -> 8x` ceiling for linear / `O(n log n)` workloads.
pub(crate) const PREFERRED_RATIO: f64 = 9.0;
/// Hard fail-closed `1x -> 8x` ceiling for linear / `O(n log n)` workloads.
pub(crate) const HARD_LIMIT_RATIO: f64 = 10.5;
/// Ceiling for `O(1)` fast-path benchmarks (`bench_o1_*`).
pub(crate) const O1_LIMIT_RATIO: f64 = 1.5;
/// Ceiling for `O(log n)` benchmarks (`bench_ologn_*`, `bench_log_*`).
pub(crate) const OLOGN_LIMIT_RATIO: f64 = 2.0;
/// Environment variable enforcing hardware PMU availability.
pub(crate) const REQUIRE_PMU_ENV: &str = "ZED_BENCH_REQUIRE_PMU";

/// Asymptotic complexity regime enforced for a discovered benchmark function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScalingClass {
    /// Constant-time `O(1)` fast path (`<= 1.5x`).
    O1,
    /// Logarithmic `O(log n)` path (`<= 2.0x`).
    OLogN,
    /// Linear `O(n)` or `O(n log n)` workload (`<= 9.0x` preferred, `< 10.5x` hard cap).
    Linear,
}

impl ScalingClass {
    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::O1 => "O(1)",
            Self::OLogN => "O(log n)",
            Self::Linear => "O(n)",
        }
    }
}

/// Heap-allocation expectation over a `1x -> 8x` benchmark pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BenchBytesPolicy {
    /// Both `n` and `8 * n` must allocate `0` bytes.
    ExpectZero,
    /// Both `n` and `8 * n` must allocate `> 0` bytes within the class scaling ceiling.
    MustAllocate,
    /// Zero or non-zero allocations allowed; non-zero must stay within the class scaling ceiling.
    Any,
}

/// CPU work metric used across a coupled `(n, 8n)` benchmark pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BenchMetric {
    /// Hardware retired user-space instructions via `zed-rt` PMU port.
    RetiredInstructions,
    /// Monotonic wall-clock nanoseconds fallback when PMU is unavailable and not required.
    WallNanos,
}

impl BenchMetric {
    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::RetiredInstructions => "pmu_instructions",
            Self::WallNanos => "wall_ns",
        }
    }
}

/// Fail-closed reason explaining why a scaling benchmark rejected.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum BenchFailReason {
    /// Hardware PMU counter was unavailable while `--require-pmu` was active.
    PmuUnavailable,
    /// Hardware PMU counter was kernel-multiplexed (`time_running != time_enabled`).
    PmuMultiplexed,
    /// Work count was zero at `n` or `8 * n`.
    ZeroWork { work_small: u64, work_large: u64 },
    /// Work ratio exceeded the class limit.
    WorkRegression { ratio: f64, limit: f64 },
    /// Allocated-byte ratio exceeded the scaling class limit (or `0 -> >0`).
    BytesRegression {
        bytes_small: u64,
        bytes_large: u64,
        ratio: f64,
    },
    /// Heap allocation occurred under `ExpectZero`.
    UnexpectedAllocation { bytes_small: u64, bytes_large: u64 },
    /// Zero heap bytes observed under `MustAllocate`.
    UnexpectedZeroBytes { bytes_small: u64, bytes_large: u64 },
    /// Benchmark leaked live RC heap objects (`live_objects() != 0`).
    HeapLeak { live_objects: u64 },
    /// Benchmark returned a runtime failure atom.
    RuntimeFailure { atom: String },
}

impl BenchFailReason {
    pub(crate) fn describe(&self) -> String {
        match self {
            Self::PmuUnavailable => "hardware PMU unavailable (--require-pmu active)".to_owned(),
            Self::PmuMultiplexed => {
                "hardware PMU multiplexed (time_running != time_enabled)".to_owned()
            }
            Self::ZeroWork {
                work_small,
                work_large,
            } => format!("zero measured work ({work_small} -> {work_large})"),
            Self::WorkRegression { ratio, limit } => {
                format!("work ratio {ratio:.2}x exceeded limit {limit:.1}x")
            }
            Self::BytesRegression {
                bytes_small,
                bytes_large,
                ratio,
            } => {
                format!(
                    "bytes ratio {ratio:.2}x ({bytes_small} -> {bytes_large} B) exceeded class limit"
                )
            }
            Self::UnexpectedAllocation {
                bytes_small,
                bytes_large,
            } => {
                format!("unexpected allocation under ExpectZero ({bytes_small} -> {bytes_large} B)")
            }
            Self::UnexpectedZeroBytes {
                bytes_small,
                bytes_large,
            } => format!("zero allocation under MustAllocate ({bytes_small} -> {bytes_large} B)"),
            Self::HeapLeak { live_objects } => {
                format!("heap leak detected ({live_objects} live objects)")
            }
            Self::RuntimeFailure { atom } => format!("runtime failure atom {atom}"),
        }
    }
}

/// Overall status of one evaluated `1x -> 8x` scaling benchmark.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum BenchVerdictStatus {
    /// Passed within preferred thresholds (`<= 9.0x` / `<= 1.5x` / `<= 2.0x`).
    PassPreferred,
    /// Passed `< 10.5x` hard cap while exceeding `9.0x` preferred target.
    PassHardCap,
    /// Failed closed with structured diagnostic reason.
    Fail(BenchFailReason),
}

impl BenchVerdictStatus {
    pub(crate) const fn is_pass(&self) -> bool {
        matches!(self, Self::PassPreferred | Self::PassHardCap)
    }
}

/// Measured report for one benchmark function.
#[derive(Clone, Debug)]
pub(crate) struct BenchCaseReport {
    pub(crate) name: String,
    pub(crate) class: ScalingClass,
    pub(crate) metric: BenchMetric,
    pub(crate) small_n: usize,
    pub(crate) large_n: usize,
    pub(crate) work_small: u64,
    pub(crate) work_large: u64,
    pub(crate) work_ratio: f64,
    pub(crate) bytes_small: u64,
    pub(crate) bytes_large: u64,
    pub(crate) bytes_ratio: Option<f64>,
    pub(crate) status: BenchVerdictStatus,
}

/// Aggregate report across all selected benchmarks in a `.zed` file.
#[derive(Clone, Debug)]
pub(crate) struct BenchSuiteReport {
    pub(crate) passed: usize,
    pub(crate) failed: usize,
    pub(crate) cases: Vec<BenchCaseReport>,
}

/// Classifies a `bench_*` function name into its expected `(ScalingClass, BenchBytesPolicy)`.
#[must_use]
pub(crate) fn classify_bench_name(name: &str) -> (ScalingClass, BenchBytesPolicy) {
    if name.starts_with("bench_o1_") || name == "bench_o1" {
        (ScalingClass::O1, BenchBytesPolicy::ExpectZero)
    } else if name.starts_with("bench_ologn_zero_") || name.starts_with("bench_log_zero_") {
        (ScalingClass::OLogN, BenchBytesPolicy::ExpectZero)
    } else if name.starts_with("bench_ologn_") || name.starts_with("bench_log_") {
        (ScalingClass::OLogN, BenchBytesPolicy::Any)
    } else if name.starts_with("bench_zero_") {
        (ScalingClass::Linear, BenchBytesPolicy::ExpectZero)
    } else if name.starts_with("bench_alloc_") {
        (ScalingClass::Linear, BenchBytesPolicy::MustAllocate)
    } else {
        (ScalingClass::Linear, BenchBytesPolicy::Any)
    }
}

/// Evaluates raw `(work, bytes)` pairs at `n` and `8 * n` against normative thresholds.
#[must_use]
pub(crate) fn evaluate_bench_scaling(
    small: (u64, u64),
    large: (u64, u64),
    class: ScalingClass,
    bytes_policy: BenchBytesPolicy,
) -> (f64, Option<f64>, BenchVerdictStatus) {
    let ((ws, bs), (wl, bl)) = (small, large);
    if ws == 0 || wl == 0 {
        return (
            0.0,
            None,
            BenchVerdictStatus::Fail(BenchFailReason::ZeroWork {
                work_small: ws,
                work_large: wl,
            }),
        );
    }
    let work_ratio = wl as f64 / ws as f64;
    let bytes_ratio = match (bs, bl) {
        (0, 0) => None,
        (0, _) => Some(f64::INFINITY),
        (s, l) => Some(l as f64 / s as f64),
    };
    if let Some(fail) = check_bytes_verdict(bs, bl, bytes_ratio, class, bytes_policy) {
        return (work_ratio, bytes_ratio, BenchVerdictStatus::Fail(fail));
    }
    let status = match class {
        ScalingClass::O1 => check_fixed_limit(work_ratio, O1_LIMIT_RATIO),
        ScalingClass::OLogN => check_fixed_limit(work_ratio, OLOGN_LIMIT_RATIO),
        ScalingClass::Linear => {
            if work_ratio >= HARD_LIMIT_RATIO {
                BenchVerdictStatus::Fail(BenchFailReason::WorkRegression {
                    ratio: work_ratio,
                    limit: HARD_LIMIT_RATIO,
                })
            } else if work_ratio > PREFERRED_RATIO
                || bytes_ratio.is_some_and(|r| r > PREFERRED_RATIO)
            {
                BenchVerdictStatus::PassHardCap
            } else {
                BenchVerdictStatus::PassPreferred
            }
        }
    };
    (work_ratio, bytes_ratio, status)
}

fn check_fixed_limit(ratio: f64, limit: f64) -> BenchVerdictStatus {
    if ratio <= limit {
        BenchVerdictStatus::PassPreferred
    } else {
        BenchVerdictStatus::Fail(BenchFailReason::WorkRegression { ratio, limit })
    }
}

const fn bytes_ratio_exceeded(class: ScalingClass, r: f64) -> bool {
    match class {
        ScalingClass::O1 => r > O1_LIMIT_RATIO,
        ScalingClass::OLogN => r > OLOGN_LIMIT_RATIO,
        ScalingClass::Linear => r >= HARD_LIMIT_RATIO,
    }
}

fn check_bytes_verdict(
    bs: u64,
    bl: u64,
    bytes_ratio: Option<f64>,
    class: ScalingClass,
    policy: BenchBytesPolicy,
) -> Option<BenchFailReason> {
    match policy {
        BenchBytesPolicy::ExpectZero if bs > 0 || bl > 0 => {
            Some(BenchFailReason::UnexpectedAllocation {
                bytes_small: bs,
                bytes_large: bl,
            })
        }
        BenchBytesPolicy::MustAllocate if bs == 0 || bl == 0 => {
            Some(BenchFailReason::UnexpectedZeroBytes {
                bytes_small: bs,
                bytes_large: bl,
            })
        }
        _ => bytes_ratio
            .filter(|&r| bytes_ratio_exceeded(class, r))
            .map(|ratio| BenchFailReason::BytesRegression {
                bytes_small: bs,
                bytes_large: bl,
                ratio,
            }),
    }
}

pub(crate) fn parse_require_pmu_flag(val: Option<&std::ffi::OsStr>) -> bool {
    val.is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

pub(crate) fn env_require_pmu() -> bool {
    parse_require_pmu_flag(std::env::var_os(REQUIRE_PMU_ENV).as_deref())
}

/// Validates that zero RC heap objects remain live after benchmark execution.
pub(crate) const fn check_zero_live_objects(
    live_objects: u64,
) -> std::result::Result<(), BenchFailReason> {
    if live_objects != 0 {
        return Err(BenchFailReason::HeapLeak { live_objects });
    }
    Ok(())
}

/// Renders a [`BenchSuiteReport`] in plain text or deterministic `zedc.bench.v1` JSON,
/// returning `Err` (fail-closed non-zero CLI exit) whenever `report.failed > 0`.
pub(crate) fn render_bench_report(report: &BenchSuiteReport, json: bool) -> Result<String> {
    let text = if json {
        render_bench_json(report)
    } else {
        render_bench_plain(report)
    };
    if report.failed > 0 {
        bail!("{text}");
    }
    Ok(text)
}

fn render_bench_json(report: &BenchSuiteReport) -> String {
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    w.field_str("schema", "zedc.bench.v1");
    w.field_u64("passed", report.passed as u64);
    w.field_u64("failed", report.failed as u64);
    w.begin_field_arr("cases");
    for c in &report.cases {
        w.begin_obj();
        w.field_str("name", &c.name);
        w.field_str("class", c.class.label());
        w.field_str("metric", c.metric.label());
        w.field_u64("small_n", c.small_n as u64);
        w.field_u64("large_n", c.large_n as u64);
        w.field_u64("work_small", c.work_small);
        w.field_u64("work_large", c.work_large);
        w.field_str("work_ratio", &format!("{:.3}", c.work_ratio));
        w.field_u64("bytes_small", c.bytes_small);
        w.field_u64("bytes_large", c.bytes_large);
        w.field_bool("passed", c.status.is_pass());
        let detail = match &c.status {
            BenchVerdictStatus::PassPreferred => "preferred".to_owned(),
            BenchVerdictStatus::PassHardCap => "hard_cap".to_owned(),
            BenchVerdictStatus::Fail(reason) => reason.describe(),
        };
        w.field_str("verdict", &detail);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn render_bench_plain(report: &BenchSuiteReport) -> String {
    let mut out = String::new();
    for c in &report.cases {
        let bytes_str = match c.bytes_ratio {
            Some(r) => format!("{} -> {} B ({r:.2}x)", c.bytes_small, c.bytes_large),
            None => "0 -> 0 B".to_owned(),
        };
        match &c.status {
            BenchVerdictStatus::PassPreferred => {
                let _ = writeln!(
                    out,
                    "PASS {} [{} {}] {}->{}: work {} -> {} ({:.2}x), bytes {bytes_str}",
                    c.name,
                    c.class.label(),
                    c.metric.label(),
                    c.small_n,
                    c.large_n,
                    c.work_small,
                    c.work_large,
                    c.work_ratio,
                );
            }
            BenchVerdictStatus::PassHardCap => {
                let _ = writeln!(
                    out,
                    "PASS(hard-cap) {} [{} {}] {}->{}: work {} -> {} ({:.2}x), bytes {bytes_str}",
                    c.name,
                    c.class.label(),
                    c.metric.label(),
                    c.small_n,
                    c.large_n,
                    c.work_small,
                    c.work_large,
                    c.work_ratio,
                );
            }
            BenchVerdictStatus::Fail(reason) => {
                let _ = writeln!(
                    out,
                    "FAIL {} [{} {}]: {}",
                    c.name,
                    c.class.label(),
                    c.metric.label(),
                    reason.describe(),
                );
            }
        }
    }
    let _ = write!(
        out,
        "bench result: {} passed, {} failed",
        report.passed, report.failed
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sublinear_classes_enforce_class_specific_bytes_ratio_ceilings() {
        // O(log n) with Any allows <= 2.0x allocation growth (e.g. persistent path copy)
        // and rejects linear 8.0x allocation growth.
        let (_, br_ok, st_ok) = evaluate_bench_scaling(
            (1000, 128),
            (1800, 256),
            ScalingClass::OLogN,
            BenchBytesPolicy::Any,
        );
        assert_eq!(br_ok, Some(2.0));
        assert_eq!(st_ok, BenchVerdictStatus::PassPreferred);

        let (_, _, st_bad) = evaluate_bench_scaling(
            (1000, 128),
            (1800, 1024),
            ScalingClass::OLogN,
            BenchBytesPolicy::Any,
        );
        assert!(matches!(
            st_bad,
            BenchVerdictStatus::Fail(BenchFailReason::BytesRegression {
                bytes_small: 128,
                bytes_large: 1024,
                ..
            })
        ));

        // O(1) with Any enforces <= 1.5x bytes ratio.
        assert_eq!(
            evaluate_bench_scaling(
                (1000, 64),
                (1200, 96),
                ScalingClass::O1,
                BenchBytesPolicy::Any,
            )
            .2,
            BenchVerdictStatus::PassPreferred
        );
        assert!(matches!(
            evaluate_bench_scaling(
                (1000, 64),
                (1200, 128),
                ScalingClass::O1,
                BenchBytesPolicy::Any,
            )
            .2,
            BenchVerdictStatus::Fail(BenchFailReason::BytesRegression { .. })
        ));
    }
}
