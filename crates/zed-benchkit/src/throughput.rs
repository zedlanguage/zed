//! Zero-allocation per-unit throughput metrics derived from [`ScalingReport`].
//!
//! Computes instructions-per-unit and heap-bytes-per-unit ratios (`Elements`,
//! `Bytes`, `Flops`) purely from an existing [`ScalingReport`] without altering
//! `ScalingReport` fields or `HARD_LIMIT_RATIO`.

#![forbid(unsafe_code)]

use std::fmt;

use crate::{BenchError, ScalingReport, WorkMetric};

/// Logical throughput unit counted at small (`n`) and large (`8n`) scale points.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThroughputUnit {
    /// Discrete logical items processed (elements, records, keys, AST nodes).
    Elements,
    /// Raw byte volume processed.
    Bytes,
    /// Floating-point operations executed.
    Flops,
}

impl ThroughputUnit {
    /// Returns the plural display label for this unit (`"elements"`, `"bytes"`, `"flops"`).
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Elements => "elements",
            Self::Bytes => "bytes",
            Self::Flops => "flops",
        }
    }

    /// Returns the singular denominator suffix (`"elem"`, `"byte"`, `"flop"`).
    #[must_use]
    pub const fn per_unit_label(self) -> &'static str {
        match self {
            Self::Elements => "elem",
            Self::Bytes => "byte",
            Self::Flops => "flop",
        }
    }
}

impl fmt::Display for ThroughputUnit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// Zero-allocation per-unit work and heap-byte report computed from a [`ScalingReport`].
///
/// All fields are `Copy` so deriving throughput statistics inside a scaling harness
/// performs zero heap allocations (`BytesExpectation::ExpectZero`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ThroughputReport {
    /// Unit counted by `count_small` and `count_large`.
    pub unit: ThroughputUnit,
    /// Work metric carried over from the source [`ScalingReport`].
    pub metric: WorkMetric,
    /// Logical unit count processed at scale `n`.
    pub count_small: u64,
    /// Logical unit count processed at scale `8n`.
    pub count_large: u64,
    /// Measured work (retired instructions or wall nanos) per unit at scale `n`.
    pub instr_per_unit_small: f64,
    /// Measured work (retired instructions or wall nanos) per unit at scale `8n`.
    pub instr_per_unit_large: f64,
    /// Ratio `instr_per_unit_large / instr_per_unit_small` (`~1.0` for `O(n)`).
    pub per_unit_ratio: f64,
    /// Heap bytes allocated per unit at scale `n`.
    pub heap_bytes_per_unit_small: f64,
    /// Heap bytes allocated per unit at scale `8n`.
    pub heap_bytes_per_unit_large: f64,
}

impl ThroughputReport {
    /// Computes per-unit work and allocation throughput purely from `report` and
    /// positive logical unit counts `(count_small, count_large)`.
    ///
    /// Returns [`BenchError::InvalidSize`] when either count is zero (never producing
    /// `NaN` or `Inf`), and [`BenchError::ZeroMeasurement`] if `report.work_small == 0`.
    pub fn from_scaling(
        report: &ScalingReport,
        unit: ThroughputUnit,
        count_small: u64,
        count_large: u64,
    ) -> Result<Self, BenchError> {
        if count_small == 0 || count_large == 0 {
            return Err(BenchError::InvalidSize {
                name: report.name.clone(),
                count_small,
                count_large,
            });
        }
        if report.work_small == 0 || report.work_large == 0 {
            return Err(BenchError::ZeroMeasurement {
                name: report.name.clone(),
                work_small: report.work_small,
                work_large: report.work_large,
            });
        }
        let cs = count_small as f64;
        let cl = count_large as f64;
        let instr_per_unit_small = report.work_small as f64 / cs;
        let instr_per_unit_large = report.work_large as f64 / cl;
        let per_unit_ratio = instr_per_unit_large / instr_per_unit_small;
        let heap_bytes_per_unit_small = report.bytes_small as f64 / cs;
        let heap_bytes_per_unit_large = report.bytes_large as f64 / cl;
        Ok(Self {
            unit,
            metric: report.metric,
            count_small,
            count_large,
            instr_per_unit_small,
            instr_per_unit_large,
            per_unit_ratio,
            heap_bytes_per_unit_small,
            heap_bytes_per_unit_large,
        })
    }

    /// Returns the large-scale heap bytes allocated per logical unit.
    #[must_use]
    pub const fn heap_bytes_per_unit(&self) -> f64 {
        self.heap_bytes_per_unit_large
    }
}

impl fmt::Display for ThroughputReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let work_unit = match self.metric {
            WorkMetric::RetiredInstructions => "instr",
            WorkMetric::WallNanos => "ns",
        };
        let suffix = self.unit.per_unit_label();
        write!(
            f,
            "{:.2} -> {:.2} {work_unit}/{suffix} ({:.2}x), {:.2} bytes/{suffix}",
            self.instr_per_unit_small,
            self.instr_per_unit_large,
            self.per_unit_ratio,
            self.heap_bytes_per_unit_large,
        )
    }
}

impl ScalingReport {
    /// Derives a zero-allocation [`ThroughputReport`] from this scaling report.
    pub fn throughput(
        &self,
        unit: ThroughputUnit,
        count_small: u64,
        count_large: u64,
    ) -> Result<ThroughputReport, BenchError> {
        ThroughputReport::from_scaling(self, unit, count_small, count_large)
    }
}
