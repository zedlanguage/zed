//! Debug-only `--debug-nan-origin` numerical stage provenance inspector
//! (`R9-01b/live-debug`, `design/06-01 §1.4`).
//!
//! Strictly obeys `P13(2)`:
//! - When `config.enabled == false`, every entrypoint returns in `O(1)` with
//!   strictly `0` heap allocations (`BytesExpectation::ExpectZero`).
//! - Never alters release ZIR, codegen, or observable program values.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_syntax::SyntaxMode;
use zed_zir::NodeId;

use super::nan_trace::trace_module_entry;
use crate::agent_json::JsonWriter;
use crate::live_debug::LiveDebugError;
use crate::pipeline::{CompileConfig, CompiledUnit, compile_source_with_mode};

/// IEEE-754 binary64 value classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatClass {
    /// Finite normal non-zero value.
    Normal,
    /// Signed or unsigned zero (`+0.0` or `-0.0`).
    Zero,
    /// Non-zero subnormal (denormal) value.
    Subnormal,
    /// Positive or negative infinity.
    Inf,
    /// Quiet or signaling NaN (canonicalized to `CANON_NAN_BITS`).
    Nan,
}

impl FloatClass {
    /// Classifies an IEEE-754 `f64` value in `O(1)` with zero allocation.
    #[inline]
    #[must_use]
    pub fn classify(x: f64) -> Self {
        if x.is_nan() {
            Self::Nan
        } else if x.is_infinite() {
            Self::Inf
        } else if x == 0.0 {
            Self::Zero
        } else if x.is_subnormal() {
            Self::Subnormal
        } else {
            Self::Normal
        }
    }

    /// Canonical lowercase label for plain-text and JSON provenance output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Normal => "normal",
            Self::Zero => "zero",
            Self::Subnormal => "subnormal",
            Self::Inf => "inf",
            Self::Nan => "nan",
        }
    }
}

/// Configuration for `--debug-nan-origin` numerical provenance inspection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NanOriginConfig {
    /// When `false`, provenance inspection is completely bypassed (`O(1)`, `0 B`).
    pub enabled: bool,
    /// Also record the first non-NaN numerical anomaly (`Inf` or `Subnormal`).
    pub track_anomalies: bool,
    /// Step bound preventing infinite loops during debug tracing.
    pub max_steps: u64,
}

impl Default for NanOriginConfig {
    fn default() -> Self {
        Self::disabled()
    }
}

impl NanOriginConfig {
    /// Disabled release-mode configuration (`O(1)`, `0` heap allocations).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            track_anomalies: false,
            max_steps: 0,
        }
    }

    /// Enabled debug-only configuration tracking both first NaN and first anomaly.
    #[must_use]
    pub const fn enabled() -> Self {
        Self {
            enabled: true,
            track_anomalies: true,
            max_steps: 250_000,
        }
    }
}

/// Pinpointed origin record of the first NaN or numerical anomaly stage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NanStageOrigin {
    /// Zero-based dynamic numerical stage counter where the event first appeared.
    pub stage_index: usize,
    /// Enclosing Zed function name.
    pub func_name: String,
    /// Originating ZIR node handle.
    pub node_id: NodeId,
    /// Canonical numerical operation label (`"add"`, `"sub"`, `"mul"`, `"div"`, ...).
    pub op_label: &'static str,
    /// 1-based source line (`0` if synthetic).
    pub line: usize,
    /// 1-based source column (`0` if synthetic).
    pub col: usize,
    /// Canonical keypath address (`fn:<name>/r<rid>/n<nid>`).
    pub keypath: String,
    /// IEEE-754 bits of first operand (canonicalized NaN).
    pub in_a_bits: u64,
    /// IEEE-754 bits of second operand (`0` for unary ops).
    pub in_b_bits: u64,
    /// IEEE-754 bits of output (canonicalized NaN).
    pub out_bits: u64,
    /// Classification of operand A.
    pub in_a_class: FloatClass,
    /// Classification of operand B.
    pub in_b_class: FloatClass,
    /// Classification of output.
    pub out_class: FloatClass,
}

/// Complete output of `--debug-nan-origin` numerical provenance inspection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NanOriginReport {
    /// `true` iff `--debug-nan-origin` tracing was active.
    pub enabled: bool,
    /// Total dynamic numerical stages evaluated (`0` when disabled).
    pub stages_evaluated: usize,
    /// Canonical IEEE-754 bits of the entry return value if floating-point.
    pub final_bits: Option<u64>,
    /// Classification of the entry return value if floating-point.
    pub final_class: Option<FloatClass>,
    /// Exact first stage where a `NaN` originated from non-NaN inputs (or literal `NaN`).
    pub first_nan: Option<NanStageOrigin>,
    /// Exact first stage where an `Inf` or `Subnormal` anomaly originated.
    pub first_anomaly: Option<NanStageOrigin>,
}

impl NanOriginReport {
    /// Zero-allocation report returned immediately when `--debug-nan-origin` is disabled.
    #[inline]
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            stages_evaluated: 0,
            final_bits: None,
            final_class: None,
            first_nan: None,
            first_anomaly: None,
        }
    }

    /// Renders a concise plain-text diagnostic line for CLI stderr/output.
    #[must_use]
    pub fn render_plain(&self, label: &str) -> String {
        if !self.enabled {
            return String::new();
        }
        if let Some(nan) = &self.first_nan {
            let mut out = String::new();
            let _ = write!(
                out,
                "nan-origin[debug]: first NaN in `{label}` at {} ({}:{}) op={} stage={} \
                 in_a=0x{:016x}({}) in_b=0x{:016x}({}) out=0x{:016x}({})",
                nan.keypath,
                nan.line,
                nan.col,
                nan.op_label,
                nan.stage_index,
                nan.in_a_bits,
                nan.in_a_class.as_str(),
                nan.in_b_bits,
                nan.in_b_class.as_str(),
                nan.out_bits,
                nan.out_class.as_str(),
            );
            return out;
        }
        format!(
            "nan-origin[debug]: clean finite result in `{label}` (stages={}, nan-origins=0)",
            self.stages_evaluated
        )
    }

    /// Renders a strict RFC-8259 JSON report (`schema = "zed.debug.nan_origin.v1"`).
    #[must_use]
    pub fn render_json(&self) -> String {
        let mut w = JsonWriter::with_capacity(384);
        w.begin_obj();
        w.field_str("schema", "zed.debug.nan_origin.v1");
        w.field_bool("enabled", self.enabled);
        w.field_usize("stages_evaluated", self.stages_evaluated);
        w.field_bool("nan_detected", self.first_nan.is_some());
        if let Some(cls) = self.final_class {
            w.field_str("final_class", cls.as_str());
        } else {
            w.field_raw("final_class", "null");
        }
        write_origin_opt(&mut w, "first_nan", self.first_nan.as_ref());
        write_origin_opt(&mut w, "first_anomaly", self.first_anomaly.as_ref());
        w.end_obj();
        w.finish()
    }
}

fn write_origin_opt(w: &mut JsonWriter, field: &str, opt: Option<&NanStageOrigin>) {
    let Some(o) = opt else {
        w.field_raw(field, "null");
        return;
    };
    w.begin_field_obj(field);
    w.field_usize("stage_index", o.stage_index);
    w.field_str("func", &o.func_name);
    w.field_u64("node_id", u64::from(o.node_id.0));
    w.field_str("op", o.op_label);
    w.field_usize("line", o.line);
    w.field_usize("col", o.col);
    w.field_str("keypath", &o.keypath);
    w.field_str("in_a_class", o.in_a_class.as_str());
    w.field_str("in_b_class", o.in_b_class.as_str());
    w.field_str("out_class", o.out_class.as_str());
    w.field_str("in_a_hex", &format!("0x{:016x}", o.in_a_bits));
    w.field_str("in_b_hex", &format!("0x{:016x}", o.in_b_bits));
    w.field_str("out_hex", &format!("0x{:016x}", o.out_bits));
    w.end_obj();
}

/// Strictly `O(1)` zero-allocation fast-path guard checked when `--debug-nan-origin`
/// is disabled (`0` heap allocations regardless of program/stage count).
#[inline]
#[must_use]
pub const fn nan_origin_fast_bypass(config: NanOriginConfig, _stage_count: usize) -> bool {
    !config.enabled
}

/// Runs `--debug-nan-origin` numerical provenance inspection on a compiled unit.
///
/// Strictly `O(1)` with **zero heap allocations** when `!config.enabled`.
pub fn inspect_nan_origin_unit(
    unit: &CompiledUnit,
    config: NanOriginConfig,
) -> Result<NanOriginReport, LiveDebugError> {
    if !config.enabled {
        return Ok(NanOriginReport::disabled());
    }
    let Some(elab) = unit.elaborated() else {
        return Err(LiveDebugError::MissingZir);
    };
    let Some(entry) = elab.module.entry else {
        return Err(LiveDebugError::MissingEntry);
    };
    trace_module_entry(&elab.module, &unit.interner, &unit.sources, entry, config)
}

/// Compiles `source` under `mode` and runs `--debug-nan-origin` provenance inspection.
pub fn inspect_nan_origin_source(
    file_name: &str,
    source: &str,
    config: NanOriginConfig,
    mode: SyntaxMode,
) -> Result<NanOriginReport, LiveDebugError> {
    if !config.enabled {
        return Ok(NanOriginReport::disabled());
    }
    let unit = compile_source_with_mode(file_name, source, CompileConfig::default(), mode)?;
    if unit.has_errors() {
        return Err(LiveDebugError::CompileFailed {
            rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    inspect_nan_origin_unit(&unit, config)
}
