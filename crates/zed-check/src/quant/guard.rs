//! Static `storageOnly` carrier guard, AMD CDNA3 `fnuz` non-aliasing checks,
//! deterministic `#stochastic(seed:)` enforcement, and precision-lattice bridge
//! (`design/04-05 §6.1–§6.2`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_span::Span;
use zed_types::quant::{QuantElem, QuantSpec, QuantTypeError};

use crate::inexact::PrecisionLevel;

use super::{
    E_FIXED_OVERFLOW, E_QUANT_FORMAT_MISMATCH, E_QUANT_INVALID_SPEC,
    E_QUANT_STOCHASTIC_SEED_REQUIRED, E_QUANT_STORAGE_ONLY,
};

/// Scalar/elementwise arithmetic operator checked against `storageOnly` carriers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QuantArithOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `//`
    IntDiv,
    /// `%`
    Mod,
    /// `^`
    Pow,
    /// Unary `-`
    Neg,
}

impl QuantArithOp {
    /// Surface operator spelling for diagnostics and repairs.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::IntDiv => "//",
            Self::Mod => "%",
            Self::Pow => "^",
            Self::Neg => "-",
        }
    }
}

/// Checks direct scalar/elementwise arithmetic on quantized values (`design/04-05 §6.2`).
///
/// - Rejects any `storageOnly` carrier (`#i1`, `#t1_58`, `#i2`, `#u2`, `#i4`, `#u4`,
///   `#fp4_e2m1`, `#fp6_e2m3`, `#fp6_e3m2`, `#e8m0`) with `E_QUANT_STORAGE_ONLY` and
///   explicit `f32(x)` / `f16(x)` / fused `matmul`/`dot` repairs.
/// - Rejects non-aliasing formats (including AMD CDNA3 `#fp8_e4m3fnuz` vs `#fp8_e4m3`
///   and `#fp8_e5m2fnuz` vs `#fp8_e5m2`) with `E_QUANT_FORMAT_MISMATCH`.
/// - Returns [`PrecisionLevel::Quantized`] for valid compute-capable arithmetic.
pub fn check_quant_scalar_op(
    op: QuantArithOp,
    lhs: QuantSpec,
    rhs: Option<QuantSpec>,
    span: Span,
) -> Result<PrecisionLevel, Box<DiagDoc>> {
    if lhs.is_storage_only() {
        return Err(Box::new(diag_storage_only(op, lhs.elem, span)));
    }
    if let Some(r) = rhs {
        if r.is_storage_only() {
            return Err(Box::new(diag_storage_only(op, r.elem, span)));
        }
        check_quant_assign_or_call_compat(r, lhs, span)?;
    }
    Ok(PrecisionLevel::Quantized)
}

/// Enforces strict format compatibility and AMD CDNA3 `fnuz` non-aliasing (`§6.2`).
pub fn check_quant_assign_or_call_compat(
    actual: QuantSpec,
    expected: QuantSpec,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if !actual.elem.is_aliasing_compatible(expected.elem) {
        return Err(Box::new(diag_format_mismatch(
            actual.elem,
            expected.elem,
            span,
        )));
    }
    if actual.scale != expected.scale {
        return Err(Box::new(
            DiagDoc::error(
                E_QUANT_FORMAT_MISMATCH,
                span,
                format!(
                    "quantized scale mismatch: found `{}`, expected `{}`",
                    actual.scale, expected.scale
                ),
            )
            .with_note("quantized carriers with distinct block/channel scale descriptors never alias implicitly")
            .with_repair(
                RepairOption::single(
                    span,
                    "f32(x).quantize(to: Target)",
                    "dequantize explicitly and re-quantize into the target scale layout",
                )
                .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
            ),
        ));
    }
    Ok(())
}

/// Validates fused quantized `matmul` / `dot` operands (`storageOnly` sub-byte formats
/// ARE permitted here; scale-only `#e8m0` and non-aliasing CDNA3 `fnuz` mixes are rejected).
pub fn check_quant_fused_matmul(
    lhs: QuantSpec,
    rhs: QuantSpec,
    span: Span,
) -> Result<PrecisionLevel, Box<DiagDoc>> {
    if lhs.elem == QuantElem::E8M0 || rhs.elem == QuantElem::E8M0 {
        return Err(Box::new(
            DiagDoc::error(
                E_QUANT_STORAGE_ONLY,
                span,
                "scale-only carrier `#e8m0` cannot be used directly as a `matmul`/`dot` operand",
            )
            .with_note("attach `#e8m0` as the block scale inside `Quant(elem: ..., scale: #mx(block: 32, type: #e8m0))`"),
        ));
    }
    if is_cdna3_fnuz_conflict(lhs.elem, rhs.elem) {
        return Err(Box::new(diag_format_mismatch(lhs.elem, rhs.elem, span)));
    }
    Ok(PrecisionLevel::Quantized)
}

/// Validates explicit dequantization (`f32(x)`, `f16(x)`, `bf16(x)`, `f64(x)`), returning
/// [`PrecisionLevel::Quantized`] to keep provenance tracked in the precision lattice (`§3.1.5`).
pub fn check_quant_dequant(
    src: QuantSpec,
    target_float: &str,
    span: Span,
) -> Result<PrecisionLevel, Box<DiagDoc>> {
    if !matches!(target_float, "f32" | "f16" | "bf16" | "f64") {
        return Err(Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            format!(
                "cannot dequantize `{}` into non-float carrier `{target_float}`",
                src.elem
            ),
        )));
    }
    Ok(PrecisionLevel::Quantized)
}

/// Enforces that `#stochastic(seed:)` carries an explicit deterministic seed (`§6.2`).
pub fn check_stochastic_rounding_seed(has_seed: bool, span: Span) -> Result<(), Box<DiagDoc>> {
    if has_seed {
        return Ok(());
    }
    Err(diag_stochastic_seed_required(span))
}

pub(super) fn diag_stochastic_seed_required(span: Span) -> Box<DiagDoc> {
    Box::new(
        DiagDoc::error(
            E_QUANT_STOCHASTIC_SEED_REQUIRED,
            span,
            "`#stochastic` rounding requires an explicit deterministic `seed:` argument",
        )
        .with_note("deterministic replay requires combining an explicit `u64` seed with element keypath coordinates (`design/04-05 §6.2`)")
        .with_repair(
            RepairOption::single(
                span,
                "#stochastic(seed: seed)",
                "pass an explicit deterministic `seed:` parameter",
            )
            .with_safety(RepairSafety::ApiChanging),
        ),
    )
}

/// Converts a `zed-types` [`QuantTypeError`] into a structured [`DiagDoc`] with repairs.
#[must_use]
pub fn quant_type_error_to_diag(err: &QuantTypeError, span: Span) -> DiagDoc {
    match err {
        QuantTypeError::SignedMissingSignBit { .. }
        | QuantTypeError::InvalidFixedWidth { .. }
        | QuantTypeError::UnknownQuantElem { .. }
        | QuantTypeError::InvalidBlockSize { .. }
        | QuantTypeError::InvalidMxSpec { .. }
        | QuantTypeError::InvalidNvFp4Spec { .. }
        | QuantTypeError::ScaleOnlyElemNestedScale => {
            DiagDoc::error(E_QUANT_INVALID_SPEC, span, err.to_string())
        }
        QuantTypeError::FixedValueOverflow { .. } => {
            DiagDoc::error(E_FIXED_OVERFLOW, span, err.to_string())
        }
        QuantTypeError::AmbiguousFormatAlias { canonical, .. } => {
            DiagDoc::error(E_QUANT_INVALID_SPEC, span, err.to_string()).with_repair(
                RepairOption::single(
                    span,
                    format!("#{canonical}"),
                    format!("replace ambiguous alias with explicit `#{canonical}`"),
                )
                .with_safety(RepairSafety::BehaviorPreserving),
            )
        }
        QuantTypeError::MissingStochasticSeed => {
            DiagDoc::error(E_QUANT_STOCHASTIC_SEED_REQUIRED, span, err.to_string()).with_repair(
                RepairOption::single(
                    span,
                    "#stochastic(seed: seed)",
                    "supply an explicit deterministic `seed:`",
                )
                .with_safety(RepairSafety::ApiChanging),
            )
        }
    }
}

/// Rejects direct builtin scalar function/method calls (e.g., `abs(a)`, `min(a, b)`)
/// on a `storageOnly` quantized carrier (`design/04-05 §6.2`).
pub(super) fn diag_quant_storage_only_call(callee: &str, spec: QuantSpec, span: Span) -> DiagDoc {
    DiagDoc::error(
        E_QUANT_STORAGE_ONLY,
        span,
        format!(
            "direct scalar call `{callee}` is rejected on `storageOnly` quantized carrier `{}` (`design/04-05 §6.2`)",
            spec.elem
        ),
    )
    .with_note("sub-byte and scale-only carriers (`#i1`, `#t1_58`, `#i2`, `#i4`, `#fp4_e2m1`, `#fp6_*`, `#e8m0`) forbid scalar arithmetic; dequantize with `f32(x)` or use fused `matmul`/`dot`")
    .with_repair(
        RepairOption::single(
            span,
            format!("{callee}(f32(x))"),
            "dequantize explicitly with `f32(...)` before scalar operations",
        )
        .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
    )
}

fn diag_storage_only(op: QuantArithOp, elem: QuantElem, span: Span) -> DiagDoc {
    let op_s = op.as_str();
    let f32_fix = if op == QuantArithOp::Neg {
        "-f32(x)".to_owned()
    } else {
        format!("f32(lhs) {op_s} f32(rhs)")
    };
    let f16_fix = if op == QuantArithOp::Neg {
        "-f16(x)".to_owned()
    } else {
        format!("f16(lhs) {op_s} f16(rhs)")
    };
    DiagDoc::error(
        E_QUANT_STORAGE_ONLY,
        span,
        format!(
            "direct scalar `{op_s}` is rejected on `storageOnly` quantized carrier `{elem}` (`design/04-05 §6.2`)"
        ),
    )
    .with_note("sub-byte and scale-only carriers (`#i1`, `#t1_58`, `#i2`, `#i4`, `#fp4_e2m1`, `#fp6_*`, `#e8m0`) forbid scalar arithmetic to prevent slow emulation or silent precision loss")
    .with_repair(
        RepairOption::single(span, f32_fix, "dequantize explicitly with `f32(...)`")
            .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
    )
    .with_repair(
        RepairOption::single(span, f16_fix, "dequantize explicitly with `f16(...)`")
            .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
    )
    .with_repair(
        RepairOption::single(
            span,
            "a.matmul(b)",
            "use fused quantized `matmul` or `dot` kernel lowering",
        )
        .with_safety(RepairSafety::BehaviorPreserving),
    )
}

fn diag_format_mismatch(actual: QuantElem, expected: QuantElem, span: Span) -> DiagDoc {
    let mut doc = DiagDoc::error(
        E_QUANT_FORMAT_MISMATCH,
        span,
        format!("incompatible quantized carriers: `{actual}` cannot silently alias `{expected}`"),
    );
    if is_cdna3_fnuz_conflict(actual, expected) {
        let a_info = actual.info();
        let e_info = expected.info();
        doc = doc.with_note(format!(
            "AMD CDNA3 unsigned-zero `fnuz` formats never alias IEEE/OCP FP8: `{actual}` has exponent bias {} (signed zero: {}) vs `{expected}` bias {} (signed zero: {}); `fnuz` encodes NaN at `0x80` with no `-0.0` or infinities (`design/04-05 §6.2`)",
            a_info.exp_bias, a_info.has_signed_zero, e_info.exp_bias, e_info.has_signed_zero
        ));
    }
    doc.with_repair(
        RepairOption::single(
            span,
            format!("f32(x).quantize(to: Quant(elem: {expected}))"),
            format!("explicitly dequantize and re-quantize to `{expected}`"),
        )
        .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
    )
}

const fn is_cdna3_fnuz_conflict(a: QuantElem, b: QuantElem) -> bool {
    (a.is_cdna3_fnuz() || b.is_cdna3_fnuz()) && (a as u8) != (b as u8)
}
