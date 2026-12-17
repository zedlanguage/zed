//! Plan, operation, PWL LUT table, codegen inspection, and fail-closed error
//! model types for `R7-02b/approx-math`.

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::CodegenError;
use crate::strategy::TargetKind;

use super::types::{
    ApproxDomain, ApproxFloatKind, BilinearKernelKind, NewtonFuncKind, NewtonStrategy,
    PolyEvalScheme, RemezFuncKind,
};

/// Precomputed uniform piecewise-linear (PWL) LUT packed as interleaved
/// `[y0_0, dy_0, y0_1, dy_1, ...]` so one pointer passes the table into JIT IR.
#[derive(Clone, Debug, PartialEq)]
pub struct PwlTable {
    /// Domain lower endpoint `lo`.
    pub lo: f64,
    /// Domain upper endpoint `hi`.
    pub hi: f64,
    /// Reciprocal segment width `segments / (hi - lo)`.
    pub inv_step: f64,
    /// Power-of-two segment count (`4..=4096`).
    pub segments: u32,
    /// Interleaved `(y0, dy)` pairs in `f64` (length `2 * segments`).
    pub entries_f64: Vec<f64>,
    /// Interleaved `(y0, dy)` pairs in `f32` (length `2 * segments`).
    pub entries_f32: Vec<f32>,
}

/// Lowered operation encoded inside a validated [`ApproxMathPlan`].
#[derive(Clone, Debug, PartialEq)]
pub enum ApproxMathOp {
    /// Vectorized Remez minimax polynomial (Horner or Estrin) with optional
    /// domain-aware range-reduction elision.
    RemezPoly {
        /// Target elementary function.
        func: RemezFuncKind,
        /// IEEE float carrier (`F64` or `F32`).
        float_kind: ApproxFloatKind,
        /// Verified input interval `[lo, hi]`.
        domain: ApproxDomain,
        /// `true` iff `domain` fits inside the primary interval and range reduction is elided.
        elide_range_reduction: bool,
        /// Polynomial degree (`2..=7`).
        degree: u8,
        /// IEEE 754 `f64` bit patterns of coefficients `[c_0, ..., c_degree]`.
        coeffs_bits: Vec<u64>,
        /// Evaluation schedule (`Horner` or `Estrin`).
        scheme: PolyEvalScheme,
        /// Conservative proved maximum absolute error over `domain`.
        proved_max_abs_err: f64,
        /// Conservative proved maximum relative error over `domain` (`INFINITY` if zero-crossing).
        proved_max_rel_err: f64,
    },
    /// Vectorized piecewise-linear (PWL) LUT with `(h^2/8)*M_2` proved error bound.
    PwlLut {
        /// Target elementary function.
        func: RemezFuncKind,
        /// IEEE float carrier (`F64` or `F32`).
        float_kind: ApproxFloatKind,
        /// Verified input interval `[lo, hi]`.
        domain: ApproxDomain,
        /// Synthesized interleaved LUT table.
        table: PwlTable,
        /// Conservative proved maximum absolute error over `domain`.
        proved_max_abs_err: f64,
    },
    /// Vectorized Newton–Raphson seed + `0/1/2` refinement steps (or native exact IEEE fallback).
    NewtonRefine {
        /// Target function (`Rcp`, `Rsqrt`, `Sqrt`).
        func: NewtonFuncKind,
        /// IEEE float carrier (`F64` or `F32`).
        float_kind: ApproxFloatKind,
        /// Selected refinement count or exact fallback.
        strategy: NewtonStrategy,
        /// Proved maximum relative error on positive/non-zero finite inputs.
        proved_max_rel_err: f64,
    },
    /// Native Cranelift exact-ring or `@approx`-gated bilinear multiplication kernel.
    Bilinear {
        /// Bilinear kernel variant.
        kind: BilinearKernelKind,
        /// Explicit `@approx` opt-in (required for floating-point Strassen).
        approx_opt_in: bool,
    },
}

/// Content-addressed, target-validated `@approx` math & bilinear codegen plan.
#[derive(Clone, Debug, PartialEq)]
pub struct ApproxMathPlan {
    /// Exported C-ABI kernel symbol name.
    pub symbol: String,
    /// Exhaustive target architecture profile checked during planning.
    pub target: TargetKind,
    /// Lowered `@approx` math or bilinear operation.
    pub op: ApproxMathOp,
    /// Whether `@cryptosafe` restrictions apply.
    pub is_cryptosafe: bool,
    /// Deterministic BLAKE3 digest over symbol, target, guard flags, and op.
    pub plan_digest: [u8; 32],
}

/// Compiler-side read-only CLIF + native `vcode` inspection report for an [`ApproxMathPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApproxCodegenInspection {
    /// Exported kernel symbol name.
    pub symbol: String,
    /// Deterministic Cranelift CLIF SSA IR text.
    pub clif: String,
    /// Native Cranelift `vcode` machine-instruction disassembly.
    pub vcode: String,
    /// Compiled native machine-code size in bytes.
    pub code_bytes: usize,
    /// `true` iff CLIF contains native 128-bit SIMD vector types (`f64x2` / `f32x4`).
    pub uses_simd_types: bool,
    /// `true` iff CLIF contains native `fma` instructions (when ISA supports FMA).
    pub uses_native_fma: bool,
    /// `true` iff CLIF emits unaligned `notrap` loads/stores on 128-bit vector memory ops.
    pub has_unaligned_vec_mem: bool,
    /// `true` iff CLIF erroneously emits `trusted` on any 128-bit vector load/store (must be `false`).
    pub has_trusted_vec_mem: bool,
    /// Count of scalar `imul` / `fmul` instructions in CLIF (for bilinear mul-count audits).
    pub scalar_mul_count: usize,
}

/// Fail-closed validation, planning, compilation, and execution errors for `approx_math`.
#[derive(Clone, Debug, PartialEq, Error)]
pub enum ApproxMathError {
    /// Underlying Cranelift backend error.
    #[error("codegen backend error: {0}")]
    Codegen(#[from] CodegenError),
    /// Exported C-ABI symbol name is invalid.
    #[error("invalid kernel symbol: {reason}")]
    InvalidSymbol {
        /// Exact rejection reason.
        reason: &'static str,
    },
    /// `@approx` budget is non-finite or `<= 0`.
    #[error("invalid @approx budget {value}: must be finite and strictly positive")]
    InvalidBudget {
        /// Rejected budget value.
        value: f64,
    },
    /// `@approx` budget is strictly smaller than carrier unit roundoff `u`.
    #[error("@approx budget {budget:e} is below {float_kind:?} unit roundoff {unit_roundoff:e}")]
    BudgetBelowUnitRoundoff {
        /// Float carrier.
        float_kind: ApproxFloatKind,
        /// Rejected budget.
        budget: f64,
        /// Carrier unit roundoff `u`.
        unit_roundoff: f64,
    },
    /// Static input domain is non-finite, inverted, or degenerate for PWL synthesis.
    #[error("invalid @approx domain [{lo}, {hi}]")]
    InvalidDomain {
        /// Domain lower bound.
        lo: f64,
        /// Domain upper bound.
        hi: f64,
    },
    /// No admissible polynomial/PWL degree or segment count can prove the requested budget.
    #[error("proved approximation error {proved:e} exceeds requested @approx budget")]
    ErrorExceedsBudget {
        /// Tightest proved error achieved by available approximation tiers.
        proved: f64,
    },
    /// Strict IEEE float forbids silent fast bilinear / Strassen rewrites without `@approx`.
    #[error("strict IEEE float forbids bilinear kernel {kind:?} without explicit @approx opt-in")]
    StrictFloatBilinearForbidden {
        /// Rejected bilinear kernel.
        kind: BilinearKernelKind,
    },
    /// `@cryptosafe` forbids approximate floating-point math lowering.
    #[error("@cryptosafe forbids approximate floating-point math lowering")]
    CryptosafeApproxForbidden,
    /// Exhaustive target architecture profile does not support a required hardware feature.
    #[error("target {target:?} lacks required feature `{feature}`: {reason}")]
    TargetBlocker {
        /// Rejected target architecture.
        target: TargetKind,
        /// Missing hardware feature tag.
        feature: &'static str,
        /// Exact target-profile rejection reason.
        reason: &'static str,
    },
    /// Caller invoked an execution wrapper that does not match the compiled kernel op.
    #[error("compiled kernel `{symbol}` does not match requested execution variant `{expected}`")]
    KernelMismatch {
        /// Compiled kernel symbol.
        symbol: String,
        /// Expected execution variant.
        expected: &'static str,
    },
    /// Input/output slice lengths do not match kernel stride requirements.
    #[error("slice length mismatch: expected {expected}, got {got}")]
    SliceLengthMismatch {
        /// Expected element count.
        expected: usize,
        /// Actual element count.
        got: usize,
    },
}
