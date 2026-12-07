//! Static overflow checking for `Fixed(m, n)` / `UFixed(m, n)` via `zed-domains`
//! and static `storageOnly`, CDNA3 `fnuz` non-aliasing, and deterministic
//! `#stochastic(seed:)` guards for `Quant(elem, scale, rounding)`
//! (`R6-01b/fixed-quant`, `design/04-05 §5–§6`).
//!
//! Strictly iterative `O(|AST| + V + E)`, zero global state, `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

mod ast_call;
mod ast_check;
mod ast_walk;
mod ast_walk_sched;
mod fixed_check;
mod fixed_lower;
mod fixed_site;
mod fixed_witness;
mod guard;
mod parse_expr_spec;
mod parse_scale;
mod parse_ty;

use zed_diag::{DiagDoc, Severity};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_types::quant::{FixedSpec, QuantSpec};

pub use crate::error_bounds::E_FIXED_OVERFLOW;

pub use self::ast_check::{check_unit_fixed_quant, check_unit_fixed_quant_with_dead};
pub use self::fixed_check::{
    FixedCheckSummary, FixedExpr, check_fixed_overflow, derive_required_int_bits,
    float_domain_to_fixed_bounds, int_interval_to_fixed_bounds,
};
pub use self::guard::{
    QuantArithOp, check_quant_assign_or_call_compat, check_quant_dequant, check_quant_fused_matmul,
    check_quant_scalar_op, check_stochastic_rounding_seed, quant_type_error_to_diag,
};
pub use self::parse_ty::{QuantCarrierType, parse_ast_quant_or_fixed_type};

/// Permanent diagnostic code when direct scalar/elementwise arithmetic targets a
/// `storageOnly` quantized carrier (`#i1`, `#t1_58`, `#i2`, `#u2`, `#i4`, `#u4`,
/// `#fp4_e2m1`, `#fp6_e2m3`, `#fp6_e3m2`, `#e8m0`) (`design/04-05 §6.2`).
pub const E_QUANT_STORAGE_ONLY: &str = "E_QUANT_STORAGE_ONLY";
/// Permanent diagnostic code when incompatible or non-aliasing quantized formats
/// (such as AMD CDNA3 `#fp8_e4m3fnuz` vs `#fp8_e4m3`) are mixed (`design/04-05 §6.2`).
pub const E_QUANT_FORMAT_MISMATCH: &str = "E_QUANT_FORMAT_MISMATCH";
/// Permanent diagnostic code for malformed `Fixed`/`UFixed`/`Quant` descriptors (`§5–§6`).
pub const E_QUANT_INVALID_SPEC: &str = "E_QUANT_INVALID_SPEC";
/// Permanent diagnostic code when `#stochastic` rounding omits an explicit deterministic
/// `seed:` (`design/04-05 §6.2`).
pub const E_QUANT_STOCHASTIC_SEED_REQUIRED: &str = "E_QUANT_STOCHASTIC_SEED_REQUIRED";
/// Permanent diagnostic code when a `Fixed`/`UFixed` expression cannot be lowered into a
/// statically bounded arithmetic DAG (`design/04-05 §5`).
pub const E_FIXED_UNVERIFIED: &str = "E_FIXED_UNVERIFIED";

/// Unit-wide report emitted by [`check_unit_fixed_quant`].
#[derive(Clone, Debug, Default)]
pub struct QuantCheckReport {
    /// Validated `Fixed`/`UFixed` type aliases keyed by alias symbol (`O(1)` lookup).
    pub fixed_aliases: FastHashMap<SymId, FixedSpec>,
    /// Validated `Quant` type aliases keyed by alias symbol (`O(1)` lookup).
    pub quant_aliases: FastHashMap<SymId, QuantSpec>,
    /// Number of checked `Fixed`/`UFixed` sites (declarations and expressions).
    pub checked_fixed_sites: usize,
    /// Number of checked `Quant` sites (operations, calls, dequant, matmul, quantize).
    pub checked_quant_sites: usize,
    /// Structured diagnostics emitted across the unit.
    pub diagnostics: Vec<DiagDoc>,
}

impl QuantCheckReport {
    /// Returns `true` iff any error-severity diagnostic was emitted.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }

    /// Looks up a resolved `FixedSpec` type alias in `O(1)`.
    #[must_use]
    pub fn fixed_alias(&self, sym: SymId) -> Option<FixedSpec> {
        self.fixed_aliases.get(&sym).copied()
    }

    /// Looks up a resolved `QuantSpec` type alias in `O(1)`.
    #[must_use]
    pub fn quant_alias(&self, sym: SymId) -> Option<QuantSpec> {
        self.quant_aliases.get(&sym).copied()
    }
}
