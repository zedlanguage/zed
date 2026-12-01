//! Static prefix-scan typing (`scan`, `scanLeft`, `scanInclusive`, `scanExclusive`),
//! automatic semiring-affine recurrence & multi-accumulator tupling synthesis,
//! `ScanFSM` finite-state combiner lifting, monotonic `OrderRelation`
//! preservation, and structured refusal diagnostics (`R3-02b2`).

use zed_hash::FastHashMap;
use zed_syntax::ast::ExprId;
use zed_zir::ScanPlan;

mod affine;
mod ast_util;
mod carrier;
mod check;
mod check_ty;
mod diag;
mod matrix;
mod order_prop;
mod synth;
mod tupling;

pub use carrier::{finite_state_cardinality, scalar_carrier_of_type};
pub use check::{ScanMethodKind, parse_scan_method_name};
pub use diag::{E_SCAN_MISSING_IDENTITY, E_SCAN_NON_ASSOCIATIVE, E_SCAN_UNLIFTED_ATOMS};
pub use order_prop::{ScanOrderInputs, derive_scan_output_order};
pub use synth::{ScanRefusalReason, ScanStrategyOverride, ScanSynthCtx, synthesize_scan_combiner};

pub(crate) use check::{expected_scan_method_param_types, try_check_scan_method};

use crate::env::TypedUnit;
use crate::order::SeqOrderFact;

/// Checked prefix-scan plan attaching the canonical content-addressed ZIR
/// [`ScanPlan`], propagated static output [`SeqOrderFact`], and any algebraic
/// refusal reason when exact parallel combiner synthesis could not discharge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedScanPlan {
    /// Canonical content-addressed ZIR prefix-scan descriptor.
    pub plan: ScanPlan,
    /// Derived static output sequence order fact propagated into `env.orders`.
    pub output_order: SeqOrderFact,
    /// Concrete refusal reason when exact associative synthesis did not discharge.
    pub refusal: Option<ScanRefusalReason>,
    /// Deterministic explanation of the selected strategy or refusal.
    pub rationale: String,
    /// `true` iff the caller explicitly supplied `#parallel`, `#canonicalTree`, or `#sequential`.
    pub explicit_strategy: bool,
}

/// Per-unit checked prefix-scan plan table stored on [`crate::TypeEnv`] and
/// moved immutably into [`TypedUnit`].
#[derive(Clone, Debug, Default)]
pub(crate) struct ScanTable {
    plans: FastHashMap<ExprId, CheckedScanPlan>,
}

impl ScanTable {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn record_plan(&mut self, expr: ExprId, plan: CheckedScanPlan) {
        self.plans.insert(expr, plan);
    }

    pub(crate) fn plan(&self, expr: ExprId) -> Option<&CheckedScanPlan> {
        self.plans.get(&expr)
    }
}

impl TypedUnit {
    /// Returns the checked prefix-scan plan recorded for expression `expr`, if any.
    #[must_use]
    pub fn scan_plan(&self, expr: ExprId) -> Option<&CheckedScanPlan> {
        self.scans.plan(expr)
    }

    /// Returns the canonical ZIR [`ScanPlan`] recorded for expression `expr`, if any.
    #[must_use]
    pub fn zir_scan_plan(&self, expr: ExprId) -> Option<&ScanPlan> {
        self.scans.plan(expr).map(|p| &p.plan)
    }
}
