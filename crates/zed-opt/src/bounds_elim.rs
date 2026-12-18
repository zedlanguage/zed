//! Loop-range `0 <= i < arr.len` bounds-check and `#outOfBounds` `ElseHandle` elimination.
//!
//! Strictly iterative `O(|V| + |E|)`, `#![forbid(unsafe_code)]` middle-end pass that:
//! 1. Proves `0 <= idx < arr.len` across `Theta` induction variables, `Gamma` guards,
//!    `min(a.len, b.len)` bounds, affine offsets (`i + c`, `i - c`), length-preserving
//!    `ArraySet` recurrences, and statically known-length arrays.
//! 2. Eliminates dead `#outOfBounds` `ElseHandle` wrappers whose body solely performs
//!    proved-in-bounds `ArrayGet` / `ArraySet` (plus total atom-free arithmetic) on
//!    provably non-atom `Array` receivers, splicing the body directly into the enclosing
//!    region and compacting away dead handler regions.
//! 3. Fails closed whenever `@cryptosafe` applies, `idx` could be `< 0` or `>= arr.len`,
//!    the array length could be mutated (e.g. `ArrayPush` / `ArrayPop`), or any operand
//!    or array element could carry an `Atom`.

#![forbid(unsafe_code)]

mod analyze;
mod guards;
mod rewrite;
#[cfg(test)]
mod tests;
mod theta;

use zed_zir::{ZirError, ZirModule, validate_module};

use self::analyze::collect_elide_plans;
use self::rewrite::apply_elide_plans;

/// Summary counters returned by [`eliminate_bounds_checks`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BoundsElimReport {
    /// Number of `ElseHandle` nodes inspected outside `@cryptosafe` regions.
    pub else_handles_inspected: usize,
    /// Number of `#outOfBounds` `ElseHandle` wrappers eliminated and spliced directly.
    pub elided_else_handles: usize,
    /// Number of proved-in-bounds `ArrayGet` / `ArraySet` operations inside elided wrappers.
    pub proved_array_ops: usize,
    /// Number of `ElseHandle` sites skipped because they reside in `@cryptosafe` regions.
    pub cryptosafe_skipped: usize,
}

impl BoundsElimReport {
    /// Returns `true` if at least one `ElseHandle` wrapper was eliminated.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.elided_else_handles > 0
    }
}

/// Eliminates provably dead `#outOfBounds` `ElseHandle` wrappers in `O(|V| + |E|)` time,
/// validating structural ZIR invariants before and after rewriting.
///
/// # Errors
/// Returns [`ZirError`] if the module fails structural validation.
pub fn eliminate_bounds_checks(module: &mut ZirModule) -> Result<BoundsElimReport, ZirError> {
    validate_module(module)?;
    let report = eliminate_bounds_checks_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Eliminates provably dead `#outOfBounds` `ElseHandle` wrappers on an already-validated
/// [`ZirModule`] in strictly iterative `O(|V| + |E|)` time.
pub(crate) fn eliminate_bounds_checks_validated(module: &mut ZirModule) -> BoundsElimReport {
    let (plans, mut report) = collect_elide_plans(module);
    if plans.is_empty() {
        return report;
    }
    if !apply_elide_plans(module, &plans) {
        report.elided_else_handles = 0;
        report.proved_array_ops = 0;
    }
    report
}
