//! Profitability-guided counted `Theta` loop unrolling (`2x`/`4x` with exact
//! scalar remainder epilogue).
//!
//! Identifies pure scalar and array-reduction counted `Theta` loops (unit stride
//! `i' = i + 1`, loop-invariant bound `n`, small loop body `<= 40` ZIR nodes, no
//! inner loops, side effects, or escaping allocations) and unrolls them by `4x`
//! (`<= 20` body nodes) or `2x` (`21..=40` body nodes) with:
//! 1. A guarded bulk `Theta` loop (`i + U <= n`) executing `U` chained copies of
//!    the body per iteration.
//! 2. An exact guarded scalar remainder epilogue (`!has_bulk || i_mid < n`)
//!    preserving 100% bit-identical semantics for all `n` including `0, 1, 2, 3,
//!    4, 5, 7, 8, 9, 1000` and negative bounds.
//!
//! Enforces a strict module-wide code-size growth cap so `.text` never bloats
//! and stripped standalone AOT ELFs stay well under `< 1 MB`.

#![forbid(unsafe_code)]

mod analyze;
mod rewrite;
#[cfg(test)]
mod tests;

use zed_zir::{ZirError, ZirModule, validate_module};

use self::analyze::find_unroll_candidates;
use self::rewrite::apply_unroll_candidates;

/// Configuration for profitability-guided counted `Theta` loop unrolling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopUnrollConfig {
    /// Master enable switch for loop unrolling.
    pub enabled: bool,
    /// Maximum ZIR node count in a `Theta` body eligible for unrolling (`<= 40`).
    pub max_body_nodes: usize,
    /// Maximum body node count eligible for `4x` unrolling (larger bodies up to
    /// `max_body_nodes` receive `2x` unrolling).
    pub max_unroll4_nodes: usize,
    /// Hard module-wide node growth budget to prevent `.text` bloat.
    pub max_module_growth_nodes: usize,
}

impl Default for LoopUnrollConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            max_body_nodes: 40,
            max_unroll4_nodes: 20,
            max_module_growth_nodes: 2048,
        }
    }
}

impl LoopUnrollConfig {
    /// Default release configuration (`4x` for `<= 20` nodes, `2x` for `21..=40`).
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_body_nodes: 40,
            max_unroll4_nodes: 20,
            max_module_growth_nodes: 2048,
        }
    }

    /// Disabled configuration (no-op pass).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            max_body_nodes: 40,
            max_unroll4_nodes: 20,
            max_module_growth_nodes: 2048,
        }
    }
}

/// Summary counters returned by [`unroll_counted_loops`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoopUnrollReport {
    /// Total `Theta` loops inspected outside `@cryptosafe` functions.
    pub loops_inspected: usize,
    /// Counted `Theta` loops unrolled by `4x`.
    pub loops_unrolled_4x: usize,
    /// Counted `Theta` loops unrolled by `2x`.
    pub loops_unrolled_2x: usize,
    /// Loops conservatively skipped (side effects, inner loop, growth cap, etc.).
    pub loops_skipped: usize,
    /// Net ZIR nodes added across all unrolled loops.
    pub nodes_added: usize,
}

impl LoopUnrollReport {
    /// Returns `true` if at least one `Theta` loop was unrolled.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.loops_unrolled_4x > 0 || self.loops_unrolled_2x > 0
    }
}

/// Unrolls eligible counted `Theta` loops in `module` with `2x`/`4x` bulk loops
/// and exact scalar remainder epilogues, validating ZIR before and after.
///
/// # Errors
/// Returns [`ZirError`] if input or rewritten ZIR fails structural validation.
pub fn unroll_counted_loops(
    module: &mut ZirModule,
    cfg: &LoopUnrollConfig,
) -> Result<LoopUnrollReport, ZirError> {
    validate_module(module)?;
    if !cfg.enabled {
        return Ok(LoopUnrollReport::default());
    }
    let before_nodes = module.nodes.len();
    let (candidates, loops_inspected, loops_skipped) = find_unroll_candidates(module, cfg);
    let mut report = LoopUnrollReport {
        loops_inspected,
        loops_unrolled_4x: 0,
        loops_unrolled_2x: 0,
        loops_skipped,
        nodes_added: 0,
    };
    if candidates.is_empty() {
        return Ok(report);
    }
    apply_unroll_candidates(module, &candidates, &mut report)?;
    report.nodes_added = module.nodes.len().saturating_sub(before_nodes);
    validate_module(module)?;
    Ok(report)
}

/// Convenience entry point for already-validated middle-end modules using
/// [`LoopUnrollConfig::release`]. Fails closed (leaves `module` untouched) on
/// any unexpected internal error.
pub fn unroll_counted_loops_validated(module: &mut ZirModule) -> LoopUnrollReport {
    let cfg = LoopUnrollConfig::release();
    let before_nodes = module.nodes.len();
    let (candidates, loops_inspected, loops_skipped) = find_unroll_candidates(module, &cfg);
    if candidates.is_empty() {
        return LoopUnrollReport {
            loops_inspected,
            loops_unrolled_4x: 0,
            loops_unrolled_2x: 0,
            loops_skipped,
            nodes_added: 0,
        };
    }
    let backup = module.clone();
    let mut report = LoopUnrollReport {
        loops_inspected,
        loops_unrolled_4x: 0,
        loops_unrolled_2x: 0,
        loops_skipped,
        nodes_added: 0,
    };
    if apply_unroll_candidates(module, &candidates, &mut report).is_ok()
        && validate_module(module).is_ok()
    {
        report.nodes_added = module.nodes.len().saturating_sub(before_nodes);
        report
    } else {
        *module = backup;
        LoopUnrollReport {
            loops_inspected,
            loops_unrolled_4x: 0,
            loops_unrolled_2x: 0,
            loops_skipped: loops_inspected,
            nodes_added: 0,
        }
    }
}
