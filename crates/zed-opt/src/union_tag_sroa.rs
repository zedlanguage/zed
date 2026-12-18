//! Scalar replacement of 2-variant scalar+atom unions (`T | #none`, `T | #eof`,
//! `T | #err`) across `Theta` loops and non-escaping `Gamma` joins (`O(|V| + |E|)`).
//!
//! When a `Theta` loop-carried state slot or a non-escaping `Gamma` join carries
//! a pure 2-variant union `{ T, #atom }` where `T` is an unboxed scalar
//! (`int`, `f64`, `f32`, or `bool`) and `#atom` is an exact bare atom
//! (`ZirType::Atom(Some(sym))`), keeping the value boxed as a 16-byte `Word`
//! forces per-iteration tag checks and prevents Cranelift scalar unboxing.
//!
//! This pass splits qualifying union values into an unboxed
//! `(has_val: bool, payload: T)` register pair inside the loop or diamond,
//! materializing the tagged union once at loop exit only when the exit value
//! escapes. `@cryptosafe` functions are strictly skipped, and any escaping or
//! heap-bearing union fails closed.

#![forbid(unsafe_code)]

mod analyze;
mod gamma;
mod rewrite;
#[cfg(test)]
mod tests;
mod theta;
mod theta_emit;

use zed_ds::Id;
use zed_zir::{NodeKind, ZirError, ZirModule, validate_module};

use crate::wave_o8_util::compute_region_preorder_and_crypto;

/// Maximum bounded fixpoint passes across nested `Theta`/`Gamma` regions.
const MAX_SROA_PASSES: usize = 3;

/// Summary metrics returned by [`sroa_union_tags`] and [`sroa_union_tags_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UnionTagSroaReport {
    /// Number of non-`@cryptosafe` `Theta` loops inspected.
    pub thetas_inspected: usize,
    /// Number of non-`@cryptosafe` `Gamma` joins inspected.
    pub gammas_inspected: usize,
    /// Number of `Theta` loop-carried 2-variant union slots split into `(bool, scalar)`.
    pub theta_slots_split: usize,
    /// Number of standalone non-escaping `Gamma` 2-variant union joins split.
    pub gamma_joins_split: usize,
    /// Number of `AtomIs` / `IsAnyAtom` / `Eq` / `Ne` tag tests folded onto `has_val`.
    pub tag_checks_folded: usize,
    /// Number of `Theta` loop exits materialized back into a tagged union once after the loop.
    pub exits_materialized: usize,
    /// Number of `@cryptosafe` regions skipped untouched.
    pub cryptosafe_skipped: usize,
}

impl UnionTagSroaReport {
    /// Returns `true` when at least one `Theta` slot or `Gamma` join was split.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.theta_slots_split > 0 || self.gamma_joins_split > 0
    }

    /// Total rewrite count for middle-end certification accounting.
    #[must_use]
    pub const fn total_rewrites(self) -> usize {
        self.theta_slots_split + self.gamma_joins_split + self.tag_checks_folded
    }
}

/// Runs 2-variant scalar+atom union SROA on `module`, validating ZIR invariants
/// before and (when changed) after rewriting.
///
/// # Errors
/// Returns [`ZirError`] if the input module fails structural validation.
pub fn sroa_union_tags(module: &mut ZirModule) -> Result<UnionTagSroaReport, ZirError> {
    validate_module(module)?;
    let report = sroa_union_tags_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs 2-variant scalar+atom union SROA on an already-validated [`ZirModule`],
/// clearing stale `ddg_ranks` whenever any rewrite is applied.
pub fn sroa_union_tags_validated(module: &mut ZirModule) -> UnionTagSroaReport {
    let mut report = UnionTagSroaReport::default();
    for pass in 0..MAX_SROA_PASSES {
        let prev = report.total_rewrites();
        let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
        for &parent_rid in &preorder {
            if in_crypto.get(parent_rid.index()).copied().unwrap_or(false) {
                if pass == 0 {
                    report.cryptosafe_skipped += 1;
                }
                continue;
            }
            let node_ids = module
                .regions
                .get(parent_rid)
                .map(|r| r.nodes.clone())
                .unwrap_or_default();
            for &nid in &node_ids {
                match module.nodes.get(nid).map(|n| n.kind) {
                    Some(NodeKind::Theta { body }) => {
                        if pass == 0 {
                            report.thetas_inspected += 1;
                        }
                        theta::split_theta_unions(
                            module,
                            parent_rid,
                            nid,
                            body,
                            &in_crypto,
                            &mut report,
                        );
                    }
                    Some(NodeKind::Gamma { branches }) => {
                        if pass == 0 {
                            report.gammas_inspected += 1;
                        }
                        gamma::split_gamma_union(
                            module,
                            parent_rid,
                            nid,
                            branches,
                            &in_crypto,
                            &mut report,
                        );
                    }
                    _ => {}
                }
            }
        }
        if report.total_rewrites() == prev {
            break;
        }
    }
    if report.changed() {
        let mut batch = crate::laws::index::RewriteBatch::new(module, 0);
        if let Ok(compacted) = crate::laws::compact::compact_module(module, &mut batch) {
            *module = compacted;
        }
        module.ddg_ranks.clear();
    }
    report
}
