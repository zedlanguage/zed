//! Certified Closure Defunctionalization & Known-Closure Devirtualization Pass
//! (`docs/TODO.md` §6.1).
//!
//! Tracks `NodeKind::Lambda` closures intraprocedurally, across small pure
//! closure-returning factories (such as `make_affine(a, b) -> x -> ...`),
//! across monomorphic private higher-order helpers, across nested region
//! boundaries (`Lambda`, loop-invariant `Theta`, `Gamma`, `ElseHandle`), and
//! across small closed-set `Gamma` joins (`<= 4` tags).
//!
//! Every resolved `ApplyTarget::Indirect` is rewritten into either a direct
//! call (`ApplyTarget::Direct`) to a specialized unboxed `FuncDef` taking
//! captures as scalar SSA parameters or a tagged-switch `Gamma` (`2..=4` tags).
//! Dead closure captures, dead `NodeKind::Lambda` heap allocations, dead
//! helper closure parameters, and dead pure factory calls are pruned so
//! downstream fusion (`inline_small`, `carrier_fuse`, `stream_fuse`) collapses
//! pipelines to `0 B` heap.
//!
//! `@cryptosafe` functions are strictly skipped, exact `@fuel` and failure-atom
//! semantics are preserved, and every rewrite is committed in a framed
//! [`ClosureDefuncCert`] independently verified by [`verify_closure_defunc_cert`].

#![forbid(unsafe_code)]

mod analyze;
mod analyze_ctrl;
mod analyze_helpers;
mod clone;
pub(crate) use clone::copy_node_remap_info;
mod plan;
mod prune;
mod prune_helpers;
mod rewrite;
mod rewrite_apply;
pub mod verify;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_cov;
#[cfg(test)]
mod tests_switch;

use thiserror::Error;
use zed_intern::Interner;
use zed_zir::{ZirError, ZirModule, validate_module};

pub use verify::{
    CLOSURE_DEFUNC_CERT_HASH_TAG, ClosureDefuncAuditReport, ClosureDefuncCert,
    ClosureDefuncCertEntry, ClosureDefuncCertError, DevirtMode, MAX_CERT_SWITCH_TAGS,
    build_closure_defunc_cert, verify_closure_defunc_cert,
};

/// Default maximum number of distinct closure tags in a tagged-switch `Gamma`.
pub const DEFAULT_MAX_SWITCH_TAGS: usize = 4;

/// Default maximum node count for a pure closure-returning factory function.
pub const DEFAULT_MAX_FACTORY_NODES: usize = 24;

/// Default maximum number of captured environment slots per specialized lambda.
pub const DEFAULT_MAX_CAPTURES: usize = 16;

/// Configuration for [`defunctionalize_known_closures`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosureDefuncConfig {
    /// Master enable switch.
    pub enabled: bool,
    /// Maximum distinct lambdas allowed in a tagged-switch `Gamma` (`<= 4`).
    pub max_switch_tags: usize,
    /// Maximum node count in a pure closure-returning factory body.
    pub max_factory_nodes: usize,
    /// Maximum number of scalar captures to unbox per lambda.
    pub max_captures: usize,
    /// When `true`, emit and independently verify a [`ClosureDefuncCert`].
    pub certify: bool,
}

impl ClosureDefuncConfig {
    /// Standard release-mode configuration with independent certification enabled.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_switch_tags: DEFAULT_MAX_SWITCH_TAGS,
            max_factory_nodes: DEFAULT_MAX_FACTORY_NODES,
            max_captures: DEFAULT_MAX_CAPTURES,
            certify: true,
        }
    }

    /// Disabled no-op configuration.
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            max_switch_tags: DEFAULT_MAX_SWITCH_TAGS,
            max_factory_nodes: DEFAULT_MAX_FACTORY_NODES,
            max_captures: DEFAULT_MAX_CAPTURES,
            certify: false,
        }
    }
}

impl Default for ClosureDefuncConfig {
    fn default() -> Self {
        Self::release()
    }
}

/// Summary statistics returned by [`defunctionalize_known_closures`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClosureDefuncStats {
    /// Indirect calls rewritten directly to `ApplyTarget::Direct`.
    pub direct_calls_devirtualized: usize,
    /// Indirect calls rewritten to a tagged-switch `Gamma` (`2..=4` tags).
    pub switch_calls_devirtualized: usize,
    /// Private unboxed `FuncDef`s created from specialized `NodeKind::Lambda`s.
    pub specialized_funcs_created: usize,
    /// Dead pure factory `ApplyTarget::Direct` calls eliminated.
    pub factories_eliminated: usize,
    /// Dead `NodeKind::Lambda` closure allocations eliminated.
    pub lambdas_eliminated: usize,
    /// Scalar capture values unboxed across nested region boundaries.
    pub captures_unboxed: usize,
}

impl ClosureDefuncStats {
    /// Returns `true` iff at least one indirect call was devirtualized.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.total_devirtualized() > 0
    }

    /// Total indirect calls devirtualized (direct + tagged switch).
    #[must_use]
    pub const fn total_devirtualized(self) -> usize {
        self.direct_calls_devirtualized + self.switch_calls_devirtualized
    }

    /// Total dead closure allocations eliminated (lambdas + pure factories).
    #[must_use]
    pub const fn total_eliminated(self) -> usize {
        self.lambdas_eliminated + self.factories_eliminated
    }
}

/// Result of running [`defunctionalize_known_closures`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureDefuncResult {
    /// Rewrite statistics.
    pub stats: ClosureDefuncStats,
    /// Cryptographically framed certificate (when `cfg.certify` is `true`).
    pub cert: Option<ClosureDefuncCert>,
    /// Independent verification audit report (when `cfg.certify` is `true`).
    pub audit: Option<ClosureDefuncAuditReport>,
}

/// Errors returned by [`defunctionalize_known_closures`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ClosureDefuncError {
    /// Input or output ZIR failed structural validation.
    #[error("invalid ZIR module in closure defunctionalization: {0}")]
    InvalidZir(#[from] ZirError),
    /// Independent certificate verification failed closed.
    #[error("closure defunctionalization certification failed: {0}")]
    CertFailed(#[from] ClosureDefuncCertError),
}

/// Runs certified `O(N log N)` closure defunctionalization and known-closure
/// devirtualization on `module`.
///
/// # Errors
/// Returns [`ClosureDefuncError`] if input/output ZIR fails validation or if
/// independent certificate verification rejects the emitted [`ClosureDefuncCert`].
pub fn defunctionalize_known_closures(
    module: &mut ZirModule,
    interner: &Interner,
    cfg: &ClosureDefuncConfig,
) -> Result<ClosureDefuncResult, ClosureDefuncError> {
    if !cfg.enabled {
        return Ok(ClosureDefuncResult {
            stats: ClosureDefuncStats::default(),
            cert: None,
            audit: None,
        });
    }
    validate_module(module)?;
    let clamped = ClosureDefuncConfig {
        max_switch_tags: cfg.max_switch_tags.min(MAX_CERT_SWITCH_TAGS as usize),
        ..*cfg
    };
    let plan = analyze::analyze_closure_defunc(module, &clamped);
    let before = (clamped.certify && !plan.is_empty()).then(|| module.clone());

    let (stats, entries) = if plan.is_empty() {
        (ClosureDefuncStats::default(), Vec::new())
    } else {
        let out = rewrite::apply_closure_defunc(module, &plan);
        module.ddg_ranks.clear();
        validate_module(module)?;
        (out.stats, out.entries)
    };

    let (cert, audit) = if clamped.certify {
        let before_ref = before.as_ref().unwrap_or(module);
        let c = build_closure_defunc_cert(before_ref, module, interner, entries)?;
        let a = verify_closure_defunc_cert(before_ref, module, interner, &c)?;
        (Some(c), Some(a))
    } else {
        (None, None)
    };

    Ok(ClosureDefuncResult { stats, cert, audit })
}
