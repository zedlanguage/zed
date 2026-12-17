//! UMP-3A: Certified Inter-Procedural SROA (Scalar Replacement of Aggregates
//! Across Direct Call Boundaries) (`design/05-compilation-and-runtime/10-unified-memory-plan.md` §3.3).
//!
//! Strictly `O(V + E)` batch analysis and rewriting over flat-arena RVSDG ZIR:
//! - **Parameter SROA:** Explodes fresh `RecordMake` (`1..=16` sorted fields),
//!   `TupleMake` (`1..=16` elements), or fixed-key small `MapMake` (`1..=8`
//!   constant scalar keys) passed to private direct-called functions whose
//!   parameter is only projected via `RecordGet`/`TupleGet`/`MapGet`.
//! - **Return SROA:** Explodes fresh `RecordMake`/`TupleMake` (`1..=16`)
//!   returned by private direct-called functions whose callers only project
//!   fields or forward them into a matching parameter-SROA callee.
//! - **Certification:** Emits and independently verifies a framed `Domain::Zir`
//!   [`InterprocSroaCert`] via `zed-verify::verify_interproc_sroa_cert`.

#![forbid(unsafe_code)]

mod analyze;
mod multiret;
mod rewrite;
mod scan;

use thiserror::Error;
use zed_intern::Interner;
use zed_verify::{
    InterprocSroaAuditReport, InterprocSroaCert, InterprocSroaCertError, MAX_INTERPROC_SROA_FIELDS,
    MAX_INTERPROC_SROA_MAP_KEYS, build_interproc_sroa_cert, verify_interproc_sroa_cert_with_mode,
};
use zed_zir::{ZirError, ZirModule, validate_module};

/// Configuration for [`sroa_interproc_aggregates`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterprocSroaConfig {
    /// Master enable switch.
    pub enabled: bool,
    /// Maximum number of record fields or tuple elements to scalarize (`<= 16`).
    pub max_fields: usize,
    /// Maximum number of constant scalar keys in a small `MapMake` (`<= 8`).
    pub max_map_keys: usize,
    /// When `true`, emit and independently verify an [`InterprocSroaCert`].
    pub certify: bool,
    /// When `true` and `module.entry.is_some()`, non-entry, non-`@export("c")`
    /// sibling-module helpers are eligible for closed-world SROA.
    pub closed_world: bool,
}

impl InterprocSroaConfig {
    /// Standard release-mode configuration with independent certification enabled.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_fields: MAX_INTERPROC_SROA_FIELDS,
            max_map_keys: MAX_INTERPROC_SROA_MAP_KEYS,
            certify: true,
            closed_world: false,
        }
    }

    /// Disabled configuration (no-op pass).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            max_fields: MAX_INTERPROC_SROA_FIELDS,
            max_map_keys: MAX_INTERPROC_SROA_MAP_KEYS,
            certify: false,
            closed_world: false,
        }
    }
}

impl Default for InterprocSroaConfig {
    fn default() -> Self {
        Self::release()
    }
}

/// Summary statistics returned by [`sroa_interproc_aggregates`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InterprocSroaStats {
    /// Number of function parameters scalarized into direct SSA parameters.
    pub params_scalarized: usize,
    /// Number of function return slots scalarized into direct SSA returns.
    pub returns_scalarized: usize,
    /// Number of direct call sites rewritten.
    pub call_sites_rewritten: usize,
    /// Number of `RecordGet`/`TupleGet`/`MapGet` projections folded away.
    pub projections_folded: usize,
    /// Number of dead `RecordMake`/`TupleMake`/`MapMake` allocations eliminated.
    pub allocations_eliminated: usize,
}

impl InterprocSroaStats {
    /// Returns `true` iff at least one parameter or return boundary was scalarized.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.params_scalarized > 0 || self.returns_scalarized > 0
    }
}

/// Result of running [`sroa_interproc_aggregates`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterprocSroaResult {
    /// Rewrite statistics.
    pub stats: InterprocSroaStats,
    /// Cryptographically framed certificate (when `cfg.certify` is `true`).
    pub cert: Option<InterprocSroaCert>,
    /// Independent Layer 0/1 verification report (when `cfg.certify` is `true`).
    pub audit: Option<InterprocSroaAuditReport>,
}

/// Errors returned by [`sroa_interproc_aggregates`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum InterprocSroaError {
    /// Input or output ZIR failed structural validation.
    #[error("invalid ZIR module in inter-procedural SROA: {0}")]
    InvalidZir(#[from] ZirError),
    /// Independent certificate verification failed closed.
    #[error("inter-procedural SROA certification failed: {0}")]
    CertFailed(#[from] InterprocSroaCertError),
}

/// Runs certified `O(V + E)` inter-procedural SROA on `module`.
///
/// # Errors
/// Returns [`InterprocSroaError`] if input/output ZIR is invalid or
/// independent verification rejects the emitted [`InterprocSroaCert`].
pub fn sroa_interproc_aggregates(
    module: &mut ZirModule,
    interner: &Interner,
    cfg: &InterprocSroaConfig,
) -> Result<InterprocSroaResult, InterprocSroaError> {
    if !cfg.enabled {
        return Ok(InterprocSroaResult {
            stats: InterprocSroaStats::default(),
            cert: None,
            audit: None,
        });
    }
    validate_module(module)?;
    let plan = analyze::analyze_interproc_sroa(module, cfg);
    let before = (cfg.certify && !plan.is_empty()).then(|| module.clone());
    let stats = if plan.is_empty() {
        InterprocSroaStats::default()
    } else {
        let st = rewrite::apply_interproc_sroa(module, &plan);
        module.ddg_ranks.clear();
        validate_module(module)?;
        st
    };
    let (cert, audit) = if cfg.certify {
        let before_ref = before.as_ref().unwrap_or(module);
        let (c, a) = build_interproc_sroa_cert(before_ref, module, interner, plan.entries)
            .and_then(|c| {
                verify_interproc_sroa_cert_with_mode(
                    before_ref,
                    module,
                    interner,
                    &c,
                    cfg.closed_world,
                )
                .map(|a| (c, a))
            })?;
        (Some(c), Some(a))
    } else {
        (None, None)
    };
    Ok(InterprocSroaResult { stats, cert, audit })
}
