//! Mutual Tail-Call SCC Contification (`Wave O2-A`).
//!
//! Runs strictly `O(V + E)` iterative Tarjan SCC discovery over direct tail-position
//! `Apply` edges in a [`ZirModule`], identifies eligible mutually tail-recursive SCCs
//! (`k >= 2`), and fuses each SCC into ONE structured `NodeKind::Theta` loop:
//! - **Deterministic Chain Fast-Path (`m_0 -> m_1 -> ... -> m_{k-1} -> m_0`)**: fuses
//!   straight-line chain links directly into `m_0`'s `Theta` body with zero `state_id`
//!   dispatch and zero extra loop-carried slots.
//! - **General Mutual-SCC Path**: fuses `{m_0..m_{k-1}}` into ONE `Theta` with
//!   edge-coalesced typed shared parameter slots (`<= 32`), `Gamma`/`ElseHandle`
//!   tail exits, and `Gamma` state dispatch + `cont_flag`.
//!
//! Emits a self-contained [`ContifySccCert`] verified independently by
//! [`zed_verify::verify_contify_scc_cert`].

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_intern::Interner;
use zed_verify::{
    ContifySccCert, ContifySccKind, compute_contify_scc_cert_digest, verify_contify_scc_cert,
};
use zed_zir::{ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::contify_scc_analyze::analyze_contify_sccs;
use crate::contify_scc_lower::lower_contify_sccs;

/// Default upper bound on combined ZIR nodes per contified SCC (protects `< 1 MB` ELF budget).
pub const DEFAULT_MAX_SCC_NODES: usize = 2048;

/// Maximum shared parameter slots carried by a single contified `Theta` loop.
pub const DEFAULT_MAX_SCC_SLOTS: usize = 32;

/// Configuration for [`contify_scc_module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContifySccConfig {
    /// Maximum combined ZIR node count across all regions of a single SCC.
    pub max_scc_nodes: usize,
    /// When `true`, immediately verifies the emitted [`ContifySccCert`] via `zed-verify`.
    pub verify_after: bool,
}

impl Default for ContifySccConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl ContifySccConfig {
    /// Default Release-mode configuration (`max_scc_nodes = 2048`, `verify_after = true`).
    #[must_use]
    pub const fn release() -> Self {
        Self {
            max_scc_nodes: DEFAULT_MAX_SCC_NODES,
            verify_after: true,
        }
    }
}

/// Summary counters returned by [`contify_scc_module`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ContifySccStats {
    /// Total mutual tail-call SCCs contified into `Theta` loops.
    pub sccs_contified: usize,
    /// Total member functions fused across all contified SCCs.
    pub funcs_fused: usize,
    /// Deterministic-chain cycles fused without `state_id` dispatch.
    pub chain_cycles_fused: usize,
    /// General branching mutual-SCCs fused via `Theta` + `Gamma` state machine.
    pub state_machines_fused: usize,
}

/// Output bundle returned by [`contify_scc_module`].
#[derive(Clone, Debug)]
pub struct ContifySccResult {
    /// Optimized [`ZirModule`] (cloned unchanged when `stats.sccs_contified == 0`).
    pub module: ZirModule,
    /// Summary counters.
    pub stats: ContifySccStats,
    /// Self-contained certificate verifiable by [`zed_verify::verify_contify_scc_cert`].
    pub cert: ContifySccCert,
}

/// Errors returned by [`contify_scc_module`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ContifySccError {
    /// Input or lowered ZIR failed structural validation.
    #[error("invalid ZIR in contify_scc: {0}")]
    InvalidZir(#[from] ZirError),
    /// Emitted certificate failed independent `zed-verify` check.
    #[error("contify_scc certificate rejected: {0}")]
    CertRejected(#[from] zed_verify::ContifySccCheckError),
}

/// Contifies all eligible mutually tail-recursive function SCCs in `module` into
/// structured `Theta` loops and emits a verifiable [`ContifySccCert`].
///
/// # Errors
/// Returns [`ContifySccError`] if `module` is invalid ZIR, lowering fails, or
/// post-pass `zed-verify` validation rejects the emitted certificate.
pub fn contify_scc_module(
    module: &ZirModule,
    interner: &Interner,
    cfg: &ContifySccConfig,
) -> Result<ContifySccResult, ContifySccError> {
    validate_module(module)?;
    alpha_hash_module(module, interner)
        .map_err(ContifySccError::from)
        .and_then(|before_digest| {
            let plans = analyze_contify_sccs(module, cfg);
            if plans.is_empty() {
                let cert_digest =
                    compute_contify_scc_cert_digest(before_digest, before_digest, &[]);
                return Ok(ContifySccResult {
                    module: module.clone(),
                    stats: ContifySccStats::default(),
                    cert: ContifySccCert {
                        before_digest,
                        after_digest: before_digest,
                        groups: Vec::new(),
                        cert_digest,
                    },
                });
            }
            lower_contify_sccs(module, &plans)
                .and_then(|(out_mod, groups)| {
                    validate_module(&out_mod)
                        .and_then(|()| alpha_hash_module(&out_mod, interner))
                        .map(|after_digest| {
                            let cert_digest = compute_contify_scc_cert_digest(
                                before_digest,
                                after_digest,
                                &groups,
                            );
                            let cert = ContifySccCert {
                                before_digest,
                                after_digest,
                                groups,
                                cert_digest,
                            };
                            (out_mod, cert)
                        })
                })
                .map_err(ContifySccError::from)
                .and_then(|(out_mod, cert)| {
                    if cfg.verify_after {
                        verify_contify_scc_cert(module, &out_mod, &cert, interner)
                            .map_err(ContifySccError::from)
                            .map(|_| (out_mod, cert))
                    } else {
                        Ok((out_mod, cert))
                    }
                })
                .map(|(out_mod, cert)| {
                    let mut stats = ContifySccStats {
                        sccs_contified: cert.groups.len(),
                        funcs_fused: 0,
                        chain_cycles_fused: 0,
                        state_machines_fused: 0,
                    };
                    for g in &cert.groups {
                        stats.funcs_fused += g.members.len();
                        match g.kind {
                            ContifySccKind::DeterministicChain => stats.chain_cycles_fused += 1,
                            ContifySccKind::StateMachine => stats.state_machines_fused += 1,
                        }
                    }
                    ContifySccResult {
                        module: out_mod,
                        stats,
                        cert,
                    }
                })
        })
}

#[cfg(test)]
#[path = "contify_scc_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "contify_scc_cov_extra_tests.rs"]
mod cov_extra_tests;
#[cfg(test)]
#[path = "contify_scc_tail_spill_tests.rs"]
mod tail_spill_tests;
