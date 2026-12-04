//! Independent tiny-TCB certificate verifier for whole-loop Perceus reuse,
//! Value-Hole TRMC lowering, and `REFCOUNT_FRAME` escape specialization
//! (`R4-02b/reuse-opt`, `design/05-01 §2.4, §2.4.1–§2.4.3`).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-hash`,
//! `zed-intern`, `zed-zir`) and NEVER on `zed-opt` or `zed-codegen`. Replays
//! the `(before -> after)` TRMC lowering and alias-writeback transition
//! independently so any forged or semantically mutated `after` module is
//! rejected fail-closed.

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{
    ModuleRcPlan, ReuseLoopError, ReuseLoopPlan, ZirError, ZirModule, alpha_hash_module,
    apply_alias_facts, decode_reuse_loop_plan, lower_trmc_module, plan_reuse_loop_with_trmc,
    validate_module, verify_reuse_loop_plan,
};

use crate::Grade;

/// Domain-separation version tag for [`ReuseOptCert`] BLAKE3 commitments.
pub const REUSE_OPT_CERT_HASH_TAG: &str = "zed.opt.reuse_cert.v1";

/// Self-contained verifiable certificate binding `before_digest -> after_digest`
/// to the verified [`ReuseLoopPlan`] digest and optional canonical binary bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReuseOptCert {
    /// α-invariant BLAKE3 digest of the input [`ZirModule`].
    pub before_digest: Digest,
    /// α-invariant BLAKE3 digest of the optimized [`ZirModule`].
    pub after_digest: Digest,
    /// α-invariant BLAKE3 digest of the verified [`ReuseLoopPlan`].
    pub plan_digest: Digest,
    /// Optional canonical versioned binary encoding of [`ReuseLoopPlan`].
    pub plan_bytes: Option<Vec<u8>>,
    /// Framed `Domain::Zir` BLAKE3 commitment over `(before, after, plan_digest)`.
    pub cert_digest: Digest,
}

/// Verified audit report returned by [`verify_reuse_opt_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReuseAuditReport {
    /// Number of independently replayed and verified TRMC-lowered functions.
    pub trmc_funcs_verified: usize,
    /// Number of independently verified Perceus reuse sites.
    pub reuse_sites_verified: usize,
    /// Number of verified `FrameCallable` stack closures.
    pub frame_callables_verified: usize,
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Fail-closed error taxonomy for independent tiny-TCB [`ReuseOptCert`] verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ReuseCheckError {
    /// Input or output ZIR failed structural validation.
    #[error("invalid ZIR module during reuse certificate check: {0}")]
    InvalidZir(#[from] ZirError),
    /// Reuse-loop plan verification, RC balance, or binary codec failed.
    #[error("reuse-loop verification or codec failed: {0}")]
    ReuseLoop(#[from] ReuseLoopError),
    /// Certificate digest or embedded binary payload commitment failed.
    #[error("reuse optimization certificate mismatch: {reason}")]
    CertMismatch {
        /// Specific integrity check that failed.
        reason: &'static str,
    },
    /// Independent `(before -> after)` replay disagreed with `after`.
    #[error("reuse optimization transition mismatch: {reason}")]
    TransitionMismatch {
        /// Specific replay divergence detected.
        reason: &'static str,
    },
}

/// Computes the framed `Domain::Zir` BLAKE3 commitment over `(before, after, plan)`.
#[must_use]
pub fn compute_reuse_opt_cert_digest(
    before_digest: Digest,
    after_digest: Digest,
    plan_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(REUSE_OPT_CERT_HASH_TAG);
    h.write_bytes(before_digest.as_bytes());
    h.write_bytes(after_digest.as_bytes());
    h.write_bytes(plan_digest.as_bytes());
    h.finish()
}

/// Independently verifies a [`ReuseOptCert`] against `(before, after, rc_plan, plan)`
/// from Layer-0/1 primitives alone, including:
/// 1. Structural validation and α-invariant BLAKE3 digest checks on `before` and `after`,
/// 2. Framed certificate commitment and optional binary `plan_bytes` round-trip equality,
/// 3. Full fail-closed [`verify_reuse_loop_plan`] check on `after`, and
/// 4. Independent deterministic `(before -> after)` replay of TRMC lowering and
///    Perceus `AliasClass` writeback proving `after` cannot diverge from `before`.
///
/// # Errors
/// Returns the first typed [`ReuseCheckError`] rejecting the certificate or transition.
pub fn verify_reuse_opt_cert(
    before: &ZirModule,
    after: &ZirModule,
    rc_plan: &ModuleRcPlan,
    plan: &ReuseLoopPlan,
    cert: &ReuseOptCert,
    interner: &Interner,
) -> Result<ReuseAuditReport, ReuseCheckError> {
    validate_module(before)?;
    validate_module(after)?;

    let actual_before = hash_mod(before, interner)?;
    if cert.before_digest != actual_before {
        return Err(ReuseCheckError::CertMismatch {
            reason: "before_digest does not match input module",
        });
    }
    let actual_after = hash_mod(after, interner)?;
    if cert.after_digest != actual_after {
        return Err(ReuseCheckError::CertMismatch {
            reason: "after_digest does not match optimized module",
        });
    }
    if cert.plan_digest != plan.digest {
        return Err(ReuseCheckError::CertMismatch {
            reason: "plan_digest does not match ReuseLoopPlan.digest",
        });
    }
    let expected_cert_digest =
        compute_reuse_opt_cert_digest(cert.before_digest, cert.after_digest, cert.plan_digest);
    if cert.cert_digest != expected_cert_digest {
        return Err(ReuseCheckError::CertMismatch {
            reason: "cert_digest commitment mismatch",
        });
    }

    verify_reuse_loop_plan(after, rc_plan, plan, interner)?;
    if let Some(bytes) = &cert.plan_bytes {
        let decoded = decode_reuse_loop_plan(bytes)?;
        if decoded != *plan {
            return Err(ReuseCheckError::CertMismatch {
                reason: "embedded binary plan_bytes disagrees with ReuseLoopPlan",
            });
        }
    }

    verify_reuse_transition(before, actual_before, actual_after, plan, interner)?;

    Ok(ReuseAuditReport {
        trmc_funcs_verified: plan.trmc_funcs.len(),
        reuse_sites_verified: plan.reuse_sites.len(),
        frame_callables_verified: plan.stats.frame_callable_closures,
        grade: Grade::Proved,
    })
}

fn hash_mod(module: &ZirModule, interner: &Interner) -> Result<Digest, ReuseCheckError> {
    Ok(alpha_hash_module(module, interner)?)
}

fn replay_writeback_digest(
    base: &ZirModule,
    trmc_funcs: Vec<zed_zir::TrmcLoweredFunc>,
    interner: &Interner,
) -> Result<Digest, ReuseCheckError> {
    let (_, expected_rc) = plan_reuse_loop_with_trmc(base, trmc_funcs, interner)?;
    let mut wb_mod = base.clone();
    apply_alias_facts(&mut wb_mod, &expected_rc);
    hash_mod(&wb_mod, interner)
}

fn verify_reuse_transition(
    before: &ZirModule,
    before_digest: Digest,
    after_digest: Digest,
    plan: &ReuseLoopPlan,
    interner: &Interner,
) -> Result<(), ReuseCheckError> {
    if plan.trmc_funcs.is_empty() {
        if after_digest == before_digest {
            return Ok(());
        }
        let expected_wb = replay_writeback_digest(before, Vec::new(), interner)?;
        if after_digest != expected_wb {
            return Err(ReuseCheckError::TransitionMismatch {
                reason: "after module does not match independent alias-writeback replay of before",
            });
        }
        return Ok(());
    }

    let (trmc_mod, expected_trmc) = lower_trmc_module(before)?;
    if plan.trmc_funcs != expected_trmc {
        return Err(ReuseCheckError::TransitionMismatch {
            reason: "plan.trmc_funcs disagrees with independent TRMC lowering of before",
        });
    }
    if after_digest == hash_mod(&trmc_mod, interner)? {
        return Ok(());
    }
    let trmc_with_wb = replay_writeback_digest(&trmc_mod, expected_trmc, interner)?;
    if after_digest != trmc_with_wb {
        return Err(ReuseCheckError::TransitionMismatch {
            reason: "after module does not match independent TRMC + alias-writeback replay of before",
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use zed_hash::Digest;
    use zed_intern::Interner;
    use zed_zir::{
        FuncId, NodeId, ReuseLayout, ReuseLoopPlan, ReuseLoopStats, TrmcHoleOp, TrmcLoweredFunc,
        ZirModule,
    };

    use super::{ReuseCheckError, hash_mod, replay_writeback_digest, verify_reuse_transition};

    #[test]
    fn reuse_check_helpers_propagate_zir_errors() {
        let interner = Interner::new();
        let bad = ZirModule {
            entry: Some(FuncId(99)),
            ..ZirModule::default()
        };
        assert!(matches!(
            hash_mod(&bad, &interner),
            Err(ReuseCheckError::InvalidZir(_))
        ));
        assert!(matches!(
            replay_writeback_digest(&bad, Vec::new(), &interner),
            Err(ReuseCheckError::ReuseLoop(_))
        ));
        let empty_plan = ReuseLoopPlan {
            reuse_sites: Vec::new(),
            trmc_funcs: Vec::new(),
            func_escapes: Vec::new(),
            closure_sites: Vec::new(),
            stats: ReuseLoopStats::default(),
            digest: Digest::ZERO,
        };
        assert!(matches!(
            verify_reuse_transition(
                &bad,
                Digest::ZERO,
                Digest::from_bytes([1u8; 32]),
                &empty_plan,
                &interner,
            ),
            Err(ReuseCheckError::ReuseLoop(_))
        ));
        let mut trmc_plan = empty_plan;
        trmc_plan.trmc_funcs.push(TrmcLoweredFunc {
            func: FuncId(0),
            theta_node: NodeId(0),
            constructor_layout: ReuseLayout::Tuple(2),
            hole_field_index: 1,
            zero_init_op: TrmcHoleOp::FrameStackCapture,
            write_hole_op: TrmcHoleOp::ReverseReconstruct,
            abort_drop_safe: true,
        });
        assert!(matches!(
            verify_reuse_transition(
                &bad,
                Digest::ZERO,
                Digest::from_bytes([1u8; 32]),
                &trmc_plan,
                &interner,
            ),
            Err(ReuseCheckError::ReuseLoop(_))
        ));
    }
}
