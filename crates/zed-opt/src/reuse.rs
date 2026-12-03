//! Whole-loop/recursive Perceus reuse, Value-Hole TRMC lowering, and
//! `REFCOUNT_FRAME` escape-specialization optimization pass (`R4-02b/reuse-opt`,
//! `design/05-compilation-and-runtime/01-zir-and-memory.md` §2.4, §2.4.1–§2.4.3).
//!
//! Orchestrates:
//! 1. Value-Hole TRMC detection and RVSDG `Theta` lowering (`lower_trmc_module`),
//! 2. Whole-loop & recursive Perceus reuse pairing with static `AliasClass::Unique`
//!    elision of runtime `rc == 1` checks and §2.4.1/§2.4.2 composition,
//! 3. Post-RC greatest-fixpoint 64-bit `nonescaping_fn_params` & `REFCOUNT_FRAME`
//!    stack-closure specialization,
//! 4. Independent fail-closed verification (`verify_reuse_loop_plan`) and
//!    self-contained certificate digest emission (`ReuseOptCert`).

use std::fmt;

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{
    AliasClass, ModuleRcPlan, ReuseLoopError, ReuseLoopPlan, ZirError, ZirModule,
    alpha_hash_module, apply_alias_facts, decode_reuse_loop_plan, encode_reuse_loop_plan,
    lower_trmc_module, plan_reuse_loop_with_trmc, validate_module, verify_reuse_loop_plan,
};

use crate::laws::OptLevel;

#[path = "reuse_parity.rs"]
mod parity;

pub use parity::{ReuseParityReport, verify_reuse_module_invariants, verify_value_hole_parity};

/// Domain-separation version tag for [`ReuseOptCert`] BLAKE3 commitments.
pub const REUSE_OPT_CERT_HASH_TAG: &str = "zed.opt.reuse_cert.v1";

/// Configuration for [`optimize_reuse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReuseOptConfig {
    /// Optimization level (`OptLevel::Fast` = `--debug` preserves recursive frames
    /// unless `enable_trmc` is explicitly requested; `OptLevel::Release` enables all).
    pub opt_level: OptLevel,
    /// Enable Value-Hole TRMC self-recursive constructor-tail -> `Theta` lowering.
    pub enable_trmc: bool,
    /// Enable whole-loop and recursive Perceus reuse specialization & alias write-back.
    pub enable_unique_alias_writeback: bool,
    /// Independently run `verify_reuse_loop_plan` before returning (fail-closed).
    pub verify_after: bool,
    /// Embed serialized binary [`ReuseLoopPlan`] bytes inside [`ReuseOptCert`].
    pub emit_binary_plan: bool,
}

impl ReuseOptConfig {
    /// Full release optimization configuration (TRMC + reuse + Frame Callables + verification).
    #[must_use]
    pub const fn release() -> Self {
        Self {
            opt_level: OptLevel::Release,
            enable_trmc: true,
            enable_unique_alias_writeback: true,
            verify_after: true,
            emit_binary_plan: true,
        }
    }

    /// `--debug` (`OptLevel::Fast`) configuration: preserves source call frames
    /// (skips structural TRMC rewrite) while keeping verified RC/escape analysis.
    #[must_use]
    pub const fn debug() -> Self {
        Self {
            opt_level: OptLevel::Fast,
            enable_trmc: false,
            enable_unique_alias_writeback: false,
            verify_after: true,
            emit_binary_plan: false,
        }
    }
}

impl Default for ReuseOptConfig {
    fn default() -> Self {
        Self::release()
    }
}

/// Typed fail-closed error returned by [`optimize_reuse`] and certificate checks.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ReuseOptError {
    /// Input or lowered ZIR failed structural validation.
    #[error("invalid ZIR module during reuse optimization: {0}")]
    InvalidZir(#[from] ZirError),
    /// Reuse-loop planning, verification, or binary codec failed.
    #[error("reuse-loop verification or codec failed: {0}")]
    ReuseLoop(#[from] ReuseLoopError),
    /// Certificate commitment mismatch against before/after modules or binary payload.
    #[error("reuse optimization certificate mismatch: {reason}")]
    CertMismatch {
        /// Specific integrity check that failed.
        reason: &'static str,
    },
    /// Reference vs optimized execution parity diverged or leaked memory.
    #[error("reuse optimization parity failure: {reason}")]
    ParityMismatch {
        /// Specific parity/stack/allocation invariant that failed.
        reason: &'static str,
    },
}

/// Summary metrics emitted by [`optimize_reuse`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ReuseOptStats {
    /// Functions lowered via Value-Hole TRMC into `O(1)`-stack `Theta` loops.
    pub trmc_lowered: usize,
    /// Total paired Perceus reuse sites across the module.
    pub total_reuses: usize,
    /// Reuse sites inside `Theta` loop bodies.
    pub loop_reuses: usize,
    /// Reuse sites inside recursive function SCCs.
    pub recursive_reuses: usize,
    /// Reuse sites with elided `rc == 1` branch (`StaticUnconditionalInPlace`).
    pub static_unique_reuses: usize,
    /// Reuse sites retaining dynamic `rc == 1` check (`DynamicCheckRcOne`).
    pub dynamic_reuses: usize,
    /// Reuse sites composing with §2.4.2 residual-shell dismantling.
    pub dismantle_composed_reuses: usize,
    /// Closures specialized to `REFCOUNT_FRAME` stack-allocated `FrameCallable`.
    pub frame_callables: usize,
    /// Closures retained as heap-allocated `HeapRc`.
    pub heap_closures: usize,
    /// Total `1` bits across all published 64-bit `nonescaping_fn_params` bitmasks.
    pub nonescaping_param_bits: u32,
    /// Total allocation sites eliminated in steady state (`static_unique_reuses + frame_callables`).
    pub steady_state_allocs_eliminated: usize,
    /// Count of `ZirModule::edge_facts` upgraded to proven `AliasClass::Unique`.
    pub unique_edges_written: usize,
}

impl fmt::Display for ReuseOptStats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "trmc={}, reuses={} (loop={}, rec={}, static_unique={}, dyn={}, dismantle={}), frame_callables={}, heap_closures={}, nonesc_bits={}, steady_allocs_elim={}",
            self.trmc_lowered,
            self.total_reuses,
            self.loop_reuses,
            self.recursive_reuses,
            self.static_unique_reuses,
            self.dynamic_reuses,
            self.dismantle_composed_reuses,
            self.frame_callables,
            self.heap_closures,
            self.nonescaping_param_bits,
            self.steady_state_allocs_eliminated,
        )
    }
}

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

/// Output bundle returned by [`optimize_reuse`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReuseOptResult {
    /// Optimized, validated [`ZirModule`].
    pub module: ZirModule,
    /// Verified whole-loop reuse, TRMC, and Frame Callables plan.
    pub plan: ReuseLoopPlan,
    /// Scrubbed, balance-verified Perceus [`ModuleRcPlan`].
    pub rc_plan: ModuleRcPlan,
    /// Summary optimization statistics.
    pub stats: ReuseOptStats,
    /// Self-contained before/after optimization certificate.
    pub cert: ReuseOptCert,
}

/// Runs the `R4-02b/reuse-opt` pipeline (Value-Hole TRMC lowering -> whole-loop
/// & recursive Perceus reuse specialization -> `REFCOUNT_FRAME` escape analysis
/// -> independent fail-closed verification) over `module`.
pub fn optimize_reuse(
    module: &ZirModule,
    interner: &Interner,
    config: &ReuseOptConfig,
) -> Result<ReuseOptResult, ReuseOptError> {
    validate_module(module)?;
    let before_digest = alpha_hash_module(module, interner)?;

    let run_trmc = config.enable_trmc && config.opt_level != OptLevel::Fast;
    let (mut opt_module, trmc_funcs) = if run_trmc {
        lower_trmc_module(module)?
    } else {
        (module.clone(), Vec::new())
    };

    let (mut plan, rc_plan) = plan_reuse_loop_with_trmc(&opt_module, trmc_funcs, interner)?;

    let mut unique_edges_written = 0usize;
    if config.enable_unique_alias_writeback {
        let before_aliases: Vec<AliasClass> =
            opt_module.edge_facts.iter().map(|ef| ef.alias).collect();
        apply_alias_facts(&mut opt_module, &rc_plan);
        let mut any_alias_changed = false;
        for (ef, &prev) in opt_module.edge_facts.iter().zip(before_aliases.iter()) {
            if ef.alias != prev {
                any_alias_changed = true;
                if ef.alias == AliasClass::Unique {
                    unique_edges_written += 1;
                }
            }
        }
        if any_alias_changed {
            plan.digest = zed_zir::compute_reuse_loop_digest(&plan, &opt_module, interner)?;
        }
    }

    if config.verify_after {
        verify_reuse_loop_plan(&opt_module, &rc_plan, &plan, interner)?;
    }

    let after_digest = alpha_hash_module(&opt_module, interner)?;
    let plan_bytes = config
        .emit_binary_plan
        .then(|| encode_reuse_loop_plan(&plan));
    let cert_digest = compute_reuse_opt_cert_digest(before_digest, after_digest, plan.digest);
    let cert = ReuseOptCert {
        before_digest,
        after_digest,
        plan_digest: plan.digest,
        plan_bytes,
        cert_digest,
    };
    let stats = build_opt_stats(&plan, unique_edges_written);
    Ok(ReuseOptResult {
        module: opt_module,
        plan,
        rc_plan,
        stats,
        cert,
    })
}

/// Independently verifies a [`ReuseOptCert`] against `(before, after, rc_plan)`
/// including binary plan decoding (when embedded) and full fail-closed
/// [`verify_reuse_loop_plan`] replay.
pub fn verify_reuse_opt_cert(
    before: &ZirModule,
    after: &ZirModule,
    rc_plan: &ModuleRcPlan,
    plan: &ReuseLoopPlan,
    cert: &ReuseOptCert,
    interner: &Interner,
) -> Result<(), ReuseOptError> {
    validate_module(before)?;
    validate_module(after)?;
    let actual_before = alpha_hash_module(before, interner)?;
    if cert.before_digest != actual_before {
        return Err(ReuseOptError::CertMismatch {
            reason: "before_digest does not match input module",
        });
    }
    let actual_after = alpha_hash_module(after, interner)?;
    if cert.after_digest != actual_after {
        return Err(ReuseOptError::CertMismatch {
            reason: "after_digest does not match optimized module",
        });
    }
    if cert.plan_digest != plan.digest {
        return Err(ReuseOptError::CertMismatch {
            reason: "plan_digest does not match ReuseLoopPlan.digest",
        });
    }
    let expected_cert_digest =
        compute_reuse_opt_cert_digest(cert.before_digest, cert.after_digest, cert.plan_digest);
    if cert.cert_digest != expected_cert_digest {
        return Err(ReuseOptError::CertMismatch {
            reason: "cert_digest commitment mismatch",
        });
    }
    verify_reuse_loop_plan(after, rc_plan, plan, interner)?;
    if let Some(bytes) = &cert.plan_bytes {
        let decoded = decode_reuse_loop_plan(bytes)?;
        if decoded != *plan {
            return Err(ReuseOptError::CertMismatch {
                reason: "embedded binary plan_bytes disagrees with ReuseLoopPlan",
            });
        }
    }
    Ok(())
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

fn build_opt_stats(plan: &ReuseLoopPlan, unique_edges_written: usize) -> ReuseOptStats {
    let nonescaping_param_bits: u32 = plan
        .func_escapes
        .iter()
        .map(|s| s.nonescaping_fn_params.count_ones())
        .sum();
    ReuseOptStats {
        trmc_lowered: plan.stats.trmc_lowered_funcs,
        total_reuses: plan.stats.total_reuse_sites,
        loop_reuses: plan.stats.theta_loop_reuses,
        recursive_reuses: plan.stats.recursive_func_reuses,
        static_unique_reuses: plan.stats.static_unique_reuses,
        dynamic_reuses: plan.stats.dynamic_rc_reuses,
        dismantle_composed_reuses: plan.stats.dismantle_composed_reuses,
        frame_callables: plan.stats.frame_callable_closures,
        heap_closures: plan.stats.heap_rc_closures,
        nonescaping_param_bits,
        steady_state_allocs_eliminated: plan.stats.static_unique_reuses
            + plan.stats.frame_callable_closures,
        unique_edges_written,
    }
}

#[cfg(test)]
mod tests {
    use zed_hash::Digest;

    use super::{
        REUSE_OPT_CERT_HASH_TAG, ReuseOptConfig, ReuseOptError, ReuseOptStats,
        compute_reuse_opt_cert_digest,
    };

    #[test]
    fn reuse_opt_config_digest_and_display_invariants() {
        let rel = ReuseOptConfig::release();
        let dbg = ReuseOptConfig::debug();
        assert_eq!(ReuseOptConfig::default(), rel);
        assert!(rel.enable_trmc && rel.enable_unique_alias_writeback && rel.emit_binary_plan);
        assert!(!dbg.enable_trmc && !dbg.enable_unique_alias_writeback && !dbg.emit_binary_plan);
        assert!(REUSE_OPT_CERT_HASH_TAG.contains("reuse_cert"));

        let d1 = compute_reuse_opt_cert_digest(Digest::ZERO, Digest::ZERO, Digest::ZERO);
        let d2 = compute_reuse_opt_cert_digest(Digest::ZERO, Digest::ZERO, Digest::ZERO);
        assert_eq!(d1, d2);
        assert_ne!(d1, Digest::ZERO);

        let st = ReuseOptStats {
            trmc_lowered: 1,
            total_reuses: 2,
            loop_reuses: 1,
            recursive_reuses: 1,
            static_unique_reuses: 1,
            dynamic_reuses: 1,
            dismantle_composed_reuses: 1,
            frame_callables: 1,
            heap_closures: 0,
            nonescaping_param_bits: 3,
            steady_state_allocs_eliminated: 2,
            unique_edges_written: 4,
        };
        assert!(st.to_string().contains("trmc=1"));
        assert!(st.to_string().contains("steady_allocs_elim=2"));

        let e = ReuseOptError::CertMismatch { reason: "test" };
        assert!(e.to_string().contains("test"));
    }
}
