//! Whole-loop/recursive Perceus reuse, Value-Hole TRMC lowering, and
//! `REFCOUNT_FRAME` escape-specialization optimization pass (`R4-02b/reuse-opt`,
//! `design/05-compilation-and-runtime/01-zir-and-memory.md` §2.4, §2.4.1–§2.4.3).
//!
//! Orchestrates:
//! 1. Value-Hole TRMC detection and RVSDG `Theta` lowering (`lower_trmc_module`),
//! 2. Whole-loop & recursive Perceus reuse pairing with static `AliasClass::Unique`
//!    elision of runtime `rc == 1` checks, pure-`Gamma`-bridged reuse strengthening,
//!    and §2.4.1/§2.4.2 composition,
//! 3. Post-RC greatest-fixpoint 64-bit `nonescaping_fn_params` & `REFCOUNT_FRAME`
//!    stack-closure specialization,
//! 4. Independent fail-closed verification (`verify_reuse_loop_plan`) and
//!    self-contained certificate digest emission (`ReuseOptCert`).

#![forbid(unsafe_code)]

use std::fmt;

use thiserror::Error;
use zed_intern::Interner;
use zed_verify::ReuseCheckError;
use zed_zir::{
    AliasClass, ModuleRcPlan, ReuseLoopError, ReuseLoopPlan, ZirError, ZirModule,
    alpha_hash_module, apply_alias_facts, compute_reuse_loop_digest, encode_reuse_loop_plan,
    lower_trmc_module, plan_reuse_loop_with_trmc, validate_module, verify_reuse_loop_plan,
};

use crate::laws::OptLevel;

#[path = "reuse_parity.rs"]
mod parity;

pub use parity::{ReuseParityReport, verify_reuse_module_invariants, verify_value_hole_parity};
pub use zed_verify::{REUSE_OPT_CERT_HASH_TAG, ReuseOptCert, compute_reuse_opt_cert_digest};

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
    let crypto_clean = module.cryptosafe_funcs.is_empty();
    let run_trmc = config.enable_trmc && config.opt_level != OptLevel::Fast && crypto_clean;
    let (mut opt_module, trmc_funcs) = if run_trmc {
        lower_trmc_module(module)?
    } else {
        (module.clone(), Vec::new())
    };
    let (mut plan, mut rc_plan) = plan_reuse_loop_with_trmc(&opt_module, trmc_funcs, interner)?;
    let mut plan_dirty = false;
    if crypto_clean && config.opt_level != OptLevel::Fast {
        plan_dirty |= parity::strengthen_pure_gamma_reuses(&opt_module, &mut rc_plan, &mut plan)?;
    }

    let mut unique_edges_written = 0usize;
    if config.enable_unique_alias_writeback && crypto_clean {
        let before_aliases: Vec<AliasClass> =
            opt_module.edge_facts.iter().map(|ef| ef.alias).collect();
        apply_alias_facts(&mut opt_module, &rc_plan);
        for (ef, &prev) in opt_module.edge_facts.iter().zip(before_aliases.iter()) {
            if ef.alias != prev {
                plan_dirty = true;
                unique_edges_written += usize::from(ef.alias == AliasClass::Unique);
            }
        }
    }
    if plan_dirty {
        plan.digest = compute_reuse_loop_digest(&plan, &opt_module, interner)?;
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

/// Independently verifies a [`ReuseOptCert`] against `(before, after, rc_plan, plan)`
/// via the tiny-TCB `zed-verify::verify_reuse_opt_cert` transition replay checker.
pub fn verify_reuse_opt_cert(
    before: &ZirModule,
    after: &ZirModule,
    rc_plan: &ModuleRcPlan,
    plan: &ReuseLoopPlan,
    cert: &ReuseOptCert,
    interner: &Interner,
) -> Result<(), ReuseOptError> {
    zed_verify::verify_reuse_opt_cert(before, after, rc_plan, plan, cert, interner)
        .map(|_| ())
        .map_err(|err| match err {
            ReuseCheckError::InvalidZir(e) => ReuseOptError::InvalidZir(e),
            ReuseCheckError::ReuseLoop(e) => ReuseOptError::ReuseLoop(e),
            ReuseCheckError::CertMismatch { reason }
            | ReuseCheckError::TransitionMismatch { reason } => {
                ReuseOptError::CertMismatch { reason }
            }
        })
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
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{AliasClass, ConstVal, EdgeFact, ModuleBuilder, PrimOp, RegionKind, ZirType};

    use super::{ReuseOptConfig, ReuseOptError, optimize_reuse, verify_reuse_module_invariants};
    use crate::hoist::hoist_pure_invariants;

    #[test]
    fn parity_outcome_guard_and_config_invariants() {
        use zed_hash::Digest;
        use zed_zir::{ValueHoleEvalResult, ValueHoleEvalStats, ValueHoleOp, ValueHoleProgram};
        let (rel, dbg) = (ReuseOptConfig::release(), ReuseOptConfig::debug());
        assert_eq!(ReuseOptConfig::default(), rel);
        assert!(
            rel.enable_trmc
                && !dbg.enable_trmc
                && super::REUSE_OPT_CERT_HASH_TAG.contains("reuse_cert")
        );
        assert_ne!(
            super::compute_reuse_opt_cert_digest(Digest::ZERO, Digest::ZERO, Digest::ZERO),
            Digest::ZERO
        );
        assert!(
            super::ReuseOptStats {
                trmc_lowered: 1,
                ..super::ReuseOptStats::default()
            }
            .to_string()
            .contains("trmc=1")
        );
        assert!(
            ReuseOptError::CertMismatch { reason: "x" }
                .to_string()
                .contains('x')
        );
        let prog = ValueHoleProgram {
            op: ValueHoleOp::MapAffine { scale: 2, bias: 1 },
            input_unique: true,
            frame_callable_step: true,
        };
        let ok_ref = ValueHoleEvalResult {
            outcome: Ok(vec![3]),
            stats: ValueHoleEvalStats {
                heap_cell_allocs: 1,
                closure_heap_allocs: 1,
                in_place_reuses: 0,
                max_stack_depth: 2,
                live_objects: 0,
                frame_sentinel_verified: true,
            },
        };
        let ok_opt = ValueHoleEvalResult {
            outcome: Ok(vec![3]),
            stats: ValueHoleEvalStats {
                heap_cell_allocs: 0,
                closure_heap_allocs: 0,
                in_place_reuses: 1,
                max_stack_depth: 1,
                live_objects: 0,
                frame_sentinel_verified: true,
            },
        };
        assert!(super::parity::check_value_hole_outcomes(1, prog, &ok_ref, &ok_opt).is_ok());
        let mut b = ok_opt.clone();
        b.outcome = Ok(vec![9]);
        assert!(super::parity::check_value_hole_outcomes(1, prog, &ok_ref, &b).is_err());
        let mut b = ok_opt.clone();
        b.stats.max_stack_depth = 2;
        assert!(super::parity::check_value_hole_outcomes(1, prog, &ok_ref, &b).is_err());
        let mut b = ok_opt.clone();
        b.stats.live_objects = 1;
        assert!(super::parity::check_value_hole_outcomes(1, prog, &ok_ref, &b).is_err());
        let mut b = ok_opt.clone();
        b.stats.frame_sentinel_verified = false;
        assert!(super::parity::check_value_hole_outcomes(1, prog, &ok_ref, &b).is_err());
        let mut b = ok_opt.clone();
        b.stats.heap_cell_allocs = 1;
        assert!(super::parity::check_value_hole_outcomes(1, prog, &ok_ref, &b).is_err());
        let mut b = ok_opt.clone();
        b.stats.closure_heap_allocs = 1;
        assert!(super::parity::check_value_hole_outcomes(1, prog, &ok_ref, &b).is_err());
        let sh = ValueHoleProgram {
            input_unique: false,
            frame_callable_step: false,
            ..prog
        };
        let mut b = ok_opt;
        b.stats.heap_cell_allocs = 2;
        assert!(super::parity::check_value_hole_outcomes(1, sh, &ok_ref, &b).is_err());
    }

    #[test]
    fn pure_gamma_bridged_tuple_reuse_and_cryptosafe_isolation() -> Result<(), ReuseOptError> {
        let (mut intr, sp) = (Interner::new(), Span::synthetic());
        let (fi, fb) = (
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        );
        let mut ftup = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
        ftup.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, r_fn, ps) = b.begin_function(
            intr.intern("step"),
            &[
                zed_zir::ParamSpec::new(fi.clone()),
                zed_zir::ParamSpec::new(fi.clone()),
                zed_zir::ParamSpec::new(fb),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, tup) = b.emit_prim(r_fn, PrimOp::TupleMake, &[ps[0], ps[1]], ftup.clone(), sp)?;
        let (_, x0) = b.emit_prim(r_fn, PrimOp::TupleGet(0), &[tup], fi.clone(), sp)?;
        let (_, x1) = b.emit_prim(r_fn, PrimOp::TupleGet(1), &[tup], fi.clone(), sp)?;
        let (b0, p0) = b.create_region(
            RegionKind::GammaBranch,
            &[zed_zir::ParamSpec::new(fi.clone())],
        )?;
        let (_, c1) = b.emit_const(b0, ConstVal::Int(Int::from(1i64)), fi.clone(), sp)?;
        let (_, inc) = b.emit_prim(b0, PrimOp::Add, &[p0[0], c1], fi.clone(), sp)?;
        b.set_region_results(b0, &[inc])?;
        let (b1, p1) = b.create_region(
            RegionKind::GammaBranch,
            &[zed_zir::ParamSpec::new(fi.clone())],
        )?;
        b.set_region_results(b1, &[p1[0]])?;
        let (_, g_outs) = b.emit_gamma(r_fn, ps[2], &[x0], &[b0, b1], &[fi], sp)?;
        let (_, rebuilt) = b.emit_prim(r_fn, PrimOp::TupleMake, &[g_outs[0], x1], ftup, sp)?;
        b.set_region_results(r_fn, &[rebuilt])?;
        let m = b.finish();
        let res = verify_reuse_module_invariants(&m, &intr, &ReuseOptConfig::release())?;
        assert!(res.stats.total_reuses >= 1);

        let mut cs_mod = m;
        cs_mod.cryptosafe_funcs.push(fid);
        let cs_res = optimize_reuse(&cs_mod, &intr, &ReuseOptConfig::release())?;
        assert_eq!(cs_res.stats.trmc_lowered, 0);
        Ok(())
    }

    #[test]
    fn hoist_pure_invariants_lifts_bytes_and_downgrades_unique()
    -> Result<(), Box<dyn std::error::Error>> {
        let (mut intr, sp) = (Interner::new(), Span::synthetic());
        let (fi, fb) = (
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        );
        let mut f_bs = EdgeFact::typed(ZirType::Bytes);
        f_bs.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, r_fn, ps) = b.begin_function(
            intr.intern("loop_inv"),
            &[zed_zir::ParamSpec::new(fi.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (r_th, tps) = b.create_region(
            RegionKind::ThetaBody,
            &[zed_zir::ParamSpec::new(fi.clone())],
        )?;
        let (_, c0) = b.emit_const(r_th, ConstVal::Int(Int::from(0i64)), fi.clone(), sp)?;
        let (_, bs) = b.emit_prim(r_th, PrimOp::BytesMake, &[], f_bs, sp)?;
        let (_, blen) = b.emit_prim(r_th, PrimOp::BytesLen, &[bs], fi.clone(), sp)?;
        let (_, next) = b.emit_prim(r_th, PrimOp::Add, &[tps[0], blen], fi.clone(), sp)?;
        let (_, cond) = b.emit_prim(r_th, PrimOp::Lt, &[next, c0], fb, sp)?;
        b.set_region_results(r_th, &[cond, next])?;
        let (_, th_outs) = b.emit_theta(r_fn, r_th, &[ps[0]], &[fi], sp)?;
        b.set_region_results(r_fn, &th_outs)?;
        let out = hoist_pure_invariants(&b.finish())?;
        assert!(out.report.hoisted_loop_invariant >= 2);
        assert_eq!(
            out.module.edge_fact(bs).map(|f| f.alias),
            Some(AliasClass::Shared)
        );
        Ok(())
    }
}
