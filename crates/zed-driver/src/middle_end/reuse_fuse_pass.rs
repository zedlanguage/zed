//! Certified `R4-02b` middle-end pass wiring recursive fusion (`zed_opt::rec_fuse`),
//! Value-Hole TRMC (`lower_trmc_module`), and whole-loop/recursive Perceus reuse
//! (`zed_opt::reuse`) with independent fail-closed `zed-verify` certificate checks.
//!
//! Runs strictly in `O((V + E) log F)` iterative time while enforcing:
//! - `@cryptosafe` isolation (zero transformations on modules carrying `@cryptosafe`),
//! - `@fuel(n)` step-accounting preservation (no cross-function fusion/inlining when
//!   fuel bounds are present),
//! - independent `zed_verify::verify_rec_fuse_cert` (`Grade::Proved`) before accepting
//!   any fused module,
//! - independent `zed_verify::verify_reuse_opt_cert` (`Grade::Proved`) before accepting
//!   any TRMC/reuse-specialized module,
//! - structural ZIR + `BoundaryRepr` validity (`validate_module`), Perceus RC balance
//!   (`verify_rc_balance`), and zero multi-use `AliasClass::Unique` conflicts.

#![forbid(unsafe_code)]

use std::borrow::Cow;

use zed_codegen::CodegenError;
use zed_intern::Interner;
use zed_opt::rec_fuse::{RecFuseConfig, RecFuseError, RecFuseResult, optimize_rec_fuse};
use zed_opt::reuse::{ReuseOptConfig, ReuseOptError, ReuseOptResult, optimize_reuse};
use zed_stage::{PublishedEndingVerdict, StagedUnit};
use zed_verify::{
    RecFuseAuditReport, ReuseAuditReport, find_multi_use_unique_values, verify_rec_fuse_cert,
    verify_reuse_opt_cert,
};
use zed_zir::{AliasClass, ModuleRcPlan, NodeKind, ZirModule, validate_module, verify_rc_balance};

use crate::DriverError;
use crate::middle_end::MiddleEndReport;
use crate::oracle_opt::ensure_proved_grade;

/// Summary counters emitted by [`run_reuse_fuse_pass`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ReuseFuseStats {
    /// Total Perceus reuse tokens paired across acyclic, `Theta` loop, and recursive scopes.
    pub reuse_tokens_paired: usize,
    /// Static `AliasClass::Unique` reuse sites with elided `rc == 1` branch.
    pub static_unique_reuses: usize,
    /// Functions lowered via Value-Hole TRMC into `O(1)`-stack `Theta` loops.
    pub trmc_lowered: usize,
    /// Recursive/container fusion steps independently verified by `zed-verify::rec_fuse_check`.
    pub rec_fusions_verified: usize,
    /// Non-escaping closures specialized to `REFCOUNT_FRAME` stack callables.
    pub frame_callables: usize,
    /// `true` when rewriting was skipped for `@cryptosafe` or attached-table isolation.
    pub skipped_isolated: bool,
}

/// Output bundle returned by [`run_reuse_fuse_pass`].
#[derive(Clone, Debug)]
pub struct ReuseFuseOutcome {
    /// Counters surfaced onto [`MiddleEndReport`] and `--remarks=opt`.
    pub stats: ReuseFuseStats,
    /// Verified optimized `(ZirModule, ModuleRcPlan)` replacing the input residual, if applied.
    pub replaced: Option<(ZirModule, ModuleRcPlan)>,
}

/// Recursive-fusion optimizer hook (injectable for fail-closed tamper testing).
pub type RecFuseFn =
    fn(&ZirModule, &Interner, &RecFuseConfig) -> Result<RecFuseResult, RecFuseError>;

/// Perceus reuse + Value-Hole TRMC optimizer hook (injectable for fail-closed tamper testing).
pub type ReuseOptFn =
    fn(&ZirModule, &Interner, &ReuseOptConfig) -> Result<ReuseOptResult, ReuseOptError>;

/// Records `stats` onto `report` for `--remarks=opt` display and telemetry.
pub const fn record_report(report: &mut MiddleEndReport, stats: ReuseFuseStats) {
    report.reuse_tokens_paired = stats.reuse_tokens_paired;
    report.trmc_lowered = stats.trmc_lowered;
    report.rec_fusions_verified = stats.rec_fusions_verified;
}

/// Returns `true` when `staged` declares any `@fuel(n)`-bounded definition whose
/// per-function fuel accounting forbids cross-function fusion or TRMC reshaping.
#[must_use]
pub fn staged_has_fuel_bounds(staged: &StagedUnit) -> bool {
    staged.rec_effects.defs.iter().any(|(&def_id, eff)| {
        matches!(eff.ending, PublishedEndingVerdict::FuelBounded { .. })
            || staged
                .typed
                .termination_verdict(def_id)
                .is_some_and(|v| v.fuel_limit.is_some())
    })
}

/// Runs certified recursive fusion (`zed_opt::rec_fuse` -> `zed_verify::verify_rec_fuse_cert`)
/// followed by whole-loop/recursive Perceus reuse + Value-Hole TRMC (`zed_opt::reuse` ->
/// `zed_verify::verify_reuse_opt_cert`) over `module`.
///
/// # Errors
/// Fails closed with [`DriverError`] on invalid ZIR, broken `BoundaryRepr` invariants,
/// rejected or downgraded certificates, or unbalanced Perceus RC plans.
pub fn run_reuse_fuse_pass(
    module: &ZirModule,
    interner: &Interner,
) -> Result<ReuseFuseOutcome, DriverError> {
    run_reuse_fuse_pass_opts(module, interner, true)
}

/// Runs [`run_reuse_fuse_pass`] with an explicit `allow_rec_transform` gate
/// (`false` when `@fuel(n)` bounds prohibit cross-function fusion or TRMC reshaping).
///
/// # Errors
/// See [`run_reuse_fuse_pass`].
pub fn run_reuse_fuse_pass_opts(
    module: &ZirModule,
    interner: &Interner,
    allow_rec_transform: bool,
) -> Result<ReuseFuseOutcome, DriverError> {
    run_reuse_fuse_pass_with(
        module,
        interner,
        allow_rec_transform,
        optimize_rec_fuse,
        optimize_reuse,
    )
}

/// [`run_reuse_fuse_pass_opts`] with injectable `rec_fuse_fn` and `reuse_fn` hooks;
/// every independent `zed-verify` check runs unconditionally so any tampered
/// optimization output or certificate fails closed.
///
/// # Errors
/// Returns [`DriverError`] on invalid ZIR, optimizer error, certificate mismatch,
/// verification grade below `Grade::Proved`, or RC balance violation.
pub fn run_reuse_fuse_pass_with(
    module: &ZirModule,
    interner: &Interner,
    allow_rec_transform: bool,
    rec_fuse_fn: RecFuseFn,
    reuse_fn: ReuseOptFn,
) -> Result<ReuseFuseOutcome, DriverError> {
    if is_isolated_module(module) {
        return Ok(ReuseFuseOutcome {
            stats: ReuseFuseStats {
                skipped_isolated: true,
                ..ReuseFuseStats::default()
            },
            replaced: None,
        });
    }
    validate_module(module).map_err(zed_opt::OptError::from)?;
    let can_reshape = allow_rec_transform && !has_unclonable_parallel_nodes(module);
    let has_loop_plans = !module.theta_plans.is_empty() || !module.frame_plans.is_empty();
    let clean_in = prepare_reuse_input(module, has_loop_plans);

    let (working, rec_fusions_verified) = if can_reshape {
        run_verified_rec_fuse(clean_in.as_ref(), interner, rec_fuse_fn)?
    } else {
        (Cow::Borrowed(clean_in.as_ref()), 0)
    };

    let reuse_cfg = ReuseOptConfig {
        enable_trmc: can_reshape,
        emit_binary_plan: false,
        verify_after: false,
        ..ReuseOptConfig::release()
    };
    let reused = reuse_fn(working.as_ref(), interner, &reuse_cfg)
        .map_err(|err| DriverError::Runtime(format!("reuse optimization failed: {err}")))?;
    let reuse_audit = verify_reuse_opt_result(working.as_ref(), &reused, interner)?;
    drop(working);
    drop(clean_in);

    let mut final_mod = reused.module;
    if has_loop_plans {
        final_mod.theta_plans = module.theta_plans.clone();
        final_mod.frame_plans = module.frame_plans.clone();
    }
    let final_rc = reused.rc_plan;
    downgrade_conflicting_unique_in_place(&mut final_mod);
    validate_module(&final_mod).map_err(zed_opt::OptError::from)?;
    verify_rc_balance(&final_mod, &final_rc).map_err(CodegenError::InvalidRcPlan)?;

    let stats = ReuseFuseStats {
        reuse_tokens_paired: reuse_audit.reuse_sites_verified,
        static_unique_reuses: reused.stats.static_unique_reuses,
        trmc_lowered: reuse_audit.trmc_funcs_verified,
        rec_fusions_verified,
        frame_callables: reuse_audit.frame_callables_verified,
        skipped_isolated: false,
    };
    Ok(ReuseFuseOutcome {
        stats,
        replaced: Some((final_mod, final_rc)),
    })
}

/// Independently verifies `result.cert` against `(before -> result.module)` via
/// `zed_verify::verify_rec_fuse_cert`, enforcing `Grade::Proved` and exact step counts.
///
/// # Errors
/// Returns [`DriverError`] when verification rejects `result.cert` or counts diverge.
pub fn verify_rec_fuse_result(
    before: &ZirModule,
    result: &RecFuseResult,
    interner: &Interner,
) -> Result<RecFuseAuditReport, DriverError> {
    let audit = verify_rec_fuse_cert(before, &result.module, &result.cert, interner)
        .map_err(|err| DriverError::Runtime(format!("rec-fuse cert check failed: {err}")))?;
    ensure_proved_grade(audit.grade)?;
    if audit.steps_verified != result.stats.steps_applied {
        return Err(DriverError::Runtime(format!(
            "rec-fuse cert step count mismatch: verified {} != applied {}",
            audit.steps_verified, result.stats.steps_applied
        )));
    }
    Ok(audit)
}

/// Independently verifies `result.cert` against `(before -> result.module)` via
/// `zed_verify::verify_reuse_opt_cert`, enforcing `Grade::Proved`.
///
/// # Errors
/// Returns [`DriverError`] when verification rejects `result.cert` or grades it below `Proved`.
pub fn verify_reuse_opt_result(
    before: &ZirModule,
    result: &ReuseOptResult,
    interner: &Interner,
) -> Result<ReuseAuditReport, DriverError> {
    let audit = verify_reuse_opt_cert(
        before,
        &result.module,
        &result.rc_plan,
        &result.plan,
        &result.cert,
        interner,
    )
    .map_err(|err| DriverError::Runtime(format!("reuse cert check failed: {err}")))?;
    ensure_proved_grade(audit.grade)?;
    Ok(audit)
}

fn run_verified_rec_fuse<'a>(
    before: &'a ZirModule,
    interner: &Interner,
    rec_fuse_fn: RecFuseFn,
) -> Result<(Cow<'a, ZirModule>, usize), DriverError> {
    let rec_cfg = RecFuseConfig {
        verify_after: false,
        emit_binary_cert: false,
        ..RecFuseConfig::release()
    };
    let fused = rec_fuse_fn(before, interner, &rec_cfg)
        .map_err(|err| DriverError::Runtime(format!("rec-fuse optimization failed: {err}")))?;
    let audit = verify_rec_fuse_result(before, &fused, interner)?;
    if audit.steps_verified == 0 {
        return Ok((Cow::Borrowed(before), 0));
    }
    validate_module(&fused.module).map_err(zed_opt::OptError::from)?;
    Ok((Cow::Owned(fused.module), audit.steps_verified))
}

fn is_isolated_module(module: &ZirModule) -> bool {
    !module.cryptosafe_funcs.is_empty()
        || !module.patch_plans.is_empty()
        || !module.splice_plans.is_empty()
        || !module.stream_plans.is_empty()
        || module
            .theta_plans
            .iter()
            .any(|p| p.key_only_split.cryptosafe_padded_bound.is_some())
        || module.has_par_fork_plans()
}

fn has_unclonable_parallel_nodes(module: &ZirModule) -> bool {
    module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }
        )
    })
}

fn prepare_reuse_input(module: &ZirModule, strip_loop_plans: bool) -> Cow<'_, ZirModule> {
    let multi = find_multi_use_unique_values(module);
    if multi.is_empty() && !strip_loop_plans {
        return Cow::Borrowed(module);
    }
    let mut cleaned = module.clone();
    for vid in multi {
        if let Some(ef) = cleaned.edge_facts.get_mut(vid.0 as usize) {
            ef.alias = AliasClass::Shared;
        }
    }
    if strip_loop_plans {
        cleaned.theta_plans.clear();
        cleaned.frame_plans.clear();
    }
    Cow::Owned(cleaned)
}

fn downgrade_conflicting_unique_in_place(module: &mut ZirModule) {
    for vid in find_multi_use_unique_values(module) {
        if let Some(ef) = module.edge_facts.get_mut(vid.0 as usize) {
            ef.alias = AliasClass::Shared;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp, RegionKind, ZirType};

    #[test]
    fn downgrade_conflicting_unique_in_place_clears_multi_use_unique() {
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let f_main = it.intern("main");
        let fi = EdgeFact::typed(ZirType::Int);
        let mut fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        fa.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (mr, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
        let (_, c1) = b
            .emit_const(mr, ConstVal::Int(Int::from(7_i64)), fi.clone(), sp)
            .expect("c");
        let (_, arr) = b
            .emit_prim(mr, PrimOp::ArrayMake, &[c1], fa.clone(), sp)
            .expect("arr");
        let (_, p1) = b
            .emit_prim(mr, PrimOp::ArrayPush, &[arr, c1], fa.clone(), sp)
            .expect("p1");
        let (_, p2) = b
            .emit_prim(mr, PrimOp::ArrayPush, &[arr, c1], fa, sp)
            .expect("p2");
        let (_, l1) = b
            .emit_prim(mr, PrimOp::ArrayLen, &[p1], fi.clone(), sp)
            .expect("l1");
        let (_, l2) = b
            .emit_prim(mr, PrimOp::ArrayLen, &[p2], fi.clone(), sp)
            .expect("l2");
        let (_, sum) = b
            .emit_prim(mr, PrimOp::Add, &[l1, l2], fi, sp)
            .expect("sum");
        b.set_region_results(mr, &[sum]).expect("res");
        let fid = b.add_function(f_main, mr, true, sp);
        b.set_entry(fid.expect("fid"));
        let mut m = b.finish();
        assert!(!find_multi_use_unique_values(&m).is_empty());
        downgrade_conflicting_unique_in_place(&mut m);
        assert!(find_multi_use_unique_values(&m).is_empty());
        assert!(validate_module(&m).is_ok());
    }
}
