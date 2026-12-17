//! Driver middle end: strategy scheduling, algebraic laws + Weld/cross-fn fusion, e-graph + verify.

#![forbid(unsafe_code)]

mod cross_fn_fuse_pass;
mod egraph_newton;
pub mod egraph_pass;
mod egraph_subdag;
mod guard;
pub mod pass_cert;
pub mod reactive_pass;
pub mod reactive_remarks;
pub mod reuse_fuse_pass;
mod sm_fuse_pass;
pub mod strategy_driver;
pub mod stream_fuse_pass;
/// Certified UMP-8 universal carrier & multi-stage codec fusion middle-end pass.
pub mod ump8_carrier_codec_pass;
/// Certified UMP-3A inter-procedural SROA middle-end pass.
pub mod ump_interproc_sroa_pass;
/// Certified UMP-2 polyvariant Perceus ownership specialization middle-end pass.
pub mod ump_rc_spec_pass;
/// Vectorization, `intrinsic_vec`, `BilinearCert`, `ParFork`, and placement pass (`R7-02b` + `R9-04b`).
pub mod vector_par_pass;

pub use egraph_pass::{
    EGraphCertEntry, EGraphPassConfig, EGraphPassOutput, check_egraph_cert,
    check_egraph_cert_with_policy, egraph_pass, egraph_pass_with_config,
};
pub use strategy_driver::{
    CryptosafeFastPlan, ProofUnlockSummary, StrategySchedule, compute_module_proof_unlocks,
    enrich_report_with_ddg_unlocks, host_target_kind, select_and_validate_strategy,
    select_strategy_mode, validate_cryptosafe_fast_path, validate_strategy_for_mode,
};

use crate::oracle_opt::plan_and_verify_opt_rc;
pub use guard::unsupported_table;
use guard::{
    optimize_and_check, reemit_ddg_and_replan_rc, run_ad_opt_pass, run_contify_scc_pass,
    run_reactive_and_stream_passes, run_rec_dp_pass, run_unsupported_table_path,
    run_wave_o8_and_loop_nest_passes,
};
use zed_intern::Interner;
use zed_opt::strategy::OptStrategyMode;
use zed_opt::{
    Determinism, OptError, PipelineOptConfig, PipelineOptResult, apply_fold_plans, optimize_module,
};
use zed_stage::{StageLimits, StagedUnit};
use zed_zir::{ModuleRcPlan, ZirModule, validate_module};

use crate::DriverError;

/// Configuration for [`crate::compile_source`].
#[derive(Clone, Copy, Debug)]
pub struct CompileConfig {
    /// Staging work and memory bounds (`W = 10^8`, `M = 64 MiB` by default).
    pub stage_limits: StageLimits,
    /// Automatically links referenced exports from the embedded standard prelude (`true` by default).
    pub use_prelude: bool,
    /// Middle-end optimization level applied to the residual module (`Release` by default).
    pub middle_end: MiddleEndLevel,
}

impl Default for CompileConfig {
    fn default() -> Self {
        Self::at(MiddleEndLevel::Release)
    }
}

impl CompileConfig {
    /// Default limits and prelude linking with the middle end at `level`.
    #[must_use]
    pub fn at(middle_end: MiddleEndLevel) -> Self {
        Self {
            stage_limits: StageLimits::default(),
            use_prelude: true,
            middle_end,
        }
    }
}

/// Optimization level of the driver middle end.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum MiddleEndLevel {
    /// Skip the middle end; codegen sees the unoptimized residual module.
    Off,
    /// Location-preserving laws only, fusion and e-graph suppressed (`--debug`).
    Debug,
    /// Full law catalog, fusion, fold plans, and e-graph extraction.
    #[default]
    Release,
}

/// Counters and strategy digests describing one middle-end run over a compiled unit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MiddleEndReport {
    /// Level the middle end ran at.
    pub level: MiddleEndLevel,
    /// Reason the optimizer was not run, when it was skipped.
    pub skipped: Option<&'static str>,
    /// Whether the residual module was replaced by the optimized module.
    pub applied: bool,
    /// Algebraic-law rewrites applied.
    pub law_rewrites: usize,
    /// Weld fusions applied.
    pub fusions: usize,
    /// Intermediate collections removed by fusion.
    pub deforested: usize,
    /// Steps in the combined certificate replayed by `zed-verify`.
    pub cert_steps: usize,
    /// Fold plans extracted from the optimized module.
    pub fold_plans: usize,
    /// Functions saturated and extracted through the e-graph.
    pub egraph_funcs: usize,
    /// E-graph rule merges across all saturated functions.
    pub egraph_merges: usize,
    /// Perceus reuse tokens paired across loop, recursive, and acyclic scopes (`R4-02b`).
    pub reuse_tokens_paired: usize,
    /// Functions lowered via Value-Hole TRMC into `O(1)`-stack `Theta` loops (`R4-02b`).
    pub trmc_lowered: usize,
    /// Recursive/container fusion steps verified by `zed-verify::rec_fuse_check` (`R4-02b`).
    pub rec_fusions_verified: usize,
    /// Per-function `EGraphCert` certificates independently verified by `zed-verify`.
    pub egraph_certs_verified: usize,
    /// Total Tarjan SCCs solved by `zed_opt::newton_fix` across converged e-graphs.
    pub egraph_newton_sccs: usize,
    /// Active validated `zed_opt::strategy` + `zed_codegen::strategy` digest (`[0; 32]` when `Off`).
    pub strategy_digest: [u8; 32],
    /// Active validated `zed_codegen::strategy` lowering-plan digest (`[0; 32]` when `Off`).
    pub codegen_strategy_digest: [u8; 32],
    /// Unlocked proof count from `proof_catalog`, safe niche unboxing, and DDG ranks.
    pub proof_unlocks: usize,
    /// Values classified into 8-byte unboxed/niched registers via `proof_catalog::niche`.
    pub niche_unboxed: usize,
    /// Values certified eligible for alias-free affine vectorization via `DdgEdgeRank`.
    pub ddg_vectorizable: usize,
    /// Certified vectorized `Theta` loops and SLP packs (`zed_opt::vectorize`).
    pub vectorized_loops: usize,
    /// Per-tier `TierVectorPlan`s computed by `zed_opt::intrinsic_vec::plan_multi_tier_vectorization`.
    pub tier_vector_plans: usize,
    /// Tier-aware `zed_opt::intrinsic_vec` rewrites and vectorized tier-wrapper plans.
    pub intrinsic_vec_rewrites: usize,
    /// Certified `BilinearCert` lowerings verified by `zed-verify` (`zed_opt::bilinear_lower`).
    pub bilinear_lowerings: usize,
    /// Admitted `ParFork` parallel lanes and coarsened `DagSchedule` chunks (`zed_opt::par_fork_plan`).
    pub par_fork_chunks: usize,
    /// Verified antichain multicore CPU / GPU placement decisions (`zed_opt::placement`).
    pub placement_decisions: usize,
    /// AD algebraic identities, tuple projections, and dead nodes eliminated by `ad_opt`.
    pub ad_nodes_eliminated: usize,
    /// Node count of the residual module before optimization.
    pub nodes_before: usize,
    /// Node count of the residual module after optimization.
    pub nodes_after: usize,
    /// `R9-01c` reactive staging, soft-reactive hoisting, and retained-port counters.
    pub reactive: reactive_pass::ReactivePassStats,
    /// `R5-02a/stream-fuse` stream plans optimized in Release mode.
    pub stream_plans_fused: usize,
    /// `StreamFuseCert`s independently verified to `Grade::Proved`.
    pub stream_fuse_certs_verified: usize,
    /// Intermediate stream stages eliminated by `stream_fuse`.
    pub stream_stages_eliminated: usize,
    /// Mutually tail-recursive SCCs fused into `Theta` loops (`Wave O2-A`).
    pub contify_sccs_fused: usize,
    /// Total member functions fused by `contify_scc` (`Wave O2-A`).
    pub contify_scc_funcs_fused: usize,
    /// Tuple-returning `Gamma` joins split into multi-output scalar `Gamma`s (`Wave O25`).
    pub gamma_tuples_split: usize,
    /// `Gamma` arm `EdgeFact` domains tightened by `gamma_refine` (`Wave O8`).
    pub gamma_facts_refined: usize,
    /// Pure loop-invariant nodes hoisted from `Theta` bodies by `theta_licm` (`Wave O8`).
    pub theta_licm_hoisted: usize,
    /// Small pure non-recursive helper calls inlined by `zed_opt::inline_small` (`Wave O12`).
    pub inlined_small_helpers: usize,
    /// `TupleGet(TupleMake)` and `RecordGet(RecordMake)` projections folded after inlining (`Wave O12`).
    pub folded_small_projections: usize,
    /// Naive recursive functions rewritten into bottom-up DP loops by `zed_opt::rec_dp` (`Wave O22A`).
    pub rec_dp_lowered: usize,
    /// `d >= 2` affine-wavefront DP rewrites carrying a certified `ThetaWavefrontSpec` (`Wave O22A`).
    pub rec_dp_wavefronts: usize,
    /// Invariant inner `Theta` reductions hoisted out of outer `Theta` loops (`Wave O23`).
    pub nested_reductions_hoisted: usize,
    /// Unit-stride induction `PrimOp::Mod` sites strength-reduced to wraparound `rem`
    /// counters (`Wave O23`).
    pub iv_mod_strength_reduced: usize,
    /// Step 9B ML planner counts (`quant_gemm_fuse`, `online_reduce_fuse`, `vmap_batch_lift`).
    pub ml: crate::ml_pass::MlPlanCounts,
    /// Inter-procedural producer-consumer collection clusters fused (`Wave O24`).
    pub cross_fn_collections_fused: usize,
    /// Intermediate collection allocations eliminated by `cross_fn_fuse` (`Wave O24`).
    pub cross_fn_intermediate_arrays_eliminated: usize,
    /// Polyvariant `Unique`-specialized function clones certified by `zed-verify::rc_spec_check` (`UMP-2`).
    pub ump_rc_clones_emitted: usize,
    /// Functions scalarized across direct call boundaries by `UMP-3A` (`interproc_sroa`).
    pub ump_sroa_funcs_rewritten: usize,
    /// Aggregate allocations eliminated by `UMP-3A` (`interproc_sroa`).
    pub ump_sroa_aggregates_eliminated: usize,
}

impl MiddleEndReport {
    /// Total law rewrites plus fusions applied to the module.
    #[must_use]
    pub const fn rewrites(&self) -> usize {
        self.law_rewrites + self.fusions
    }
}

/// Optimized residual module paired with its re-planned, balanced refcount plan.
pub type OptimizedModule = (ZirModule, ModuleRcPlan);

/// Module optimizer run by the middle end ([`optimize_module`] in production).
pub(crate) type Optimizer =
    fn(&ZirModule, &Interner, &PipelineOptConfig) -> Result<PipelineOptResult, OptError>;

/// Combined output of [`optimize_residual_with_certs`].
#[derive(Clone, Debug)]
pub struct MiddleEndOutput {
    /// Optimized residual module + balanced RC plan, or `None` when skipped.
    pub optimized: Option<OptimizedModule>,
    /// Counters, strategy digests, and proof-unlock telemetry.
    pub report: MiddleEndReport,
    /// Independently verified per-function `EGraphCert` entries.
    pub egraph_certs: Vec<EGraphCertEntry>,
}

/// Combined output of [`run_middle_end_and_ddg`].
pub(crate) struct MiddleEndDdgOutput {
    pub(crate) middle_end: Option<MiddleEndReport>,
    pub(crate) egraph_certs: Vec<EGraphCertEntry>,
    pub(crate) pre_spec_trace_order_cert: Option<zed_verify::TraceOrderCert>,
    pub(crate) trace_order_cert: Option<zed_verify::TraceOrderCert>,
}

/// Runs the middle end at `level` over `staged`'s residual module in place.
///
/// # Errors
/// See [`optimize_residual`].
pub fn run_middle_end(
    staged: &mut StagedUnit,
    interner: &Interner,
    level: MiddleEndLevel,
) -> Result<MiddleEndReport, DriverError> {
    run_middle_end_with_certs(staged, interner, level).map(|(rep, _)| rep)
}

/// Runs the middle end (when `diagnostics` has no errors), attaches compiled
/// DDG / `TraceOrderCert` tables, and enriches the middle-end report with
/// module-bound DDG proof unlocks in one call.
pub(crate) fn run_middle_end_and_ddg(
    staged: &mut StagedUnit,
    diagnostics: &zed_diag::DiagBag,
    interner: &Interner,
    level: MiddleEndLevel,
) -> Result<MiddleEndDdgOutput, DriverError> {
    let (mut middle_end, egraph_certs) = if diagnostics.has_errors() {
        (None, Vec::new())
    } else {
        let (rep, certs) = run_middle_end_with_certs(staged, interner, level)?;
        (Some(rep), certs)
    };
    let (pre_spec_trace_order_cert, trace_order_cert) =
        crate::ddg_emit::attach_compiled_ddg_certs(staged, diagnostics, interner)?;
    if let Some(ref mut rep) = middle_end {
        enrich_report_with_ddg_unlocks(
            rep,
            staged.residual.as_ref(),
            trace_order_cert.as_ref(),
            interner,
        )?;
    }
    Ok(MiddleEndDdgOutput {
        middle_end,
        egraph_certs,
        pre_spec_trace_order_cert,
        trace_order_cert,
    })
}

/// Runs the middle end at `level` over `staged`'s residual module in place and
/// returns both the [`MiddleEndReport`] and verified per-function [`EGraphCertEntry`]s.
///
/// # Errors
/// See [`optimize_residual_with_certs`].
pub fn run_middle_end_with_certs(
    staged: &mut StagedUnit,
    interner: &Interner,
    level: MiddleEndLevel,
) -> Result<(MiddleEndReport, Vec<EGraphCertEntry>), DriverError> {
    let allow_rec_transform = !reuse_fuse_pass::staged_has_fuel_bounds(staged);
    let Some(res) = staged.residual.as_mut() else {
        return Ok((
            MiddleEndReport {
                level,
                skipped: Some("no residual module"),
                ..MiddleEndReport::default()
            },
            Vec::new(),
        ));
    };
    let out = if level == MiddleEndLevel::Off || unsupported_table(&res.residual_module).is_some() {
        optimize_residual_owned(
            res.residual_module.clone(),
            interner,
            level,
            optimize_module,
            allow_rec_transform,
        )?
    } else {
        let taken = std::mem::take(&mut res.residual_module);
        optimize_residual_owned(taken, interner, level, optimize_module, allow_rec_transform)?
    };
    if let Some((module, rc)) = out.optimized {
        res.residual_module = module;
        res.residual_rc_plan = rc;
    }
    Ok((out.report, out.egraph_certs))
}

/// Optimizes `module` at `level` and checks the result; returns the new
/// module and refcount plan, or `None` when the level or module tables
/// require leaving `module` unchanged.
///
/// # Errors
/// Returns [`DriverError`] when strategy validation fails, the module is
/// invalid before or after optimization, the certificate does not replay to
/// `Grade::Proved`, the refcount plan does not balance, or an e-graph
/// certificate is rejected.
pub fn optimize_residual(
    module: &ZirModule,
    interner: &Interner,
    level: MiddleEndLevel,
) -> Result<(Option<OptimizedModule>, MiddleEndReport), DriverError> {
    optimize_residual_with_certs(module, interner, level).map(|out| (out.optimized, out.report))
}

/// Like [`optimize_residual`], additionally returning every verified
/// per-function [`EGraphCertEntry`] emitted during e-graph saturation.
pub fn optimize_residual_with_certs(
    module: &ZirModule,
    interner: &Interner,
    level: MiddleEndLevel,
) -> Result<MiddleEndOutput, DriverError> {
    optimize_residual_with(module, interner, level, optimize_module)
}

/// [`optimize_residual_with_certs`] with an explicit `optimizer`; every check
/// after the optimizer runs unchanged, so a faulty optimizer fails closed.
pub(crate) fn optimize_residual_with(
    module: &ZirModule,
    interner: &Interner,
    level: MiddleEndLevel,
    optimizer: Optimizer,
) -> Result<MiddleEndOutput, DriverError> {
    optimize_residual_owned(module.clone(), interner, level, optimizer, true)
}

fn validate_and_plan_rc(module: &mut ZirModule) -> Result<ModuleRcPlan, DriverError> {
    validate_module(module).map_err(OptError::from)?;
    plan_and_verify_opt_rc(module)
}

fn optimize_residual_owned(
    module: ZirModule,
    interner: &Interner,
    level: MiddleEndLevel,
    optimizer: Optimizer,
    allow_rec_transform: bool,
) -> Result<MiddleEndOutput, DriverError> {
    let mut report = MiddleEndReport {
        level,
        nodes_before: module.nodes.len(),
        nodes_after: module.nodes.len(),
        ..MiddleEndReport::default()
    };
    let mode = match level {
        MiddleEndLevel::Off => {
            report.skipped = Some("disabled");
            return Ok(MiddleEndOutput {
                optimized: None,
                report,
                egraph_certs: Vec::new(),
            });
        }
        MiddleEndLevel::Debug => OptStrategyMode::Debug,
        MiddleEndLevel::Release => OptStrategyMode::R7EGraphSpeed,
    };
    if let Some(table) = unsupported_table(&module) {
        return run_unsupported_table_path(&module, interner, table, level, report);
    }
    let ad_cleaned = run_ad_opt_pass(&module, &mut report)?;
    let schedule = validate_strategy_for_mode(mode, level, host_target_kind())?;
    let cfg = if schedule.run_fusion {
        PipelineOptConfig::release()
    } else {
        PipelineOptConfig::debug_fast()
    };
    let opt_input = ad_cleaned.as_ref().unwrap_or(&module);
    let (mut opt, mut rc) = optimize_and_check(opt_input, interner, &cfg, optimizer, &mut report)?;
    drop(ad_cleaned);
    drop(module);
    let egraph_certs = if schedule.run_egraph {
        run_egraph_and_fusion_passes(
            &mut opt,
            &mut rc,
            interner,
            &schedule,
            allow_rec_transform,
            &mut report,
        )?
    } else {
        if zed_opt::lower_const_maps_validated(&mut opt, interner).changed() {
            let reemit_ddg = !opt.ddg_ranks.is_empty();
            reemit_ddg_and_replan_rc(&mut opt, &mut rc, interner, reemit_ddg)?;
        }
        Vec::new()
    };
    let unlocks = compute_module_proof_unlocks(&opt, None, &schedule)?;
    report.strategy_digest = unlocks.strategy_digest;
    report.codegen_strategy_digest = unlocks.codegen_plan_digest;
    report.proof_unlocks = unlocks.unlocked_proof_count;
    report.niche_unboxed = unlocks.niche_unboxed;
    report.ddg_vectorizable = unlocks.ddg_vectorizable;
    report.nodes_after = opt.nodes.len();
    report.applied = true;
    Ok(MiddleEndOutput {
        optimized: Some((opt, rc)),
        report,
        egraph_certs,
    })
}

fn run_egraph_and_fusion_passes(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    schedule: &StrategySchedule,
    allow: bool,
    report: &mut MiddleEndReport,
) -> Result<Vec<EGraphCertEntry>, DriverError> {
    let mut needs_rc =
        cross_fn_fuse_pass::run_cross_fn_fuse_pass(opt, rc, interner, allow, report)?;
    needs_rc |= sm_fuse_pass::run_sm_fuse_pass(opt, rc, interner, allow)?;
    if allow {
        let inl = zed_opt::inline_small_helpers(opt, &zed_opt::InlineSmallConfig::default());
        report.inlined_small_helpers += inl.inlined_calls;
        report.folded_small_projections += inl.folded_tuple_gets + inl.folded_record_gets;
        needs_rc |= inl.inlined_calls > 0;
    }
    needs_rc |= zed_opt::lower_const_maps_validated(opt, interner).changed();
    let fp = run_rec_dp_pass(opt, rc, interner, allow, report)
        .and_then(|()| run_contify_scc_pass(opt, rc, interner, allow, report))
        .and_then(|()| {
            apply_fold_plans(opt, Determinism::BitIdentical).map_err(DriverError::from)
        })?;
    report.fold_plans = fp.total_plans;
    needs_rc |= fp.changed;
    if needs_rc && !opt.ddg_ranks.is_empty() {
        crate::ddg_emit::emit_module_ddg_ranks(opt, interner)?;
    }
    let eg_cfg = EGraphPassConfig {
        skip_cryptosafe: true,
        run_newton_cost_check: schedule.run_newton_fix,
        ..EGraphPassConfig::default()
    };
    let eg = egraph_pass_with_config(opt, interner, &eg_cfg)?;
    report.egraph_funcs = eg.funcs;
    report.egraph_merges = eg.merges;
    report.egraph_certs_verified = eg.certs.len();
    report.egraph_newton_sccs = eg.newton_sccs;
    if let Some(spliced) = eg.module {
        (*opt, *rc, needs_rc) = (spliced, ModuleRcPlan::default(), true);
    }
    let rf = reuse_fuse_pass::run_reuse_fuse_pass_opts(opt, interner, allow)?;
    reuse_fuse_pass::record_report(report, rf.stats);
    if let Some((rf_mod, rf_rc)) = rf.replaced {
        (*opt, *rc) = (rf_mod, rf_rc);
    }
    needs_rc |= run_reactive_and_stream_passes(opt, rc, interner, report)?;
    needs_rc |= allow && zed_opt::inline_small_leaf_calls(opt).calls_inlined > 0;
    needs_rc |= zed_opt::lower_const_maps_validated(opt, interner).changed();
    let had_ddg = !opt.ddg_ranks.is_empty();
    needs_rc |= zed_opt::unpack_theta_aggregate_state_validated(opt).slots_unpacked > 0;
    needs_rc |= run_wave_o8_and_loop_nest_passes(opt, report)?;
    report.ml = crate::ml_pass::run_ml_pushdown_planners(opt);
    if needs_rc {
        reemit_ddg_and_replan_rc(opt, rc, interner, had_ddg || !opt.ddg_ranks.is_empty())?;
    }
    ump8_carrier_codec_pass::run_pass(opt, rc, interner, allow, report)
        .and_then(|_| ump_interproc_sroa_pass::run_pass(opt, rc, interner, allow, report))
        .and_then(|_| ump_rc_spec_pass::run_ump_rc_spec_pass(opt, rc, interner, allow, report))?;
    Ok(eg.certs)
}

#[cfg(test)]
#[path = "middle_end_o17_tests.rs"]
mod o17_tests;
#[cfg(test)]
#[path = "middle_end_tests.rs"]
mod tests;
