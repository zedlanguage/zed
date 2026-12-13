//! Driver middle end: strategy-driven `zed_opt::strategy` + `proof_catalog`
//! scheduling, certified `zed-opt` algebraic laws + Weld fusion, fold-plan
//! extraction, and per-function e-graph saturation + Newtonian semiring cost
//! extraction + independent `zed-verify` certificate replay (`R3`, `R7-00`, `R7-02a`).
//!
//! Order: strategy validation (`zed_opt::strategy` + `zed_codegen::strategy`)
//! -> `validate_module` -> `optimize_module` (algebraic laws, then Weld fusion,
//! each followed by compaction) -> `validate_module` -> strict
//! `verify_combined_cert` replay (`Grade::Proved` required) -> refcount
//! re-planning and balance check -> fold-plan extraction -> per-function
//! e-graph saturation, DAG-aware & Newtonian cost extraction, and independent
//! `EGraphCert` replay -> `proof_catalog` niche/DDG unlock accounting.

#![forbid(unsafe_code)]

mod egraph_newton;
pub mod egraph_pass;
mod guard;
pub mod reactive_pass;
pub mod reactive_remarks;
pub mod reuse_fuse_pass;
pub mod strategy_driver;
pub mod stream_fuse_pass;
/// Vectorization, `intrinsic_vec`, `BilinearCert`, `ParFork`, and placement middle-end pass (`R7-02b` + `R9-04b`).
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

pub use guard::unsupported_table;
use guard::{optimize_and_check, run_ad_opt_pass};
use zed_intern::Interner;
use zed_opt::strategy::OptStrategyMode;
use zed_opt::{
    ContifySccConfig, Determinism, OptError, PipelineOptConfig, PipelineOptResult,
    apply_fold_plans, contify_scc_module, optimize_module,
};
use zed_stage::{StageLimits, StagedUnit};
use zed_zir::{ModuleRcPlan, ZirModule, validate_module};

use crate::DriverError;
use crate::oracle_opt::plan_and_verify_opt_rc;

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
    /// `Gamma` arm `EdgeFact` domains tightened by `gamma_refine` (`Wave O8`).
    pub gamma_facts_refined: usize,
    /// Pure loop-invariant nodes hoisted from `Theta` bodies by `theta_licm` (`Wave O8`).
    pub theta_licm_hoisted: usize,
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
    let out = optimize_residual_inner(
        &res.residual_module,
        interner,
        level,
        optimize_module,
        allow_rec_transform,
    )?;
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
    optimize_residual_inner(module, interner, level, optimizer, true)
}

fn validate_and_plan_rc(module: &mut ZirModule) -> Result<ModuleRcPlan, DriverError> {
    validate_module(module).map_err(OptError::from)?;
    plan_and_verify_opt_rc(module)
}

fn optimize_residual_inner(
    module: &ZirModule,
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
    let ad_cleaned = run_ad_opt_pass(module, &mut report)?;
    if let Some(table) = unsupported_table(module) {
        return run_unsupported_table_path(module, interner, table, level, ad_cleaned, report);
    }
    let schedule = validate_strategy_for_mode(mode, level, host_target_kind())?;
    let cfg = if schedule.run_fusion {
        PipelineOptConfig::release()
    } else {
        PipelineOptConfig::debug_fast()
    };
    let opt_input = ad_cleaned.as_ref().unwrap_or(module);
    let (mut opt, mut rc) = optimize_and_check(opt_input, interner, &cfg, optimizer, &mut report)?;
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

/// Verifies every `@cryptosafe` function reference points to a live function body
/// region in `O(|cryptosafe_funcs|)` with zero heap allocations on valid modules.
fn validate_cryptosafe_entries(module: &ZirModule) -> Result<(), DriverError> {
    for &fid in &module.cryptosafe_funcs {
        let valid = module
            .funcs
            .get(fid)
            .is_some_and(|f| module.regions.get(f.body).is_some());
        if !valid {
            return Err(DriverError::Runtime(format!(
                "invalid @cryptosafe function entry `{fid:?}`"
            )));
        }
    }
    Ok(())
}

fn run_unsupported_table_path(
    module: &ZirModule,
    interner: &Interner,
    table: &'static str,
    level: MiddleEndLevel,
    mut early_opt: Option<ZirModule>,
    mut report: MiddleEndReport,
) -> Result<MiddleEndOutput, DriverError> {
    if table == "cryptosafe_funcs" {
        validate_cryptosafe_entries(module)?;
        let fast = validate_cryptosafe_fast_path(host_target_kind())?;
        report.strategy_digest = fast.strategy_digest;
        report.codegen_strategy_digest = fast.codegen_strategy_digest;
        report.proof_unlocks = fast.catalog_unlocks;
    } else if level == MiddleEndLevel::Release {
        let mut opt = module.clone();
        let fp = apply_fold_plans(&mut opt, Determinism::BitIdentical)?;
        report.fold_plans = fp.total_plans;
        if fp.changed {
            early_opt = Some(opt);
        }
    }
    report.skipped = Some(table);
    let has_tier_meta = !module.cpu_tiers.is_empty()
        || !module.intrinsics.is_empty()
        || !module.tier_variants.is_empty();
    if level == MiddleEndLevel::Release && (table != "cryptosafe_funcs" || has_tier_meta) {
        let plan_mod = early_opt.as_ref().unwrap_or(module);
        vector_par_pass::run_tier_vector_plan_only(plan_mod, interner, &mut report)?;
    }
    let optimized = if let Some(mut early) = early_opt {
        let rc = validate_and_plan_rc(&mut early)?;
        report.nodes_after = early.nodes.len();
        report.applied = true;
        Some((early, rc))
    } else {
        None
    };
    Ok(MiddleEndOutput {
        optimized,
        report,
        egraph_certs: Vec::new(),
    })
}

fn run_egraph_and_fusion_passes(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    schedule: &StrategySchedule,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<Vec<EGraphCertEntry>, DriverError> {
    let mut needs_rc = false;
    if allow_rec_transform && opt.cryptosafe_funcs.is_empty() {
        let cs_cfg = ContifySccConfig::release();
        let cs = contify_scc_module(opt, interner, &cs_cfg)
            .map_err(|e| DriverError::Runtime(format!("contify_scc failed: {e}")))?;
        if cs.stats.sccs_contified > 0 {
            let audit = zed_verify::verify_contify_scc_cert(opt, &cs.module, &cs.cert, interner)
                .map_err(|e| DriverError::Runtime(format!("contify_scc verify failed: {e}")))?;
            crate::oracle_opt::ensure_proved_grade(audit.grade)?;
            report.contify_sccs_fused = audit.groups_verified;
            report.contify_scc_funcs_fused = audit.funcs_fused;
            *opt = cs.module;
            *rc = validate_and_plan_rc(opt)?;
            needs_rc = false;
        }
    }
    let fp = apply_fold_plans(opt, Determinism::BitIdentical)?;
    report.fold_plans = fp.total_plans;
    needs_rc |= fp.changed;
    let eg_cfg = EGraphPassConfig {
        run_newton_cost_check: schedule.run_newton_fix,
        ..EGraphPassConfig::default()
    };
    let eg = egraph_pass_with_config(opt, interner, &eg_cfg)?;
    report.egraph_funcs = eg.funcs;
    report.egraph_merges = eg.merges;
    report.egraph_certs_verified = eg.certs.len();
    report.egraph_newton_sccs = eg.newton_sccs;
    if let Some(spliced) = eg.module {
        *opt = spliced;
        needs_rc = true;
    }
    let rf = reuse_fuse_pass::run_reuse_fuse_pass_opts(opt, interner, allow_rec_transform)?;
    reuse_fuse_pass::record_report(report, rf.stats);
    rf.replaced.into_iter().for_each(|(rf_mod, rf_rc)| {
        (*opt, *rc) = (rf_mod, rf_rc);
    });
    let reactive_out = reactive_pass::run_reactive_middle_end_pass(
        opt,
        interner,
        None,
        zed_stage::reactive::ReactivityProfile::balanced(),
        zed_rt::retained_port::PortRetentionProfile::balanced(),
        &[],
    )?;
    report.reactive = reactive_out.stats;
    if let Some((hoisted_mod, hoisted_rc)) = reactive_out.rewritten {
        (*opt, *rc) = (hoisted_mod, hoisted_rc);
    }
    let sf = stream_fuse_pass::run_stream_fuse_pass(opt)?;
    report.stream_plans_fused = sf.plans_optimized;
    report.stream_fuse_certs_verified = sf.certs_verified;
    report.stream_stages_eliminated = sf.stages_eliminated;
    needs_rc |= vector_par_pass::run_vector_par_passes(opt, interner, report)?;
    let (gr, tl) = zed_opt::run_wave_o8_passes(opt);
    report.gamma_facts_refined = gr.facts_refined;
    report.theta_licm_hoisted = tl.nodes_hoisted;
    needs_rc |= (gr.facts_refined > 0) | (tl.nodes_hoisted > 0);
    if needs_rc {
        *rc = validate_and_plan_rc(opt)?;
    }
    Ok(eg.certs)
}

#[cfg(test)]
#[path = "middle_end_tests.rs"]
mod tests;
