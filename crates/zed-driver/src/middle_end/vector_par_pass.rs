//! Release middle-end orchestration pass wiring `zed_opt::{vectorize,
//! intrinsic_vec, bilinear_lower, par_fork_plan, placement}` into
//! [`crate::middle_end`] (`R7-02b` + `R9-04b`, `100% #![forbid(unsafe_code)]`).
//!
//! Runs strictly in `O(V + E)` time over compacted post-PE ZIR:
//! 1. Tier-aware loop & SLP auto-vectorization (`vectorize` + `intrinsic_vec`),
//! 2. Exact-ring & explicit `@approx` `BilinearCert` verification (`bilinear_lower`),
//! 3. `ParFork` work-quantum planning, `@cryptosafe` isolation, `ParBool`
//!    promotion (`tau_fork >= 30 us`), and HEFT/LPT DAG coarsening (`par_fork_plan`),
//! 4. Antichain multicore CPU / GPU placement solving & independent verification
//!    (`placement`), bridged to [`zed_codegen::gpu::GpuPlacementMetadata`].

#![forbid(unsafe_code)]

#[path = "vector_par_helpers.rs"]
mod helpers;

pub use helpers::promote_admitted_par_forks;

use std::collections::BTreeSet;

use zed_codegen::gpu::GpuPlacementMetadata;
use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLoweringDecision, BilinearLoweringPolicy, BilinearSchemeKind,
    FloatStrassenSpec, verify_and_lower_bilinear, verify_custom_bilinear_cert,
};
use zed_opt::intrinsic_vec::{TierVectorPlan, plan_multi_tier_vectorization};
use zed_opt::par_fork_plan::{CoarsenedDagSchedule, ForkPlanConfig, ForkPlanReport};
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementPlan, PlacementProfile, plan_placement,
    verify_placement_plan,
};
use zed_span::Span;
use zed_verify::BilinearCert;
use zed_zir::ZirModule;

use crate::middle_end::MiddleEndReport;
use crate::remarks::RemarkFilter;
use crate::{DriverError, rt_err};

/// Summary counters recorded on [`MiddleEndReport`] from one vector/parallel
/// middle-end pass run (`--remarks=opt`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VectorParStats {
    /// Certified vectorized `Theta` loops plus bottom-up SLP packs.
    pub vectorized_loops: usize,
    /// Per-tier `TierVectorPlan`s computed by `zed_opt::intrinsic_vec::plan_multi_tier_vectorization`.
    pub tier_vector_plans: usize,
    /// Tier-aware `intrinsic_vec` rewrites and vectorized tier-wrapper plans.
    pub intrinsic_vec_rewrites: usize,
    /// Certified `BilinearCert` lowerings verified by `zed-verify`.
    pub bilinear_lowerings: usize,
    /// Admitted `ParFork` parallel lanes and coarsened `DagSchedule` chunks.
    pub par_fork_chunks: usize,
    /// Verified antichain multicore/GPU placement decisions.
    pub placement_decisions: usize,
}

/// Configuration for [`analyze_module_vector_par`].
#[derive(Clone, Debug)]
pub struct VectorParConfig {
    /// Calibrated target profile for multicore CPU / hybrid GPU placement.
    pub placement_profile: PlacementProfile,
    /// Parallel-fork and speculation planning configuration (`tau_fork_us >= 30`).
    pub fork_config: ForkPlanConfig,
    /// Optional explicit `@approx` float Strassen specification (opt-in only).
    pub approx_float_strassen: Option<FloatStrassenSpec>,
    /// Optional custom `BilinearCert`s to verify fail-closed against exact carriers.
    pub custom_bilinear_certs: Vec<(BilinearCert, BilinearSchemeKind, AlgebraicCarrier)>,
    /// `@equivalent` Strassen crossover dimension (`>= 2`, default `64`).
    pub strassen_crossover_n: u64,
}

impl Default for VectorParConfig {
    fn default() -> Self {
        Self {
            placement_profile: PlacementProfile::multicore_cpu(4),
            fork_config: ForkPlanConfig::default(),
            approx_float_strassen: None,
            custom_bilinear_certs: Vec::new(),
            strassen_crossover_n: 64,
        }
    }
}

/// Full verified output bundle produced by [`analyze_module_vector_par`].
#[derive(Clone, Debug)]
pub struct VectorParPlanBundle {
    /// Per-tier vectorization plans (`vectorize` + `intrinsic_vec`).
    pub tier_plans: Vec<TierVectorPlan>,
    /// Certified `BilinearCert` lowering decisions (`bilinear_lower`).
    pub bilinear_decisions: Vec<BilinearLoweringDecision>,
    /// Static `ParFork` / `ParBool` / `SpeculativeSelect` report (`par_fork_plan`).
    pub fork_report: ForkPlanReport,
    /// Coarsened sub-DAG chunk schedule when `>= 2` parallel sites exist.
    pub dag_schedule: Option<CoarsenedDagSchedule>,
    /// Verified antichain multicore CPU / GPU placement plan (`placement`).
    pub placement_plan: PlacementPlan,
    /// Placement metadata ready for [`zed_codegen::gpu::lower_gpu_with_placement`].
    pub gpu_metadata: GpuPlacementMetadata,
    /// Aggregate pass counters propagated to [`MiddleEndReport`].
    pub stats: VectorParStats,
}

/// Converts a verified [`PlacementPlan`] into [`GpuPlacementMetadata`] for
/// [`zed_codegen::gpu::lower_gpu_with_placement`].
#[must_use]
pub fn placement_to_gpu_metadata(plan: &PlacementPlan) -> GpuPlacementMetadata {
    let mut wavefront_ids = BTreeSet::new();
    for p in &plan.placements {
        if let DeviceAssignment::GpuKernel {
            wavefront_schedule_id: Some(id),
            ..
        } = p.device
        {
            wavefront_ids.insert(id);
        }
    }
    GpuPlacementMetadata {
        gpu_offloaded_values: plan.gpu_offloaded_count,
        max_antichain_width: plan.max_antichain_width,
        estimated_makespan_us: plan.estimated_makespan_us,
        wavefront_schedule_ids: wavefront_ids.into_iter().collect(),
        plan_digest: plan.plan_digest,
    }
}

/// Formats structured `Severity::Remark` diagnostics for [`VectorParStats`]
/// (`--remarks=opt` / `--remarks=all`), allocating zero bytes when disabled.
#[must_use]
pub fn remarks_from_vector_par_stats(
    span: Span,
    stats: VectorParStats,
    filter: RemarkFilter,
) -> Vec<DiagDoc> {
    if !matches!(filter, RemarkFilter::All | RemarkFilter::Opt) {
        return Vec::new();
    }
    let mut out = Vec::new();
    if stats.vectorized_loops > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_VECTORIZE",
                span,
                format!(
                    "planned {} vectorized loop/SLP pack(s)",
                    stats.vectorized_loops
                ),
            )
            .with_note("category: opt.vectorize"),
        );
    }
    if stats.bilinear_lowerings > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_BILINEAR",
                span,
                format!(
                    "verified {} BilinearCert exact/approx lowering(s)",
                    stats.bilinear_lowerings
                ),
            )
            .with_note("category: opt.bilinear"),
        );
    }
    if stats.par_fork_chunks > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_PAR_FORK",
                span,
                format!(
                    "planned {} ParFork/DagSchedule parallel chunk(s)",
                    stats.par_fork_chunks
                ),
            )
            .with_note("category: opt.par_fork"),
        );
    }
    if stats.placement_decisions > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_PLACEMENT",
                span,
                format!(
                    "verified {} antichain CPU/GPU placement decision(s)",
                    stats.placement_decisions
                ),
            )
            .with_note("category: opt.placement"),
        );
    }
    out
}

fn needs_trace_order_cert(module: &ZirModule) -> bool {
    module.ddg_ranks.is_empty()
        || module.ddg_ranks.iter().any(|r| {
            matches!(
                r.edge_rank,
                zed_zir::DdgEdgeRank::Tier2DisjointWrite { .. }
                    | zed_zir::DdgEdgeRank::Tier3Hyperplane { .. }
            )
        })
}

/// Runs all 5 `zed-opt` passes (`vectorize`, `intrinsic_vec`, `bilinear_lower`,
/// `par_fork_plan`, `placement`) over `module` under `cfg` with independent
/// verification (`verify_bilinear_cert`, `verify_placement_plan`).
pub fn analyze_module_vector_par(
    module: &ZirModule,
    interner: &Interner,
    cfg: &VectorParConfig,
) -> Result<VectorParPlanBundle, DriverError> {
    let mut work_mod = module.clone();
    let cert = if needs_trace_order_cert(&work_mod) {
        Some(crate::ddg_emit::emit_module_ddg_ranks(
            &mut work_mod,
            interner,
        )?)
    } else {
        None
    };
    analyze_with_populated_ddg(&work_mod, cert.as_ref(), cfg)
}

fn analyze_with_populated_ddg(
    module: &ZirModule,
    cert: Option<&zed_verify::TraceOrderCert>,
    cfg: &VectorParConfig,
) -> Result<VectorParPlanBundle, DriverError> {
    let is_cryptosafe = !module.cryptosafe_funcs.is_empty();
    let elem = helpers::detect_simd_elem_kind(module, is_cryptosafe);
    let helpers::TierVectorSummary {
        plans: tier_plans,
        vectorized_loops,
        intrinsic_vec_rewrites,
    } = helpers::plan_tier_vectors(module, cert, elem, is_cryptosafe)?;

    let bil_policy = BilinearLoweringPolicy::standard(cfg.strassen_crossover_n, is_cryptosafe);
    for (cert, scheme, carrier) in &cfg.custom_bilinear_certs {
        let _ = verify_custom_bilinear_cert(cert, *scheme, carrier, &bil_policy).map_err(rt_err)?;
    }
    let mut bilinear_decisions = Vec::new();
    let mut bilinear_lowerings = 0usize;
    for (scheme, carrier, size) in helpers::detect_bilinear_candidates(module, cfg) {
        let dec = verify_and_lower_bilinear(scheme, &carrier, size, &bil_policy).map_err(rt_err)?;
        if matches!(dec, BilinearLoweringDecision::LowerToScheme { .. }) {
            bilinear_lowerings += 1;
        }
        bilinear_decisions.push(dec);
    }

    let cs_regions = helpers::collect_cryptosafe_regions(module);
    let helpers::ParForkPlanSummary {
        report: fork_report,
        dag_schedule,
        chunks: par_fork_chunks,
    } = helpers::plan_par_forks_and_dag(module, &cfg.fork_config, cs_regions)?;

    let mut place_cfg = PlacementConfig::new(cfg.placement_profile);
    place_cfg.cryptosafe_mode = is_cryptosafe;
    let placement_plan = plan_placement(module, None, &place_cfg).map_err(rt_err)?;
    verify_placement_plan(module, &placement_plan, &place_cfg).map_err(rt_err)?;
    let gpu_metadata = placement_to_gpu_metadata(&placement_plan);
    let placement_decisions = placement_plan.placements.len();

    let stats = VectorParStats {
        vectorized_loops,
        tier_vector_plans: tier_plans.len(),
        intrinsic_vec_rewrites,
        bilinear_lowerings,
        par_fork_chunks,
        placement_decisions,
    };
    Ok(VectorParPlanBundle {
        tier_plans,
        bilinear_decisions,
        fork_report,
        dag_schedule,
        placement_plan,
        gpu_metadata,
        stats,
    })
}

/// Release middle-end hook invoked from [`crate::middle_end::optimize_residual_with`]
/// to run `vectorize`, `intrinsic_vec`, `bilinear_lower`, `par_fork_plan`, and
/// `placement`, promote admitted heavy `ParBool`s to `ParFork`, and record the
/// 5 pass counters on `report`.
pub(crate) fn run_vector_par_passes(
    module: &mut ZirModule,
    interner: &Interner,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let cfg = VectorParConfig::default();
    let promoted = promote_admitted_par_forks(module, &cfg.fork_config)?;
    let mut work_mod;
    let (plan_mod, cert) = if needs_trace_order_cert(module) {
        work_mod = module.clone();
        let c = crate::ddg_emit::emit_module_ddg_ranks(&mut work_mod, interner)?;
        (&work_mod, Some(c))
    } else {
        (module as &ZirModule, None)
    };
    let bundle = analyze_with_populated_ddg(plan_mod, cert.as_ref(), &cfg)?;
    report.vectorized_loops = bundle.stats.vectorized_loops;
    report.tier_vector_plans = bundle.stats.tier_vector_plans;
    report.intrinsic_vec_rewrites = bundle.stats.intrinsic_vec_rewrites;
    report.bilinear_lowerings = bundle.stats.bilinear_lowerings;
    report.par_fork_chunks = bundle.stats.par_fork_chunks;
    report.placement_decisions = bundle.stats.placement_decisions;
    Ok(promoted > 0)
}

/// Computes read-only multi-tier vectorization plans directly via
/// [`plan_multi_tier_vectorization`] for modules skipped from R3 compaction
/// (such as `--cpu-tiers`, `@intrinsic`, and `@cryptosafe` units) and records
/// `tier_vector_plans`, `vectorized_loops`, and `intrinsic_vec_rewrites` on
/// `report` while enforcing `@cryptosafe` DOIT / `ct_dit_active` isolation.
pub(crate) fn run_tier_vector_plan_only(
    module: &ZirModule,
    interner: &Interner,
    report: &mut MiddleEndReport,
) -> Result<(), DriverError> {
    let mut work_mod;
    let (plan_mod, cert) = if needs_trace_order_cert(module) {
        work_mod = module.clone();
        let c = crate::ddg_emit::emit_module_ddg_ranks(&mut work_mod, interner)?;
        (&work_mod, Some(c))
    } else {
        (module, None)
    };
    let is_cryptosafe = !plan_mod.cryptosafe_funcs.is_empty();
    let elem = helpers::detect_simd_elem_kind(plan_mod, is_cryptosafe);
    let plans = plan_multi_tier_vectorization(plan_mod, cert.as_ref(), elem, is_cryptosafe)
        .map_err(rt_err)?;
    let (vectorized_loops, intrinsic_vec_rewrites) =
        helpers::summarize_tier_plans(plan_mod, &plans);
    report.tier_vector_plans = plans.len();
    report.vectorized_loops = vectorized_loops;
    report.intrinsic_vec_rewrites = intrinsic_vec_rewrites;
    Ok(())
}

#[cfg(test)]
#[path = "vector_par_pass_tests.rs"]
mod tests;
