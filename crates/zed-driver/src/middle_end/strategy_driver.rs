//! Strategy-driven middle-end pass scheduling, `zed_opt::proof_catalog`
//! unlock computation (safe niche classification + `DdgEdgeRank` /
//! `TraceOrderCert` unlocks), and `zed_codegen::strategy` lowering-plan
//! validation (`R7-00/zed-trivial-proofs`, `R7-00/zed-opt-strategy`).

#![forbid(unsafe_code)]

use zed_codegen::strategy::{
    LoweringPassId, LoweringPhase, NumericCarrier, TargetKind, cranelift_default_pipeline,
    pass_descriptor, target_profile, validate_carrier_on_target, validate_lowering_plan,
    validate_pass_on_target,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_opt::proof_catalog::{
    DdgUnlockError, NicheContext, all_strategy_eliminated_and_simplified_covered,
    analyze_ddg_proof_unlocks, analyze_ddg_proof_unlocks_bound, classify_niche_unboxing,
    unlock_entry,
};
use zed_opt::strategy::{
    AlgebraicRewriteKind, OPT_STRATEGY_PLAN_DOMAIN, OptStageId, OptStrategyMode, PipelinePolicy,
    opt_pipeline_for_mode, opt_stage_descriptor, validate_complexity_floor_canonical,
    validate_opt_strategy_plan, validate_phase_pipeline, zed_cryptosafe_opt_pipeline,
    zed_debug_pipeline, zed_reduced_pipeline,
};
use zed_stage::ResidualZir;
use zed_verify::{TraceOrderCert, TraceOrderError};
use zed_zir::{NodeKind, RegionKind, ValueId, ValueOrigin, ZirModule};

use super::{MiddleEndLevel, MiddleEndReport};
use crate::DriverError;

const CLIF_DEBUG_PASSES: [LoweringPassId; 5] = [
    LoweringPassId::ClifPreopt,
    LoweringPassId::ClifIsleSelect,
    LoweringPassId::ClifRegalloc2Fastalloc,
    LoweringPassId::ClifFrameSlotLower,
    LoweringPassId::ClifAbiTailCall,
];

const RELEASE_PROPOSALS: [AlgebraicRewriteKind; 2] = [
    AlgebraicRewriteKind::StrictIeeeMatmul,
    AlgebraicRewriteKind::HongKungCacheBlocking {
        tile_dim: 64,
        is_affine_or_exact_swizzle: true,
    },
];

const STRICT_PROPOSALS: [AlgebraicRewriteKind; 1] = [AlgebraicRewriteKind::StrictIeeeMatmul];

/// Validated middle-end and backend pass schedule produced by
/// [`select_and_validate_strategy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StrategySchedule {
    /// Active `zed_opt::strategy` mode driving this pass schedule.
    pub mode: OptStrategyMode,
    /// Target architecture validated against `zed_codegen::strategy`.
    pub target: TargetKind,
    /// Whether `@cryptosafe` constant-time rules were enforced.
    pub cryptosafe: bool,
    /// Execute Tier-1 algebraic laws (`OptStageId::Tier1LinearCanonicalizer`).
    pub run_laws: bool,
    /// Execute Weld loop/builder fusion (`OptStageId::WeldBuilderFusion`).
    pub run_fusion: bool,
    /// Execute Tier-2 e-graph saturation & extraction (`OptStageId::Tier2AcEGraphSaturation`).
    pub run_egraph: bool,
    /// Execute Newtonian semiring cost/fixpoint checks (`OptStageId::NewtonSemiringFixpoint`).
    pub run_newton_fix: bool,
    /// Compute safe niche unboxing unlocks (`OptStageId::SafeNicheUnboxing`).
    pub run_niche_unlocks: bool,
    /// Compute `DdgEdgeRank` / `TraceOrderCert` unlocks (`OptStageId::DdgHyperplaneAndLookback`).
    pub run_ddg_unlocks: bool,
    /// Number of validated optimization stages in the active strategy plan.
    pub active_stage_count: usize,
    /// Distinct catalog proof-unlock entries backing the active stages.
    pub catalog_unlock_count: usize,
    /// Canonical BLAKE3 digest from `zed_opt::strategy::validate_opt_strategy_plan`.
    pub opt_plan_digest: [u8; 32],
    /// Canonical BLAKE3 digest from `zed_opt::strategy::validate_phase_pipeline`.
    pub phase_pipeline_digest: [u8; 32],
    /// Canonical BLAKE3 digest from `zed_codegen::strategy::validate_lowering_plan`.
    pub codegen_plan_digest: [u8; 32],
}

/// Real module-derived proof-unlock metrics computed from `zed_opt::proof_catalog`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProofUnlockSummary {
    /// Combined strategy digest (`opt_plan_digest` + `phase_pipeline_digest` + `codegen_plan_digest`).
    pub strategy_digest: [u8; 32],
    /// Codegen lowering-plan digest from `zed_codegen::strategy`.
    pub codegen_plan_digest: [u8; 32],
    /// Total proof-driven optimization unlocks (catalog + niche + DDG unlocks).
    pub unlocked_proof_count: usize,
    /// Distinct `OptimizationUnlockId` catalog entries active in the schedule.
    pub catalog_unlocks: usize,
    /// Values classified into 8-byte unboxed/niched registers by `classify_niche_unboxing`.
    pub niche_unboxed: usize,
    /// Values whose union tag bits or singleton wrappers were eliminated internally.
    pub niche_tag_elided: usize,
    /// Values certified eligible for alias-free affine vectorization via `DdgEdgeRank`.
    pub ddg_vectorizable: usize,
    /// Values guarded from linear stride-stepping by a non-affine swizzle (`is_affine == false`).
    pub ddg_non_affine_guards: usize,
    /// Certified `d`-D hyperplane wavefront tiling unlocks.
    pub ddg_hyperplanes: usize,
    /// Certified zero-check bounded frame lookback unlocks.
    pub ddg_bounded_lookbacks: usize,
    /// Canonical BLAKE3 digest of the DDG unlock report (zeros when no DDG ranks present).
    pub ddg_report_digest: [u8; 32],
}

/// Returns the host native [`TargetKind`] validated by `zed_codegen::strategy`.
#[must_use]
pub const fn host_target_kind() -> TargetKind {
    if cfg!(target_arch = "aarch64") {
        TargetKind::Arm64Neon
    } else {
        TargetKind::X86_64Avx2
    }
}

/// Maps `(level, has_cryptosafe)` onto the authoritative [`OptStrategyMode`].
#[must_use]
pub const fn select_strategy_mode(
    level: MiddleEndLevel,
    has_cryptosafe: bool,
) -> Option<OptStrategyMode> {
    match level {
        MiddleEndLevel::Off => None,
        MiddleEndLevel::Debug | MiddleEndLevel::Release if has_cryptosafe => {
            Some(OptStrategyMode::Cryptosafe)
        }
        MiddleEndLevel::Debug => Some(OptStrategyMode::Debug),
        MiddleEndLevel::Release => Some(OptStrategyMode::R7EGraphSpeed),
    }
}

const _: () = assert!(all_strategy_eliminated_and_simplified_covered());

/// Selects and validates both the `zed_opt::strategy` middle-end plan and the
/// `zed_codegen::strategy` lowering plan for `(level, has_cryptosafe, target)`.
///
/// Returns `Ok(None)` in `O(1)` with zero heap allocations when `level == Off`.
pub fn select_and_validate_strategy(
    level: MiddleEndLevel,
    has_cryptosafe: bool,
    target: TargetKind,
) -> Result<Option<StrategySchedule>, DriverError> {
    match select_strategy_mode(level, has_cryptosafe) {
        None => Ok(None),
        Some(mode) => validate_strategy_for_mode(mode, level, target).map(Some),
    }
}

/// Validates the concrete `zed_opt::strategy` and `zed_codegen::strategy` plans
/// for a non-`Off` [`OptStrategyMode`].
pub fn validate_strategy_for_mode(
    mode: OptStrategyMode,
    level: MiddleEndLevel,
    target: TargetKind,
) -> Result<StrategySchedule, DriverError> {
    let has_cryptosafe = mode == OptStrategyMode::Cryptosafe;
    let stages = opt_pipeline_for_mode(mode);
    let proposals = match mode {
        OptStrategyMode::R7EGraphSpeed | OptStrategyMode::R9PureZedBackend => {
            &RELEASE_PROPOSALS[..]
        }
        OptStrategyMode::Debug | OptStrategyMode::Cryptosafe => &STRICT_PROPOSALS[..],
    };
    let opt_plan = validate_opt_strategy_plan(mode, stages, proposals).map_err(strat_err)?;
    let (classical_passes, policy) = match mode {
        OptStrategyMode::Debug => (zed_debug_pipeline(), PipelinePolicy::zed_debug()),
        OptStrategyMode::Cryptosafe => (zed_reduced_pipeline(), PipelinePolicy::zed_cryptosafe()),
        OptStrategyMode::R7EGraphSpeed | OptStrategyMode::R9PureZedBackend => {
            (zed_reduced_pipeline(), PipelinePolicy::zed_speed())
        }
    };
    let phase_plan = validate_phase_pipeline(classical_passes, policy).map_err(strat_err)?;

    let profile = target_profile(target);
    let clif_passes = match level {
        MiddleEndLevel::Debug if !has_cryptosafe => &CLIF_DEBUG_PASSES[..],
        MiddleEndLevel::Off | MiddleEndLevel::Debug | MiddleEndLevel::Release => {
            cranelift_default_pipeline()
        }
    };
    let cg_plan =
        validate_lowering_plan(&profile, clif_passes, has_cryptosafe).map_err(strat_err)?;
    validate_carrier_on_target(&profile, NumericCarrier::I64).map_err(strat_err)?;
    if profile.has_hw_fpu {
        validate_carrier_on_target(&profile, NumericCarrier::F64).map_err(strat_err)?;
    }

    let catalog_unlock_count = count_validated_stage_unlocks(&opt_plan.stages, has_cryptosafe)?;
    let has_stage = |id: OptStageId| opt_plan.stages.contains(&id);
    Ok(StrategySchedule {
        mode,
        target,
        cryptosafe: has_cryptosafe,
        run_laws: has_stage(OptStageId::Tier1LinearCanonicalizer),
        run_fusion: has_stage(OptStageId::WeldBuilderFusion),
        run_egraph: has_stage(OptStageId::Tier2AcEGraphSaturation),
        run_newton_fix: has_stage(OptStageId::NewtonSemiringFixpoint),
        run_niche_unlocks: has_stage(OptStageId::SafeNicheUnboxing),
        run_ddg_unlocks: has_stage(OptStageId::DdgHyperplaneAndLookback),
        active_stage_count: opt_plan.stages.len(),
        catalog_unlock_count,
        opt_plan_digest: opt_plan.plan_digest,
        phase_pipeline_digest: phase_plan.pipeline_digest,
        codegen_plan_digest: cg_plan.plan_digest,
    })
}

/// Zero-allocation `@cryptosafe` strategy validation result returned by
/// [`validate_cryptosafe_fast_path`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CryptosafeFastPlan {
    /// Validated `zed_opt::strategy` plan digest for `OptStrategyMode::Cryptosafe`.
    pub strategy_digest: [u8; 32],
    /// Validated `zed_codegen::strategy` lowering-plan digest under `@cryptosafe`.
    pub codegen_strategy_digest: [u8; 32],
    /// Distinct `@cryptosafe`-admissible proof-unlock entries backing the active stages.
    pub catalog_unlocks: usize,
}

/// Zero-allocation `O(1)` `@cryptosafe` strategy and lowering-plan validator
/// used on the `@cryptosafe` skip fast path so `@cryptosafe` modules still
/// certify their constant-time pass plans with `0` heap bytes allocated.
pub fn validate_cryptosafe_fast_path(
    target: TargetKind,
) -> Result<CryptosafeFastPlan, DriverError> {
    let stages = zed_cryptosafe_opt_pipeline();
    let strategy_digest = validate_cryptosafe_stages_zero_alloc(stages)?;
    let codegen_strategy_digest =
        validate_codegen_passes_zero_alloc(target, cranelift_default_pipeline(), true)?;
    let catalog_unlocks = count_validated_stage_unlocks(stages, true)?;
    Ok(CryptosafeFastPlan {
        strategy_digest,
        codegen_strategy_digest,
        catalog_unlocks,
    })
}

pub(crate) fn validate_cryptosafe_stages_zero_alloc(
    stages: &[OptStageId],
) -> Result<[u8; 32], DriverError> {
    let mut seen_mask = 0u32;
    let mut prev_phase = None;
    let mut opt_hasher = Hasher::with_domain(OPT_STRATEGY_PLAN_DOMAIN);
    opt_hasher.write_u8(OptStrategyMode::Cryptosafe.tag());
    opt_hasher.write_u64(stages.len() as u64);
    for &stage in stages {
        let desc = opt_stage_descriptor(stage);
        if !desc.cryptosafe_safe {
            return Err(strat_err("cryptosafe stage failed safety check"));
        }
        if prev_phase.is_some_and(|p| desc.phase < p) {
            return Err(strat_err("cryptosafe stage phase order violated"));
        }
        for &req in desc.requires_stages {
            if (seen_mask & req.bit()) == 0 {
                return Err(strat_err("cryptosafe stage missing prerequisite"));
            }
        }
        seen_mask |= stage.bit();
        prev_phase = Some(desc.phase);
        opt_hasher.write_bytes(&[stage.index() as u8, desc.phase.tag()]);
    }
    if stages.last().copied() != Some(OptStageId::ZedVerifyCertEmit) {
        return Err(strat_err("cryptosafe plan must end with ZedVerifyCertEmit"));
    }
    opt_hasher.write_u64(1);
    validate_complexity_floor_canonical(AlgebraicRewriteKind::StrictIeeeMatmul)
        .map_err(strat_err)?;
    opt_hasher.write_u8(2);
    Ok(*opt_hasher.finish().as_bytes())
}

pub(super) fn validate_codegen_passes_zero_alloc(
    target: TargetKind,
    passes: &[LoweringPassId],
    is_cryptosafe: bool,
) -> Result<[u8; 32], DriverError> {
    let profile = target_profile(target);
    let mut prev: Option<(LoweringPassId, LoweringPhase)> = None;
    let mut hasher = Hasher::with_domain("zed.codegen.lowering_plan.v1");
    hasher.write_u8(profile.kind.tag());
    hasher.write_bool(is_cryptosafe);
    for (idx, &pass) in passes.iter().enumerate() {
        let phase =
            validate_pass_on_target(&profile, prev, idx, pass, is_cryptosafe).map_err(strat_err)?;
        let desc = pass_descriptor(pass);
        hasher.write_bytes(&[phase as u8, desc.backend.tag()]);
        hasher.write_u32(pass.payload_u32());
        hasher.write_str(desc.name);
        prev = Some((pass, phase));
    }
    Ok(*hasher.finish().as_bytes())
}

fn count_validated_stage_unlocks(
    stages: &[OptStageId],
    cryptosafe: bool,
) -> Result<usize, DriverError> {
    let mut mask = 0u32;
    for &stage in stages {
        let desc = opt_stage_descriptor(stage);
        for &uid in desc.linked_proof_unlocks {
            let entry = unlock_entry(uid);
            if cryptosafe && !entry.cryptosafe_admissible {
                return Err(strat_err("non-cryptosafe proof unlock in @cryptosafe plan"));
            }
            mask |= 1u32 << (uid.index() as u32);
        }
    }
    Ok(mask.count_ones() as usize)
}

/// Computes module-level safe niche unboxing and `DdgEdgeRank`/`TraceOrderCert`
/// proof-unlock facts in strictly `O(V + E)` time.
pub fn compute_module_proof_unlocks(
    module: &ZirModule,
    trace_cert: Option<&TraceOrderCert>,
    schedule: &StrategySchedule,
) -> Result<ProofUnlockSummary, DriverError> {
    let (mut niche_unboxed, mut niche_tag_elided) = (0usize, 0usize);
    if schedule.run_niche_unlocks {
        for fact in &module.edge_facts {
            let plan =
                classify_niche_unboxing(&fact.ty, fact.domain.as_ref(), NicheContext::default());
            if plan.register_bytes == 8 {
                niche_unboxed += 1;
            }
            if plan.tag_bits_eliminated {
                niche_tag_elided += 1;
            }
        }
    }

    let (
        mut ddg_vectorizable,
        mut ddg_non_affine_guards,
        mut ddg_hyperplanes,
        mut ddg_bounded_lookbacks,
        mut ddg_report_digest,
    ) = (0usize, 0usize, 0usize, 0usize, [0u8; 32]);
    if schedule.run_ddg_unlocks
        && (!module.ddg_ranks.is_empty() || !module.frame_plans.is_empty() || trace_cert.is_some())
    {
        let ddg = analyze_ddg_proof_unlocks(module, trace_cert).map_err(strat_err)?;
        ddg_vectorizable = ddg.vectorizable_values.len();
        ddg_non_affine_guards = ddg.non_affine_swizzle_guards;
        ddg_hyperplanes = ddg.hyperplane_unlocks.len();
        ddg_bounded_lookbacks = ddg.bounded_lookback_unlocks.len();
        ddg_report_digest = ddg.report_digest;
    }

    let strategy_digest = combine_strategy_digests(
        schedule.opt_plan_digest,
        schedule.phase_pipeline_digest,
        schedule.codegen_plan_digest,
    );
    let unlocked_proof_count = schedule
        .catalog_unlock_count
        .saturating_add(niche_unboxed)
        .saturating_add(ddg_vectorizable)
        .saturating_add(ddg_hyperplanes)
        .saturating_add(ddg_bounded_lookbacks);

    Ok(ProofUnlockSummary {
        strategy_digest,
        codegen_plan_digest: schedule.codegen_plan_digest,
        unlocked_proof_count,
        catalog_unlocks: schedule.catalog_unlock_count,
        niche_unboxed,
        niche_tag_elided,
        ddg_vectorizable,
        ddg_non_affine_guards,
        ddg_hyperplanes,
        ddg_bounded_lookbacks,
        ddg_report_digest,
    })
}

/// Enriches `report` after `attach_compiled_ddg_certs` has populated
/// `residual_module.ddg_ranks` and its module-bound [`TraceOrderCert`].
///
/// Allocates zero heap bytes and returns immediately when `report.level != Release`
/// or `!report.applied`.
///
/// When `residual_module` contains valid non-`--total` general recursion
/// (`UncertifiedRecursiveScc`) or a `ParBool` node/region whose emitted
/// `Tier2BranchInduced` rank is outside `zed-verify`'s `Gamma`/`ElseHandle`
/// fragment, DDG unlocks fail closed to zero (`Ok(())`) without aborting
/// compilation. Every digest, hash-binding, structural, cycle, or forged-rank
/// violation still fails closed with `Err`.
pub fn enrich_report_with_ddg_unlocks(
    report: &mut MiddleEndReport,
    residual: Option<&ResidualZir>,
    trace_cert: Option<&TraceOrderCert>,
    interner: &Interner,
) -> Result<(), DriverError> {
    if !report.applied || report.level != MiddleEndLevel::Release {
        return Ok(());
    }
    let (Some(res), Some(cert)) = (residual, trace_cert) else {
        return Ok(());
    };
    let ddg = match analyze_ddg_proof_unlocks_bound(&res.residual_module, cert, interner) {
        Ok(ddg) => ddg,
        Err(DdgUnlockError::TraceOrderVerificationFailed(
            TraceOrderError::UncertifiedRecursiveScc { .. },
        )) => return Ok(()),
        Err(DdgUnlockError::TraceOrderVerificationFailed(
            TraceOrderError::UngroundedBranchInduced { value },
        )) if is_par_bool_value(&res.residual_module, value) => return Ok(()),
        Err(err) => return Err(strat_err(err)),
    };
    let vec_cnt = ddg.vectorizable_values.len();
    let extra = vec_cnt
        .saturating_add(ddg.hyperplane_unlocks.len())
        .saturating_add(ddg.bounded_lookback_unlocks.len());
    report.ddg_vectorizable = vec_cnt;
    report.proof_unlocks = report.proof_unlocks.saturating_add(extra);
    Ok(())
}

fn is_par_bool_value(module: &ZirModule, value: ValueId) -> bool {
    module.values.get(value).is_some_and(|vdef| {
        let in_pb_region = module
            .regions
            .get(vdef.region)
            .is_some_and(|r| r.kind == RegionKind::ParBoolBranch);
        let from_pb_node = matches!(
            vdef.origin,
            ValueOrigin::NodeOutput { node, .. }
                if module
                    .nodes
                    .get(node)
                    .is_some_and(|n| matches!(n.kind, NodeKind::ParBool { .. }))
        );
        in_pb_region || from_pb_node
    })
}

fn combine_strategy_digests(opt: [u8; 32], phase: [u8; 32], codegen: [u8; 32]) -> [u8; 32] {
    let mut h = Hasher::with_domain("zed.driver.strategy_bundle.v1");
    h.write_bytes(&opt);
    h.write_bytes(&phase);
    h.write_bytes(&codegen);
    *h.finish().as_bytes()
}

fn strat_err(err: impl std::fmt::Display) -> DriverError {
    DriverError::Runtime(format!("strategy validation failed: {err}"))
}

#[cfg(test)]
#[path = "strategy_driver_tests.rs"]
mod tests;
