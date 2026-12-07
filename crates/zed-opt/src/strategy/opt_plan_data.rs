//! Static `const` [`OptStageDescriptor`] definitions for all 16 exhaustive
//! [`OptStageId`] stages (`0` heap allocation, wildcard-free `O(1)` lookup).

#![forbid(unsafe_code)]

use super::catalog::pass_entry;
use super::opt_plan::{ALL_OPT_STAGES, OptPhase, OptStageDescriptor, OptStageId, OptStrategyMode};
use super::types::{ClassicalPassId, PassComplexity};
use crate::proof_catalog::OptimizationUnlockId;

const REQ_NONE: &[OptStageId] = &[];
const REQ_TIER1: &[OptStageId] = &[OptStageId::Tier1LinearCanonicalizer];
const REQ_EGRAPH: &[OptStageId] = &[OptStageId::Tier2AcEGraphSaturation];
const REQ_TRAP: &[OptStageId] = &[OptStageId::TrapAndBoundsElision];
const REQ_PAR_FORK: &[OptStageId] = &[OptStageId::ParForkAndDagSchedulePlan];

const S_TIER1: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::Tier1LinearCanonicalizer,
    phase: OptPhase::Tier1Canonicalize,
    name: "tier1_linear_canonicalizer",
    complexity: PassComplexity::ON,
    debug_safe: true,
    cryptosafe_safe: true,
    requires_stages: REQ_NONE,
    linked_classical_passes: &[ClassicalPassId::SccpIpsccp, ClassicalPassId::DceAdce],
    linked_proof_unlocks: &[OptimizationUnlockId::StructuralRvsdgControl],
};
const S_WELD: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::WeldBuilderFusion,
    phase: OptPhase::FusionAndDeforest,
    name: "weld_builder_fusion",
    complexity: PassComplexity::ON,
    debug_safe: false,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[
        ClassicalPassId::LoopFusionDeforest,
        ClassicalPassId::MemCpyOpt,
    ],
    linked_proof_unlocks: &[OptimizationUnlockId::PerceusInPlaceReuse],
};
const S_DEFOREST: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::BijectiveLayoutDeforest,
    phase: OptPhase::FusionAndDeforest,
    name: "bijective_layout_deforest",
    complexity: PassComplexity::ON,
    debug_safe: false,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[ClassicalPassId::LoopFusionDeforest],
    linked_proof_unlocks: &[OptimizationUnlockId::BijectiveSwizzleFusion],
};
const S_EGRAPH: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::Tier2AcEGraphSaturation,
    phase: OptPhase::Tier2EGraph,
    name: "tier2_ac_egraph_saturation",
    complexity: PassComplexity::ONLogN,
    debug_safe: false,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[
        ClassicalPassId::InstCombineMatchPd,
        ClassicalPassId::Reassociate,
        ClassicalPassId::GvnPre,
    ],
    linked_proof_unlocks: &[OptimizationUnlockId::EGraphAcFlattening],
};
const S_EXTRACT: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::CostGuidedDagExtract,
    phase: OptPhase::Tier2EGraph,
    name: "cost_guided_dag_extract",
    complexity: PassComplexity::ONLogN,
    debug_safe: false,
    cryptosafe_safe: true,
    requires_stages: REQ_EGRAPH,
    linked_classical_passes: &[ClassicalPassId::GvnPre],
    linked_proof_unlocks: &[OptimizationUnlockId::EGraphAcFlattening],
};
const S_NEWTON: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::NewtonSemiringFixpoint,
    phase: OptPhase::Tier2EGraph,
    name: "newton_semiring_fixpoint",
    complexity: PassComplexity::ONLogN,
    debug_safe: false,
    cryptosafe_safe: false,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[ClassicalPassId::LoopIdiomRecognize],
    linked_proof_unlocks: &[OptimizationUnlockId::CalmBarrierElimination],
};
const S_NICHE: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::SafeNicheUnboxing,
    phase: OptPhase::ProofDrivenUnlocks,
    name: "safe_niche_unboxing",
    complexity: PassComplexity::ON,
    debug_safe: true,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[ClassicalPassId::Mem2RegSroa, ClassicalPassId::ArgPromotion],
    linked_proof_unlocks: &[
        OptimizationUnlockId::NicheUnboxingI64,
        OptimizationUnlockId::NicheUnboxingPtr,
        OptimizationUnlockId::NicheUnboxingF64,
        OptimizationUnlockId::UnboxedSingletonWrapper,
    ],
};
const S_DDG: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::DdgHyperplaneAndLookback,
    phase: OptPhase::ProofDrivenUnlocks,
    name: "ddg_hyperplane_and_lookback",
    complexity: PassComplexity::ONLogN,
    debug_safe: false,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[
        ClassicalPassId::PolyhedralPollyGraphite,
        ClassicalPassId::IndVarSimplifyScev,
    ],
    linked_proof_unlocks: &[
        OptimizationUnlockId::HyperplaneWavefrontTiling,
        OptimizationUnlockId::ZeroCheckBoundedLookback,
    ],
};
const S_TRAP: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::TrapAndBoundsElision,
    phase: OptPhase::ProofDrivenUnlocks,
    name: "trap_and_bounds_elision",
    complexity: PassComplexity::ON,
    debug_safe: true,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[
        ClassicalPassId::CorrelatedValuePropVrp,
        ClassicalPassId::BoundsCheckElim,
    ],
    linked_proof_unlocks: &[
        OptimizationUnlockId::TrapElisionDivOverflowNan,
        OptimizationUnlockId::BoundsCheckElisionOrSingleBranch,
    ],
};
const S_SIMD: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::EvlSimdAndQuantLower,
    phase: OptPhase::SimdQuantApprox,
    name: "evl_simd_and_quant_lower",
    complexity: PassComplexity::ONLogN,
    debug_safe: false,
    cryptosafe_safe: true,
    requires_stages: REQ_TRAP,
    linked_classical_passes: &[
        ClassicalPassId::LoopVectorize,
        ClassicalPassId::SlpVectorizer,
    ],
    linked_proof_unlocks: &[OptimizationUnlockId::AliasFreeVectorization],
};
const S_FASTDIV: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::FastDivInvariantHoist,
    phase: OptPhase::SimdQuantApprox,
    name: "fast_div_invariant_hoist",
    complexity: PassComplexity::ON,
    debug_safe: false,
    cryptosafe_safe: true,
    requires_stages: REQ_TRAP,
    linked_classical_passes: &[ClassicalPassId::StrengthReductionFastDiv],
    linked_proof_unlocks: &[OptimizationUnlockId::FastDivInvariantHoist],
};
const S_UNSWITCH: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::BoundaryUnswitchTiling,
    phase: OptPhase::SimdQuantApprox,
    name: "boundary_unswitch_tiling",
    complexity: PassComplexity::ON,
    debug_safe: false,
    cryptosafe_safe: false,
    requires_stages: REQ_TRAP,
    linked_classical_passes: &[ClassicalPassId::LoopUnswitch],
    linked_proof_unlocks: &[OptimizationUnlockId::BoundsCheckElisionOrSingleBranch],
};
const S_PARFORK: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::ParForkAndDagSchedulePlan,
    phase: OptPhase::ParallelAndSpecPlan,
    name: "par_fork_and_dag_schedule_plan",
    complexity: PassComplexity::ONLogN,
    debug_safe: false,
    cryptosafe_safe: false,
    requires_stages: REQ_TRAP,
    linked_classical_passes: &[ClassicalPassId::Licm],
    linked_proof_unlocks: &[OptimizationUnlockId::CalmBarrierElimination],
};
const S_SPEC: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::SpeculativeSelectPlan,
    phase: OptPhase::ParallelAndSpecPlan,
    name: "speculative_select_plan",
    complexity: PassComplexity::ON,
    debug_safe: false,
    cryptosafe_safe: false,
    requires_stages: REQ_PAR_FORK,
    linked_classical_passes: &[ClassicalPassId::SpeculativeExecution],
    linked_proof_unlocks: &[OptimizationUnlockId::PureSpeculativeHoist],
};
const S_PUREZED: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::PureZedSsaLinearScanPrep,
    phase: OptPhase::VerifyAndEmit,
    name: "pure_zed_ssa_linear_scan_prep",
    complexity: PassComplexity::ONLogN,
    debug_safe: true,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[
        ClassicalPassId::InstructionSelect,
        ClassicalPassId::RegisterAlloc,
    ],
    linked_proof_unlocks: &[
        OptimizationUnlockId::DefunctionalizeAndTrmc,
        OptimizationUnlockId::CryptosafeBranchlessGuard,
    ],
};
const S_VERIFY: OptStageDescriptor = OptStageDescriptor {
    id: OptStageId::ZedVerifyCertEmit,
    phase: OptPhase::VerifyAndEmit,
    name: "zed_verify_cert_emit",
    complexity: PassComplexity::ON,
    debug_safe: true,
    cryptosafe_safe: true,
    requires_stages: REQ_TIER1,
    linked_classical_passes: &[ClassicalPassId::IfConversion],
    linked_proof_unlocks: &[OptimizationUnlockId::CryptosafeBranchlessGuard],
};

/// Exhaustive wildcard-free, zero-allocation `O(1)` lookup returning the static
/// [`OptStageDescriptor`] for `id`.
#[inline]
#[must_use]
pub const fn opt_stage_descriptor(id: OptStageId) -> &'static OptStageDescriptor {
    match id {
        OptStageId::Tier1LinearCanonicalizer => &S_TIER1,
        OptStageId::WeldBuilderFusion => &S_WELD,
        OptStageId::BijectiveLayoutDeforest => &S_DEFOREST,
        OptStageId::Tier2AcEGraphSaturation => &S_EGRAPH,
        OptStageId::CostGuidedDagExtract => &S_EXTRACT,
        OptStageId::NewtonSemiringFixpoint => &S_NEWTON,
        OptStageId::SafeNicheUnboxing => &S_NICHE,
        OptStageId::DdgHyperplaneAndLookback => &S_DDG,
        OptStageId::TrapAndBoundsElision => &S_TRAP,
        OptStageId::EvlSimdAndQuantLower => &S_SIMD,
        OptStageId::FastDivInvariantHoist => &S_FASTDIV,
        OptStageId::BoundaryUnswitchTiling => &S_UNSWITCH,
        OptStageId::ParForkAndDagSchedulePlan => &S_PARFORK,
        OptStageId::SpeculativeSelectPlan => &S_SPEC,
        OptStageId::PureZedSsaLinearScanPrep => &S_PUREZED,
        OptStageId::ZedVerifyCertEmit => &S_VERIFY,
    }
}

const R7_SPEED_STAGES: [OptStageId; 15] = [
    OptStageId::Tier1LinearCanonicalizer,
    OptStageId::WeldBuilderFusion,
    OptStageId::BijectiveLayoutDeforest,
    OptStageId::Tier2AcEGraphSaturation,
    OptStageId::CostGuidedDagExtract,
    OptStageId::NewtonSemiringFixpoint,
    OptStageId::SafeNicheUnboxing,
    OptStageId::DdgHyperplaneAndLookback,
    OptStageId::TrapAndBoundsElision,
    OptStageId::EvlSimdAndQuantLower,
    OptStageId::FastDivInvariantHoist,
    OptStageId::BoundaryUnswitchTiling,
    OptStageId::ParForkAndDagSchedulePlan,
    OptStageId::SpeculativeSelectPlan,
    OptStageId::ZedVerifyCertEmit,
];

const R9_PURE_ZED_STAGES: [OptStageId; 9] = [
    OptStageId::Tier1LinearCanonicalizer,
    OptStageId::WeldBuilderFusion,
    OptStageId::SafeNicheUnboxing,
    OptStageId::TrapAndBoundsElision,
    OptStageId::FastDivInvariantHoist,
    OptStageId::BoundaryUnswitchTiling,
    OptStageId::ParForkAndDagSchedulePlan,
    OptStageId::PureZedSsaLinearScanPrep,
    OptStageId::ZedVerifyCertEmit,
];

const DEBUG_STAGES: [OptStageId; 4] = [
    OptStageId::Tier1LinearCanonicalizer,
    OptStageId::SafeNicheUnboxing,
    OptStageId::TrapAndBoundsElision,
    OptStageId::ZedVerifyCertEmit,
];

const CRYPTOSAFE_STAGES: [OptStageId; 10] = [
    OptStageId::Tier1LinearCanonicalizer,
    OptStageId::WeldBuilderFusion,
    OptStageId::Tier2AcEGraphSaturation,
    OptStageId::CostGuidedDagExtract,
    OptStageId::SafeNicheUnboxing,
    OptStageId::TrapAndBoundsElision,
    OptStageId::EvlSimdAndQuantLower,
    OptStageId::FastDivInvariantHoist,
    OptStageId::PureZedSsaLinearScanPrep,
    OptStageId::ZedVerifyCertEmit,
];

// Compile-time soundness invariant: every `@cryptosafe`-safe optimization stage
// must link ONLY classical passes that are themselves `@cryptosafe`-safe.
const _: () = {
    let mut i = 0;
    while i < ALL_OPT_STAGES.len() {
        let stage = opt_stage_descriptor(ALL_OPT_STAGES[i]);
        if stage.cryptosafe_safe {
            let mut j = 0;
            while j < stage.linked_classical_passes.len() {
                assert!(pass_entry(stage.linked_classical_passes[j]).cryptosafe_safe);
                j += 1;
            }
        }
        i += 1;
    }
};

/// Canonical `R7` E-Graph / full speed optimization pipeline.
#[inline]
#[must_use]
pub const fn r7_egraph_speed_pipeline() -> &'static [OptStageId] {
    &R7_SPEED_STAGES
}

/// Canonical `R9` compact pure-Zed self-hosted backend optimization pipeline.
#[inline]
#[must_use]
pub const fn r9_pure_zed_pipeline() -> &'static [OptStageId] {
    &R9_PURE_ZED_STAGES
}

/// Canonical `--debug` location-preserving optimization pipeline.
#[inline]
#[must_use]
pub const fn zed_debug_opt_pipeline() -> &'static [OptStageId] {
    &DEBUG_STAGES
}

/// Canonical `@cryptosafe` constant-time optimization pipeline (zero secret `ForkGuard`/speculation).
#[inline]
#[must_use]
pub const fn zed_cryptosafe_opt_pipeline() -> &'static [OptStageId] {
    &CRYPTOSAFE_STAGES
}

/// Exhaustive wildcard-free `O(1)` lookup returning the canonical stage slice for `mode`.
#[inline]
#[must_use]
pub const fn opt_pipeline_for_mode(mode: OptStrategyMode) -> &'static [OptStageId] {
    match mode {
        OptStrategyMode::R7EGraphSpeed => r7_egraph_speed_pipeline(),
        OptStrategyMode::R9PureZedBackend => r9_pure_zed_pipeline(),
        OptStrategyMode::Debug => zed_debug_opt_pipeline(),
        OptStrategyMode::Cryptosafe => zed_cryptosafe_opt_pipeline(),
    }
}
