//! Optimal per-phase optimization strategy for `R7` E-Graph/Speed, `R9`
//! Pure-Zed self-hosted backend, `--debug`, and `@cryptosafe` modes
//! (`R7-00/zed-opt-strategy`, `design/05-03 §3–§9`, `design/05-05 §3.5`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::Hasher;

use super::catalog::survey_digest;
use super::complexity_floor::{
    AlgebraicRewriteKind, CANONICAL_OPT_COMPLEXITY_FLOOR, ComplexityFloorError,
    validate_complexity_floor,
};
pub use super::opt_plan_data::{
    opt_pipeline_for_mode, opt_stage_descriptor, r7_egraph_speed_pipeline, r9_pure_zed_pipeline,
    zed_cryptosafe_opt_pipeline, zed_debug_opt_pipeline,
};
use super::types::{ClassicalPassId, PassComplexity};
use crate::proof_catalog::{OptimizationUnlockId, proof_catalog_digest};

/// Canonical BLAKE3 domain tag for [`opt_strategy_digest`].
pub const OPT_STRATEGY_CATALOG_DOMAIN: &str = "zed.opt.strategy_catalog.v1";

/// Canonical BLAKE3 domain tag for [`ValidatedOptStrategyPlan::plan_digest`].
pub const OPT_STRATEGY_PLAN_DOMAIN: &str = "zed.opt.strategy_plan.v1";

/// Exhaustive compilation optimization strategy modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OptStrategyMode {
    /// `R7` E-Graph / full speed pipeline (Cranelift/MLIR + post-fusion parallel/spec planning).
    R7EGraphSpeed,
    /// `R9` compact pure-Zed self-hosted backend pipeline (zero LLVM overhead).
    R9PureZedBackend,
    /// `--debug` location-preserving pipeline (`design/05-03 §8`).
    Debug,
    /// `@cryptosafe` constant-time pipeline (branchless `ctselect`, zero secret fork/spec).
    Cryptosafe,
}

impl OptStrategyMode {
    /// Exhaustive ordered list of all 4 strategy modes.
    pub const ALL: [Self; 4] = [
        Self::R7EGraphSpeed,
        Self::R9PureZedBackend,
        Self::Debug,
        Self::Cryptosafe,
    ];

    /// Stable canonical byte tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::R7EGraphSpeed => 1,
            Self::R9PureZedBackend => 2,
            Self::Debug => 3,
            Self::Cryptosafe => 4,
        }
    }
}

/// Strictly ordered per-phase optimization stages (`0..=6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum OptPhase {
    /// Tier-1 acyclic linear canonicalizer (`O(V + E)`).
    Tier1Canonicalize = 0,
    /// Weld loop/builder fusion and bijective layout deforestation.
    FusionAndDeforest = 1,
    /// Tier-2 bounded flattened-AC e-graph saturation, DAG extraction, and Newton fixpoints.
    Tier2EGraph = 2,
    /// Proof-driven niche unboxing, DDG hyperplane/lookback, and trap/bounds elision.
    ProofDrivenUnlocks = 3,
    /// EVL predicated-tail SIMD, quantization, FastDiv hoist, and 3-region unswitching.
    SimdQuantApprox = 4,
    /// Post-fusion/post-vectorization operand `ParFork`, `DagSchedule`, and `SpeculativeSelect`.
    ParallelAndSpecPlan = 5,
    /// Self-hosted SSA prep and mandatory `zed-verify` certificate emission.
    VerifyAndEmit = 6,
}

impl OptPhase {
    /// Stable canonical byte tag (`0..=6`).
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Tier1Canonicalize => 0,
            Self::FusionAndDeforest => 1,
            Self::Tier2EGraph => 2,
            Self::ProofDrivenUnlocks => 3,
            Self::SimdQuantApprox => 4,
            Self::ParallelAndSpecPlan => 5,
            Self::VerifyAndEmit => 6,
        }
    }
}

/// Exhaustive 16 concrete optimization stages in Zed's optimal per-phase plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OptStageId {
    /// Tier-1 `O(V + E)` constant folding, projection cleanup, and canonical arg ordering.
    Tier1LinearCanonicalizer,
    /// Weld parallel `Appender`/`Merger`/`DictMerger`/`VecMerger` loop fusion.
    WeldBuilderFusion,
    /// Zero-materialization deforestation & bijective `ZirLayout` swizzle fusion.
    BijectiveLayoutDeforest,
    /// Tier-2 bounded equality saturation over flattened sorted `O(m log m)` AC multisets.
    Tier2AcEGraphSaturation,
    /// Knuth–Dijkstra acyclic + DAG-sharing cost-guided e-graph extraction.
    CostGuidedDagExtract,
    /// Tarjan-SCC Newtonian semiring fixpoint acceleration & selective-superior solving.
    NewtonSemiringFixpoint,
    /// Safe compiler-derived `NichedI64`/`NichedPtr`/`NichedF64`/`UnboxedSingleton` unboxing.
    SafeNicheUnboxing,
    /// `DdgEdgeRank` / `TraceOrderCert` hyperplane wavefront tiling & zero-check lookbacks.
    DdgHyperplaneAndLookback,
    /// `EdgeFact.domain` `#divByZero`/`#intOverflow`/bounds elision + unsigned single-branch check.
    TrapAndBoundsElision,
    /// EVL predicated-tail SIMD vectorization, `Quant(i4)`/`Fixed(m,n)`/`@approx` lowering.
    EvlSimdAndQuantLower,
    /// Loop-invariant positive `FastDiv` magic-multiplier hoisting (`@cryptosafe`-safe).
    FastDivInvariantHoist,
    /// 3-region boundary-unswitched loop tiling (disallowed inside `@cryptosafe` regions).
    BoundaryUnswitchTiling,
    /// Static `ParFork` operand/call splitting & coarsened `DagSchedule` planning.
    ParForkAndDagSchedulePlan,
    /// Four-condition `JoinMode::SpeculativeSelect` planning (`design/05-05 §3.5(3)`).
    SpeculativeSelectPlan,
    /// Pure-Zed `R9` compact SSA + linear-scan register-allocation preparation.
    PureZedSsaLinearScanPrep,
    /// Mandatory witness-carrying `RewriteCertificate` emission checked by `zed-verify`.
    ZedVerifyCertEmit,
}

/// Total number of concrete [`OptStageId`] stages.
pub const OPT_STAGE_COUNT: usize = 16;

/// Exhaustive ordered list of all 16 [`OptStageId`] stages.
pub const ALL_OPT_STAGES: [OptStageId; OPT_STAGE_COUNT] = [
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
    OptStageId::PureZedSsaLinearScanPrep,
    OptStageId::ZedVerifyCertEmit,
];

impl OptStageId {
    /// Dense index `0..OPT_STAGE_COUNT` (wildcard-free).
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        match self {
            Self::Tier1LinearCanonicalizer => 0,
            Self::WeldBuilderFusion => 1,
            Self::BijectiveLayoutDeforest => 2,
            Self::Tier2AcEGraphSaturation => 3,
            Self::CostGuidedDagExtract => 4,
            Self::NewtonSemiringFixpoint => 5,
            Self::SafeNicheUnboxing => 6,
            Self::DdgHyperplaneAndLookback => 7,
            Self::TrapAndBoundsElision => 8,
            Self::EvlSimdAndQuantLower => 9,
            Self::FastDivInvariantHoist => 10,
            Self::BoundaryUnswitchTiling => 11,
            Self::ParForkAndDagSchedulePlan => 12,
            Self::SpeculativeSelectPlan => 13,
            Self::PureZedSsaLinearScanPrep => 14,
            Self::ZedVerifyCertEmit => 15,
        }
    }

    /// Single-bit mask `(1u32 << self.index())`.
    #[inline]
    #[must_use]
    pub const fn bit(self) -> u32 {
        1u32 << (self.index() as u32)
    }
}

/// Complete executable metadata for one [`OptStageId`] linking classical survey
/// passes and static proof unlocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OptStageDescriptor {
    /// Stage identifier.
    pub id: OptStageId,
    /// Ordered optimization phase (`0..=6`).
    pub phase: OptPhase,
    /// Stable canonical stage name.
    pub name: &'static str,
    /// Compile-time complexity ceiling (`<= PassComplexity::ONLogN`).
    pub complexity: PassComplexity,
    /// Admissible under `--debug` 3-condition source-location preservation filter.
    pub debug_safe: bool,
    /// Admissible inside `@cryptosafe` secret-bearing regions.
    pub cryptosafe_safe: bool,
    /// Prerequisite stages that must execute earlier in any pipeline containing `id`.
    pub requires_stages: &'static [OptStageId],
    /// Classical passes in [`crate::strategy`] superseded by this stage.
    pub linked_classical_passes: &'static [ClassicalPassId],
    /// Static-proof unlocks in [`crate::proof_catalog`] exploited by this stage.
    pub linked_proof_unlocks: &'static [OptimizationUnlockId],
}

/// Fail-closed validation error returned by [`validate_opt_strategy_plan`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum OptStrategyError {
    /// Strategy plan contained zero optimization stages.
    #[error("optimization strategy plan must not be empty")]
    EmptyPlan,
    /// A stage disallowed under `--debug` entered a `Debug` plan.
    #[error("stage #{index} ({stage:?}) violates --debug location preservation filter")]
    DebugUnsafeStage {
        /// Zero-based stage index.
        index: usize,
        /// Offending stage.
        stage: OptStageId,
    },
    /// A stage disallowed under `@cryptosafe` entered a `Cryptosafe` plan.
    #[error("stage #{index} ({stage:?}) is forbidden inside @cryptosafe regions")]
    CryptosafeUnsafeStage {
        /// Zero-based stage index.
        index: usize,
        /// Offending stage.
        stage: OptStageId,
    },
    /// Stage phase order moved backwards.
    #[error("stage #{index} ({next:?}) cannot follow {prev:?} in a later OptPhase")]
    IllegalPhaseOrder {
        /// Zero-based stage index.
        index: usize,
        /// Preceding stage.
        prev: OptStageId,
        /// Out-of-order stage.
        next: OptStageId,
    },
    /// A stage's prerequisite stage had not executed earlier.
    #[error("stage #{index} ({stage:?}) requires prerequisite stage {missing:?}")]
    MissingRequiredStage {
        /// Zero-based stage index.
        index: usize,
        /// Dependent stage.
        stage: OptStageId,
        /// Missing prerequisite stage.
        missing: OptStageId,
    },
    /// Final stage was not [`OptStageId::ZedVerifyCertEmit`].
    #[error("optimization strategy plan must terminate with ZedVerifyCertEmit")]
    MissingFinalVerifyCertEmit,
    /// `R9PureZedBackend` plan omitted [`OptStageId::PureZedSsaLinearScanPrep`].
    #[error("R9PureZedBackend strategy plan must include PureZedSsaLinearScanPrep")]
    MissingPureZedPrep,
    /// Algebraic or I/O complexity-floor policy violation.
    #[error("complexity floor violation: {0}")]
    ComplexityFloorViolation(#[from] ComplexityFloorError),
}

/// Content-addressed certified optimization strategy plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedOptStrategyPlan {
    /// Strategy mode under which the plan was certified.
    pub mode: OptStrategyMode,
    /// Certified stage sequence in exact execution order.
    pub stages: Vec<OptStageId>,
    /// Bitmask of [`OptPhase`]s covered by `stages`.
    pub phases_mask: u8,
    /// Highest compile-time complexity across all stages (`<= PassComplexity::ONLogN`).
    pub max_complexity: PassComplexity,
    /// Number of verified algebraic/I/O complexity-floor proposals.
    pub verified_proposals: usize,
    /// Canonical BLAKE3 digest over mode, stages, and verified proposals.
    pub plan_digest: [u8; 32],
}

fn hash_rewrite_proposal(h: &mut Hasher, p: AlgebraicRewriteKind) {
    match p {
        AlgebraicRewriteKind::SemiringClosure {
            scc_dim,
            max_scc_dim,
            has_additive_inverse,
        } => {
            h.write_u8(1);
            h.write_u64(scc_dim as u64);
            h.write_u64(max_scc_dim as u64);
            h.write_bool(has_additive_inverse);
        }
        AlgebraicRewriteKind::StrictIeeeMatmul => h.write_u8(2),
        AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring,
            has_bilinear_cert,
            has_equivalent_crossover,
            has_approx_and_fptaylor,
            log2_crossover,
        } => {
            h.write_bytes(&[
                3,
                u8::from(exact_ring),
                u8::from(has_bilinear_cert),
                u8::from(has_equivalent_crossover),
                u8::from(has_approx_and_fptaylor),
                log2_crossover,
            ]);
        }
        AlgebraicRewriteKind::ExactNttCrtConvolution {
            n_log2,
            exact_int_or_rat,
            crt_modulus_bits_sufficient,
        } => {
            h.write_bytes(&[
                4,
                n_log2,
                u8::from(exact_int_or_rat),
                u8::from(crt_modulus_bits_sufficient),
            ]);
        }
        AlgebraicRewriteKind::HongKungCacheBlocking {
            tile_dim,
            is_affine_or_exact_swizzle,
        } => {
            h.write_u8(5);
            h.write_u32(tile_dim);
            h.write_bool(is_affine_or_exact_swizzle);
        }
        AlgebraicRewriteKind::CompileTimeTensorRankSearch
        | AlgebraicRewriteKind::BorderRankDegeneration => {}
        AlgebraicRewriteKind::GalacticAsymptoticCrossover { log2_crossover } => {
            h.write_bytes(&[8, log2_crossover]);
        }
    }
}

/// Validates an optimization strategy stage schedule and algebraic rewrite
/// proposals in strictly `O(N + P)` time with zero recursion.
pub fn validate_opt_strategy_plan(
    mode: OptStrategyMode,
    stages: &[OptStageId],
    proposals: &[AlgebraicRewriteKind],
) -> Result<ValidatedOptStrategyPlan, OptStrategyError> {
    if stages.is_empty() {
        return Err(OptStrategyError::EmptyPlan);
    }
    let mut seen_mask = 0u32;
    let mut phases_mask = 0u8;
    let mut prev: Option<(OptStageId, OptPhase)> = None;
    let mut max_complexity = PassComplexity::O1;
    let mut out = Vec::with_capacity(stages.len());
    let mut hasher = Hasher::with_domain(OPT_STRATEGY_PLAN_DOMAIN);
    hasher.write_u8(mode.tag());
    hasher.write_u64(stages.len() as u64);

    for (index, &stage) in stages.iter().enumerate() {
        let desc = opt_stage_descriptor(stage);
        if mode == OptStrategyMode::Debug && !desc.debug_safe {
            return Err(OptStrategyError::DebugUnsafeStage { index, stage });
        }
        if mode == OptStrategyMode::Cryptosafe && !desc.cryptosafe_safe {
            return Err(OptStrategyError::CryptosafeUnsafeStage { index, stage });
        }
        if let Some((prev_stage, prev_phase)) = prev
            && desc.phase < prev_phase
        {
            return Err(OptStrategyError::IllegalPhaseOrder {
                index,
                prev: prev_stage,
                next: stage,
            });
        }
        for &req in desc.requires_stages {
            if (seen_mask & req.bit()) == 0 {
                return Err(OptStrategyError::MissingRequiredStage {
                    index,
                    stage,
                    missing: req,
                });
            }
        }
        seen_mask |= stage.bit();
        phases_mask |= 1u8 << desc.phase.tag();
        if desc.complexity > max_complexity {
            max_complexity = desc.complexity;
        }
        hasher.write_bytes(&[stage.index() as u8, desc.phase.tag()]);
        out.push(stage);
        prev = Some((stage, desc.phase));
    }

    if mode == OptStrategyMode::R9PureZedBackend
        && (seen_mask & OptStageId::PureZedSsaLinearScanPrep.bit()) == 0
    {
        return Err(OptStrategyError::MissingPureZedPrep);
    }
    if out.last().copied() != Some(OptStageId::ZedVerifyCertEmit) {
        return Err(OptStrategyError::MissingFinalVerifyCertEmit);
    }
    hasher.write_u64(proposals.len() as u64);
    for &proposal in proposals {
        validate_complexity_floor(&CANONICAL_OPT_COMPLEXITY_FLOOR, proposal)?;
        hash_rewrite_proposal(&mut hasher, proposal);
    }

    Ok(ValidatedOptStrategyPlan {
        mode,
        stages: out,
        phases_mask,
        max_complexity,
        verified_proposals: proposals.len(),
        plan_digest: *hasher.finish().as_bytes(),
    })
}

/// Computes the deterministic canonical BLAKE3 digest binding all 16
/// [`OptStageDescriptor`]s, all 4 mode pipelines, [`CANONICAL_OPT_COMPLEXITY_FLOOR`],
/// [`survey_digest`], and [`proof_catalog_digest`].
#[must_use]
pub fn opt_strategy_digest() -> [u8; 32] {
    let mut h = Hasher::with_domain(OPT_STRATEGY_CATALOG_DOMAIN);
    h.write_bytes(&survey_digest());
    h.write_bytes(&proof_catalog_digest());
    h.write_bytes(&[
        CANONICAL_OPT_COMPLEXITY_FLOOR.max_collection_log2,
        u8::from(CANONICAL_OPT_COMPLEXITY_FLOOR.semiring_kerr_cubic_floor),
        u8::from(CANONICAL_OPT_COMPLEXITY_FLOOR.strict_ieee_matmul_cubic_default),
        u8::from(CANONICAL_OPT_COMPLEXITY_FLOOR.hong_kung_cache_tiling_primary),
        u8::from(CANONICAL_OPT_COMPLEXITY_FLOOR.forbid_tensor_rank_search),
        u8::from(CANONICAL_OPT_COMPLEXITY_FLOOR.forbid_border_rank_degeneration),
        u8::from(CANONICAL_OPT_COMPLEXITY_FLOOR.forbid_galactic_crossover_above_bound),
    ]);
    for id in ALL_OPT_STAGES {
        let d = opt_stage_descriptor(id);
        h.write_bytes(&[
            d.id.index() as u8,
            d.phase.tag(),
            d.complexity.tag(),
            u8::from(d.debug_safe),
            u8::from(d.cryptosafe_safe),
        ]);
        h.write_str(d.name);
        h.write_u64(d.requires_stages.len() as u64);
        for &req in d.requires_stages {
            h.write_u8(req.index() as u8);
        }
        h.write_u64(d.linked_classical_passes.len() as u64);
        for &cp in d.linked_classical_passes {
            h.write_u8(cp.index() as u8);
        }
        h.write_u64(d.linked_proof_unlocks.len() as u64);
        for &pu in d.linked_proof_unlocks {
            h.write_u8(pu.index() as u8);
        }
    }
    for mode in OptStrategyMode::ALL {
        let pipe = opt_pipeline_for_mode(mode);
        h.write_u8(mode.tag());
        h.write_u64(pipe.len() as u64);
        for &s in pipe {
            h.write_u8(s.index() as u8);
        }
    }
    *h.finish().as_bytes()
}
