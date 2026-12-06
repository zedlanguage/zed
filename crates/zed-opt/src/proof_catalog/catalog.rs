//! Static 18-entry proof-unlock catalog, zero-allocation `O(1)` lookup
//! helpers, strategy back-link completeness checker, and canonical BLAKE3
//! digest (`R7-00/zed-trivial-proofs`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::types::{
    ALL_OPTIMIZATION_UNLOCKS, OptimizationUnlockId, ProofUnlockEntry, StaticProofSource,
};
use crate::strategy::{
    ClassicalPassId, PassComplexity, passes_eliminated_by_zed, passes_simplified_by_zed,
};

/// Canonical BLAKE3 domain tag for [`proof_catalog_digest`].
pub const PROOF_CATALOG_DIGEST_DOMAIN: &str = "zed.opt.proof_catalog.v1";

const SUP_NONE: &[StaticProofSource] = &[];
const SUP_AFFINE: &[StaticProofSource] = &[
    StaticProofSource::InjectivityWitness,
    StaticProofSource::PerceusAliasUnique,
];
const SUP_DOMAIN: &[StaticProofSource] = &[StaticProofSource::EdgeFactDomain];
const SUP_CARRIER: &[StaticProofSource] = &[StaticProofSource::CarrierMask];
const SUP_TERM: &[StaticProofSource] = &[StaticProofSource::TerminationAndFuel];
const SUP_RVSDG: &[StaticProofSource] = &[StaticProofSource::RvsdgStructure];
const SUP_CRYPTO: &[StaticProofSource] = &[StaticProofSource::CryptosafeBarrier];

const U_ALIAS_FREE_VEC: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::AliasFreeVectorization,
    name: "alias_free_vectorization",
    primary_proof: StaticProofSource::DdgEdgeRankAndTraceOrder,
    supporting_proofs: SUP_AFFINE,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[
        ClassicalPassId::LoopVectorize,
        ClassicalPassId::SlpVectorizer,
    ],
    requires_affine_layout: true,
    cryptosafe_admissible: true,
    summary: "Tier-1/2 acyclic DDG + immutable heap + is_affine==true enable EVL SIMD vectorization",
};

const U_HYPERPLANE_TILING: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::HyperplaneWavefrontTiling,
    name: "hyperplane_wavefront_tiling",
    primary_proof: StaticProofSource::DdgEdgeRankAndTraceOrder,
    supporting_proofs: SUP_AFFINE,
    classical_cost: PassComplexity::ExponentialWorstCase,
    zed_cost: PassComplexity::ONLogN,
    linked_classical_passes: &[ClassicalPassId::PolyhedralPollyGraphite],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "Verified TraceOrderCert normal.dep>=1 schedules lock-free d-D hyperplane wavefronts",
};

const U_BOUNDED_LOOKBACK: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::ZeroCheckBoundedLookback,
    name: "zero_check_bounded_lookback",
    primary_proof: StaticProofSource::DdgEdgeRankAndTraceOrder,
    supporting_proofs: SUP_DOMAIN,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[ClassicalPassId::IndVarSimplifyScev],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "StaticallyProved SliceLastK/DynamicLookback inside FixedRing elides runtime OOB checks",
};

const U_NICHE_I64: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::NicheUnboxingI64,
    name: "niche_unboxing_i64",
    primary_proof: StaticProofSource::EdgeFactDomain,
    supporting_proofs: SUP_CARRIER,
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::O1,
    linked_classical_passes: &[ClassicalPassId::Mem2RegSroa],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "int[0..=i64::MAX] | #a_1..#a_k unboxes into single I64 register using negative sentinels",
};

const U_NICHE_PTR: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::NicheUnboxingPtr,
    name: "niche_unboxing_ptr",
    primary_proof: StaticProofSource::CarrierMask,
    supporting_proofs: SUP_NONE,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    linked_classical_passes: &[ClassicalPassId::ArgPromotion, ClassicalPassId::GccIpaSra],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "HeapRc | #a_1..#a_k (k<=7) packs 0 and low-tag bits 0b001..0b111 with zero RC on sentinels",
};

const U_NICHE_F64: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::NicheUnboxingF64,
    name: "niche_unboxing_f64",
    primary_proof: StaticProofSource::EdgeFactDomain,
    supporting_proofs: SUP_CARRIER,
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::O1,
    linked_classical_passes: &[ClassicalPassId::Mem2RegSroa],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "f64[nonNaN] | #atom encodes #atom in canonical quiet NaN bits inside a single F64 register",
};

const U_UNBOXED_SINGLETON: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::UnboxedSingletonWrapper,
    name: "unboxed_singleton_wrapper",
    primary_proof: StaticProofSource::CarrierMask,
    supporting_proofs: SUP_RVSDG,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    linked_classical_passes: &[
        ClassicalPassId::Mem2RegSroa,
        ClassicalPassId::ArgPromotion,
        ClassicalPassId::GccIpaSra,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "Sole-constructor #tag(T) erases tag and heap wrapper completely for zero-cost nominal types",
};

const U_FAST_DIV: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::FastDivInvariantHoist,
    name: "fast_div_invariant_hoist",
    primary_proof: StaticProofSource::EdgeFactDomain,
    supporting_proofs: SUP_RVSDG,
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[ClassicalPassId::StrengthReductionFastDiv],
    requires_affine_layout: true,
    cryptosafe_admissible: true,
    summary: "Loop-invariant d: int[1..] hoists exact (magic, shift) mul-hi replacing hardware idiv",
};

const U_BOUNDS_CHECK: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::BoundsCheckElisionOrSingleBranch,
    name: "bounds_check_elision_or_single_branch",
    primary_proof: StaticProofSource::EdgeFactDomain,
    supporting_proofs: SUP_RVSDG,
    classical_cost: PassComplexity::ExponentialWorstCase,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[
        ClassicalPassId::BoundsCheckElim,
        ClassicalPassId::LoopUnswitch,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "0<=i<len + 3-region boundary unswitch elides checks; dynamic indices use UInt(i)<UInt(len)",
};

const U_TRAP_ELISION: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::TrapElisionDivOverflowNan,
    name: "trap_elision_div_overflow_nan",
    primary_proof: StaticProofSource::EdgeFactDomain,
    supporting_proofs: SUP_NONE,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[
        ClassicalPassId::CorrelatedValuePropVrp,
        ClassicalPassId::SccpIpsccp,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "Domain intervals/congruences elide #divByZero, #intOverflow, and unreachable match arms",
};

const U_PERCEUS_REUSE: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::PerceusInPlaceReuse,
    name: "perceus_in_place_reuse",
    primary_proof: StaticProofSource::PerceusAliasUnique,
    supporting_proofs: SUP_NONE,
    classical_cost: PassComplexity::ON3,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[
        ClassicalPassId::AliasAnalysisAndersenSteensgaard,
        ClassicalPassId::DeadStoreElim,
        ClassicalPassId::EscapeAnalysisStackAlloc,
        ClassicalPassId::MemCpyOpt,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "O(V+E) Perceus AliasClass::Unique, TryReuse, DismantleTake, and REFCOUNT_FRAME replace AA/DSE",
};

const U_SWIZZLE_FUSION: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::BijectiveSwizzleFusion,
    name: "bijective_swizzle_fusion",
    primary_proof: StaticProofSource::InjectivityWitness,
    supporting_proofs: SUP_RVSDG,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[
        ClassicalPassId::LoopFusionDeforest,
        ClassicalPassId::LoopUnroll,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "Bijective ZirLayout remaps fuse pi^-1 into consumers while is_affine guards stride-stepping",
};

const U_PURE_HOIST: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::PureSpeculativeHoist,
    name: "pure_speculative_hoist",
    primary_proof: StaticProofSource::PurityAndLinearState,
    supporting_proofs: SUP_RVSDG,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    linked_classical_passes: &[
        ClassicalPassId::FunctionAttrs,
        ClassicalPassId::Licm,
        ClassicalPassId::SpeculativeExecution,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: false,
    summary: "Explicit Purity + linear State + absence of failure atoms certify exact trap-free hoisting",
};

const U_STRUCTURAL_RVSDG: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::StructuralRvsdgControl,
    name: "structural_rvsdg_control",
    primary_proof: StaticProofSource::RvsdgStructure,
    supporting_proofs: SUP_NONE,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    linked_classical_passes: &[
        ClassicalPassId::CfgSimplify,
        ClassicalPassId::LoopSimplifyLcssa,
        ClassicalPassId::JumpThreading,
        ClassicalPassId::DceAdce,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "Structured Gamma/Theta regions + demand cones eliminate CFG cleanup, LCSSA, and threading",
};

const U_CALM_BARRIER: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::CalmBarrierElimination,
    name: "calm_barrier_elimination",
    primary_proof: StaticProofSource::DdgEdgeRankAndTraceOrder,
    supporting_proofs: SUP_TERM,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    linked_classical_passes: &[ClassicalPassId::LoopIdiomRecognize],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "CALM monotonicity + TraceOrderCert execute monotone parallel cones without sync barriers",
};

const U_EGRAPH_AC: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::EGraphAcFlattening,
    name: "egraph_ac_flattening",
    primary_proof: StaticProofSource::RvsdgStructure,
    supporting_proofs: SUP_CRYPTO,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    linked_classical_passes: &[
        ClassicalPassId::InstCombineMatchPd,
        ClassicalPassId::Reassociate,
        ClassicalPassId::GvnPre,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "O(m log m) sorted AC multisets + hashconsing + float-taint barrier supersede InstCombine/GVN",
};

const U_DEFUNC_TRMC: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::DefunctionalizeAndTrmc,
    name: "defunctionalize_and_trmc",
    primary_proof: StaticProofSource::TerminationAndFuel,
    supporting_proofs: SUP_RVSDG,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    linked_classical_passes: &[
        ClassicalPassId::TailCallElimContify,
        ClassicalPassId::DevirtualizeDefunc,
        ClassicalPassId::Inliner,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "Finite closure-family Gamma dispatch + Value-Hole TRMC + contification eliminate indirect frames",
};

const U_CRYPTOSAFE_CT: ProofUnlockEntry = ProofUnlockEntry {
    id: OptimizationUnlockId::CryptosafeBranchlessGuard,
    name: "cryptosafe_branchless_guard",
    primary_proof: StaticProofSource::CryptosafeBarrier,
    supporting_proofs: SUP_NONE,
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    linked_classical_passes: &[
        ClassicalPassId::IfConversion,
        ClassicalPassId::InstructionSelect,
        ClassicalPassId::RegisterAlloc,
        ClassicalPassId::PeepholeMachineSink,
        ClassicalPassId::GccRtlCombine,
    ],
    requires_affine_layout: false,
    cryptosafe_admissible: true,
    summary: "@cryptosafe enforces branchless CtSelect and prohibits secret-indexed lookup rewrites",
};

/// Exhaustive wildcard-free, zero-allocation `O(1)` lookup returning the static
/// [`ProofUnlockEntry`] for `id`.
#[inline]
#[must_use]
pub const fn unlock_entry(id: OptimizationUnlockId) -> &'static ProofUnlockEntry {
    match id {
        OptimizationUnlockId::AliasFreeVectorization => &U_ALIAS_FREE_VEC,
        OptimizationUnlockId::HyperplaneWavefrontTiling => &U_HYPERPLANE_TILING,
        OptimizationUnlockId::ZeroCheckBoundedLookback => &U_BOUNDED_LOOKBACK,
        OptimizationUnlockId::NicheUnboxingI64 => &U_NICHE_I64,
        OptimizationUnlockId::NicheUnboxingPtr => &U_NICHE_PTR,
        OptimizationUnlockId::NicheUnboxingF64 => &U_NICHE_F64,
        OptimizationUnlockId::UnboxedSingletonWrapper => &U_UNBOXED_SINGLETON,
        OptimizationUnlockId::FastDivInvariantHoist => &U_FAST_DIV,
        OptimizationUnlockId::BoundsCheckElisionOrSingleBranch => &U_BOUNDS_CHECK,
        OptimizationUnlockId::TrapElisionDivOverflowNan => &U_TRAP_ELISION,
        OptimizationUnlockId::PerceusInPlaceReuse => &U_PERCEUS_REUSE,
        OptimizationUnlockId::BijectiveSwizzleFusion => &U_SWIZZLE_FUSION,
        OptimizationUnlockId::PureSpeculativeHoist => &U_PURE_HOIST,
        OptimizationUnlockId::StructuralRvsdgControl => &U_STRUCTURAL_RVSDG,
        OptimizationUnlockId::CalmBarrierElimination => &U_CALM_BARRIER,
        OptimizationUnlockId::EGraphAcFlattening => &U_EGRAPH_AC,
        OptimizationUnlockId::DefunctionalizeAndTrmc => &U_DEFUNC_TRMC,
        OptimizationUnlockId::CryptosafeBranchlessGuard => &U_CRYPTOSAFE_CT,
    }
}

/// Zero-allocation `O(1)` predicate checking whether classical pass `pass` is
/// backed by at least one [`ProofUnlockEntry`] in this catalog.
#[inline]
#[must_use]
pub const fn has_proof_unlock_for_pass(pass: ClassicalPassId) -> bool {
    let mut i = 0;
    while i < ALL_OPTIMIZATION_UNLOCKS.len() {
        let entry = unlock_entry(ALL_OPTIMIZATION_UNLOCKS[i]);
        let mut j = 0;
        while j < entry.linked_classical_passes.len() {
            if entry.linked_classical_passes[j].index() == pass.index() {
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    false
}

/// Returns all [`OptimizationUnlockId`]s backing classical pass `pass`.
#[must_use]
pub fn unlocks_for_classical_pass(pass: ClassicalPassId) -> Vec<OptimizationUnlockId> {
    let mut out = Vec::new();
    for id in ALL_OPTIMIZATION_UNLOCKS {
        if unlock_entry(id).linked_classical_passes.contains(&pass) {
            out.push(id);
        }
    }
    out
}

/// Zero-allocation check returning `true` iff every pass in `passes` has at
/// least one concrete [`ProofUnlockEntry`] backing it in this catalog.
#[must_use]
pub const fn all_passes_backed_by_proofs(passes: &[ClassicalPassId]) -> bool {
    let mut i = 0;
    while i < passes.len() {
        if !has_proof_unlock_for_pass(passes[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Verifies that every `EliminatedByConstruction` and `SimplifiedToLinearProof`
/// pass in [`crate::strategy`] has a concrete proof justification in this catalog.
#[must_use]
pub const fn all_strategy_eliminated_and_simplified_covered() -> bool {
    all_passes_backed_by_proofs(passes_eliminated_by_zed())
        && all_passes_backed_by_proofs(passes_simplified_by_zed())
}

/// Computes the deterministic canonical BLAKE3 digest over all 18 proof-unlock
/// catalog entries.
#[must_use]
pub fn proof_catalog_digest() -> [u8; 32] {
    let mut h = Hasher::with_domain(PROOF_CATALOG_DIGEST_DOMAIN);
    h.write_u64(ALL_OPTIMIZATION_UNLOCKS.len() as u64);
    for id in ALL_OPTIMIZATION_UNLOCKS {
        let e = unlock_entry(id);
        h.write_bytes(&[
            e.id.index() as u8,
            e.primary_proof.tag(),
            e.classical_cost.tag(),
            e.zed_cost.tag(),
            u8::from(e.requires_affine_layout),
            u8::from(e.cryptosafe_admissible),
        ]);
        h.write_str(e.name);
        h.write_str(e.summary);
        h.write_u64(e.supporting_proofs.len() as u64);
        for &sup in e.supporting_proofs {
            h.write_u8(sup.tag());
        }
        h.write_u64(e.linked_classical_passes.len() as u64);
        for &cp in e.linked_classical_passes {
            h.write_u8(cp.index() as u8);
        }
    }
    *h.finish().as_bytes()
}
