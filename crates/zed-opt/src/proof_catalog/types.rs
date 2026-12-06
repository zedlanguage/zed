//! Exhaustive wildcard-free types for Zed's proof-trivialized optimization
//! catalog (`R7-00/zed-trivial-proofs`, `design/05-01 §3.1`, `design/05-03 §6.4, §9.1`).

#![forbid(unsafe_code)]

use crate::strategy::{ClassicalPassId, PassComplexity};

/// Exhaustive source of static compiler proof enabling an optimization unlock.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StaticProofSource {
    /// Carried `EdgeFact.domain` intervals, congruences, finite sets, non-zero/non-NaN facts.
    EdgeFactDomain,
    /// Exhaustive `CarrierMask` / union-carrier and singleton-tag discrimination.
    CarrierMask,
    /// `O(V + E)` Perceus RC, `AliasClass::Unique`, outcome restitution, and `REFCOUNT_FRAME`.
    PerceusAliasUnique,
    /// Structured RVSDG `Gamma`/`Theta`/`Fam`/`Fold` regions with zero unstructured CFG/phis.
    RvsdgStructure,
    /// Explicit `Purity`, linear `State` tokens, and static failure-atom absence.
    PurityAndLinearState,
    /// Algebraic DDG Tiers 1–3 (`DdgEdgeRank`, `VersionRank`) and `TraceOrderCert` witnesses.
    DdgEdgeRankAndTraceOrder,
    /// `ZirInjectivityCert`, Remap Conservation Law, and `cert.is_affine` swizzle guards.
    InjectivityWitness,
    /// `TerminationCert`, well-founded measures, and `@total`/`@fuel` bounds.
    TerminationAndFuel,
    /// `@cryptosafe` constant-time barrier and `SecretSafe` rewrite guards.
    CryptosafeBarrier,
}

impl StaticProofSource {
    /// Exhaustive ordered list of all 9 static proof sources.
    pub const ALL: [Self; 9] = [
        Self::EdgeFactDomain,
        Self::CarrierMask,
        Self::PerceusAliasUnique,
        Self::RvsdgStructure,
        Self::PurityAndLinearState,
        Self::DdgEdgeRankAndTraceOrder,
        Self::InjectivityWitness,
        Self::TerminationAndFuel,
        Self::CryptosafeBarrier,
    ];

    /// Stable canonical byte tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::EdgeFactDomain => 1,
            Self::CarrierMask => 2,
            Self::PerceusAliasUnique => 3,
            Self::RvsdgStructure => 4,
            Self::PurityAndLinearState => 5,
            Self::DdgEdgeRankAndTraceOrder => 6,
            Self::InjectivityWitness => 7,
            Self::TerminationAndFuel => 8,
            Self::CryptosafeBarrier => 9,
        }
    }
}

/// Exhaustive catalog of 18 proof-trivialized or `O(n log n)`-accelerated
/// optimizations on Zed's RVSDG ZIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OptimizationUnlockId {
    /// Alias-free EVL predicated-tail SIMD vectorization (`DdgEdgeRank` + `is_affine == true`).
    AliasFreeVectorization,
    /// Lock-free `d`-D hyperplane wavefront tiling (`n · d_k >= 1` via `TraceOrderCert`).
    HyperplaneWavefrontTiling,
    /// Zero-check bounded `SliceLastK` / `DynamicLookback` ring access (`FrameWindowPlan`).
    ZeroCheckBoundedLookback,
    /// Single-register `NichedI64` unboxing (`int[0..=i64::MAX] | #a_1 | ... | #a_k`).
    NicheUnboxingI64,
    /// Single-register `NichedPtr` unboxing (`HeapRc | #a_1 | ... | #a_k`, `1 <= k <= 7`).
    NicheUnboxingPtr,
    /// Single-register `NichedF64` unboxing (`f64[nonNaN] | #atom` via canonical qNaN sentinel).
    NicheUnboxingF64,
    /// Zero-tag `UnboxedSingleton` erasure for sole-constructor `#tag(T)` wrappers (`A6`).
    UnboxedSingletonWrapper,
    /// Loop-invariant positive divisor `FastDiv` magic-multiply hoisting (`d: int[1..]`).
    FastDivInvariantHoist,
    /// Static bounds-check elision or single-branch `UInt(idx) < UInt(len)` + 3-region boundary unswitch.
    BoundsCheckElisionOrSingleBranch,
    /// Static `#divByZero`, `#intOverflow`, and non-NaN trap elision from `EdgeFact.domain`.
    TrapElisionDivOverflowNan,
    /// Perceus in-place `TryReuse`, `DismantleTake`, outcome restitution, and `REFCOUNT_FRAME`.
    PerceusInPlaceReuse,
    /// Bijective `ZirLayout` swizzle fusion & zero-materialization deforestation with `is_affine` guard.
    BijectiveSwizzleFusion,
    /// Trap-free pure LICM and speculative hoisting from `Purity` + failure-atom absence.
    PureSpeculativeHoist,
    /// Structured RVSDG `Gamma`/`Theta` control eliminating CFG/phi/LCSSA/jump-threading.
    StructuralRvsdgControl,
    /// CALM monotonicity coordination-free parallel execution (`TraceOrderCert`).
    CalmBarrierElimination,
    /// `O(m log m)` flattened sorted AC multisets, congruence closure, and float-taint barrier.
    EGraphAcFlattening,
    /// Finite closure-family defunctionalization, Value-Hole TRMC, and dominator contification.
    DefunctionalizeAndTrmc,
    /// `@cryptosafe` mandatory branchless `CtSelect` lowering and secret-indexed lookup prohibition.
    CryptosafeBranchlessGuard,
}

/// Total number of surveyed [`OptimizationUnlockId`] entries.
pub const OPTIMIZATION_UNLOCK_COUNT: usize = 18;

/// Exhaustive ordered array of all 18 [`OptimizationUnlockId`] variants.
pub const ALL_OPTIMIZATION_UNLOCKS: [OptimizationUnlockId; OPTIMIZATION_UNLOCK_COUNT] = [
    OptimizationUnlockId::AliasFreeVectorization,
    OptimizationUnlockId::HyperplaneWavefrontTiling,
    OptimizationUnlockId::ZeroCheckBoundedLookback,
    OptimizationUnlockId::NicheUnboxingI64,
    OptimizationUnlockId::NicheUnboxingPtr,
    OptimizationUnlockId::NicheUnboxingF64,
    OptimizationUnlockId::UnboxedSingletonWrapper,
    OptimizationUnlockId::FastDivInvariantHoist,
    OptimizationUnlockId::BoundsCheckElisionOrSingleBranch,
    OptimizationUnlockId::TrapElisionDivOverflowNan,
    OptimizationUnlockId::PerceusInPlaceReuse,
    OptimizationUnlockId::BijectiveSwizzleFusion,
    OptimizationUnlockId::PureSpeculativeHoist,
    OptimizationUnlockId::StructuralRvsdgControl,
    OptimizationUnlockId::CalmBarrierElimination,
    OptimizationUnlockId::EGraphAcFlattening,
    OptimizationUnlockId::DefunctionalizeAndTrmc,
    OptimizationUnlockId::CryptosafeBranchlessGuard,
];

impl OptimizationUnlockId {
    /// Dense zero-based index in `0..OPTIMIZATION_UNLOCK_COUNT` (wildcard-free).
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        match self {
            Self::AliasFreeVectorization => 0,
            Self::HyperplaneWavefrontTiling => 1,
            Self::ZeroCheckBoundedLookback => 2,
            Self::NicheUnboxingI64 => 3,
            Self::NicheUnboxingPtr => 4,
            Self::NicheUnboxingF64 => 5,
            Self::UnboxedSingletonWrapper => 6,
            Self::FastDivInvariantHoist => 7,
            Self::BoundsCheckElisionOrSingleBranch => 8,
            Self::TrapElisionDivOverflowNan => 9,
            Self::PerceusInPlaceReuse => 10,
            Self::BijectiveSwizzleFusion => 11,
            Self::PureSpeculativeHoist => 12,
            Self::StructuralRvsdgControl => 13,
            Self::CalmBarrierElimination => 14,
            Self::EGraphAcFlattening => 15,
            Self::DefunctionalizeAndTrmc => 16,
            Self::CryptosafeBranchlessGuard => 17,
        }
    }
}

/// Executable survey descriptor linking one Zed proof-unlocked optimization to
/// its static proof sources, complexity drop, and replaced classical passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProofUnlockEntry {
    /// Exhaustive optimization unlock identifier.
    pub id: OptimizationUnlockId,
    /// Stable canonical machine name.
    pub name: &'static str,
    /// Primary static proof source unlocking this optimization.
    pub primary_proof: StaticProofSource,
    /// Additional supporting proof sources (may be empty).
    pub supporting_proofs: &'static [StaticProofSource],
    /// Classical C/C++ worst-case compile-time complexity without Zed's static proof.
    pub classical_cost: PassComplexity,
    /// Zed RVSDG ZIR compile-time complexity (`<= PassComplexity::ONLogN`).
    pub zed_cost: PassComplexity,
    /// Classical LLVM/GCC passes in [`crate::strategy`] eliminated or simplified by this unlock.
    pub linked_classical_passes: &'static [ClassicalPassId],
    /// Whether linear stride-stepping/vectorization requires `cert.is_affine == true`.
    pub requires_affine_layout: bool,
    /// Whether this unlock is admissible inside `@cryptosafe` regions.
    pub cryptosafe_admissible: bool,
    /// Concise normative justification citing the Zed static invariant.
    pub summary: &'static str,
}
