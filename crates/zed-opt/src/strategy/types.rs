//! Exhaustive wildcard-free types for the LLVM & GCC middle-end/codegen pass
//! and phase-ordering survey (`R7-00/survey-llvm-gcc`, `design/05-03 §9`).

#![forbid(unsafe_code)]

/// Compiler lineage in which a classical optimization pass originates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompilerOrigin {
    /// LLVM-specific pass (no direct 1:1 GCC equivalent).
    Llvm,
    /// GCC-specific pass (no direct 1:1 LLVM equivalent).
    Gcc,
    /// Shared classical pass present in both LLVM and GCC middle-end/codegen pipelines.
    Shared,
}

impl CompilerOrigin {
    /// Stable canonical byte tag for BLAKE3 survey digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Llvm => 1,
            Self::Gcc => 2,
            Self::Shared => 3,
        }
    }
}

/// Strictly ordered middle-end and codegen-preparation pipeline phases (`0..=6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MiddleEndPhase {
    /// SSA construction, CFG cleanup, loop canonicalization, and algebraic normalization.
    Canonicalize = 0,
    /// Constant propagation, value numbering, DCE, VRP, and bounds/strength simplification.
    Simplify = 1,
    /// Call-graph specialization, inlining, purity/argument promotion, and tail-call lowering.
    InlineAndSpecialize = 2,
    /// Loop-invariant hoisting, SCEV, unswitching, Weld/loop fusion, and polyhedral transforms.
    LoopAndRegion = 3,
    /// Loop and superword-level SIMD vectorization.
    Vectorize = 4,
    /// Points-to/alias analysis, dead-store elimination, memcpy folding, and escape analysis.
    MemoryAndAlias = 5,
    /// Instruction selection, if-conversion, register allocation, and machine peepholes.
    CodegenPrep = 6,
}

impl MiddleEndPhase {
    /// Exhaustive ordered list of all 7 middle-end/codegen phases.
    pub const ALL: [Self; 7] = [
        Self::Canonicalize,
        Self::Simplify,
        Self::InlineAndSpecialize,
        Self::LoopAndRegion,
        Self::Vectorize,
        Self::MemoryAndAlias,
        Self::CodegenPrep,
    ];

    /// Stable canonical byte tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Canonicalize => 0,
            Self::Simplify => 1,
            Self::InlineAndSpecialize => 2,
            Self::LoopAndRegion => 3,
            Self::Vectorize => 4,
            Self::MemoryAndAlias => 5,
            Self::CodegenPrep => 6,
        }
    }
}

/// Worst-case compile-time asymptotic complexity class of a compiler pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum PassComplexity {
    /// Constant `O(1)` lookup or statically eliminated by construction.
    O1 = 0,
    /// Linear `O(V + E)` single pass over structured RVSDG ZIR.
    ON = 1,
    /// Linearithmic `O(n log n)` pass (Zed's strict compile-time scaling ceiling).
    ONLogN = 2,
    /// Quadratic `O(n^2)` classical pass (disallowed as a Zed target cost).
    ON2 = 3,
    /// Cubic `O(n^3)` classical pass (e.g., Andersen points-to analysis).
    ON3 = 4,
    /// Exponential worst-case classical pass (e.g., ILP polyhedral or unguarded unswitch).
    ExponentialWorstCase = 5,
}

impl PassComplexity {
    /// Stable canonical byte tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::O1 => 0,
            Self::ON => 1,
            Self::ONLogN => 2,
            Self::ON2 => 3,
            Self::ON3 => 4,
            Self::ExponentialWorstCase => 5,
        }
    }

    /// Returns `true` iff this complexity exceeds Zed's `O(n log n)` scaling ceiling.
    #[inline]
    #[must_use]
    pub const fn exceeds_nlogn(self) -> bool {
        match self {
            Self::O1 | Self::ON | Self::ONLogN => false,
            Self::ON2 | Self::ON3 | Self::ExponentialWorstCase => true,
        }
    }
}

/// Disposition of a classical LLVM/GCC optimization pass in Zed's RVSDG ZIR pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZedDisposition {
    /// Completely eliminated by RVSDG SSA, immutability, explicit `State`, or Perceus invariants.
    EliminatedByConstruction,
    /// Reduced from heuristic/quadratic analysis to an `O(1)` or `O(V + E)` proof query.
    SimplifiedToLinearProof,
    /// Retained explicitly as a verified pass in `zed-opt`.
    RetainedInZedOpt,
    /// Subsumed by `zed-opt`'s Tier-1 canonicalizer + Tier-2 flattened-AC e-graph.
    HandledByEGraph,
    /// Subsumed by `zed-opt`'s Weld loop/builder fusion and zero-materialization deforestation.
    HandledByWeldFusion,
    /// Handled cleanly during Low-ZIR lowering, Cranelift/MLIR, or pure-Zed R9 codegen.
    HandledByLowerOrCodegen,
    /// Explicitly rejected for semantic soundness (e.g., silent IEEE 754 fast-math drift).
    RejectedForSoundness,
}

impl ZedDisposition {
    /// Stable canonical byte tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::EliminatedByConstruction => 1,
            Self::SimplifiedToLinearProof => 2,
            Self::RetainedInZedOpt => 3,
            Self::HandledByEGraph => 4,
            Self::HandledByWeldFusion => 5,
            Self::HandledByLowerOrCodegen => 6,
            Self::RejectedForSoundness => 7,
        }
    }
}

/// Exhaustive catalog of 38 concrete classical LLVM & GCC middle-end and
/// codegen-preparation passes surveyed against Zed's static proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClassicalPassId {
    /// SSA construction & scalar replacement of aggregates (`mem2reg`/`sroa` | `tree-into-ssa`/`esra`).
    Mem2RegSroa,
    /// Control-flow graph simplification (`simplifycfg` | `cfgcleanup`).
    CfgSimplify,
    /// Loop canonicalization and LCSSA form (`loop-simplify`/`lcssa` | `loopinit`/`loopclosed`).
    LoopSimplifyLcssa,
    /// Local algebraic peephole combining (`instcombine` | `match.pd`/`forwprop`).
    InstCombineMatchPd,
    /// Associative/commutative expression reassociation (`reassociate` | `reassoc`).
    Reassociate,
    /// Sparse conditional constant propagation (`sccp`/`ipsccp` | `ccp`/`ipa-cp`).
    SccpIpsccp,
    /// Global value numbering & partial redundancy elimination (`gvn`/`newgvn` | `fre`/`pre`).
    GvnPre,
    /// Dead / aggressive dead-code elimination (`adce`/`bdce` | `dce`/`cddce`).
    DceAdce,
    /// Branch-correlating jump threading (`jump-threading` | `thread`/`vrp-thread`).
    JumpThreading,
    /// Correlated value propagation / value range propagation (`correlated-value-propagation` | `evrp`/`vrp`).
    CorrelatedValuePropVrp,
    /// Array/slice bounds-check elimination (`constraint-elimination` | `vrp-bounds`).
    BoundsCheckElim,
    /// Induction strength reduction & invariant fast division (`loop-reduce`/`div-rem-pairs` | `ivopts`).
    StrengthReductionFastDiv,
    /// Interprocedural purity/memory-effect inference (`function-attrs` | `ipa-pure-const`/`ipa-modref`).
    FunctionAttrs,
    /// Cost-guided function inlining (`inline` | `ipa-inline`).
    Inliner,
    /// LLVM by-reference argument promotion (`argpromotion`).
    ArgPromotion,
    /// GCC interprocedural scalar replacement of aggregates (`ipa-sra`).
    GccIpaSra,
    /// Tail-call elimination / contification (`tailcallelim` | `tailc`/`sibcall`).
    TailCallElimContify,
    /// Whole-program devirtualization / closure defunctionalization (`wholeprogramdevirt` | `ipa-devirt`).
    DevirtualizeDefunc,
    /// Speculative instruction hoisting across branches (`speculative-execution` | `cprop-spec`).
    SpeculativeExecution,
    /// Loop-invariant code motion (`licm` | `lim`).
    Licm,
    /// Induction variable simplification & scalar evolution (`indvars`/`scalar-evolution` | `ivcanon`/`scev`).
    IndVarSimplifyScev,
    /// Loop unswitching (`simple-loop-unswitch` | `unswitch`).
    LoopUnswitch,
    /// Loop fusion & intermediate stream deforestation (`loop-fusion` | `ldist`).
    LoopFusionDeforest,
    /// Loop idiom recognition (`loop-idiom` | `ldist-pattern`).
    LoopIdiomRecognize,
    /// Loop unrolling (`loop-unroll` | `cunroll`/`unroll`).
    LoopUnroll,
    /// Polyhedral loop-nest scheduling (`polly` | `graphite`).
    PolyhedralPollyGraphite,
    /// Unsafe floating-point reassociation/contraction (`fast-math` | `-ffast-math`).
    FastMathReassoc,
    /// SIMD loop vectorization (`loop-vectorize` | `vect`).
    LoopVectorize,
    /// Superword-level parallelism vectorization (`slp-vectorizer` | `slp-vect`).
    SlpVectorizer,
    /// Points-to & type-based alias analysis (`cfl-anders-aa`/`tbaa` | `ipa-pta`/`tbaa`).
    AliasAnalysisAndersenSteensgaard,
    /// Dead store elimination (`dse` | `dse`).
    DeadStoreElim,
    /// Redundant memory-copy elimination (`memcpyopt` | `memcpy-fold`).
    MemCpyOpt,
    /// LLVM heap-to-stack escape promotion (`heap-to-stack`).
    EscapeAnalysisStackAlloc,
    /// Target instruction selection (`isel`/`globalisel` | `expand`).
    InstructionSelect,
    /// GCC RTL multi-instruction algebraic combiner (`combine`).
    GccRtlCombine,
    /// Branch-to-conditional-select if-conversion (`early-ifcvt` | `ce1`/`ce2`).
    IfConversion,
    /// Target register allocation (`regalloc-greedy` | `ira`/`lra`).
    RegisterAlloc,
    /// Machine-level peephole & code sinking (`peephole-opt`/`machine-sink` | `peephole2`).
    PeepholeMachineSink,
}

/// Total number of surveyed [`ClassicalPassId`] variants.
pub const CLASSICAL_PASS_COUNT: usize = 38;

/// Exhaustive ordered array of all 38 surveyed [`ClassicalPassId`] variants.
pub const ALL_CLASSICAL_PASSES: [ClassicalPassId; CLASSICAL_PASS_COUNT] = [
    ClassicalPassId::Mem2RegSroa,
    ClassicalPassId::CfgSimplify,
    ClassicalPassId::LoopSimplifyLcssa,
    ClassicalPassId::InstCombineMatchPd,
    ClassicalPassId::Reassociate,
    ClassicalPassId::SccpIpsccp,
    ClassicalPassId::GvnPre,
    ClassicalPassId::DceAdce,
    ClassicalPassId::JumpThreading,
    ClassicalPassId::CorrelatedValuePropVrp,
    ClassicalPassId::BoundsCheckElim,
    ClassicalPassId::StrengthReductionFastDiv,
    ClassicalPassId::FunctionAttrs,
    ClassicalPassId::Inliner,
    ClassicalPassId::ArgPromotion,
    ClassicalPassId::GccIpaSra,
    ClassicalPassId::TailCallElimContify,
    ClassicalPassId::DevirtualizeDefunc,
    ClassicalPassId::SpeculativeExecution,
    ClassicalPassId::Licm,
    ClassicalPassId::IndVarSimplifyScev,
    ClassicalPassId::LoopUnswitch,
    ClassicalPassId::LoopFusionDeforest,
    ClassicalPassId::LoopIdiomRecognize,
    ClassicalPassId::LoopUnroll,
    ClassicalPassId::PolyhedralPollyGraphite,
    ClassicalPassId::FastMathReassoc,
    ClassicalPassId::LoopVectorize,
    ClassicalPassId::SlpVectorizer,
    ClassicalPassId::AliasAnalysisAndersenSteensgaard,
    ClassicalPassId::DeadStoreElim,
    ClassicalPassId::MemCpyOpt,
    ClassicalPassId::EscapeAnalysisStackAlloc,
    ClassicalPassId::InstructionSelect,
    ClassicalPassId::GccRtlCombine,
    ClassicalPassId::IfConversion,
    ClassicalPassId::RegisterAlloc,
    ClassicalPassId::PeepholeMachineSink,
];

impl ClassicalPassId {
    /// Compact dense index in `0..CLASSICAL_PASS_COUNT` (wildcard-free).
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        match self {
            Self::Mem2RegSroa => 0,
            Self::CfgSimplify => 1,
            Self::LoopSimplifyLcssa => 2,
            Self::InstCombineMatchPd => 3,
            Self::Reassociate => 4,
            Self::SccpIpsccp => 5,
            Self::GvnPre => 6,
            Self::DceAdce => 7,
            Self::JumpThreading => 8,
            Self::CorrelatedValuePropVrp => 9,
            Self::BoundsCheckElim => 10,
            Self::StrengthReductionFastDiv => 11,
            Self::FunctionAttrs => 12,
            Self::Inliner => 13,
            Self::ArgPromotion => 14,
            Self::GccIpaSra => 15,
            Self::TailCallElimContify => 16,
            Self::DevirtualizeDefunc => 17,
            Self::SpeculativeExecution => 18,
            Self::Licm => 19,
            Self::IndVarSimplifyScev => 20,
            Self::LoopUnswitch => 21,
            Self::LoopFusionDeforest => 22,
            Self::LoopIdiomRecognize => 23,
            Self::LoopUnroll => 24,
            Self::PolyhedralPollyGraphite => 25,
            Self::FastMathReassoc => 26,
            Self::LoopVectorize => 27,
            Self::SlpVectorizer => 28,
            Self::AliasAnalysisAndersenSteensgaard => 29,
            Self::DeadStoreElim => 30,
            Self::MemCpyOpt => 31,
            Self::EscapeAnalysisStackAlloc => 32,
            Self::InstructionSelect => 33,
            Self::GccRtlCombine => 34,
            Self::IfConversion => 35,
            Self::RegisterAlloc => 36,
            Self::PeepholeMachineSink => 37,
        }
    }

    /// Single-bit mask `(1u64 << self.index())` for zero-allocation `O(1)` set tracking.
    #[inline]
    #[must_use]
    pub const fn bit(self) -> u64 {
        1u64 << (self.index() as u32)
    }
}

/// Complete executable survey entry for one classical LLVM/GCC optimization pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ClassicalPassEntry {
    /// Exhaustive pass identifier.
    pub id: ClassicalPassId,
    /// Compiler lineage (`Llvm`, `Gcc`, or `Shared`).
    pub origin: CompilerOrigin,
    /// Pipeline phase (`0..=6`).
    pub phase: MiddleEndPhase,
    /// Canonical LLVM pass name (`""` when GCC-only).
    pub llvm_name: &'static str,
    /// Canonical GCC pass name (`""` when LLVM-only).
    pub gcc_name: &'static str,
    /// Classical C/C++ worst-case compile-time complexity.
    pub classical_cost: PassComplexity,
    /// Zed RVSDG ZIR compile-time complexity.
    pub zed_cost: PassComplexity,
    /// Disposition inside Zed's optimization and lowering architecture.
    pub disposition: ZedDisposition,
    /// Zed IR / `EdgeFact` / RVSDG / DDG invariant replacing or simplifying this pass.
    pub zed_static_proof: &'static str,
    /// Classical phase-ordering prerequisites that must precede this pass.
    pub requires_phases: &'static [ClassicalPassId],
    /// Passes that conflict with or invalidate this pass if scheduled together.
    pub invalidates_or_conflicts: &'static [ClassicalPassId],
    /// Admissible under `--debug` 3-condition source-location preservation filter (`design/05-03 §8`).
    pub debug_safe: bool,
    /// Admissible inside `@cryptosafe` constant-time secret-bearing regions.
    pub cryptosafe_safe: bool,
}
