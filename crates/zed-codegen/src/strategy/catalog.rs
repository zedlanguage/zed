//! Executable Cranelift (ISLE / mid-end e-graph / `regalloc2`) and MLIR dialect
//! (`arith`, `scf`, `linalg`, `vector`, `gpu`, `llvm`) lowering survey types
//! and canonical catalog hashing (`R7-00/survey-mlir-clif`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

pub use super::catalog_data::{construct_lowering, pass_descriptor};
use super::targets::BackendKind;

/// Effect of Zed static proofs (`EdgeFact`, `DdgEdgeRank`, Perceus RC, `@cryptosafe`)
/// on a backend lowering or optimization pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProofImpact {
    /// Pass is completely eliminated or reduced to `O(1)` lookup by Zed static proofs.
    Trivialized,
    /// Pass drops from heuristic/quadratic search to deterministic `O(n)` / `O(n log n)`.
    Accelerated,
    /// Pass runs as standard target lowering unchanged by static proofs.
    Unchanged,
    /// Pass is strictly disabled inside `@cryptosafe` functions to preserve constant time.
    DisabledUnderCryptosafe,
}

impl ProofImpact {
    /// Stable integer tag for canonical BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Trivialized => 1,
            Self::Accelerated => 2,
            Self::Unchanged => 3,
            Self::DisabledUnderCryptosafe => 4,
        }
    }
}

/// Asymptotic compile-time complexity class of a lowering pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ComplexityClass {
    /// Constant time per IR node.
    O1,
    /// Linear `O(n)` single pass over IR nodes/edges.
    ON,
    /// Linearithmic `O(n log n)` pass (e-graph saturation, regalloc, tiling).
    ONLogN,
}

impl ComplexityClass {
    /// Stable integer tag for canonical BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::O1 => 1,
            Self::ON => 2,
            Self::ONLogN => 3,
        }
    }
}

/// Strictly ordered backend lowering phases (`0..=6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum LoweringPhase {
    /// Legalize Mid/Low-ZIR structured nodes and proof annotations.
    MidZirLegalize = 0,
    /// Convert ZIR into target IR / MLIR high-level dialects (`linalg`/`scf`/`arith`).
    DialectConvert = 1,
    /// Mid-end algebraic/e-graph GVN, LICM, and rematerialization.
    MidEndOpt = 2,
    /// Cache/register tiling, swizzle addressing, vectorization, and GPU staging.
    TileAndVectorize = 3,
    /// ISLE instruction selection or LLVM dialect lowering.
    InstructionSelect = 4,
    /// Register allocation (`regalloc2` backtracking/fastalloc or linear scan).
    RegisterAllocate = 5,
    /// Stack-slot/frame layout, ABI lowering, tail-call jumps, and binary emit.
    FrameAbiEmit = 6,
}

/// Mid/Low-ZIR construct mapped across both Cranelift and MLIR lowering paths.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZirConstruct {
    /// Data-parallel map/comprehension (`Fam`).
    Fam,
    /// Affine/index permutation (`Reindex`).
    Reindex,
    /// Parallel/sequential algebraic reduction (`Fold`).
    Fold,
    /// Generational / stateful iteration (`Gen` / `Theta`).
    Gen,
    /// Parallel temporal short-circuit (`&&&` / `|||`, `ParBool`).
    ParBool,
    /// Structured dynamic fork-join (`ParFork`).
    ParFork,
    /// Coarsened static partial-order chunk DAG (`DagSchedule`).
    DagSchedule,
    /// Affine strided `ZirLayout` (`is_affine == true`).
    ZirLayoutAffine,
    /// GF(2) XOR bit-swizzled `ZirLayout` (`is_affine == false`).
    ZirLayoutSwizzled,
    /// Fixed-point, quantized (`Quant`), and `BilinearCert`-verified ops.
    FixedQuantBilinear,
    /// `@cryptosafe` constant-time branchless/cache-oblivious regions.
    CryptosafeCt,
    /// Perceus exact RC, TRMC value holes, and in-place `TryReuse` / `FrameCallable`.
    PerceusRcTrmcReuse,
}

/// Exhaustive ordered list of all 12 surveyed [`ZirConstruct`]s.
pub const ALL_ZIR_CONSTRUCTS: [ZirConstruct; 12] = [
    ZirConstruct::Fam,
    ZirConstruct::Reindex,
    ZirConstruct::Fold,
    ZirConstruct::Gen,
    ZirConstruct::ParBool,
    ZirConstruct::ParFork,
    ZirConstruct::DagSchedule,
    ZirConstruct::ZirLayoutAffine,
    ZirConstruct::ZirLayoutSwizzled,
    ZirConstruct::FixedQuantBilinear,
    ZirConstruct::CryptosafeCt,
    ZirConstruct::PerceusRcTrmcReuse,
];

/// Exhaustive lowering pass identifier spanning Cranelift, MLIR, target-gated
/// operations, and explicitly forbidden passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoweringPassId {
    /// Cranelift pre-optimization (`preopt`: CFG cleanup & constant folding).
    ClifPreopt,
    /// Cranelift mid-end acyclic e-graph (GVN, LICM, rematerialization).
    ClifEgraphMidEnd,
    /// Cranelift ISLE declarative instruction selection.
    ClifIsleSelect,
    /// Cranelift `regalloc2` backtracking allocator (`OptLevel::Speed`).
    ClifRegalloc2Backtrack,
    /// Cranelift `regalloc2` single-pass fastalloc (`OptLevel::Fast`).
    ClifRegalloc2Fastalloc,
    /// Cranelift stack-slot, `FrameCallable`, and frame-pointer lowering.
    ClifFrameSlotLower,
    /// Cranelift calling-convention ABI and zero-frame `return_call` tail calls.
    ClifAbiTailCall,
    /// MLIR Mid/Low-ZIR -> `linalg` + `scf` + `arith` dialect conversion.
    MlirZirToLinalgScfArith,
    /// MLIR `linalg` cache/register tiling -> `vector` dialect (EVL masked tails).
    MlirLinalgTileToVector,
    /// MLIR `linalg`/`scf` -> `gpu` dialect (shared-memory tiling & `PipelineBackend`).
    MlirLinalgToGpu,
    /// MLIR `scf` + `vector` + `arith` -> `llvm` dialect lowering.
    MlirScfVectorToLlvm,
    /// MLIR `gpu` dialect -> PTX / AMDGPU / SPIR-V / MSL device kernel binary.
    MlirGpuToDeviceBinary,
    /// MLIR `@cryptosafe` constant-time barrier locking branchless selects.
    MlirCryptosafeCtGuard,
    /// Hardware floating-point instruction lowering (rejected on FPU-less targets).
    EmitHwFpuOps,
    /// Parallel fork emission with estimated chunk cost `est_us` microseconds.
    EmitParFork {
        /// Estimated parallel chunk execution work in microseconds.
        est_us: u32,
    },
    /// Linear stride-stepping loop lowering (forbidden when `is_affine == false`).
    EmitAffineStrideStep {
        /// Certified layout affinity flag (`cert.is_affine`).
        is_affine: bool,
    },
    /// Exact two-level affine + GF(2) XOR address calculation for swizzled layouts.
    EmitExactAffineXorSwizzle,
    /// Forbidden under `@cryptosafe`: converts branchless select back to branch.
    SecretBranchIfConvert,
    /// Forbidden under `@cryptosafe`: secret-indexed table/cache lookup.
    SecretIndexedLookup,
    /// Forbidden under `@cryptosafe`: absorbing-zero short-circuiting on secret values.
    SecretAbsorbingZeroShortCircuit,
    /// Forbidden everywhere: NP-hard compile-time tensor-rank search.
    CompileTimeTensorRankSearch,
    /// Forbidden everywhere: approximate border-rank (`eps -> 0`) degeneration.
    BorderRankDegeneration,
    /// Galactic asymptotic matmul crossover (forbidden when `log2_crossover > 48`).
    GalacticMatmulCrossover {
        /// Base-2 logarithm of crossover matrix dimension.
        log2_crossover: u8,
    },
}

impl LoweringPassId {
    /// Exhaustive payload value folded into canonical plan digests so distinct
    /// parameterizations (`est_us`, `is_affine`, `log2_crossover`) never collide.
    #[inline]
    #[must_use]
    pub const fn payload_u32(self) -> u32 {
        match self {
            Self::EmitParFork { est_us } => est_us,
            Self::EmitAffineStrideStep { is_affine } => is_affine as u32,
            Self::GalacticMatmulCrossover { log2_crossover } => log2_crossover as u32,
            Self::ClifPreopt
            | Self::ClifEgraphMidEnd
            | Self::ClifIsleSelect
            | Self::ClifRegalloc2Backtrack
            | Self::ClifRegalloc2Fastalloc
            | Self::ClifFrameSlotLower
            | Self::ClifAbiTailCall
            | Self::MlirZirToLinalgScfArith
            | Self::MlirLinalgTileToVector
            | Self::MlirLinalgToGpu
            | Self::MlirScfVectorToLlvm
            | Self::MlirGpuToDeviceBinary
            | Self::MlirCryptosafeCtGuard
            | Self::EmitHwFpuOps
            | Self::EmitExactAffineXorSwizzle
            | Self::SecretBranchIfConvert
            | Self::SecretIndexedLookup
            | Self::SecretAbsorbingZeroShortCircuit
            | Self::CompileTimeTensorRankSearch
            | Self::BorderRankDegeneration => 0,
        }
    }
}

/// Complete survey metadata for one [`LoweringPassId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PassDescriptor {
    /// Pass identifier.
    pub id: LoweringPassId,
    /// Primary backend path owning this pass.
    pub backend: BackendKind,
    /// Canonical stable pass name.
    pub name: &'static str,
    /// Ordered lowering phase (`0..=6`).
    pub phase: LoweringPhase,
    /// How Zed static proofs affect this pass.
    pub proof_impact: ProofImpact,
    /// Compile-time complexity class.
    pub complexity: ComplexityClass,
    /// Whether this pass requires hardware floating-point instructions.
    pub requires_fpu: bool,
    /// Whether this pass is admissible inside `@cryptosafe` functions.
    pub secret_safe: bool,
    /// Target MLIR dialect name (when part of the MLIR lowering path).
    pub mlir_dialect: Option<&'static str>,
}

/// Dual-path lowering mapping for one [`ZirConstruct`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConstructLoweringEntry {
    /// Surveyed ZIR construct.
    pub construct: ZirConstruct,
    /// Stable construct name.
    pub name: &'static str,
    /// Ordered Cranelift pass sequence lowering this construct.
    pub cranelift_passes: &'static [LoweringPassId],
    /// Ordered MLIR dialect conversion sequence lowering this construct.
    pub mlir_passes: &'static [LoweringPassId],
    /// Zed static proof unlock accelerating or trivializing lowering.
    pub proof_unlock: &'static str,
    /// Mandatory `@cryptosafe` lowering restriction (if any).
    pub cryptosafe_restriction: Option<&'static str>,
}

pub(super) const CLIF_DEFAULT: [LoweringPassId; 6] = [
    LoweringPassId::ClifPreopt,
    LoweringPassId::ClifEgraphMidEnd,
    LoweringPassId::ClifIsleSelect,
    LoweringPassId::ClifRegalloc2Backtrack,
    LoweringPassId::ClifFrameSlotLower,
    LoweringPassId::ClifAbiTailCall,
];

pub(super) const MLIR_CPU_PIPELINE: [LoweringPassId; 3] = [
    LoweringPassId::MlirZirToLinalgScfArith,
    LoweringPassId::MlirLinalgTileToVector,
    LoweringPassId::MlirScfVectorToLlvm,
];

/// Returns the default `OptLevel::Speed` Cranelift pass sequence.
#[inline]
#[must_use]
pub const fn cranelift_default_pipeline() -> &'static [LoweringPassId] {
    &CLIF_DEFAULT
}

/// Returns the default CPU MLIR dialect lowering sequence.
#[inline]
#[must_use]
pub const fn mlir_default_pipeline() -> &'static [LoweringPassId] {
    &MLIR_CPU_PIPELINE
}

/// Computes the deterministic canonical BLAKE3 digest over all 12 constructs
/// and their dual-path Cranelift/MLIR lowering descriptors.
#[must_use]
pub fn catalog_digest() -> [u8; 32] {
    let mut h = Hasher::with_domain("zed.codegen.lowering_catalog.v1");
    for c in ALL_ZIR_CONSTRUCTS {
        let e = construct_lowering(c);
        h.write_str(e.name);
        for &p in e.cranelift_passes.iter().chain(e.mlir_passes.iter()) {
            let d = pass_descriptor(p);
            h.write_bytes(&[
                d.backend.tag(),
                d.phase as u8,
                d.proof_impact.tag(),
                d.complexity.tag(),
                u8::from(d.requires_fpu),
                u8::from(d.secret_safe),
            ]);
            h.write_u32(p.payload_u32());
            h.write_str(d.name);
        }
    }
    *h.finish().as_bytes()
}
