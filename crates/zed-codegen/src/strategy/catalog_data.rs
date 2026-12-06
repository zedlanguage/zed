//! Exhaustive `const` pass descriptors and dual-path ZIR construct mappings
//! (`0` heap allocation, wildcard-free `O(1)` lookup).

#![forbid(unsafe_code)]

use super::catalog::{
    CLIF_DEFAULT, ComplexityClass, ConstructLoweringEntry, LoweringPassId, LoweringPhase,
    MLIR_CPU_PIPELINE, PassDescriptor, ProofImpact, ZirConstruct,
};
use super::targets::BackendKind;

const CLIF_FAST: [LoweringPassId; 5] = [
    LoweringPassId::ClifPreopt,
    LoweringPassId::ClifIsleSelect,
    LoweringPassId::ClifRegalloc2Fastalloc,
    LoweringPassId::ClifFrameSlotLower,
    LoweringPassId::ClifAbiTailCall,
];
const CLIF_AFFINE: [LoweringPassId; 4] = [
    LoweringPassId::ClifEgraphMidEnd,
    LoweringPassId::EmitAffineStrideStep { is_affine: true },
    LoweringPassId::ClifIsleSelect,
    LoweringPassId::ClifRegalloc2Backtrack,
];
const CLIF_SWIZZLE: [LoweringPassId; 4] = [
    LoweringPassId::ClifEgraphMidEnd,
    LoweringPassId::EmitExactAffineXorSwizzle,
    LoweringPassId::ClifIsleSelect,
    LoweringPassId::ClifRegalloc2Backtrack,
];
const CLIF_PAR: [LoweringPassId; 4] = [
    LoweringPassId::EmitParFork { est_us: 30 },
    LoweringPassId::ClifIsleSelect,
    LoweringPassId::ClifRegalloc2Backtrack,
    LoweringPassId::ClifAbiTailCall,
];
const MLIR_GPU: [LoweringPassId; 4] = [
    LoweringPassId::MlirZirToLinalgScfArith,
    LoweringPassId::MlirLinalgToGpu,
    LoweringPassId::MlirScfVectorToLlvm,
    LoweringPassId::MlirGpuToDeviceBinary,
];
const MLIR_SWIZZLE: [LoweringPassId; 4] = [
    LoweringPassId::MlirZirToLinalgScfArith,
    LoweringPassId::EmitExactAffineXorSwizzle,
    LoweringPassId::MlirLinalgTileToVector,
    LoweringPassId::MlirScfVectorToLlvm,
];
const MLIR_CT: [LoweringPassId; 3] = [
    LoweringPassId::MlirZirToLinalgScfArith,
    LoweringPassId::MlirCryptosafeCtGuard,
    LoweringPassId::MlirScfVectorToLlvm,
];

#[expect(
    clippy::too_many_arguments,
    reason = "const constructor for static PassDescriptor entries"
)]
const fn mk_desc(
    id: LoweringPassId,
    backend: BackendKind,
    name: &'static str,
    phase: LoweringPhase,
    proof_impact: ProofImpact,
    complexity: ComplexityClass,
    requires_fpu: bool,
    secret_safe: bool,
    mlir_dialect: Option<&'static str>,
) -> PassDescriptor {
    PassDescriptor {
        id,
        backend,
        name,
        phase,
        proof_impact,
        complexity,
        requires_fpu,
        secret_safe,
        mlir_dialect,
    }
}

const D_CLIF_PREOPT: PassDescriptor = mk_desc(
    LoweringPassId::ClifPreopt,
    BackendKind::Cranelift,
    "clif.preopt",
    LoweringPhase::MidZirLegalize,
    ProofImpact::Trivialized,
    ComplexityClass::ON,
    false,
    true,
    None,
);
const D_CLIF_EGRAPH: PassDescriptor = mk_desc(
    LoweringPassId::ClifEgraphMidEnd,
    BackendKind::Cranelift,
    "clif.egraph_gvn_licm_remat",
    LoweringPhase::MidEndOpt,
    ProofImpact::Accelerated,
    ComplexityClass::ONLogN,
    false,
    true,
    None,
);
const D_CLIF_ISLE: PassDescriptor = mk_desc(
    LoweringPassId::ClifIsleSelect,
    BackendKind::Cranelift,
    "clif.isle_isel",
    LoweringPhase::InstructionSelect,
    ProofImpact::Accelerated,
    ComplexityClass::ON,
    false,
    true,
    None,
);
const D_CLIF_RA_BT: PassDescriptor = mk_desc(
    LoweringPassId::ClifRegalloc2Backtrack,
    BackendKind::Cranelift,
    "clif.regalloc2_backtracking",
    LoweringPhase::RegisterAllocate,
    ProofImpact::Unchanged,
    ComplexityClass::ONLogN,
    false,
    true,
    None,
);
const D_CLIF_RA_FAST: PassDescriptor = mk_desc(
    LoweringPassId::ClifRegalloc2Fastalloc,
    BackendKind::Cranelift,
    "clif.regalloc2_fastalloc",
    LoweringPhase::RegisterAllocate,
    ProofImpact::Unchanged,
    ComplexityClass::ON,
    false,
    true,
    None,
);
const D_CLIF_FRAME: PassDescriptor = mk_desc(
    LoweringPassId::ClifFrameSlotLower,
    BackendKind::Cranelift,
    "clif.frame_slot_lower",
    LoweringPhase::FrameAbiEmit,
    ProofImpact::Trivialized,
    ComplexityClass::ON,
    false,
    true,
    None,
);
const D_CLIF_ABI: PassDescriptor = mk_desc(
    LoweringPassId::ClifAbiTailCall,
    BackendKind::Cranelift,
    "clif.abi_tail_call",
    LoweringPhase::FrameAbiEmit,
    ProofImpact::Accelerated,
    ComplexityClass::ON,
    false,
    true,
    None,
);
const D_MLIR_CONV: PassDescriptor = mk_desc(
    LoweringPassId::MlirZirToLinalgScfArith,
    BackendKind::MlirLlvm,
    "mlir.zir_to_linalg_scf_arith",
    LoweringPhase::DialectConvert,
    ProofImpact::Trivialized,
    ComplexityClass::ON,
    false,
    true,
    Some("linalg+scf+arith"),
);
const D_MLIR_VEC: PassDescriptor = mk_desc(
    LoweringPassId::MlirLinalgTileToVector,
    BackendKind::MlirLlvm,
    "mlir.linalg_tile_to_vector",
    LoweringPhase::TileAndVectorize,
    ProofImpact::Accelerated,
    ComplexityClass::ONLogN,
    false,
    true,
    Some("vector"),
);
const D_MLIR_GPU: PassDescriptor = mk_desc(
    LoweringPassId::MlirLinalgToGpu,
    BackendKind::MlirLlvm,
    "mlir.linalg_to_gpu",
    LoweringPhase::TileAndVectorize,
    ProofImpact::Accelerated,
    ComplexityClass::ONLogN,
    false,
    true,
    Some("gpu"),
);
const D_MLIR_LLVM: PassDescriptor = mk_desc(
    LoweringPassId::MlirScfVectorToLlvm,
    BackendKind::MlirLlvm,
    "mlir.scf_vector_to_llvm",
    LoweringPhase::InstructionSelect,
    ProofImpact::Unchanged,
    ComplexityClass::ON,
    false,
    true,
    Some("llvm"),
);
const D_MLIR_GPU_BIN: PassDescriptor = mk_desc(
    LoweringPassId::MlirGpuToDeviceBinary,
    BackendKind::MlirLlvm,
    "mlir.gpu_to_device_binary",
    LoweringPhase::FrameAbiEmit,
    ProofImpact::Unchanged,
    ComplexityClass::ON,
    false,
    true,
    Some("gpu"),
);
const D_MLIR_CT: PassDescriptor = mk_desc(
    LoweringPassId::MlirCryptosafeCtGuard,
    BackendKind::MlirLlvm,
    "mlir.cryptosafe_ct_guard",
    LoweringPhase::MidEndOpt,
    ProofImpact::Trivialized,
    ComplexityClass::ON,
    false,
    true,
    Some("arith"),
);
const D_FPU: PassDescriptor = mk_desc(
    LoweringPassId::EmitHwFpuOps,
    BackendKind::Cranelift,
    "codegen.emit_hw_fpu",
    LoweringPhase::InstructionSelect,
    ProofImpact::DisabledUnderCryptosafe,
    ComplexityClass::O1,
    true,
    false,
    Some("arith"),
);
const D_SWIZZLE: PassDescriptor = mk_desc(
    LoweringPassId::EmitExactAffineXorSwizzle,
    BackendKind::Cranelift,
    "codegen.emit_exact_affine_xor_swizzle",
    LoweringPhase::TileAndVectorize,
    ProofImpact::Trivialized,
    ComplexityClass::ON,
    false,
    true,
    Some("arith"),
);
const D_SECRET_BR: PassDescriptor = mk_desc(
    LoweringPassId::SecretBranchIfConvert,
    BackendKind::MlirLlvm,
    "forbidden.secret_branch_if_convert",
    LoweringPhase::MidEndOpt,
    ProofImpact::DisabledUnderCryptosafe,
    ComplexityClass::ON,
    false,
    false,
    Some("scf"),
);
const D_SECRET_LUT: PassDescriptor = mk_desc(
    LoweringPassId::SecretIndexedLookup,
    BackendKind::MlirLlvm,
    "forbidden.secret_indexed_lookup",
    LoweringPhase::MidEndOpt,
    ProofImpact::DisabledUnderCryptosafe,
    ComplexityClass::O1,
    false,
    false,
    Some("arith"),
);
const D_SECRET_ZERO: PassDescriptor = mk_desc(
    LoweringPassId::SecretAbsorbingZeroShortCircuit,
    BackendKind::MlirLlvm,
    "forbidden.secret_absorbing_zero_short_circuit",
    LoweringPhase::MidEndOpt,
    ProofImpact::DisabledUnderCryptosafe,
    ComplexityClass::O1,
    false,
    false,
    Some("arith"),
);
const D_TENSOR_RANK: PassDescriptor = mk_desc(
    LoweringPassId::CompileTimeTensorRankSearch,
    BackendKind::MlirLlvm,
    "forbidden.tensor_rank_search",
    LoweringPhase::MidEndOpt,
    ProofImpact::DisabledUnderCryptosafe,
    ComplexityClass::ONLogN,
    false,
    false,
    Some("linalg"),
);
const D_BORDER_RANK: PassDescriptor = mk_desc(
    LoweringPassId::BorderRankDegeneration,
    BackendKind::MlirLlvm,
    "forbidden.border_rank_degeneration",
    LoweringPhase::MidEndOpt,
    ProofImpact::DisabledUnderCryptosafe,
    ComplexityClass::ONLogN,
    false,
    false,
    Some("linalg"),
);

/// Exhaustive wildcard-free `O(1)` descriptor lookup for `pass`.
#[inline]
#[must_use]
pub const fn pass_descriptor(pass: LoweringPassId) -> PassDescriptor {
    match pass {
        LoweringPassId::ClifPreopt => D_CLIF_PREOPT,
        LoweringPassId::ClifEgraphMidEnd => D_CLIF_EGRAPH,
        LoweringPassId::ClifIsleSelect => D_CLIF_ISLE,
        LoweringPassId::ClifRegalloc2Backtrack => D_CLIF_RA_BT,
        LoweringPassId::ClifRegalloc2Fastalloc => D_CLIF_RA_FAST,
        LoweringPassId::ClifFrameSlotLower => D_CLIF_FRAME,
        LoweringPassId::ClifAbiTailCall => D_CLIF_ABI,
        LoweringPassId::MlirZirToLinalgScfArith => D_MLIR_CONV,
        LoweringPassId::MlirLinalgTileToVector => D_MLIR_VEC,
        LoweringPassId::MlirLinalgToGpu => D_MLIR_GPU,
        LoweringPassId::MlirScfVectorToLlvm => D_MLIR_LLVM,
        LoweringPassId::MlirGpuToDeviceBinary => D_MLIR_GPU_BIN,
        LoweringPassId::MlirCryptosafeCtGuard => D_MLIR_CT,
        LoweringPassId::EmitHwFpuOps => D_FPU,
        LoweringPassId::EmitParFork { .. } => mk_desc(
            pass,
            BackendKind::Cranelift,
            "codegen.emit_par_fork",
            LoweringPhase::TileAndVectorize,
            ProofImpact::DisabledUnderCryptosafe,
            ComplexityClass::ON,
            false,
            false,
            Some("scf"),
        ),
        LoweringPassId::EmitAffineStrideStep { .. } => mk_desc(
            pass,
            BackendKind::Cranelift,
            "codegen.emit_affine_stride_step",
            LoweringPhase::TileAndVectorize,
            ProofImpact::Accelerated,
            ComplexityClass::ON,
            false,
            true,
            Some("linalg"),
        ),
        LoweringPassId::EmitExactAffineXorSwizzle => D_SWIZZLE,
        LoweringPassId::SecretBranchIfConvert => D_SECRET_BR,
        LoweringPassId::SecretIndexedLookup => D_SECRET_LUT,
        LoweringPassId::SecretAbsorbingZeroShortCircuit => D_SECRET_ZERO,
        LoweringPassId::CompileTimeTensorRankSearch => D_TENSOR_RANK,
        LoweringPassId::BorderRankDegeneration => D_BORDER_RANK,
        LoweringPassId::GalacticMatmulCrossover { .. } => mk_desc(
            pass,
            BackendKind::MlirLlvm,
            "forbidden.galactic_matmul_crossover",
            LoweringPhase::MidEndOpt,
            ProofImpact::DisabledUnderCryptosafe,
            ComplexityClass::ONLogN,
            false,
            false,
            Some("linalg"),
        ),
    }
}

macro_rules! mk_entry {
    ($c:expr, $n:expr, $clif:expr, $mlir:expr, $u:expr, $r:expr $(,)?) => {
        ConstructLoweringEntry {
            construct: $c,
            name: $n,
            cranelift_passes: $clif,
            mlir_passes: $mlir,
            proof_unlock: $u,
            cryptosafe_restriction: $r,
        }
    };
}

const C_FAM: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::Fam,
    "Fam",
    &CLIF_DEFAULT,
    &MLIR_CPU_PIPELINE,
    "Alias-free pure loop + EVL masked vector tail",
    Some("Public static loop bound required under @cryptosafe"),
);
const C_REINDEX: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::Reindex,
    "Reindex",
    &CLIF_AFFINE,
    &MLIR_CPU_PIPELINE,
    "Injective affine index map eliminates scatter conflict checks",
    Some("No secret-dependent reindex permutation"),
);
const C_FOLD: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::Fold,
    "Fold",
    &CLIF_DEFAULT,
    &MLIR_GPU,
    "Canonical balanced-tree reduction guarantees bit-exact f64 parity",
    Some("No secret early-exit or absorbing-zero short-circuit"),
);
const C_GEN: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::Gen,
    "Gen",
    &CLIF_DEFAULT,
    &MLIR_CPU_PIPELINE,
    "DdgEdgeRank + TraceOrderCert unlock hyperplane wavefront tiling",
    Some("Fixed padded iteration count with ctselect updates"),
);
const C_PARBOOL: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::ParBool,
    "ParBool",
    &CLIF_PAR,
    &MLIR_CPU_PIPELINE,
    "CancelGroup atomic winner claim + SharePlan AcqRel RC",
    Some("Forbidden on #secret operands; must evaluate both arms"),
);
const C_PARFORK: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::ParFork,
    "ParFork",
    &CLIF_PAR,
    &MLIR_CPU_PIPELINE,
    "EdgeFact.cost W_lb >= tau_fork_us eliminates sub-quantum forks",
    Some("Forbidden on secret-dependent work splits"),
);
const C_DAG: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::DagSchedule,
    "DagSchedule",
    &CLIF_PAR,
    &MLIR_GPU,
    "Transitive-reduced HEFT chunk DAG with zero-alloc readiness counters",
    Some("Schedule shape must depend only on public metadata"),
);
const C_AFFINE: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::ZirLayoutAffine,
    "ZirLayout(is_affine=true)",
    &CLIF_AFFINE,
    &MLIR_CPU_PIPELINE,
    "Hong-Kung 3-level cache-blocked affine stride-stepping",
    None,
);
const C_SWIZZLE: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::ZirLayoutSwizzled,
    "ZirLayout(is_affine=false)",
    &CLIF_SWIZZLE,
    &MLIR_SWIZZLE,
    "Exact two-level affine+GF(2) XOR addressing; rejects stride-step",
    None,
);
const C_FIXED: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::FixedQuantBilinear,
    "Fixed/Quant/BilinearCert",
    &CLIF_DEFAULT,
    &MLIR_CPU_PIPELINE,
    "FPTaylor error cert + BilinearCert unlock verified VNNI/SDOT/CORDIC",
    Some("Fixed(m, n) allowed; hardware f32/f64 forbidden"),
);
const C_CRYPTOSAFE: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::CryptosafeCt,
    "@cryptosafe",
    &CLIF_FAST,
    &MLIR_CT,
    "select_spectre_guard + DOIT/DIT/Zkt + post-link machine-code audit",
    Some("No secret branch, secret lookup, or hardware FPU"),
);
const C_PERCEUS: ConstructLoweringEntry = mk_entry!(
    ZirConstruct::PerceusRcTrmcReuse,
    "PerceusRC/TRMC/Reuse",
    &CLIF_DEFAULT,
    &MLIR_CPU_PIPELINE,
    "Exact static ownership eliminates GC pauses and enables in-place reuse",
    Some("No secret-dependent drop/reuse timing differences"),
);

/// Exhaustive wildcard-free `O(1)` dual-path lowering entry for `construct`.
#[inline]
#[must_use]
pub const fn construct_lowering(construct: ZirConstruct) -> ConstructLoweringEntry {
    match construct {
        ZirConstruct::Fam => C_FAM,
        ZirConstruct::Reindex => C_REINDEX,
        ZirConstruct::Fold => C_FOLD,
        ZirConstruct::Gen => C_GEN,
        ZirConstruct::ParBool => C_PARBOOL,
        ZirConstruct::ParFork => C_PARFORK,
        ZirConstruct::DagSchedule => C_DAG,
        ZirConstruct::ZirLayoutAffine => C_AFFINE,
        ZirConstruct::ZirLayoutSwizzled => C_SWIZZLE,
        ZirConstruct::FixedQuantBilinear => C_FIXED,
        ZirConstruct::CryptosafeCt => C_CRYPTOSAFE,
        ZirConstruct::PerceusRcTrmcReuse => C_PERCEUS,
    }
}
