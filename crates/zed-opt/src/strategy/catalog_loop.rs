//! Static catalog entries (`19..38`) covering `LoopAndRegion`, `Vectorize`,
//! `MemoryAndAlias`, and `CodegenPrep` phases (`R7-00/survey-llvm-gcc`).

#![forbid(unsafe_code)]

use super::types::{
    ClassicalPassEntry, ClassicalPassId, CompilerOrigin, MiddleEndPhase, PassComplexity,
    ZedDisposition,
};

const REQ_NONE: &[ClassicalPassId] = &[];
const REQ_MEM2REG: &[ClassicalPassId] = &[ClassicalPassId::Mem2RegSroa];
const REQ_INSTCOMBINE: &[ClassicalPassId] = &[ClassicalPassId::InstCombineMatchPd];
const REQ_LOOP_SIMP: &[ClassicalPassId] = &[ClassicalPassId::LoopSimplifyLcssa];
const REQ_LOOP_FN: &[ClassicalPassId] = &[
    ClassicalPassId::LoopSimplifyLcssa,
    ClassicalPassId::FunctionAttrs,
];
const REQ_INDVARS: &[ClassicalPassId] = &[ClassicalPassId::IndVarSimplifyScev];
const REQ_AA: &[ClassicalPassId] = &[ClassicalPassId::AliasAnalysisAndersenSteensgaard];
const REQ_ISEL: &[ClassicalPassId] = &[ClassicalPassId::InstructionSelect];

const CONF_NONE: &[ClassicalPassId] = &[];
const CONF_REASSOC: &[ClassicalPassId] = &[ClassicalPassId::Reassociate];
const CONF_LOOP_VEC: &[ClassicalPassId] = &[ClassicalPassId::LoopVectorize];
const CONF_LOOP_UNROLL: &[ClassicalPassId] = &[ClassicalPassId::LoopUnroll];
const CONF_SPEC_EXEC: &[ClassicalPassId] = &[ClassicalPassId::SpeculativeExecution];

pub(super) const E_LICM: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::Licm,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "licm",
    gcc_name: "lim",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "Pure Theta dataflow edges + failure-atom typing certify exact invariant hoisting",
    requires_phases: REQ_LOOP_FN,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_IND_VAR_SIMPLIFY_SCEV: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::IndVarSimplifyScev,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "indvars/scalar-evolution",
    gcc_name: "ivcanon/scev",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "Declarative Fam/Gen index bounds + carried EdgeFact interval/UTVPI summaries",
    requires_phases: REQ_LOOP_SIMP,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_LOOP_UNSWITCH: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::LoopUnswitch,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "simple-loop-unswitch",
    gcc_name: "unswitch",
    classical_cost: PassComplexity::ExponentialWorstCase,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::RetainedInZedOpt,
    zed_static_proof: "Three-region tile_middle_unswitch_boundaries yields branchless interior loops",
    requires_phases: REQ_LOOP_SIMP,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: false,
};

pub(super) const E_LOOP_FUSION_DEFOREST: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::LoopFusionDeforest,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "loop-fusion",
    gcc_name: "ldist",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByWeldFusion,
    zed_static_proof: "Weld Appender/Merger/DictMerger/VecMerger fusion + zero-materialization deforestation",
    requires_phases: REQ_LOOP_SIMP,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_LOOP_IDIOM_RECOGNIZE: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::LoopIdiomRecognize,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "loop-idiom",
    gcc_name: "ldist-pattern",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::RetainedInZedOpt,
    zed_static_proof: "Closed dispatch table for Fold, ScanFSM, NTT+CRT convolution, and Newton fixpoints",
    requires_phases: REQ_INDVARS,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: false,
};

pub(super) const E_LOOP_UNROLL: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::LoopUnroll,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "loop-unroll",
    gcc_name: "cunroll/unroll",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "Checked-in reproducible autotune manifests select register-tiling unroll factors",
    requires_phases: REQ_INDVARS,
    invalidates_or_conflicts: CONF_LOOP_VEC,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_POLYHEDRAL_POLLY_GRAPHITE: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::PolyhedralPollyGraphite,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "polly",
    gcc_name: "graphite",
    classical_cost: PassComplexity::ExponentialWorstCase,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "Declarative Fam/Reindex + DdgEdgeRank wavefronts + bijective ZirLayout swizzles",
    requires_phases: REQ_INDVARS,
    invalidates_or_conflicts: CONF_LOOP_UNROLL,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_FAST_MATH_REASSOC: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::FastMathReassoc,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::LoopAndRegion,
    llvm_name: "fast-math",
    gcc_name: "funsafe-math-optimizations",
    classical_cost: PassComplexity::ON,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::RejectedForSoundness,
    zed_static_proof: "Strict IEEE 754 default forbids silent FP drift without explicit @approx + FPTaylor",
    requires_phases: REQ_NONE,
    invalidates_or_conflicts: CONF_REASSOC,
    debug_safe: false,
    cryptosafe_safe: false,
};

pub(super) const E_LOOP_VECTORIZE: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::LoopVectorize,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Vectorize,
    llvm_name: "loop-vectorize",
    gcc_name: "vect",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "Alias-free Fam/Fold data parallelism + EVL masked tails guarded by cert.is_affine",
    requires_phases: REQ_INDVARS,
    invalidates_or_conflicts: CONF_LOOP_UNROLL,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_SLP_VECTORIZER: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::SlpVectorizer,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Vectorize,
    llvm_name: "slp-vectorizer",
    gcc_name: "slp-vect",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "Structured tensor/tuple lanes + certified bijective AoS-to-SoA ZirLayout remaps",
    requires_phases: REQ_INSTCOMBINE,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_ALIAS_ANALYSIS: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::AliasAnalysisAndersenSteensgaard,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::MemoryAndAlias,
    llvm_name: "cfl-anders-aa/tbaa",
    gcc_name: "ipa-pta/tbaa",
    classical_cost: PassComplexity::ON3,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "Immutable heap + O(V+E) Perceus AliasClass::Unique + explicit State edges",
    requires_phases: REQ_MEM2REG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_DEAD_STORE_ELIM: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::DeadStoreElim,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::MemoryAndAlias,
    llvm_name: "dse",
    gcc_name: "dse",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "Pure immutable SSA values + Perceus exact in-place TryReuse eliminate dead stores",
    requires_phases: REQ_AA,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_MEMCPY_OPT: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::MemCpyOpt,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::MemoryAndAlias,
    llvm_name: "memcpyopt",
    gcc_name: "memcpy-fold",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByWeldFusion,
    zed_static_proof: "Zero-materialization deforestation + Perceus TryReuse + TRMC value holes",
    requires_phases: REQ_AA,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_ESCAPE_ANALYSIS_STACK_ALLOC: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::EscapeAnalysisStackAlloc,
    origin: CompilerOrigin::Llvm,
    phase: MiddleEndPhase::MemoryAndAlias,
    llvm_name: "heap-to-stack",
    gcc_name: "",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "O(V+E) Perceus RC + REFCOUNT_FRAME + FrameCallable stack-slot lowering",
    requires_phases: REQ_AA,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_INSTRUCTION_SELECT: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::InstructionSelect,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::CodegenPrep,
    llvm_name: "isel/globalisel",
    gcc_name: "expand",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "Cranelift ISLE, MLIR llvm dialect, or pure-Zed R9 declarative instruction selection",
    requires_phases: REQ_NONE,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_GCC_RTL_COMBINE: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::GccRtlCombine,
    origin: CompilerOrigin::Gcc,
    phase: MiddleEndPhase::CodegenPrep,
    llvm_name: "",
    gcc_name: "combine",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "ISLE pattern DAG selection + e-graph algebraic normalization supersede RTL combine",
    requires_phases: REQ_ISEL,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_IF_CONVERSION: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::IfConversion,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::CodegenPrep,
    llvm_name: "early-ifcvt",
    gcc_name: "ce1/ce2",
    classical_cost: PassComplexity::ON,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "Mandatory branchless CtSelect lowering inside @cryptosafe regions",
    requires_phases: REQ_NONE,
    invalidates_or_conflicts: CONF_SPEC_EXEC,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_REGISTER_ALLOC: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::RegisterAlloc,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::CodegenPrep,
    llvm_name: "regalloc-greedy",
    gcc_name: "ira/lra",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "Structured SSA live ranges enable O(n log n) regalloc2 or linear-scan allocation",
    requires_phases: REQ_ISEL,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_PEEPHOLE_MACHINE_SINK: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::PeepholeMachineSink,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::CodegenPrep,
    llvm_name: "peephole-opt/machine-sink",
    gcc_name: "peephole2",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::HandledByLowerOrCodegen,
    zed_static_proof: "Local machine peepholes + unsigned single-branch bounds check + FastDiv mul-hi",
    requires_phases: REQ_ISEL,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: false,
};
