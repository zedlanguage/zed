//! Static catalog entries (`0..19`) covering `Canonicalize`, `Simplify`, and
//! `InlineAndSpecialize` phases (`R7-00/survey-llvm-gcc`).

#![forbid(unsafe_code)]

use super::types::{
    ClassicalPassEntry, ClassicalPassId, CompilerOrigin, MiddleEndPhase, PassComplexity,
    ZedDisposition,
};

const REQ_NONE: &[ClassicalPassId] = &[];
const REQ_MEM2REG: &[ClassicalPassId] = &[ClassicalPassId::Mem2RegSroa];
const REQ_CFG: &[ClassicalPassId] = &[ClassicalPassId::CfgSimplify];
const REQ_MEM2REG_CFG: &[ClassicalPassId] =
    &[ClassicalPassId::Mem2RegSroa, ClassicalPassId::CfgSimplify];
const REQ_SCCP: &[ClassicalPassId] = &[ClassicalPassId::SccpIpsccp];
const REQ_CVP: &[ClassicalPassId] = &[ClassicalPassId::CorrelatedValuePropVrp];
const REQ_FN_ATTRS: &[ClassicalPassId] = &[ClassicalPassId::FunctionAttrs];

const CONF_NONE: &[ClassicalPassId] = &[];
const CONF_FAST_MATH: &[ClassicalPassId] = &[ClassicalPassId::FastMathReassoc];
const CONF_IF_CVT: &[ClassicalPassId] = &[ClassicalPassId::IfConversion];

pub(super) const E_MEM2REG_SROA: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::Mem2RegSroa,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Canonicalize,
    llvm_name: "mem2reg/sroa",
    gcc_name: "tree-into-ssa/esra",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "RVSDG ZIR is immutable SSA by construction with unboxed value records",
    requires_phases: REQ_NONE,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_CFG_SIMPLIFY: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::CfgSimplify,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Canonicalize,
    llvm_name: "simplifycfg",
    gcc_name: "cfgcleanup",
    classical_cost: PassComplexity::ON,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "Structured Gamma/Theta RVSDG regions eliminate unstructured CFGs and phis",
    requires_phases: REQ_NONE,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_LOOP_SIMPLIFY_LCSSA: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::LoopSimplifyLcssa,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Canonicalize,
    llvm_name: "loop-simplify/lcssa",
    gcc_name: "loopinit/loopclosed",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "Theta regions encode single-entry/single-exit loop ports structurally",
    requires_phases: REQ_CFG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_INST_COMBINE_MATCH_PD: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::InstCombineMatchPd,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Canonicalize,
    llvm_name: "instcombine",
    gcc_name: "match.pd/forwprop",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::HandledByEGraph,
    zed_static_proof: "Tier-1 O(V+E) canonicalizer + Tier-2 bounded e-graph with SecretSafe guards",
    requires_phases: REQ_MEM2REG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_REASSOCIATE: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::Reassociate,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Canonicalize,
    llvm_name: "reassociate",
    gcc_name: "reassoc",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::HandledByEGraph,
    zed_static_proof: "O(m log m) flattened sorted AC multisets with strict IEEE float-taint barrier",
    requires_phases: REQ_MEM2REG,
    invalidates_or_conflicts: CONF_FAST_MATH,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_SCCP_IPSCCP: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::SccpIpsccp,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Simplify,
    llvm_name: "sccp/ipsccp",
    gcc_name: "ccp/ipa-cp",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "EdgeFact constant lattice + R6-00b quiescent polyvariant specialization",
    requires_phases: REQ_MEM2REG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_GVN_PRE: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::GvnPre,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Simplify,
    llvm_name: "gvn/newgvn",
    gcc_name: "fre/pre",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::HandledByEGraph,
    zed_static_proof: "E-graph congruence closure hashconsing + DAG-aware shared extraction",
    requires_phases: REQ_MEM2REG_CFG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_DCE_ADCE: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::DceAdce,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Simplify,
    llvm_name: "adce/bdce",
    gcc_name: "dce/cddce",
    classical_cost: PassComplexity::ON,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "RVSDG Law 11 demand-honest dead pruning over pure data/state edges",
    requires_phases: REQ_MEM2REG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_JUMP_THREADING: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::JumpThreading,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Simplify,
    llvm_name: "jump-threading",
    gcc_name: "thread/vrp-thread",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "R6-00b path-sensitive dead-branch exclusion + Gamma demand cones",
    requires_phases: REQ_CFG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: false,
};

pub(super) const E_CORRELATED_VALUE_PROP_VRP: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::CorrelatedValuePropVrp,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Simplify,
    llvm_name: "correlated-value-propagation",
    gcc_name: "evrp/vrp",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "Carried EdgeFact.domain intervals, congruences, and UTVPI relations",
    requires_phases: REQ_SCCP,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_BOUNDS_CHECK_ELIM: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::BoundsCheckElim,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Simplify,
    llvm_name: "constraint-elimination",
    gcc_name: "vrp-bounds",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "EdgeFact 0<=i<len + LinearCert Farkas witnesses + unsigned single-branch check",
    requires_phases: REQ_CVP,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_STRENGTH_REDUCTION_FAST_DIV: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::StrengthReductionFastDiv,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::Simplify,
    llvm_name: "loop-reduce/div-rem-pairs",
    gcc_name: "ivopts/strength-reduce",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::RetainedInZedOpt,
    zed_static_proof: "EdgeFact congruence shifts + hoisted positive FastDiv with is_affine guard",
    requires_phases: REQ_CVP,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_FUNCTION_ATTRS: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::FunctionAttrs,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::InlineAndSpecialize,
    llvm_name: "function-attrs",
    gcc_name: "ipa-pure-const/ipa-modref",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "Explicit Purity types and linear State tokens separate pure code from ports",
    requires_phases: REQ_SCCP,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_INLINER: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::Inliner,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::InlineAndSpecialize,
    llvm_name: "inline",
    gcc_name: "ipa-inline",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ONLogN,
    disposition: ZedDisposition::RetainedInZedOpt,
    zed_static_proof: "Cost-guided RVSDG inlining + R7-01 mix specialization with zero-duplication",
    requires_phases: REQ_FN_ATTRS,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_ARG_PROMOTION: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::ArgPromotion,
    origin: CompilerOrigin::Llvm,
    phase: MiddleEndPhase::InlineAndSpecialize,
    llvm_name: "argpromotion",
    gcc_name: "",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "Immutable value-passing ABI + Perceus borrow inference remove pointer args",
    requires_phases: REQ_FN_ATTRS,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_GCC_IPA_SRA: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::GccIpaSra,
    origin: CompilerOrigin::Gcc,
    phase: MiddleEndPhase::InlineAndSpecialize,
    llvm_name: "",
    gcc_name: "ipa-sra",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::EliminatedByConstruction,
    zed_static_proof: "Unboxed RVSDG record values + Perceus borrows eliminate aggregate pointer SRA",
    requires_phases: REQ_FN_ATTRS,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: true,
    cryptosafe_safe: true,
};

pub(super) const E_TAIL_CALL_ELIM_CONTIFY: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::TailCallElimContify,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::InlineAndSpecialize,
    llvm_name: "tailcallelim",
    gcc_name: "tailc/sibcall",
    classical_cost: PassComplexity::ON,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::RetainedInZedOpt,
    zed_static_proof: "Value-Hole TRMC + zero-frame return_call lowering on pure recursive regions",
    requires_phases: REQ_CFG,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_DEVIRTUALIZE_DEFUNC: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::DevirtualizeDefunc,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::InlineAndSpecialize,
    llvm_name: "wholeprogramdevirt",
    gcc_name: "ipa-devirt",
    classical_cost: PassComplexity::ON2,
    zed_cost: PassComplexity::ON,
    disposition: ZedDisposition::RetainedInZedOpt,
    zed_static_proof: "Finite closure-family defunctionalization into direct Gamma tag dispatch",
    requires_phases: REQ_FN_ATTRS,
    invalidates_or_conflicts: CONF_NONE,
    debug_safe: false,
    cryptosafe_safe: true,
};

pub(super) const E_SPECULATIVE_EXECUTION: ClassicalPassEntry = ClassicalPassEntry {
    id: ClassicalPassId::SpeculativeExecution,
    origin: CompilerOrigin::Shared,
    phase: MiddleEndPhase::InlineAndSpecialize,
    llvm_name: "speculative-execution",
    gcc_name: "cprop-spec",
    classical_cost: PassComplexity::ONLogN,
    zed_cost: PassComplexity::O1,
    disposition: ZedDisposition::SimplifiedToLinearProof,
    zed_static_proof: "Static absence of #divByZero/#outOfBounds failure atoms certifies trap-free hoist",
    requires_phases: REQ_FN_ATTRS,
    invalidates_or_conflicts: CONF_IF_CVT,
    debug_safe: false,
    cryptosafe_safe: false,
};
