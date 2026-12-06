//! Zero-allocation `O(1)` lookup queries, canonical LLVM `-O3` / GCC `-O3` /
//! Zed reduced/debug/cryptosafe reference pipelines, and canonical BLAKE3
//! survey digest (`R7-00/survey-llvm-gcc`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::catalog_core::{
    E_ARG_PROMOTION, E_BOUNDS_CHECK_ELIM, E_CFG_SIMPLIFY, E_CORRELATED_VALUE_PROP_VRP, E_DCE_ADCE,
    E_DEVIRTUALIZE_DEFUNC, E_FUNCTION_ATTRS, E_GCC_IPA_SRA, E_GVN_PRE, E_INLINER,
    E_INST_COMBINE_MATCH_PD, E_JUMP_THREADING, E_LOOP_SIMPLIFY_LCSSA, E_MEM2REG_SROA,
    E_REASSOCIATE, E_SCCP_IPSCCP, E_SPECULATIVE_EXECUTION, E_STRENGTH_REDUCTION_FAST_DIV,
    E_TAIL_CALL_ELIM_CONTIFY,
};
use super::catalog_loop::{
    E_ALIAS_ANALYSIS, E_DEAD_STORE_ELIM, E_ESCAPE_ANALYSIS_STACK_ALLOC, E_FAST_MATH_REASSOC,
    E_GCC_RTL_COMBINE, E_IF_CONVERSION, E_IND_VAR_SIMPLIFY_SCEV, E_INSTRUCTION_SELECT, E_LICM,
    E_LOOP_FUSION_DEFOREST, E_LOOP_IDIOM_RECOGNIZE, E_LOOP_UNROLL, E_LOOP_UNSWITCH,
    E_LOOP_VECTORIZE, E_MEMCPY_OPT, E_PEEPHOLE_MACHINE_SINK, E_POLYHEDRAL_POLLY_GRAPHITE,
    E_REGISTER_ALLOC, E_SLP_VECTORIZER,
};
use super::types::{ALL_CLASSICAL_PASSES, ClassicalPassEntry, ClassicalPassId, ZedDisposition};

/// Canonical BLAKE3 domain tag for [`survey_digest`].
pub const SURVEY_DIGEST_DOMAIN: &str = "zed.opt.llvm_gcc_survey.v1";

/// Exhaustive, wildcard-free, zero-allocation `O(1)` lookup returning the
/// static [`ClassicalPassEntry`] for `id`.
#[inline]
#[must_use]
pub const fn pass_entry(id: ClassicalPassId) -> &'static ClassicalPassEntry {
    match id {
        ClassicalPassId::Mem2RegSroa => &E_MEM2REG_SROA,
        ClassicalPassId::CfgSimplify => &E_CFG_SIMPLIFY,
        ClassicalPassId::LoopSimplifyLcssa => &E_LOOP_SIMPLIFY_LCSSA,
        ClassicalPassId::InstCombineMatchPd => &E_INST_COMBINE_MATCH_PD,
        ClassicalPassId::Reassociate => &E_REASSOCIATE,
        ClassicalPassId::SccpIpsccp => &E_SCCP_IPSCCP,
        ClassicalPassId::GvnPre => &E_GVN_PRE,
        ClassicalPassId::DceAdce => &E_DCE_ADCE,
        ClassicalPassId::JumpThreading => &E_JUMP_THREADING,
        ClassicalPassId::CorrelatedValuePropVrp => &E_CORRELATED_VALUE_PROP_VRP,
        ClassicalPassId::BoundsCheckElim => &E_BOUNDS_CHECK_ELIM,
        ClassicalPassId::StrengthReductionFastDiv => &E_STRENGTH_REDUCTION_FAST_DIV,
        ClassicalPassId::FunctionAttrs => &E_FUNCTION_ATTRS,
        ClassicalPassId::Inliner => &E_INLINER,
        ClassicalPassId::ArgPromotion => &E_ARG_PROMOTION,
        ClassicalPassId::GccIpaSra => &E_GCC_IPA_SRA,
        ClassicalPassId::TailCallElimContify => &E_TAIL_CALL_ELIM_CONTIFY,
        ClassicalPassId::DevirtualizeDefunc => &E_DEVIRTUALIZE_DEFUNC,
        ClassicalPassId::SpeculativeExecution => &E_SPECULATIVE_EXECUTION,
        ClassicalPassId::Licm => &E_LICM,
        ClassicalPassId::IndVarSimplifyScev => &E_IND_VAR_SIMPLIFY_SCEV,
        ClassicalPassId::LoopUnswitch => &E_LOOP_UNSWITCH,
        ClassicalPassId::LoopFusionDeforest => &E_LOOP_FUSION_DEFOREST,
        ClassicalPassId::LoopIdiomRecognize => &E_LOOP_IDIOM_RECOGNIZE,
        ClassicalPassId::LoopUnroll => &E_LOOP_UNROLL,
        ClassicalPassId::PolyhedralPollyGraphite => &E_POLYHEDRAL_POLLY_GRAPHITE,
        ClassicalPassId::FastMathReassoc => &E_FAST_MATH_REASSOC,
        ClassicalPassId::LoopVectorize => &E_LOOP_VECTORIZE,
        ClassicalPassId::SlpVectorizer => &E_SLP_VECTORIZER,
        ClassicalPassId::AliasAnalysisAndersenSteensgaard => &E_ALIAS_ANALYSIS,
        ClassicalPassId::DeadStoreElim => &E_DEAD_STORE_ELIM,
        ClassicalPassId::MemCpyOpt => &E_MEMCPY_OPT,
        ClassicalPassId::EscapeAnalysisStackAlloc => &E_ESCAPE_ANALYSIS_STACK_ALLOC,
        ClassicalPassId::InstructionSelect => &E_INSTRUCTION_SELECT,
        ClassicalPassId::GccRtlCombine => &E_GCC_RTL_COMBINE,
        ClassicalPassId::IfConversion => &E_IF_CONVERSION,
        ClassicalPassId::RegisterAlloc => &E_REGISTER_ALLOC,
        ClassicalPassId::PeepholeMachineSink => &E_PEEPHOLE_MACHINE_SINK,
    }
}

const ELIMINATED_BY_ZED: [ClassicalPassId; 9] = [
    ClassicalPassId::Mem2RegSroa,
    ClassicalPassId::CfgSimplify,
    ClassicalPassId::LoopSimplifyLcssa,
    ClassicalPassId::JumpThreading,
    ClassicalPassId::FunctionAttrs,
    ClassicalPassId::ArgPromotion,
    ClassicalPassId::GccIpaSra,
    ClassicalPassId::AliasAnalysisAndersenSteensgaard,
    ClassicalPassId::DeadStoreElim,
];

const SIMPLIFIED_BY_ZED: [ClassicalPassId; 9] = [
    ClassicalPassId::SccpIpsccp,
    ClassicalPassId::DceAdce,
    ClassicalPassId::CorrelatedValuePropVrp,
    ClassicalPassId::BoundsCheckElim,
    ClassicalPassId::SpeculativeExecution,
    ClassicalPassId::Licm,
    ClassicalPassId::IndVarSimplifyScev,
    ClassicalPassId::PolyhedralPollyGraphite,
    ClassicalPassId::EscapeAnalysisStackAlloc,
];

const REJECTED_FOR_SOUNDNESS: [ClassicalPassId; 1] = [ClassicalPassId::FastMathReassoc];

/// Zero-allocation `O(1)` slice of all classical passes completely eliminated
/// by construction on Zed's RVSDG ZIR.
#[inline]
#[must_use]
pub const fn passes_eliminated_by_zed() -> &'static [ClassicalPassId] {
    &ELIMINATED_BY_ZED
}

/// Zero-allocation `O(1)` slice of all classical passes simplified to linear
/// or `O(1)` proof queries on Zed's RVSDG ZIR.
#[inline]
#[must_use]
pub const fn passes_simplified_by_zed() -> &'static [ClassicalPassId] {
    &SIMPLIFIED_BY_ZED
}

/// Zero-allocation `O(1)` slice of classical passes rejected for soundness.
#[inline]
#[must_use]
pub const fn passes_rejected_for_soundness() -> &'static [ClassicalPassId] {
    &REJECTED_FOR_SOUNDNESS
}

/// Zero-allocation `O(1)` check returning `true` iff `id` is eliminated by construction.
#[inline]
#[must_use]
pub const fn is_eliminated_by_zed(id: ClassicalPassId) -> bool {
    matches!(
        pass_entry(id).disposition,
        ZedDisposition::EliminatedByConstruction
    )
}

const fn slice_contains_pass(slice: &[ClassicalPassId], target: ClassicalPassId) -> bool {
    let mut i = 0;
    while i < slice.len() {
        if slice[i].index() == target.index() {
            return true;
        }
        i += 1;
    }
    false
}

/// Zero-allocation `O(1)` pairwise phase-ordering check verifying that `prev`
/// may legally precede `next`:
/// 1. `pass_entry(prev).phase <= pass_entry(next).phase`,
/// 2. `prev` does not declare `next` as a prerequisite,
/// 3. neither pass declares the other in `invalidates_or_conflicts`.
#[inline]
#[must_use]
pub const fn phase_order_ok(prev: ClassicalPassId, next: ClassicalPassId) -> bool {
    let e_prev = pass_entry(prev);
    let e_next = pass_entry(next);
    if e_prev.phase.tag() > e_next.phase.tag() {
        return false;
    }
    if slice_contains_pass(e_prev.requires_phases, next) {
        return false;
    }
    if slice_contains_pass(e_prev.invalidates_or_conflicts, next)
        || slice_contains_pass(e_next.invalidates_or_conflicts, prev)
    {
        return false;
    }
    true
}

const LLVM_O3_PIPELINE: [ClassicalPassId; 31] = [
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
    ClassicalPassId::TailCallElimContify,
    ClassicalPassId::DevirtualizeDefunc,
    ClassicalPassId::Licm,
    ClassicalPassId::IndVarSimplifyScev,
    ClassicalPassId::LoopFusionDeforest,
    ClassicalPassId::LoopIdiomRecognize,
    ClassicalPassId::LoopVectorize,
    ClassicalPassId::SlpVectorizer,
    ClassicalPassId::AliasAnalysisAndersenSteensgaard,
    ClassicalPassId::DeadStoreElim,
    ClassicalPassId::MemCpyOpt,
    ClassicalPassId::EscapeAnalysisStackAlloc,
    ClassicalPassId::InstructionSelect,
    ClassicalPassId::IfConversion,
    ClassicalPassId::RegisterAlloc,
    ClassicalPassId::PeepholeMachineSink,
];

const GCC_O3_PIPELINE: [ClassicalPassId; 31] = [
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
    ClassicalPassId::GccIpaSra,
    ClassicalPassId::TailCallElimContify,
    ClassicalPassId::DevirtualizeDefunc,
    ClassicalPassId::Licm,
    ClassicalPassId::IndVarSimplifyScev,
    ClassicalPassId::LoopFusionDeforest,
    ClassicalPassId::LoopIdiomRecognize,
    ClassicalPassId::LoopVectorize,
    ClassicalPassId::SlpVectorizer,
    ClassicalPassId::AliasAnalysisAndersenSteensgaard,
    ClassicalPassId::DeadStoreElim,
    ClassicalPassId::MemCpyOpt,
    ClassicalPassId::InstructionSelect,
    ClassicalPassId::GccRtlCombine,
    ClassicalPassId::IfConversion,
    ClassicalPassId::RegisterAlloc,
    ClassicalPassId::PeepholeMachineSink,
];

const ZED_REDUCED_PIPELINE: [ClassicalPassId; 14] = [
    ClassicalPassId::InstCombineMatchPd,
    ClassicalPassId::SccpIpsccp,
    ClassicalPassId::DceAdce,
    ClassicalPassId::CorrelatedValuePropVrp,
    ClassicalPassId::BoundsCheckElim,
    ClassicalPassId::StrengthReductionFastDiv,
    ClassicalPassId::Inliner,
    ClassicalPassId::TailCallElimContify,
    ClassicalPassId::IndVarSimplifyScev,
    ClassicalPassId::LoopFusionDeforest,
    ClassicalPassId::LoopVectorize,
    ClassicalPassId::InstructionSelect,
    ClassicalPassId::IfConversion,
    ClassicalPassId::RegisterAlloc,
];

const ZED_DEBUG_PIPELINE: [ClassicalPassId; 7] = [
    ClassicalPassId::SccpIpsccp,
    ClassicalPassId::DceAdce,
    ClassicalPassId::CorrelatedValuePropVrp,
    ClassicalPassId::BoundsCheckElim,
    ClassicalPassId::InstructionSelect,
    ClassicalPassId::IfConversion,
    ClassicalPassId::RegisterAlloc,
];

/// Returns the canonical 31-pass LLVM `-O3` reference middle-end/codegen pipeline.
#[inline]
#[must_use]
pub const fn llvm_o3_reference_pipeline() -> &'static [ClassicalPassId] {
    &LLVM_O3_PIPELINE
}

/// Returns the canonical 31-pass GCC `-O3` reference middle-end/codegen pipeline.
#[inline]
#[must_use]
pub const fn gcc_o3_reference_pipeline() -> &'static [ClassicalPassId] {
    &GCC_O3_PIPELINE
}

/// Returns Zed's reduced 14-pass RVSDG ZIR pipeline (`0` eliminated passes,
/// `0` super-`O(n log n)` passes, `100%` `@cryptosafe`-admissible).
#[inline]
#[must_use]
pub const fn zed_reduced_pipeline() -> &'static [ClassicalPassId] {
    &ZED_REDUCED_PIPELINE
}

/// Returns Zed's `--debug` 7-pass location-preserving pipeline (`design/05-03 §8`).
#[inline]
#[must_use]
pub const fn zed_debug_pipeline() -> &'static [ClassicalPassId] {
    &ZED_DEBUG_PIPELINE
}

fn hash_pass_slice(h: &mut Hasher, passes: &[ClassicalPassId]) {
    h.write_u64(passes.len() as u64);
    for &p in passes {
        h.write_u8(p.index() as u8);
    }
}

/// Computes the deterministic canonical BLAKE3 digest over all 38 catalog
/// entries and all canonical LLVM, GCC, and Zed reference pipelines.
#[must_use]
pub fn survey_digest() -> [u8; 32] {
    let mut h = Hasher::with_domain(SURVEY_DIGEST_DOMAIN);
    h.write_u64(ALL_CLASSICAL_PASSES.len() as u64);
    for id in ALL_CLASSICAL_PASSES {
        let e = pass_entry(id);
        h.write_bytes(&[
            e.id.index() as u8,
            e.origin.tag(),
            e.phase.tag(),
            e.classical_cost.tag(),
            e.zed_cost.tag(),
            e.disposition.tag(),
            u8::from(e.debug_safe),
            u8::from(e.cryptosafe_safe),
        ]);
        h.write_str(e.llvm_name);
        h.write_str(e.gcc_name);
        h.write_str(e.zed_static_proof);
        hash_pass_slice(&mut h, e.requires_phases);
        hash_pass_slice(&mut h, e.invalidates_or_conflicts);
    }
    hash_pass_slice(&mut h, llvm_o3_reference_pipeline());
    hash_pass_slice(&mut h, gcc_o3_reference_pipeline());
    hash_pass_slice(&mut h, zed_reduced_pipeline());
    hash_pass_slice(&mut h, zed_debug_pipeline());
    *h.finish().as_bytes()
}
