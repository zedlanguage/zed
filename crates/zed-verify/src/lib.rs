#![forbid(unsafe_code)]

//! Independent certificate checker and proof-grade obligation verifier.
//!
//! Depends only on `zed-ds`, `zed-hash`, `zed-intern`, `zed-num`, `zed-span`,
//! and `zed-zir`—never on `zed-opt`, `zed-domains`, `zed-check`, `zed-stage`,
//! `zed-codegen`, or `zed-driver`—so a bug in the optimizer, type checker, or
//! domain solvers cannot silently mask itself inside the verification check.

pub mod bilinear;
pub mod carrier_codec_cert;
mod carrier_codec_cert_check;
mod carrier_codec_cert_index;
mod cert;
mod cert_codec;
mod cert_decode;
mod cert_error;
mod cert_replay;
mod cert_validate;
mod codec;
mod compact_side_tables;
pub mod contify_scc_check;
mod contify_scc_preserve;
pub mod cost_cert;
pub mod discharge;
mod domain_fact;
mod domain_fact_problems;
pub mod egraph_verify;
mod farkas;
pub mod fptaylor;
mod fuse_check;
pub mod hoist_check;
mod hoist_check_replay;
pub mod inline_check;
pub mod inline_check_codec;
mod inline_check_replay;
pub mod interproc_sroa_check;
mod interproc_sroa_replay;
mod law_replay;
mod linear;
pub mod map_fuse_check;
pub mod memory_plan_arena_check;
mod memory_plan_arena_graph;
pub mod memory_plan_check;
pub mod par_fork_verify;
pub mod proof_kernel;
pub mod proof_replay;
pub mod rc_spec_check;
mod rc_spec_iso;
pub mod rec_fuse_check;
pub mod reuse_check;
pub mod sm_fuse_check;
pub mod sroa_check;
pub mod sroa_check_codec;
mod sroa_check_replay;
pub mod stream_fuse_check;
pub mod tactics;
pub mod termination;
mod termination_check;
mod termination_codec;
mod termination_decode;
mod termination_error;
mod termination_lex;
mod termination_linear;
mod termination_zir_arith;
mod termination_zir_bounds;
mod termination_zir_ctx;
mod termination_zir_edges;
mod termination_zir_euler;
mod termination_zir_ineq;
mod termination_zir_theta;
mod termination_zir_theta_check;
mod termination_zir_walk;
pub mod trace_order;
mod trace_order_codec;
mod trace_order_disjoint;
mod trace_order_error;
mod trace_order_scc;
mod trace_order_stream;
mod trace_order_stream_peel;
mod trace_order_tier3;
mod trace_order_verify;

pub use bilinear::{
    BILINEAR_CERT_HASH_TAG, BilinearCert, BilinearError, BilinearReport, DEFAULT_MAX_PRODUCT_TERMS,
    FactorEntry, FactorRole, KIND_BILINEAR_CERT, RingScope, TensorEntry, bilinear_cert_digest,
    decode_bilinear_cert, encode_bilinear_cert, verify_bilinear_cert,
    verify_bilinear_cert_with_limit,
};
pub use carrier_codec_cert::{
    CARRIER_CODEC_CERT_TAG, CarrierCodecCertError, CarrierCodecFuseCert, CarrierCodecFuseClaims,
    CarrierCodecStageClaim, CarrierKind, ProofArtifact, StageRateKind, build_carrier_codec_cert,
    compute_carrier_codec_cert_digest, verify_carrier_codec_cert,
};
pub use cert::{
    AlgebraLawId, BuilderKind, CERT_FORMAT_VERSION, DomainFactKind, FusionCert, LinearWitness,
    RewriteRule, RewriteStep, StepJustification, VerifyCert,
};
pub use cert_codec::{
    CERT_MAGIC, KIND_LINEAR_WITNESS, KIND_VERIFY_CERT, decode_linear_witness, decode_verify_cert,
    encode_linear_witness, encode_verify_cert, linear_witness_digest, verify_cert_digest,
};
pub use cert_error::CertError;
pub use cert_replay::{
    CombinedAuditReport, CombinedReplayContext, CombinedReplayError, verify_combined_cert,
    verify_combined_trace,
};
pub use cert_validate::{replay_linear_witnesses, validate_verify_cert, verify_linear_witness};
pub use contify_scc_check::{
    CONTIFY_SCC_CERT_HASH_TAG, ContifySccAuditReport, ContifySccCert, ContifySccCheckError,
    ContifySccGroupCert, ContifySccKind, compute_contify_scc_cert_digest, verify_contify_scc_cert,
};
pub use cost_cert::{
    COST_CERT_HASH_TAG, CostBoundsSummary, CostCert, CostCertError, CostClaim, CostClaimKind,
    CostExpr, CostMonomial, CostTerm, CostVerifyReport, ExpFactor, KIND_COST_CERT, MAX_COST_TERMS,
    MAX_EXP_BASE_BITS, MAX_EXP_POWER, MAX_LOG_EXP, MAX_MONO_FACTORS, MAX_POLY_EXP,
    MAX_REASON_BYTES, MemoryContract, SizeVar, check_claim_dominates_zero_alloc,
    cost_at_most_dominates, cost_big_o_dominates, cost_cert_digest, cost_little_o_dominates,
    decode_cost_cert, encode_cost_cert, monomial_big_o_dominates, monomial_little_o_dominates,
    verify_cost_cert, verify_cost_cert_with_subject,
};
pub use discharge::{
    BinderDomain, BuildPolicy, BuildTier, CounterexampleWitness, DecisionClause, DecisionListClaim,
    DecisionListSpec, DischargeConfig, DischargeRequest, DischargeVerdict, InductionHint,
    OBLIGATION_HASH_TAG, ObligationBinder, ObligationCategory, ObligationGrade, OperatorSyms,
    RefusalClass, RewriteLawSpec, RungId, StirlingCongruenceResult, StructuralRefusal, TierAction,
    WaiverKind, WaiverRecord, build_witness_artifact, compute_obligation_digest,
    decide_stirling_congruence, discharge_obligation, evaluate_tier_policy,
    shrink_collection_halving, shrink_int_halving, stirling_second_kind,
};
pub use domain_fact::{proved_nonzero_int_value, proved_positive_int_value, sound_int_bounds};
pub use farkas::{FarkasConclusion, FarkasError, check_farkas_structure, verify_farkas};
pub use fptaylor::{
    ErrorBudget, FPTAYLOR_CERT_HASH_TAG, FixedFormat, FixedNodeSpec, FixedSynthesisPlan,
    FixedVerifyReport, FpFormat, FpNode, FpOp, FpTaylorCert, FpTaylorDag, FpTaylorError,
    FpTaylorReport, IntContainer, KIND_FPTAYLOR_CERT, RatInterval, WitnessPoint, certify_fptaylor,
    dag_digest, decode_fptaylor_cert, encode_fptaylor_cert, fixed_container_bits, fixed_range,
    fptaylor_cert_digest, rat_inv_pow2, rat_pow2, required_int_bits, synthesize_fixed_plan,
    verify_fixed_dag, verify_fptaylor_cert, verify_fptaylor_dag,
};
pub use fuse_check::{
    FuseCheckContext, FuseCheckError, FusionAuditReport, find_multi_use_unique_values,
    verify_fusion_cert, verify_fusion_step, verify_fusion_trace,
};
pub use hoist_check::{
    HOIST_CERT_HASH_TAG, HoistAuditReport, HoistCert, HoistCheckError, HoistStepCert,
    HoistStepKind, compute_hoist_cert_digest, verify_hoist_cert,
};
pub use inline_check::{
    INLINE_CERT_HASH_TAG, InlineAuditReport, InlineCert, InlineCheckError, InlineSiteCert,
    MAX_INLINE_GROWTH_DEN, MAX_INLINE_GROWTH_NUM, build_inline_cert, compute_inline_cert_digest,
    verify_inline_cert,
};
pub use inline_check_codec::{KIND_INLINE_CERT, decode_inline_cert, encode_inline_cert};
pub use interproc_sroa_check::{
    INTERPROC_SROA_CERT_HASH_TAG, InterprocSroaAuditReport, InterprocSroaCert,
    InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind, MAX_INTERPROC_SROA_FIELDS,
    MAX_INTERPROC_SROA_MAP_KEYS, SroaAggShape, SroaMapKey, build_interproc_sroa_cert,
    compute_interproc_sroa_cert_digest, extract_const_scalar_key, extract_shape_from_make,
    verify_interproc_sroa_cert, verify_interproc_sroa_cert_with_mode,
};
pub use law_replay::{
    DEFAULT_MAX_UNFOLD_NODES, LawReplayContext, LawReplayError, PortCommutePolicy, replay_law_cert,
    replay_law_step, replay_law_trace,
};
pub use linear::{
    Combine, FarkasCert, FarkasStep, LinearCert, LinearIneq, LinearProblem, LinearTerm, RowDefect,
    VarDomain,
};
pub use map_fuse_check::{
    KeyInjectivityCert, MAP_FUSE_CERT_HASH_TAG, MapFuseAuditReport, MapFuseCert, MapFuseCertError,
    MapFuseLaw, build_map_fuse_cert, compute_map_fuse_cert_digest, verify_map_fuse_cert,
};
pub use memory_plan_arena_check::{RegionArenaAuditReport, verify_region_arena_placements};
pub use memory_plan_check::{
    MEMORY_PLAN_CERT_HASH_TAG, MemoryPlanAuditReport, MemoryPlanCert, MemoryPlanCertError,
    build_memory_plan_cert, compute_memory_plan_cert_digest, verify_memory_plan_cert,
};
pub use par_fork_verify::{
    ParForkVerifyError, ParForkVerifyPolicy, ParForkVerifyReport, verify_par_fork_module,
    verify_par_fork_module_with_policy,
};
pub use proof_kernel::{
    BinOp, CaseArm, CaseDomain, ChainKind, EvalBinding, EvalDomain, KIND_PROOF_TERM, LawContext,
    LawId, MAX_CASE_ARMS, MAX_EVAL_POINTS, PROOF_TERM_HASH_TAG, PathStep, ProofError, ProofExpr,
    ProofKernel, ProofPath, ProofTerm, ProofVal, ReflectProc, RegisteredLaw, RewriteDir,
    THEOREM_HASH_TAG, Theorem, UnOp, decode_proof_term, encode_proof_term, expr_digest,
    proof_term_digest,
};
pub use proof_replay::{
    CombinedOptReplayInput, KIND_PROOF_ARTIFACT, MAX_KEY_DIGESTS, MAX_PIN_PACKAGE_BYTES,
    MAX_PROOF_SUBJECTS, MAX_PROOF_WITNESSES, MAX_WITNESS_PAYLOAD_BYTES, PROOF_ARTIFACT_HASH_TAG,
    PROOF_ARTIFACT_TEXT_HEADER, PROOF_CACHE_KEY_HASH_TAG, PROOF_KERNEL_VERSION, ProofArtifactCache,
    ProofCacheKey, ProofKernelReplayInput, ProofPinLine, ProofSubjectBinding, ReplayContext,
    ReplayError, ReplayReport, TerminationReplayInput, TraceOrderReplayInput,
    VerifiedSubjectSummary, WITNESS_BLOCK_HASH_TAG, WitnessBlock, WitnessKind, ZedProofArtifact,
    decode_proof_artifact, decode_proof_artifact_text, encode_proof_artifact,
    encode_proof_artifact_text, format_proof_pin, parse_proof_pin, proof_artifact_digest,
    verify_proof_artifact_replay_only, verify_proof_pin, witness_block_digest,
};
pub use rc_spec_check::{
    RC_SPEC_CERT_HASH_TAG, RcSpecAuditReport, RcSpecCert, RcSpecCertError, RcSpecCloneEntry,
    build_rc_spec_cert, compute_rc_spec_cert_digest, verify_rc_spec_cert,
};
pub use rec_fuse_check::{
    ContainerFuseSubKind, KIND_REC_FUSE_CERT, REC_FUSE_CERT_HASH_TAG, RecFuseAuditReport,
    RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, decode_rec_fuse_cert, encode_rec_fuse_cert, verify_rec_fuse_cert,
    verify_rec_fuse_step,
};
pub use reuse_check::{
    REUSE_OPT_CERT_HASH_TAG, ReuseAuditReport, ReuseCheckError, ReuseOptCert,
    compute_reuse_opt_cert_digest, verify_reuse_opt_cert,
};
pub use sm_fuse_check::{
    SM_FUSE_CERT_HASH_TAG, SmFuseAuditReport, SmFuseCert, SmFuseCertError, SmFuseCertSpec,
    build_sm_fuse_cert, compute_sm_fuse_cert_digest, verify_sm_fuse_cert,
};
pub use sroa_check::{
    SROA_CERT_HASH_TAG, SroaAuditReport, SroaCert, SroaCheckError, SroaFoldedGet, SroaSiteCert,
    SroaSiteKind, SroaSlotMap, build_sroa_cert, compute_sroa_cert_digest, verify_sroa_cert,
};
pub use sroa_check_codec::{KIND_SROA_CERT, decode_sroa_cert, encode_sroa_cert};
pub use stream_fuse_check::{
    KIND_STREAM_FUSE_CERT, MAX_FUSED_CHAIN_STEPS, MAX_STREAM_FUSE_STEPS, STREAM_FUSE_CERT_HASH_TAG,
    STREAM_FUSE_STEP_HASH_TAG, StreamFuseAuditReport, StreamFuseCert, StreamFuseCheckError,
    StreamFuseStep, StreamFuseStepKind, compute_stream_fuse_cert_digest,
    compute_stream_fuse_step_digest, decode_stream_fuse_cert, encode_stream_fuse_cert,
    verify_stream_fuse_cert,
};
pub use tactics::{
    BILINEAR_CATALOG_PACKAGE, BilinearCatalogError, BilinearCatalogKind, KernelOmegaOutcome,
    OmegaRefusal, OmegaVerdict, OmegaWorkBudget, all_bilinear_catalog_certs, bilinear_catalog_cert,
    build_bilinear_catalog_proof_artifact, de_groote_quat_8mul_cert, eval_bilinear_cert_exact,
    gauss_complex_3mul_cert, karatsuba_2limb_cert, prove_omega_contradiction,
    prove_presburger_linear, prove_presburger_with_kernel, strassen_winograd_2x2_cert,
    toom_cook_3way_cert, verify_bilinear_catalog, verify_integer_assignment,
};
pub use termination::{
    AffineMeasure, CombinatorSiteWitness, ExternalCalleeObligation, FixHeightWitness,
    KIND_TERMINATION_CERT, LexLevelSpec, LinearObligationWitness, LoopWitnessKind,
    MeasureCallWitness, NumericEdgeWitness, SlotNumericWitness, TERM_CERT_HASH_TAG, TermCallEdge,
    TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TerminationVerifyError, VerifiedTerminationReport,
    build_constant_halving_witness, build_constant_halving_witness_with_floor,
    build_linear_decrease_witness, build_measure_decrease_witness, build_measure_floor_witness,
    decode_termination_cert, encode_termination_cert, term_cert_digest, verify_termination_cert,
    verify_termination_cert_against_zir,
};
pub use termination_zir_ctx::{
    VerifiedCalleeContext, VerifiedCalleeInfo, ZirTerminationContext,
    verify_termination_certs_against_zir,
};
pub use trace_order::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, HyperplaneWitness, KIND_TRACE_ORDER_CERT,
    TRACE_ORDER_CERT_HASH_TAG, TraceOrderCert, TraceOrderError, TraceOrderReport, WaveDelayWitness,
    check_version_rank_order, compute_trace_order_cert_digest, decode_trace_order_cert,
    encode_trace_order_cert, verify_trace_order_cert,
};

use thiserror::Error;
use zed_hash::ContentAddress;
use zed_zir::ZirGraph;

/// Strength of evidence backing a compiler obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Grade {
    /// Unproved user waiver (`@assume`).
    Assumed,
    /// Checked on finite test/model instances.
    Checked,
    /// Mechanically proved and rechecked.
    Proved,
    /// Primitive kernel axiom.
    Axiom,
}

/// Errors reported by the independent certificate verifier.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum VerifyError {
    /// Either the input or output ZIR graph failed structural validation.
    #[error("invalid ZIR graph: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Initial certificate hash does not match the input graph.
    #[error("certificate initial hash mismatch")]
    InitialHashMismatch,
    /// Final certificate hash does not match the output graph.
    #[error("certificate final hash mismatch")]
    FinalHashMismatch,
    /// Step `index` breaks the contiguous hash chain.
    #[error("broken certificate hash chain at step {index}")]
    BrokenChain {
        /// Zero-based index of the disconnected step.
        index: usize,
    },
}

/// Independently validates that `before` and `after` are structurally valid ZIR
/// graphs connected by a contiguous certificate hash chain `steps: &[(from, to)]`.
pub fn verify_hash_chain(
    before: &ZirGraph,
    after: &ZirGraph,
    steps: &[(ContentAddress, ContentAddress)],
) -> Result<Grade, VerifyError> {
    before.validate()?;
    after.validate()?;
    let start_addr = before.content_address();
    let end_addr = after.content_address();

    if steps.is_empty() {
        return if start_addr == end_addr {
            Ok(Grade::Proved)
        } else {
            Err(VerifyError::FinalHashMismatch)
        };
    }

    let mut cursor = start_addr;
    for (index, &(step_from, step_to)) in steps.iter().enumerate() {
        if step_from != cursor {
            return if index == 0 {
                Err(VerifyError::InitialHashMismatch)
            } else {
                Err(VerifyError::BrokenChain { index })
            };
        }
        cursor = step_to;
    }

    if cursor != end_addr {
        return Err(VerifyError::FinalHashMismatch);
    }
    Ok(Grade::Proved)
}

#[cfg(test)]
mod tests {
    use zed_zir::{NodeId, ZirNode, ZirOp, ZirRegion};

    use super::*;

    #[test]
    fn accepts_valid_chain_and_rejects_tampering() {
        let g1 = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::ConstI64(1),
                    inputs: vec![],
                }],
                result: Some(NodeId(0)),
            }],
        };
        let g2 = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::ConstI64(2),
                    inputs: vec![],
                }],
                result: Some(NodeId(0)),
            }],
        };
        let a1 = g1.content_address();
        let a2 = g2.content_address();

        assert_eq!(verify_hash_chain(&g1, &g1, &[]), Ok(Grade::Proved));
        assert_eq!(verify_hash_chain(&g1, &g2, &[(a1, a2)]), Ok(Grade::Proved));
        assert_eq!(
            verify_hash_chain(&g1, &g2, &[]),
            Err(VerifyError::FinalHashMismatch)
        );
        assert_eq!(
            verify_hash_chain(&g1, &g2, &[(a2, a2)]),
            Err(VerifyError::InitialHashMismatch)
        );
        assert_eq!(
            verify_hash_chain(&g1, &g2, &[(a1, a1), (a2, a2)]),
            Err(VerifyError::BrokenChain { index: 1 })
        );
        assert_eq!(
            verify_hash_chain(&g1, &g2, &[(a1, a1)]),
            Err(VerifyError::FinalHashMismatch)
        );
    }
}
