//! Algebraic ZIR rewriter, constant-folding passes, and certificate emission.
//!
//! Every transformation records its `(before, after, rule)` step in a
//! [`RewriteCertificate`] that `zed-verify` revalidates independently.
//!
//! Canonical reductions live in [`fold_plan`] (plans, combiner classification,
//! policy selection, digests), [`fold_plan_exec`] (canonical-tree, compensated,
//! exact, and sequential reference executors), and [`fold_plan_zir`]
//! (`Theta` reduction-loop extraction).

#![forbid(unsafe_code)]

/// Reverse-mode AD optimizer, Griewank-Walther Revolve checkpointing planner,
/// and higher-order Hessian-vector product (`hvp`) composition (`R6-02b/rev-vjp`).
pub mod ad_opt;
/// Checked-in `BilinearCert`-verified exact-ring lowering and `@approx` + `FPTaylor` float Strassen (`R7-02b/approx-math`).
pub mod bilinear_lower;
/// Verified `i64` machine-word peephole / superoptimizer rewrite catalog backed by
/// kernel-checked `verify/lean/ZedVerify.lean` `BitVec 64` theorems (`Step 9C`).
pub mod bv_peephole;
/// Certified RVSDG formulation-convergence pass (`R4` Corpus `#27`).
/// Mutual tail-call SCC contification (`Wave O2-A`).
pub mod contify_scc;
mod contify_scc_analyze;
mod contify_scc_clone;
#[cfg(test)]
mod contify_scc_cov_tests;
mod contify_scc_lower;
mod contify_scc_lower_sm;
mod contify_scc_slots;
pub mod converge;
/// Inter-procedural producer-consumer collection deforestation and stream consumer hoisting (`Wave O24`).
pub mod cross_fn_fuse;
/// Flat-arena e-graph congruence closure core with sorted AC multisets, framed BLAKE3 hashing, and `@cryptosafe` guards (`R7-02a/egraph-core`).
pub mod egraph;
/// Canonical fold plans, combiner classification, policy selection, and digests.
pub mod fold_plan;
mod fold_plan_exact;
/// Iterative canonical-tree, compensated, exact, and sequential fold executors.
pub mod fold_plan_exec;
mod fold_plan_f32;
/// Active [`FoldPlan`] validation and `Theta`-to-[`zed_zir::PrimOp::ParFold`] middle-end lowering (`R3-04`).
pub mod fold_plan_lower;
/// Extraction of fold plans from `Theta` reduction loops in ZIR modules.
pub mod fold_plan_zir;
mod fold_plan_zir_map;
/// Weld builder loop and map-filter-fold fusion engine with `FusionCert` emission.
pub mod fuse;
/// `Gamma` branch-predicate `EdgeFact` domain refinement (`Wave O8`).
pub mod gamma_refine;
/// Soft-reactive trap-safe RVSDG hoisting pass lifting `InitOnce` and `LoopInvariant` subgraphs (`R9-01c/reactive-engine`).
pub mod hoist;
/// Deterministic `O(V + E)` small pure non-recursive leaf-function inlining (`Wave O17`).
pub mod inline_leaf;
/// Deterministic `O(V + E)` small pure non-recursive helper inlining and tuple/record projection folding (`Wave O12`).
pub mod inline_small;
mod inline_small_clone;
mod inline_small_else;
#[cfg(test)]
mod inline_small_tests;
/// Forward `O(V + E)` integer-interval `EdgeFact` tightening (`Wave O21`).
pub mod int_interval_prop;
pub use inline_small::{
    DEFAULT_MAX_GAMMA_PER_CALLEE, DEFAULT_MAX_INLINE_NODES, InlineSmallConfig, InlineSmallStats,
    inline_small_helpers,
};
/// Tier-aware auto-vectorization and wrapper unroll/tiling planner over per-tier RVSDGs (`R9-04b`).
pub mod intrinsic_vec;
pub use intrinsic_vec::{
    TierVectorPlan, plan_multi_tier_vectorization, plan_tier_vectorization, simd_target_for_tier,
    tier_wrapper_tile_and_unroll,
};
/// 28-law algebraic RVSDG rewrite engine with `zed-verify` certificate emission.
pub mod laws;
/// General nested-loop invariant reduction hoisting, unit-stride modulo strength
/// reduction, and SIMD/parallel planning (`Wave O23`).
pub mod loop_nest_opt;
mod ml_view;
/// Newtonian semiring fixpoint acceleration and selective-superior best-first solvers (`R7-02a/cost-extract`).
pub mod newton_fix;
#[cfg(test)]
mod o15c_cov_topoff_tests;
/// Pass 2: leveled producer-consumer and multi-pass reduction fusion (online softmax, FlashAttention, matmul epilogues + normalization; `docs/TODO.md` §6.1).
pub mod online_reduce_fuse;
/// Static work-stealing fork planner, cheap-first `ParBool` filter, `SpeculativeSelect` admission, and bottom-up HEFT/LPT DAG coarsening (`R7-02b/par-fork-plan`).
pub mod par_fork_plan;
/// Strictly iterative `O(V + E)` `DdgEdgeRank`/`TraceOrderCert` antichain-guided multicore CPU & GPU placement solver (`R7-02b/place-solver`).
pub mod placement;
/// Proof-trivialized optimization catalog, safe niche unboxing classifier, and `DdgEdgeRank`/`TraceOrderCert` unlock analyzer (`R7-00/zed-trivial-proofs`).
pub mod proof_catalog;
/// Pass 1: fused dequantize-in-register blocked GEMV/GEMM lowering with `FPTaylor` error bounds (`docs/TODO.md` §6.1).
pub mod quant_gemm_fuse;
#[cfg(test)]
mod r3_cov_opt2_tests;
#[cfg(test)]
mod r3_cov_opt3_tests;
#[cfg(test)]
mod r3_cov_opt4_tests;
#[cfg(test)]
mod r3_cov_opt5_tests;
#[cfg(test)]
mod r3_cov_opt_tests;
/// Naive recursion -> bottom-up `d`-dimensional affine-wavefront DP, matrix
/// squaring, and rolling registers (`Wave O22A`).
pub mod rec_dp;
/// Recursive deforestation, Value-Hole TRMC stage fusion, and container stage fusion (`R4-02b`).
pub mod rec_fuse;
/// Whole-loop/recursive Perceus reuse, Value-Hole TRMC, and `REFCOUNT_FRAME` pass (`R4-02b`).
pub mod reuse;
/// Strictly iterative authority-constrained min-cut auto-RPC keypath cut solver (`R7-02b/place-solver`).
pub mod rpc_cut;
/// Strict-IEEE Horizontal Superword-Level Parallelism (SLP) tree matcher and planner (`Wave O4-A`).
pub mod slp_vec;
/// Executable LLVM & GCC middle-end/codegen pass survey catalog and fail-closed phase-ordering validator (`R7-00/survey-llvm-gcc`).
pub mod strategy;
/// `O(V + E)` DBSP push-pull stream fusion, shared indexed `Arrangement` CSE, and parity evaluator (`R5-02a/stream-fuse`).
pub mod stream_fuse;
/// Canonical symbolic expression algebra, graded-lex polynomial normalization, differentiation, and Boolean normal forms (`R6-02b/sym-expr`).
pub mod symbolic;
/// General pure `Theta` Loop-Invariant Code Motion (`Wave O8`).
pub(crate) mod theta_iv_eval;
pub mod theta_iv_refine;
#[cfg(test)]
mod theta_iv_tests;
pub mod theta_licm;
/// Multi-state `Theta` aggregate-state unpacking pass (`Wave O19`).
mod theta_unpack_rewrite;
pub mod theta_unpack_state;
#[cfg(test)]
mod theta_unpack_state_tests;
/// Loop & SLP auto-vectorization, EVL predicated tails, 3-region boundary-unswitched tiling, `FastDiv`, single-branch unsigned bounds, and affine register tiling (`R7-02b/simd-vec`).
pub mod vectorize;
/// Pass 3: `vmap`-style batch lifting and Revolve scan checkpointing with physical-unit checks (`docs/TODO.md` §6.1).
pub mod vmap_batch_lift;
#[cfg(test)]
mod wave_o15c_cov_tests;
#[cfg(test)]
mod wave_o8_tests;
mod wave_o8_util;

pub use ad_opt::{
    AdOptConfig, AdOptError, AdOptResult, AdOptStats, HvpConfig, HvpResult, RevolveAction,
    RevolvePlan, RevolveSimReport, TapeStrategy, hvp_function, hvp_module, optimize_ad_module,
    plan_revolve, plan_tape_strategy, revolve_beta, revolve_min_reps, revolve_num_forward_steps,
    simulate_revolve_plan,
};
pub use bilinear_lower::{
    AlgebraicCarrier, BILINEAR_LOWER_DOMAIN, BilinearLowerError, BilinearLoweringDecision,
    BilinearLoweringPolicy, BilinearSchemeKind, FLOAT_STRASSEN_DOMAIN, FloatStrassenCertBundle,
    FloatStrassenSpec, MAX_ZED_COLLECTION_LEN, SchoolbookReason, build_strassen_winograd_entry_dag,
    checked_in_template_cert, de_groote_quat_8mul_cert, eval_bilinear_cert_exact,
    gauss_complex_cert, karatsuba_2limb_cert, strassen_winograd_2x2_cert, toom_cook_3way_cert,
    verify_and_lower_bilinear, verify_custom_bilinear_cert, verify_float_strassen_fptaylor,
    verify_float_strassen_fptaylor_for_size,
};
pub use contify_scc::{
    ContifySccConfig, ContifySccError, ContifySccResult, ContifySccStats, DEFAULT_MAX_SCC_NODES,
    contify_scc_module,
};
pub use converge::{
    CONVERGE_CERT_TAG, ConvergeCert, ConvergeConfig, ConvergeError, ConvergeKind, ConvergeResult,
    ConvergeStats, ConvergeStep, R4ConvergedResult, compute_converge_cert_digest, converge_module,
    optimize_r4_converged, verify_converge_cert,
};
pub use cross_fn_fuse::{
    CollectionRole, CrossFnFuseConfig, CrossFnFuseResult, CrossFnFuseStats,
    DEFAULT_MAX_CALLEE_NODES, DEFAULT_MAX_CALLER_GROWTH, classify_module_collection_roles,
    fuse_cross_function_collections,
};
pub use egraph::{
    AcyclicityReport, BackoffScheduler, CanonicalDigests, ConstLattice, ConstPat, CostModel,
    DEFAULT_MAX_PAT_NODES, DefaultCostModel, EAcOp, EBinOp, EClassId, EGRAPH_HASH_DOMAIN, EGraph,
    EGraphError, EGraphIndex, EGraphLimits, EGraphRewriteRule, ENode, ENodeId, EPat, EPatBuilder,
    EPatNode, EUnaryOp, EmatchConfig, EmatchError, EmatchHit, EmatchInst, EmatchProgram,
    ExtractConfig, ExtractError, ExtractedDag, ExtractedId, ExtractedNode, MergeReason, OpSym,
    PatId, PatVar, PositionKey, ProofEdge, ProofEdgeId, ProofLawFlag, ProofLawSet, ProofStep,
    RebuildStats, RewriteSafety, RuleAdmissionError, RuleGuard, SaturationError, SaturationReport,
    SaturationStopReason, SchedulerConfig, SecretViolationKind, check_weak_term_acyclicity,
    compute_canonical_digests, distributive_rule, extract_acyclic, extract_dag_aware, run_ematch,
    run_ematch_indexed, standard_algebraic_rules, verify_extracted_dag_acyclic,
};
pub use fold_plan::{
    AccumulatorSide, AlgebraicProps, Determinism, FoldCarrier, FoldIdentity, FoldPlan,
    FoldPlanError, FoldPolicy, MonoidOp, MonoidSpec, PolicyRequest, auto_policy, classify_monoid,
    validate_policy,
};
pub use fold_plan_exact::ExactF64Accumulator;
pub use fold_plan_exec::{
    CanonicalF32Tree, CanonicalF64Tree, CanonicalTreeReducer, FoldExecError, NeumaierF64Tree,
    canonical_tree_reverses, execute_plan, fold_f32, fold_f64, reduce_canonical_tree,
    reduce_left_to_right,
};
pub use fold_plan_lower::{FoldPlanApplyReport, apply_fold_plans};
pub use fold_plan_zir::{
    ExtractedFold, carrier_of, const_matches_identity, emit_identity_const, extract_fold_plans,
    loop_policy, module_fold_digest, monoid_op_of, prim_op_of,
};
pub use fuse::{
    FuseConfig, FusePassResult, FusePlan, FuseStats, FusionDirection, PipelineOptConfig,
    PipelineOptResult, fuse_module, optimize_module,
};
pub use gamma_refine::{GammaRefineReport, refine_gamma_predicates};
pub use inline_leaf::{InlineLeafReport, inline_small_leaf_calls};
pub use laws::{
    LawConfig, LawPassResult, LawStats, LawWitness, LawWitnessDetail, OptLevel, PortCommutativity,
    apply_law, optimize_laws,
};
pub use loop_nest_opt::{
    DEFAULT_MIN_WORK_QUANTUM, LoopNestOptConfig, LoopNestOptReport, LoopNestOptResult,
    LoopParVecPlan, ParVecRejectReason, ThetaLoopPlanEntry, hoist_nested_invariant_reductions,
    optimize_loop_nests, optimize_loop_nests_with_config, plan_loop_nest_par_vec,
    strength_reduce_unit_stride_mods,
};
pub use newton_fix::{
    BitsetSemiring, BoolSemiring, IdempotentSemiring, MinMaxBottleneck, NewtonConfig, NewtonError,
    NewtonReport, PolyExpr, PolySystem, PolyTerm, PolyVar, SelectiveSuperiorSemiring, TropicalI64,
    TropicalU64, TropicalWeighted, kleene_star_matrix, solve_kleene_naive, solve_newton,
    solve_selective_superior,
};
pub use par_fork_plan::{
    CoarsenedChunk, CoarsenedDagSchedule, DEFAULT_SPEC_HEADROOM_PCT, DagTaskGraph, DagTaskNode,
    ForkPlanConfig, ForkPlanError, ForkPlanReport, ForkPlanTarget, MAX_SPEC_HEADROOM_PCT,
    MIN_TAU_FORK_US, ParBoolFilterPlan, ParForkDecision, SpecAdmitDecision, SpecAdmitReject,
    SpecArmReject, admit_speculative_select, classify_fork_mode, coarsen_and_schedule_dag,
    estimate_module_region_quanta, filter_par_bool_cheap_first, plan_module_par_forks,
};
pub use proof_catalog::{
    ALL_OPTIMIZATION_UNLOCKS, BoundedLookbackUnlock, CANON_F64_NAN_BITS, DDG_UNLOCK_DIGEST_DOMAIN,
    DdgUnlockError, DdgUnlockReport, HyperplaneWavefrontUnlock, MAX_NICHED_PTR_ATOMS, NicheContext,
    NicheKind, NichePlan, OPTIMIZATION_UNLOCK_COUNT, OptimizationUnlockId,
    PROOF_CATALOG_DIGEST_DOMAIN, ProofUnlockEntry, StaticProofSource, all_passes_backed_by_proofs,
    all_strategy_eliminated_and_simplified_covered, analyze_ddg_proof_unlocks,
    analyze_ddg_proof_unlocks_bound, classify_niche_unboxing, has_proof_unlock_for_pass,
    proof_catalog_digest, unlock_entry, unlocks_for_classical_pass,
};
pub use rec_dp::{
    AffineWavefrontError, AffineWavefrontShape, RecDpConfig, RecDpError, RecDpStats, rec_dp_module,
    solve_affine_wavefront, verify_affine_wavefront_shape,
};
pub use rec_fuse::{
    RecFuseChainSpec, RecFuseConfig, RecFuseError, RecFuseEvalResult, RecFuseEvalStats,
    RecFuseFoldOp, RecFuseParityReport, RecFuseResult, RecFuseStageOp, RecFuseStats,
    eval_rec_fuse_deforest_in_place, eval_rec_fuse_fused, eval_rec_fuse_reference,
    eval_rec_fuse_trmc_in_place, optimize_rec_fuse, verify_rec_fuse_chain_parity,
};
pub use reuse::{
    REUSE_OPT_CERT_HASH_TAG, ReuseOptCert, ReuseOptConfig, ReuseOptError, ReuseOptResult,
    ReuseOptStats, ReuseParityReport, compute_reuse_opt_cert_digest, optimize_reuse,
    verify_reuse_module_invariants, verify_reuse_opt_cert, verify_value_hole_parity,
};
pub use slp_vec::{
    MAX_SLP_LANES, MAX_SLP_TREE_DEPTH, SLP_VEC_PLAN_DOMAIN, SlpConfig, SlpCostBreakdown,
    SlpModulePlan, SlpOp, SlpTreePack, plan_strict_ieee_slp,
};
pub use strategy::{
    ALL_CLASSICAL_PASSES, ALL_OPT_STAGES, AlgebraicRewriteKind, CANONICAL_OPT_COMPLEXITY_FLOOR,
    CLASSICAL_PASS_COUNT, ClassicalPassEntry, ClassicalPassId, CompilerOrigin,
    ComplexityFloorError, ComplexityFloorSpec, MAX_COLLECTION_LOG2, MiddleEndPhase,
    OPT_STAGE_COUNT, OPT_STRATEGY_CATALOG_DOMAIN, OPT_STRATEGY_PLAN_DOMAIN, OptPhase,
    OptStageDescriptor, OptStageId, OptStrategyError, OptStrategyMode, PIPELINE_DIGEST_DOMAIN,
    PassComplexity, PhaseValidationError, PipelineComparison, PipelinePolicy, SURVEY_DIGEST_DOMAIN,
    ValidatedOptStrategyPlan, ValidatedPhasePipeline, ZedDisposition, compare_pipelines,
    gcc_o3_reference_pipeline, is_eliminated_by_zed, llvm_o3_reference_pipeline,
    opt_pipeline_for_mode, opt_stage_descriptor, opt_strategy_digest, pass_entry,
    passes_eliminated_by_zed, passes_rejected_for_soundness, passes_simplified_by_zed,
    phase_order_ok, r7_egraph_speed_pipeline, r9_pure_zed_pipeline, survey_digest,
    validate_catalog_acyclic, validate_complexity_floor, validate_complexity_floor_canonical,
    validate_dependency_graph, validate_opt_strategy_plan, validate_phase_pipeline,
    validate_phase_pipeline_with_deps, zed_cryptosafe_opt_pipeline, zed_debug_opt_pipeline,
    zed_debug_pipeline, zed_reduced_pipeline,
};
pub use stream_fuse::{
    DEFAULT_OVERFLOW_ATOM, RegionArrangementIndex, StreamEvalError, StreamEvalOutcome,
    StreamEvalStats, StreamFuseConfig, StreamFuseError, StreamFuseResult, StreamFuseStats,
    StreamParityReport, StreamPlanExecutor, StreamRow, StreamValue, canonicalize_rows,
    eval_fused_push_pull_fold_zero_alloc, optimize_stream_plan, verify_stream_fuse_parity,
};
pub use symbolic::{
    AlgebraLaws, BinderAssumptions, BinderSpec, MAX_EXACT_POW_BITS, Monomial, Poly, SemanticChange,
    SymArena, SymCarrier, SymId, SymNode, SymRefusal, SymRewriteRule, SymRewriteStep,
    SymRewriteTrace, SymTransformResult, WorkBudget, ZirSymBundle, anf, cnf, collect, derivative,
    dnf, domain_excludes_zero, domain_proves_nonzero, expand, from_zir_region, nnf, simplify,
    to_zir_region,
};
pub use theta_iv_refine::{ThetaIvRefineReport, refine_theta_iv_domains};
pub use theta_licm::{ThetaLicmReport, hoist_pure_theta_invariants};
pub use theta_unpack_state::{
    MAX_UNPACK_ARITY, ThetaUnpackReport, unpack_theta_aggregate_state,
    unpack_theta_aggregate_state_validated,
};
pub use vectorize::{
    BoundsCheckPlan, FastDivPlan, LoopVecPlan, LoopVecRejectReason, REGISTER_TILE_DOMAIN,
    RegisterTilePlan, RejectedLoopEntry, SLP_PLAN_DOMAIN, SimdElemKind, SimdIsaKind,
    SimdTargetSpec, SlpPack, SlpPackOp, SlpPackPlan, TailMode, UnswitchedLoopRegions,
    VECTORIZE_PLAN_DOMAIN, VecError, VecProofBasis, VectorizedLoopEntry, classify_bounds_check,
    classify_bounds_check_dynamic, plan_module_loop_vectorization, plan_module_slp_packs,
    plan_register_tile, tile_middle_unswitch_boundaries,
};
pub use wave_o8_util::run_wave_o8_passes;

use thiserror::Error;
use zed_hash::ContentAddress;
use zed_zir::{NodeId, ZirGraph, ZirNode, ZirOp, ZirRegion};

/// Named algebraic rewrite rule recorded in certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RewriteRule {
    /// Constant integer folding (`ConstI64 op ConstI64 -> ConstI64`).
    ConstFoldI64,
}

/// One atomic verified rewrite step connecting two ZIR content addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RewriteStep {
    /// Rule applied in this step.
    pub rule: RewriteRule,
    /// Graph content address prior to the step.
    pub before: ContentAddress,
    /// Graph content address after the step.
    pub after: ContentAddress,
}

/// Chain of rewrite steps emitted by an optimization pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteCertificate {
    /// Initial unoptimized graph content address.
    pub initial: ContentAddress,
    /// Final optimized graph content address.
    pub final_addr: ContentAddress,
    /// Ordered rewrite steps linking `initial` to `final_addr`.
    pub steps: Vec<RewriteStep>,
}

/// Errors returned by optimization passes.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum OptError {
    /// Input ZIR graph failed structural validation.
    #[error("cannot optimize invalid ZIR: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Emitted rewrite certificate failed structural validation.
    #[error("invalid rewrite certificate: {0}")]
    InvalidCert(#[from] zed_verify::CertError),
    /// A `ParFold` or reduction plan violated algebraic or determinism rules.
    #[error("invalid fold plan: {0}")]
    InvalidFoldPlan(#[from] FoldPlanError),
    /// A compiler-pushdown ML kernel plan violated a structural or unit invariant.
    #[error("invalid ML kernel plan: {0}")]
    MlKernel(#[from] zed_zir::ml_kernel::MlKernelError),
}

/// Folds pure 64-bit integer constant arithmetic nodes (when no overflow occurs)
/// and emits a [`RewriteCertificate`].
pub fn fold_constants(graph: &ZirGraph) -> Result<(ZirGraph, RewriteCertificate), OptError> {
    graph.validate()?;
    let before = graph.content_address();
    let mut regions = Vec::with_capacity(graph.regions.len());
    let mut changed = false;

    for root in &graph.regions {
        let mut consts: Vec<Option<i64>> = Vec::with_capacity(root.nodes.len());
        let mut new_nodes: Vec<ZirNode> = Vec::with_capacity(root.nodes.len());
        for node in &root.nodes {
            let folded = eval_const_i64_node(node, &consts);
            consts.push(folded);
            if let Some(val) = folded
                && !matches!(node.op, ZirOp::ConstI64(_))
            {
                changed = true;
                new_nodes.push(ZirNode {
                    op: ZirOp::ConstI64(val),
                    inputs: Vec::new(),
                });
            } else {
                new_nodes.push(node.clone());
            }
        }
        regions.push(ZirRegion {
            nodes: new_nodes,
            result: root.result.map(|r| NodeId(r.0)),
        });
    }

    let out = ZirGraph { regions };
    let after = out.content_address();
    let steps = if changed {
        vec![RewriteStep {
            rule: RewriteRule::ConstFoldI64,
            before,
            after,
        }]
    } else {
        Vec::new()
    };
    Ok((
        out,
        RewriteCertificate {
            initial: before,
            final_addr: after,
            steps,
        },
    ))
}

fn eval_const_i64_node(node: &ZirNode, consts: &[Option<i64>]) -> Option<i64> {
    let pair = |a: NodeId, b: NodeId| {
        consts
            .get(a.0 as usize)
            .copied()
            .flatten()
            .zip(consts.get(b.0 as usize).copied().flatten())
    };
    match (node.op, node.inputs.as_slice()) {
        (ZirOp::ConstI64(v), []) => Some(v),
        (ZirOp::AddI64, [a, b]) => pair(*a, *b).and_then(|(x, y)| x.checked_add(y)),
        (ZirOp::SubI64, [a, b]) => pair(*a, *b).and_then(|(x, y)| x.checked_sub(y)),
        (ZirOp::MulI64, [a, b]) => pair(*a, *b).and_then(|(x, y)| x.checked_mul(y)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn folds_add_sub_mul_and_leaves_overflow_and_other_ops_intact() {
        let graph = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(19),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(23),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                    ZirNode {
                        op: ZirOp::SubI64,
                        inputs: vec![NodeId(2), NodeId(0)],
                    },
                    ZirNode {
                        op: ZirOp::MulI64,
                        inputs: vec![NodeId(3), NodeId(0)],
                    },
                    ZirNode {
                        op: ZirOp::ConstBool(true),
                        inputs: vec![],
                    },
                ],
                result: Some(NodeId(4)),
            }],
        };
        let (opt, cert) = fold_constants(&graph).unwrap();
        assert_eq!(opt.regions[0].nodes[2].op, ZirOp::ConstI64(42));
        assert_eq!(opt.regions[0].nodes[3].op, ZirOp::ConstI64(23));
        assert_eq!(opt.regions[0].nodes[4].op, ZirOp::ConstI64(437));
        assert_eq!(cert.steps.len(), 1);
        assert_eq!(cert.initial, graph.content_address());
        assert_eq!(cert.final_addr, opt.content_address());

        // Second pass on already-folded graph produces zero steps.
        let (opt2, cert2) = fold_constants(&opt).unwrap();
        assert_eq!(opt2, opt);
        assert!(cert2.steps.is_empty());

        // Overflowing constant addition is not folded.
        let overflow = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(i64::MAX),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(1),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            }],
        };
        let (opt_ovf, cert_ovf) = fold_constants(&overflow).unwrap();
        assert_eq!(opt_ovf.regions[0].nodes[2].op, ZirOp::AddI64);
        assert!(cert_ovf.steps.is_empty());

        // Invalid ZIR returns OptError::InvalidZir.
        assert!(matches!(
            fold_constants(&ZirGraph::default()),
            Err(OptError::InvalidZir(_))
        ));
    }
}
