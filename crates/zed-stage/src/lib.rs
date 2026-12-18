//! Interleaved static checking and partial-evaluation compilation DAG,
//! zero-duplication PE-barrier scheduler, and deterministic R1 partial evaluation.
//!
//! Uses only the specification-defined staging limits (`W = 10^8` work units,
//! `M = 64 MiB` memory) with zero ad-hoc hidden cutoffs.

#![forbid(unsafe_code)]

mod ast_walk;
pub mod bta;
pub mod dag;
mod dag_build;
mod dag_build_if;
mod dag_cycle;
pub mod decides;
pub mod decides_wire;
mod eval_cache;
mod eval_memo;
mod eval_ops;
pub mod eval_r1;
mod eval_r1_call;
mod eval_r1_kernel;
pub mod fact_wave;
pub mod grammar_mix;
pub mod interleave;
pub mod interval_set_pe;
pub mod intrinsics_stage;
pub mod memo;
pub mod mix;
pub mod pe_barrier;
pub mod pipeline;
mod pipeline_pe;
mod purity;
pub mod reactive;
pub mod rec_effects;
mod rec_effects_affine;
mod rec_effects_ast;
mod rec_effects_cert;
mod rec_effects_proof;
mod rec_effects_pub;
pub mod residual;
mod residual_fold;
mod residual_nodes;
mod residual_regions;
mod residual_rewrite;
mod residual_topo;
pub mod rt_compile;
pub mod spec;
pub mod spec_dedup;
mod stage_guard;
pub mod target_spec;
pub mod tree_shake;
mod unit_env;
mod unit_env_prune;

use thiserror::Error;
use zed_check::cone::KnownFacts;
use zed_check::{ElaboratedUnit, TypedUnit};
use zed_hash::Digest;
use zed_resolve::ResolvedUnit;
use zed_syntax::ParseOutput;
use zed_zir::{ZirGraph, ZirOp};

pub use bta::{
    BtaConfig, BtaError, BtaSeeds, BtaSummary, DEFAULT_MAX_FINITE_DOMAIN_CARD, DOM_BTA_SUMMARY,
    FiniteDomainTrick, FuncBtaSummary, HintEscape, HintEscapeKind, HintFacetKind, HintFacetRead,
    NodeBta, ShapeReadKind, ShapeTrigger, ShapeTriggerTable, StageLevel, SubtermCheckReport,
    SubtermCheckRequest, SubtermViolation, TrickConsumerKind, TrickOutput, TrickRefusal,
    TrickRefusalReason, ValueBta, admit_finite_domain_tricks, analyze_bta, analyze_staged_bta,
    augment_spec_mask_with_shape_triggers, check_finite_subterm_instantiations,
    check_introspective_scc_subterms, collect_regular_subterms_iterative,
    collect_regular_subterms_readonly, compute_shape_spec_key, extract_staged_bta_seeds,
    scan_shape_triggers,
};
pub use dag::{
    CompileDag, CompileNode, CompileNodeId, CompileNodeKind, CycleWitness, DagAnalysis, EdgeKind,
    NodeClass, NodeStatus,
};
pub use eval_memo::eval_r1_expr_with_cache;
pub use eval_r1::{
    PeCache, PeEvalOutcome, PureFnTable, ResidualReason, const_to_kernel_value,
    const_val_mem_bytes, eval_kernel_term_metered, eval_r1_expr, kernel_value_to_const,
};
pub use interleave::{
    CallableResidualView, CanonicalNodeKey, DEFAULT_MAX_INTERLEAVE_WAVES, DOM_INTERLEAVE_DAG_V1,
    DOM_INTERLEAVE_UNIT_V1, DOM_INTERLEAVE_WS_V1, DagSettleHooks, DisjointOnceBatch,
    DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler, InterleaveError, InterleaveOutcome,
    InterleaveScheduleMetrics, InterleavedUnitOutput, InterleavedWorkspaceOutput, NoopSettleHooks,
    ParallelConeRunner, ParallelDagExecutor, ReadyConeItem, ResidualQueryContext,
    ResidualQueryError, SerialConeRunner, UnitSource, build_canonical_keys,
    build_residual_zir_view, build_workspace_unit_dag, canonical_kind_def_key,
    compute_unit_canonical_digest, inspect_ast_residual_reads, inspect_unit_residual_reads,
    interleave_unit_source, interleave_workspace_units, query_callable_residual,
    query_staged_callable_residual,
};
pub use interval_set_pe::fold_static_interval_sets;
pub use intrinsics_stage::{
    IntrinsicStageReport, compile_parsed_unit_interleaved,
    compile_unit_interleaved_with_intrinsics, compile_unit_interleaved_with_mode,
    stage_intrinsics_multi_tier, stage_intrinsics_single_target, tier_lowers_intrinsic_natively,
};
pub use memo::{
    CacheInsertRequest, CachedResidual, DOM_MIX_CACHE_STATE, DOM_MIX_L1_KEY, MixCacheTelemetry,
    MixL1Key, MixResidualCache,
};
pub use mix::{
    DEFAULT_MIX_D_SPEC, DOM_EQUIV_CERT, EquivConfig, EquivStatus, EquivalenceCert,
    EquivalenceMismatch, FuncEquivProof, MixBudgetPolicy, MixConfig, MixError, MixOutput, MixStats,
    RewritePlan, apply_structural_rewrite, mix_function, mix_module, mix_staged_unit,
    verify_mix_equivalence, verify_source_rewrite_equivalence,
};
pub use pe_barrier::walk_wto_scc_members;
pub use pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome, ScheduleMetrics};
pub use pipeline::{PostCheckHook, compile_unit_interleaved};

/// [`compile_unit_interleaved_with_mode`] invoking `post_check_hook`
/// immediately after frontend contract checks and before ZIR elaboration.
pub fn compile_unit_interleaved_with_mode_and_hook(
    file: zed_span::FileId,
    source: &str,
    intrinsic_cfg: zed_check::IntrinsicCheckConfig,
    interner: &mut zed_intern::Interner,
    limits: StageLimits,
    mode: zed_syntax::SyntaxMode,
    post_check_hook: PostCheckHook<'_>,
) -> Result<StagedUnit, StageError> {
    let start = intrinsic_cfg.trusted_prelude_start;
    let parsed = zed_syntax::parse_module_with_prelude(file, source, interner, mode, start);
    let prelude = zed_check::standard_prelude_with_collections(interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    pipeline::compile_parsed_unit_with_intrinsics(
        parsed,
        resolved,
        Some(source),
        (intrinsic_cfg, limits, true),
        interner,
        Some(post_check_hook),
        None,
    )
}

/// [`compile_unit_interleaved_with_taint`] invoking `post_check_hook`
/// immediately after frontend contract checks and before ZIR elaboration.
#[expect(
    clippy::too_many_arguments,
    reason = "interleaved compilation driver accepts file, source, intrinsic/taint configs, interner, limits, mode, and post-check hook"
)]
pub fn compile_unit_interleaved_with_taint_and_hook(
    file: zed_span::FileId,
    source: &str,
    intrinsic_cfg: zed_check::IntrinsicCheckConfig,
    interner: &mut zed_intern::Interner,
    limits: StageLimits,
    mode: zed_syntax::SyntaxMode,
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
    post_check_hook: PostCheckHook<'_>,
) -> Result<StagedUnit, StageError> {
    let start = intrinsic_cfg.trusted_prelude_start;
    let parsed = zed_syntax::parse_module_with_prelude(file, source, interner, mode, start);
    let prelude = zed_check::standard_prelude_with_collections(interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    pipeline::compile_parsed_unit_with_intrinsics(
        parsed,
        resolved,
        Some(source),
        (intrinsic_cfg, limits, true),
        interner,
        Some(post_check_hook),
        taint_cfg,
    )
}
pub use rec_effects::{
    CompiledRecEffect, PublishedEndingVerdict, PublishedEulerKind, PublishedEulerOp,
    RecEffectsTable, StagedRecEffects, VerifiedSccEffects, compile_and_publish_rec_effects,
    publish_external_scc_cert, publish_rec_effects_from_typed,
};
pub use residual::{
    ResidualZir, StageSideTable, StageTag, build_deduplicated_residual_zir, build_residual_zir,
    build_residual_zir_with_limits, const_to_edge_fact, is_unboxed_scalar_fact,
};
pub use rt_compile::{
    CachedProjection, CompileCapabilityGrant, CompileTargetSpec, CompilerGeneratorHandle,
    DOM_FUTAMURA_2, DOM_FUTAMURA_3, DOM_RT_COMPILE_CACHE_STATE, DOM_RT_COMPILE_KEY,
    DOM_RT_COMPILE_OPT_POLICY, DOM_RT_COMPILE_TARGET, EvictionPolicy, FallbackPolicy,
    FallbackReason, InputTaint, RtCompileCache, RtCompileCacheStats, RtCompileConfig,
    RtCompileError, RtCompileKey, RtCompileOutcome, RtCompileRefusal, RtCompileRequest, RtOptLevel,
    SanitizedInput, SecondProjectionRequest, StagedCompilerHandle, StaticInput, TargetArch,
    TargetOs, compute_rt_compile_key, estimate_residual_bytes, project_rt_compile,
    rt_compile_second_projection, rt_compile_third_projection,
};
pub use spec::{
    DEFAULT_D_SPEC, DEFAULT_K_SPEC, SpecArg, SpecConfig, SpecDeadBranches, SpecFallbackReason,
    SpecId, SpecKey, SpecMask, SpecOutcome, SpecializedUnit, compute_spec_key, compute_spec_masks,
    specialize_unit, specialize_unit_with_config,
};
pub use spec_dedup::{
    CanonicalSpecHash, CanonicalSpecId, DOM_SPEC_RESIDUAL, DeduplicatedSpecUnit, SpecDedupEntry,
    SpecDedupInput, SpecDedupTable, canonical_spec_changed, compute_canonical_spec_hash,
    deduplicate_specializations, hash_canonical_facts, key_spec_changed, spec_changed,
};
pub use tree_shake::{
    TreeShakeRoots, TreeShakeStats, compose_func_remap, default_residual_roots,
    executable_entry_roots, identity_tree_shake_stats, shake_residual_module, shake_residual_zir,
};

pub use pipeline::settle::ProductionStaging;

/// Full output of [`compile_unit_interleaved`].
#[derive(Debug)]
pub struct StagedUnit {
    /// Production binding-time, specialization, and quiescent fact results.
    pub staging: ProductionStaging,
    /// Parsed AST output.
    pub parsed: ParseOutput,
    /// Name resolution output.
    pub resolved: ResolvedUnit,
    /// Settled compile-time facts discovered across interleaved layers.
    pub known: KnownFacts,
    /// Interleaved single-pass checked unit with exact narrowed/constant types.
    pub typed: TypedUnit,
    /// Zero-duplication scheduler telemetry (`max_check_executions <= 1`).
    pub metrics: ScheduleMetrics,
    /// Elaborated `PreSpecZir` + `ModuleRcPlan` + `KernelOracle` (when error-free).
    pub elaborated: Option<ElaboratedUnit>,
    /// Residualized ZIR + parallel side-table (when error-free).
    pub residual: Option<ResidualZir>,
    /// Content hash of `PreSpecZir` (invariant under residual folding).
    pub pre_spec_hash: Option<Digest>,
    /// Content-addressed PE cache hits.
    pub pe_cache_hits: usize,
    /// Content-addressed PE cache misses.
    pub pe_cache_misses: usize,
    /// Independently `zed-verify`-checked termination, `@preallocated`, and Euler-tour effects.
    pub rec_effects: RecEffectsTable,
    /// Call-site polyvariant specialization masks, clones, and per-callsite specialized facts.
    pub spec: SpecializedUnit,
    /// Post-fold Level-2 canonical specialization sharing table and deduplicated call targets.
    pub spec_dedup: DeduplicatedSpecUnit,
}

/// Like [`compile_unit_interleaved_with_mode`], additionally passing a custom
/// [`zed_check::taint::TaintConfig`] lattice/sink configuration (`design/04-04 §6.1`).
pub fn compile_unit_interleaved_with_taint(
    file: zed_span::FileId,
    source: &str,
    intrinsic_cfg: zed_check::IntrinsicCheckConfig,
    interner: &mut zed_intern::Interner,
    limits: StageLimits,
    mode: zed_syntax::SyntaxMode,
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
) -> Result<StagedUnit, StageError> {
    let parsed = zed_syntax::parse_module_with_prelude(
        file,
        source,
        interner,
        mode,
        intrinsic_cfg.trusted_prelude_start,
    );
    let prelude = zed_check::standard_prelude_with_collections(interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    crate::pipeline::compile_parsed_unit_with_intrinsics(
        parsed,
        resolved,
        Some(source),
        (intrinsic_cfg, limits, true),
        interner,
        None,
        taint_cfg,
    )
}

/// Default work limit `W = 10^8` steps for partial evaluation.
pub const DEFAULT_WORK_LIMIT: u64 = 100_000_000;

/// Default memory limit `M = 64 MiB` for partial evaluation.
pub const DEFAULT_MEM_LIMIT_BYTES: usize = 64 * 1024 * 1024;

/// Explicit resource bounds governing partial evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StageLimits {
    /// Maximum abstract evaluation steps (`W`).
    pub work_limit: u64,
    /// Maximum specialized-graph bytes (`M`).
    pub mem_limit_bytes: usize,
}

impl Default for StageLimits {
    fn default() -> Self {
        Self {
            work_limit: DEFAULT_WORK_LIMIT,
            mem_limit_bytes: DEFAULT_MEM_LIMIT_BYTES,
        }
    }
}

/// Binding-time classification of a ZIR node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BindingTime {
    /// Known completely at compile time and eligible for folding.
    Static,
    /// Depends on runtime inputs and must remain residualized.
    Dynamic,
}

/// Errors produced during binding-time analysis, DAG scheduling, or residualization.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StageError {
    /// A specialization or fact-wave invariant failed.
    #[error("staging failed: {0}")]
    Specialization(String),
    /// Graph failed structural validation before staging.
    #[error("invalid ZIR input to staging: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Partial evaluation exceeded the configured work bound `W`.
    #[error("partial evaluation exceeded work limit ({limit} steps)")]
    WorkLimitExceeded {
        /// Configured `W` limit.
        limit: u64,
    },
    /// Partial evaluation exceeded the configured memory bound `M`.
    #[error("partial evaluation exceeded memory limit ({limit} bytes)")]
    MemoryLimitExceeded {
        /// Configured `M` limit in bytes.
        limit: usize,
    },
    /// Typed-AST to ZIR elaboration failed.
    #[error("ZIR elaboration failed: {0}")]
    Elab(#[from] zed_check::elab::ElabError),
    /// Residual ZIR failed Perceus RC planning or verification.
    #[error("residual ZIR RC verification failed: {0}")]
    RcPlan(#[from] zed_zir::RcPlanError),
}

/// Classifies every node in region 0 as [`BindingTime::Static`] or [`BindingTime::Dynamic`]
/// in a single `O(V + E)` topological sweep.
pub fn classify_binding_times(
    graph: &ZirGraph,
    limits: StageLimits,
) -> Result<Vec<BindingTime>, StageError> {
    graph.validate()?;
    let mut times = Vec::new();
    let mut steps = 0u64;
    if let Some(root) = graph.regions.first() {
        times.reserve(root.nodes.len());
        for node in &root.nodes {
            steps = steps.saturating_add(1);
            if steps > limits.work_limit {
                return Err(StageError::WorkLimitExceeded {
                    limit: limits.work_limit,
                });
            }
            let bt = match node.op {
                ZirOp::ConstI64(_) | ZirOp::ConstBool(_) => BindingTime::Static,
                ZirOp::AddI64
                | ZirOp::SubI64
                | ZirOp::MulI64
                | ZirOp::MakeTuple
                | ZirOp::Select => {
                    let all_static = node
                        .inputs
                        .iter()
                        .all(|&inp| times.get(inp.0 as usize) == Some(&BindingTime::Static));
                    if all_static {
                        BindingTime::Static
                    } else {
                        BindingTime::Dynamic
                    }
                }
            };
            times.push(bt);
        }
    }
    Ok(times)
}

#[cfg(test)]
mod tests {
    use zed_zir::{NodeId, ZirNode, ZirRegion};

    use super::*;

    #[test]
    fn classifies_static_constant_graph_and_respects_work_limit() {
        let graph = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(3),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(4),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::MulI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            }],
        };
        let bts = classify_binding_times(&graph, StageLimits::default()).unwrap();
        assert_eq!(bts, vec![BindingTime::Static; 3]);

        let tight = StageLimits {
            work_limit: 2,
            ..StageLimits::default()
        };
        assert_eq!(
            classify_binding_times(&graph, tight),
            Err(StageError::WorkLimitExceeded { limit: 2 })
        );
        let empty = ZirGraph { regions: vec![] };
        assert!(matches!(
            classify_binding_times(&empty, StageLimits::default()),
            Err(StageError::InvalidZir(_))
        ));
    }

    #[test]
    fn type_contains_collection_dedups_deep_shared_dag_and_handles_diff() {
        use zed_types::{TypeArena, TypeNode};
        let mut arena = TypeArena::new();
        let leaf_ty = arena.intern(TypeNode::Bool);
        let coll_ty = arena.intern(TypeNode::Set(leaf_ty));

        // 50-deep alternating Union/Inter shared DAG with 2^50 paths and no collection leaf.
        let mut cur = leaf_ty;
        for depth in 0..50 {
            cur = if depth % 2 == 0 {
                arena.intern(TypeNode::Union(Box::from([cur, cur])))
            } else {
                arena.intern(TypeNode::Inter(Box::from([cur, cur])))
            };
        }
        assert!(!unit_env_prune::type_contains_collection(&arena, cur));

        let with_coll = arena.intern(TypeNode::Union(Box::from([cur, coll_ty])));
        assert!(unit_env_prune::type_contains_collection(&arena, with_coll));

        let diff_hit = arena.intern(TypeNode::Diff(coll_ty, leaf_ty));
        let diff_miss = arena.intern(TypeNode::Diff(leaf_ty, coll_ty));
        assert!(unit_env_prune::type_contains_collection(&arena, diff_hit));
        assert!(!unit_env_prune::type_contains_collection(&arena, diff_miss));
    }
}

#[cfg(test)]
mod wave2_cov_tests;
