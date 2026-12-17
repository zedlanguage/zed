//! Canonical flat-arena RVSDG intermediate representation (`ZirModule`),
//! explicit [`EdgeFact`] annotations, α-invariant BLAKE3 content addressing,
//! iterative structural validation, lossless text/binary codecs, and static
//! memory ownership planning.

#![forbid(unsafe_code)]

/// Forward-mode automatic differentiation (`jvp`) dual-number RVSDG ZIR pass (`R6-02b/fwd-jvp`).
pub mod ad_jvp;
/// Strictly iterative `O(V + E)` RVSDG function-subgraph splicer for AD/symbolic lowering (`R6-02b`).
pub mod ad_splice;
mod ad_splice_kind;
/// Reverse-mode automatic differentiation (`vjp`, `gradient`) RVSDG ZIR pass (`R6-02b/rev-vjp`).
pub mod ad_vjp;
/// Attached-plan builder hooks, compaction remapping, and `CollPatch` metadata helpers.
mod attached_plans;
/// Scoped RVSDG builder for constructing valid flat-arena [`ZirModule`] graphs.
pub mod builder;
/// Versioned binary encoder and bounds-checked iterative decoder.
pub mod codec_bin;
mod codec_bin_dec;
mod codec_bin_dec_nodes;
mod codec_bin_dec_reader;
mod codec_bin_nodes;
/// Deterministic lossless S-expression text encoder and streaming parser.
pub mod codec_text;
mod codec_text_lex;
mod codec_text_ops;
mod codec_text_parse;
mod codec_text_parse_nodes;
/// Compact `Copy` handles and flat-arena RVSDG IR types.
/// Named mode tags for [`PrimOp::CollPartWin`] (`design/03-03 §3.4.1`, Wave Q3).
pub mod coll_part_win_mode;
/// Dominator-based direct-style tail-lambda contification analysis and RVSDG rewrite.
pub mod contify;
mod contify_ctrl;
mod contify_dispatch;
mod contify_dom;
mod contify_flow;
mod contify_hierarchy;
mod contify_lower;
mod contify_meta;
mod contify_par;
mod contify_plan;
mod contify_region_ops;
mod contify_rewrite;
#[cfg(test)]
#[path = "../tests/contify_unit_cov/mod.rs"]
mod contify_unit_cov;
mod ddg_codec;
mod ddg_hash;
/// Three-tier algebraic DDG stratification and exact version-rank metadata (`R5-03/ddg-zir-ir`).
pub mod ddg_rank;
mod ddg_text;
mod ddg_validate;
/// Typed structural validation and codec error enums.
pub mod error;
/// Explicit edge facts ([`EdgeFact`], [`ZirType`], [`DomainSummary`], [`AliasClass`], [`Purity`], [`CostHint`]).
pub mod facts;
/// Side-table metadata for `@foreign` native/isolated imports and `@export("c")` exports (`R7-03a`).
pub mod ffi_meta;
/// ZIR frame-window planning, validation, α-invariant hashing, binary codec, lowering, and parity evaluation (`R4-01b/frame-ring`).
pub mod frames;
mod frames_codec;
mod frames_eval;
mod frames_eval_vm;
mod frames_hash;
mod frames_lower;
mod frames_lower_access;
mod frames_validate;
/// Iterative `O(V + E)` α-invariant BLAKE3 content addressing.
pub mod hash;
mod hash_facts;
mod hash_region;
/// Canonical static interval-set ZIR descriptors and 5-tier adaptive lowering classifier.
pub mod interval_set;
mod interval_set_ops;
/// Canonical `@intrinsic` registry and CPU ISA feature bitmasks (`R9-04b`).
pub mod intrinsics;
/// Multi-target `--cpu-tiers` specs and ZIR intrinsic side-table helpers (`R9-04b`).
pub mod intrinsics_tiers;
pub mod ir;
mod ir_const;
mod ir_ops;
/// Immutable keypath provenance descriptors and content-addressed fact addresses.
pub mod keypath;
mod keypath_codec;
mod keypath_hash;
/// On-demand ZIR lineage maps and strictly opaque diagnostic origins.
pub mod keypath_lineage;
mod keypath_text;
/// Hierarchical mixed static/dynamic `(Shape, Stride)` layout descriptors, GF(2) swizzle algebra, and Witness Catalog certification (`R6-02a/layout-facet`).
pub mod layout;
/// ZIR metadata side-tables for native linalg codegen and AD/symbolic transforms (`R6-02`).
pub mod linalg_ad_meta;
/// Unified Memory Plan (UMP) static ownership cardinality, placement, and Perceus elision analysis (`design/05-10`).
pub mod memory_plan;
/// Certified `O(V + E)` `StaticPlacement::RegionArena` connected-component planner (`UMP-3B`).
pub mod memory_plan_arena;
mod memory_plan_arena_tree;
mod memory_plan_ctrl;
mod memory_plan_eval;
mod memory_plan_ops;
mod memory_plan_rc;
/// Compiler-pushdown ML/tensor kernel plans: fused quantized GEMV/GEMM, multi-pass reduction fusion, batch lifting, and scan checkpointing (`docs/TODO.md` §6.1).
pub mod ml_kernel;
mod ml_kernel_fusion;
#[cfg(test)]
mod ml_kernel_tests;
/// Authoritative fail-closed safe domain and pointer niche unboxing classifier (`design/05-01 §3.1`).
pub mod niche;
/// Flat N-ary parallel temporal short-circuit boolean (`&&&` / `|||`) ZIR support (`R6-00b`).
pub mod par_bool;
/// Bit-level flag encoding for [`PrimOp::ParFold`] (`R3-04/par-fold`).
pub mod par_fold_flags;
/// Structured parallel fork-join, speculative select (`ParFork`), and coarsened `DagSchedule` ZIR metadata (`R7-02b`).
pub mod par_fork;
mod par_fork_codec;
mod par_fork_hash;
mod par_fork_io;
mod par_fork_validate;
/// Canonical RVSDG `patch` & `splice` plans, domain pruning, validation, α-hashing, codec, lowering, and parity evaluation (`R4-01b/patch-splice`).
pub mod patch;
mod patch_codec;
mod patch_dynamic;
mod patch_dynamic_eval;
mod patch_dynamic_lower;
mod patch_dynamic_lower_rank;
mod patch_dynamic_lower_seq;
mod patch_eval;
mod patch_hash;
mod patch_interp;
mod patch_lower;
mod patch_lower_map;
mod patch_lower_rank;
mod patch_lower_seq;
mod patch_lower_seq_loops;
mod patch_validate;
/// Canonical `PortOp::Sync` sub-operation codes for capability ports, `StoreTxn`, and resilience policies.
pub mod port_ops;
/// Human-readable pretty-printer, summary formatter, and round-trip parser facade.
pub mod pretty;
mod prim_meta;
mod prim_meta_ext;
mod rc_alias;
/// Interprocedural and intra-region Perceus borrow inference (`O(V + E)`).
pub mod rc_borrow;
/// Dying-aggregate field-take (`DismantleTake` / `DropResidual`) planning (§2.4.2).
pub mod rc_dismantle;
mod rc_dismantle_else;
mod rc_dismantle_layout;
/// Exact Perceus `Dup`/`Drop`/`TryReuse`/`Restitute`/`DismantleTake`/`DropResidual` planner.
pub mod rc_insert;
/// Iterative `O(V + E)` backward demand and last-use analysis over ZIR regions.
pub mod rc_liveness;
mod rc_model;
/// Polynomial `O(P · (V + E))` outcome-conditioned argument restitution analysis (§2.4.1).
pub mod rc_outcomes;
mod rc_outcomes_atoms;
mod rc_outcomes_join;
mod rc_outcomes_map;
mod rc_outcomes_row;
/// Static last-use memory planning baseline and backwards-compatible [`ZirGraph`] surface.
pub mod rc_plan;
mod rc_restitute_else;
mod rc_restitute_gamma;
mod rc_restitute_plan;
/// Perceus in-place reuse layout matching and drop-to-reuse pairing.
pub mod rc_reuse;
/// Static Perceus RC balance and ownership-conservation verifier.
pub mod rc_verify;
mod rc_verify_dismantle;
mod rc_verify_ext;
mod rc_verify_modes;
mod rc_verify_ops;
mod rc_verify_restitute;
/// Constant-stack Euler-tour RVSDG lowering and evaluator for recursive `.fold`/`.map` (`R4-02a`).
pub mod rec;
/// Canonical RVSDG remap metadata, injectivity certificates, and builder emitters (`R3-02a`).
pub mod remap;
mod remap_codec;
mod remap_codec_tags;
mod remap_emit;
mod remap_hash;
mod remap_text;
/// Whole-loop/recursive Perceus reuse, Value-Hole TRMC, and Frame Callables (`R4-02b`).
pub mod reuse_loop;
/// Canonical ZIR prefix-scan descriptors, algebraic combiner algebra, Blelloch lowering, and evaluator (`R3-02b2`).
pub mod scan;
mod scan_eval;
mod scan_hash;
mod scan_lower;
mod scan_lower_driver;
mod scan_lower_ext;
mod scan_lower_ops;
mod scan_validate;
/// Static thread-escape and share-point analysis for RC specialization (§2.5, `R3-04`).
pub mod share;
mod share_analyze;
mod share_error;
mod share_graph;
mod share_lift;
mod share_prim;
mod share_promote;
mod share_verify;
mod share_verify_nodes;
/// First-class ZIR streaming pipeline and `Arrangement` metadata (`R5-02a/stream-fuse`).
pub mod stream_ir;
mod stream_ir_codec;
mod stream_ir_codec_ops;
mod stream_ir_cycles;
mod stream_ir_hash;
mod stream_ir_hash_scc;
mod stream_ir_ops;
mod stream_ir_validate;
/// Canonical RVSDG `Theta`-loop plans, validation, α-invariant hashing, binary codec, lowering, and parity evaluation (`R4-01a/gen-zir`).
pub mod theta;
mod theta_codec;
mod theta_codec_ty;
mod theta_eval;
mod theta_hash;
mod theta_interp;
mod theta_interp_ops;
mod theta_lower;
mod theta_lower_body;
mod theta_lower_ops;
mod theta_validate;
/// Post-specialization iterative `O(V + E)` interprocedural IR tree-shaking (`R9-04b/tree-shake-zir-core`).
pub mod tree_shake;
/// Canonical dynamic runtime type-test ZIR descriptors (`ZEDTY\x01\x00\x00`, `R1-07b/lower-expr`).
pub mod type_test;
/// Iterative `O((V + E) log V)` structural, acyclicity, arity, and dominance validator.
pub mod validate;
mod validate_arity;
mod validate_ports;
mod validate_scope;

pub use ad_jvp::{
    JvpConfig, JvpError, JvpKinkPolicy, JvpMathCatalog, JvpMathOp, JvpMode, JvpResult, JvpStats,
    is_differentiable_zir_type, jvp_function, jvp_module, tangent_zir_type,
};
pub use ad_splice::{
    compact_module_funcs, extract_func_subgraph, splice_func_from_module,
    splice_func_from_module_with_externs, splice_func_no_compact, splice_func_no_compact_seeded,
};
pub use ad_vjp::{
    VjpConfig, VjpError, VjpResult, VjpStats, VjpTapePolicy, gradient_function, gradient_module,
    vjp_function, vjp_module,
};
pub use attached_plans::{
    COLL_PATCH_FLAG_ARRAY_EDITS, COLL_PATCH_FLAG_CHECK_OOB, COLL_PATCH_FLAG_MAP,
    COLL_PATCH_FLAG_MAY_UPDATE, COLL_PATCH_FLAG_RANKED, COLL_PATCH_FLAG_SPLICE,
    coll_patch_may_update, collect_metadata_value_deps, copy_attached_plans,
    copy_attached_plans_into_builder, copy_attached_plans_into_builder_with_interner,
    copy_attached_plans_with_interner,
};
pub use builder::{ModuleBuilder, ParamSpec};
pub use codec_bin::{
    BINARY_FLAGS_DDG_RANKS, BINARY_FLAGS_FULL, BINARY_FLAGS_KEYPATHS, BINARY_FLAGS_PAR_FORK,
    BINARY_FLAGS_PLANS, BINARY_FLAGS_REMAPS, BINARY_MAGIC, BINARY_VERSION, decode_binary,
    encode_binary,
};
pub use codec_text::{TEXT_FORMAT_VERSION, decode_text, encode_text};
pub use contify::{
    ContifyDecision, ContifyPlan, ContifySkipReason, ContifyStats, analyze_contification,
    contify_module, contify_module_in_place,
};
pub use ddg_rank::{DdgEdgeRank, DdgTier, ValueDdgRank, VersionRank};
pub use error::{CodecError, ZirError};
pub use facts::{
    AliasClass, Congruence, CostHint, DomainSummary, EdgeFact, FactAddress, IntInterval, Purity,
    ValueRepr, ZirType,
};
pub use ffi_meta::{ZirCExport, ZirFfiPrim, ZirFfiRetRefinement, ZirForeignImport};
pub use frames::{
    FRAME_CODEC_MAGIC, FRAME_CODEC_VERSION, FRAME_LOWER_HASH_TAG, FRAME_PLAN_HASH_TAG,
    FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameEvalInput, FrameEvalResult,
    FrameEvalVal, FrameLoweredIr, FramePlanError, FrameVarWindowSpec, FrameWindowPlan,
    compute_frame_lowered_digest, compute_frame_window_digest, decode_frame_window_plan,
    encode_frame_window_plan, eval_frame_plan_ref, eval_lowered_frame_zir, infer_bounds_proof,
    lower_frame_window_to_zir, validate_frame_window_plan,
};
pub use hash::{
    alpha_hash_cert, alpha_hash_func, alpha_hash_module, alpha_hash_module_with_funcs,
    alpha_hash_region,
};
pub use interval_set::{
    INTERVAL_SET_MAKE_MAGIC, INTERVAL_SET_SPEC_MAGIC, IntervalLoweringPlan, TestIntervalSetSpec,
    ZIR_BITMASK64_MAX_SPAN, ZIR_DENSE_PREFIX_MIN_GAP, ZIR_DENSE_PREFIX_MIN_INTERVALS,
    ZIR_LINEAR_MAX_INTERVALS, ZIR_RODATA_BITSET_MAX_SPAN, ZirInterval,
    decode_test_interval_set_value, emit_test_interval_set, is_interval_set_make_marker,
    is_interval_set_make_value, is_interval_set_spec_bytes, normalize_zir_intervals,
    zir_intervals_diff, zir_intervals_intersect, zir_intervals_union,
};
pub use intrinsics::{IntrinsicCategory, IntrinsicId, IntrinsicSig, IntrinsicTy, cpu_feat};
pub use intrinsics_tiers::{
    CpuTierSpec, IntrinsicTag, TargetArch, TierVariantEntry, required_feature_mask,
};
pub use ir::{
    ApplyTarget, ConstId, ConstVal, ElseArm, ForkMode, FuncDef, FuncId, IdSpan, JoinMode, Node,
    NodeId, NodeKind, ParBoolOp, PortOp, PrimArity, PrimOp, Region, RegionId, RegionKind, ValueDef,
    ValueId, ValueOrigin, ZirModule,
};
pub use keypath::{FactAddr, KeyPath, KeyStep, LineageTransform, OriginDescriptor, ValueKeyPath};
pub use keypath_lineage::{
    ZirLineageEntry, ZirLineageMap, ZirOrigin, build_zir_lineage, value_fact_addr,
};
pub use layout::{
    FlatLeaf, LayoutDim, LayoutDimVar, LayoutError, LayoutGf2Solve, LayoutMode, LayoutSwizzle,
    LayoutTransformKind, MAX_LAYOUT_SWIZZLE_BITS, SwizzleSpec, ZirLayout, apply_gf2_masks,
    blocked_product, certify_layout, coalesce, complement, compose, distribute,
    eval_layout_linear_index, eval_layout_offset, flatten_leaves, logical_divide, remap_transpose,
    solve_layout_gf2_stack, tile, verify_grid_bijection_equiv, verify_grid_injective, width_mask,
    zipped_divide,
};
pub use linalg_ad_meta::{
    ZirAdKind, ZirAdSite, ZirLinalgOp, ZirLinalgTag, ZirStructuredKind, ad_helper_sym_seed,
};
pub use memory_plan::{
    MEMORY_PLAN_HASH_TAG, MemoryPlanSeedViolation, NodeElisionPlan, RegionElisionPlan, StaticCard,
    StaticMemoryPlan, StaticMemoryPlanStats, StaticPlacement, plan_static_memory,
    plan_static_memory_with_seeds, verify_param_seeds_inductive,
};
pub use memory_plan_arena::{
    ArenaComponent, REGION_ARENA_PLAN_HASH_TAG, RegionArenaPlan, is_arena_fresh_alloc,
    plan_region_arenas, prim_links_heap_values,
};
pub use niche::{
    CANON_F64_NAN_BITS, CanonicalNicheContext, CanonicalNicheKind, CanonicalNichePlan,
    CanonicalScalarKind, MAX_INLINE_NICHE_ATOMS, MAX_NICHED_PTR_ATOMS, classify_canonical_niche,
    int_domain_fits_bounds, is_guaranteed_heap_rc, is_sealed_monomorphic_niche_type,
};
pub use par_bool::collect_branch_outer_captures;
pub use par_fork::{
    DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DagSchedulePlan,
    ParForkEmitSpec, ParForkPlan, WorkQuantum,
};
pub use par_fork_codec::{
    decode_dag_schedule_plan, decode_par_fork_plan, encode_dag_schedule_plan, encode_par_fork_plan,
};
pub use par_fork_hash::{compute_dag_schedule_plan_digest, compute_par_fork_plan_digest};
pub use par_fork_io::{
    MAX_TRANSITIVE_REDUCE_CHUNKS, for_each_par_node_dataflow_edge,
    validate_dag_acyclic_and_transitive_reduced,
};
pub use patch::{
    DynamicDeltaEntry, DynamicPatchSpec, EvalFunctionOverlay, EvalFunctionSlot, PATCH_CODEC_MAGIC,
    PATCH_CODEC_VERSION, PATCH_EVAL_ATOM_EXISTS, PATCH_EVAL_ATOM_MISSING, PATCH_EVAL_ATOM_OOB,
    PATCH_LOWER_HASH_TAG, PATCH_PLAN_HASH_TAG, PatchDomainPrune, PatchEditKind, PatchEditSpec,
    PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal, PatchKeyPresence,
    PatchLoweredIr, PatchOpKind, PatchPlan, PatchPlanError, PatchTargetKind, PatchUpdateOp,
    SplicePlan, compute_patch_lowered_digest, compute_patch_plan_digest,
    compute_splice_plan_digest, decode_patch_plan, decode_splice_plan, encode_patch_plan,
    encode_splice_plan, eval_dynamic_patch_plan, eval_lowered_dynamic_patch_zir,
    eval_lowered_patch_zir, eval_patch_plan, eval_splice_plan, lower_patch_plan_to_zir,
    lower_splice_plan_to_zir, validate_patch_plan, validate_splice_plan,
};
pub use pretty::{format_module, format_summary, parse_module};
pub use rc_borrow::{BorrowPlan, infer_borrows};
pub use rc_dismantle::{
    AggregateOwnershipLayout, FieldSlotInfo, SlotMask, compute_ownership_layout,
};
pub use rc_insert::{
    ModuleRcPlan, NodeRcOps, RcOpStats, RcPlanError, RegionRcPlan, apply_alias_facts,
    plan_module_rc,
};
pub use rc_liveness::{LastUseSite, ModuleLiveness, RegionLiveness, analyze_liveness};
pub use rc_outcomes::{
    CalleeRestituteMap, FuncOutcomeSummary, ModuleOutcomes, RestitutedCallSite, ShellRefill,
    analyze_outcomes, compute_callee_restitute_map,
};
pub use rc_plan::{MemoryPlan, OwnershipMode, ZirGraph, ZirNode, ZirOp, ZirRegion};
pub use rc_reuse::{RcOp, ReuseLayout, ReuseSizeClass, alloc_layout, infer_value_layouts};
pub use rc_verify::verify_rc_balance;
pub use rec::{
    EulerEvalStats, EulerFieldVal, EulerLoweredIr, EulerMemberSpec, EulerNodeId, EulerOpKind,
    EulerScalar, EulerSlotKind, EulerTourPlan, EulerTreeArena, EulerTreeNode, EulerVariantSpec,
    REC_LOWER_HASH_TAG, REC_PLAN_HASH_TAG, RecZirError, StackDepthBound, ZirRecFoldOp, ZirRecMapOp,
    compute_euler_lowered_digest, compute_euler_plan_digest, eval_euler_fold,
    eval_euler_fold_with_stats, eval_euler_map, eval_fused_map_fold, lower_euler_plan_to_zir,
    lower_rec_fold_to_zir, lower_rec_map_to_zir, validate_euler_plan,
};
pub use remap::{
    EmptyLevelPolicy, NodeRemapInfo, ReindexEmitSpec, RemapMoveKind,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZIR_INJECTIVITY_CATALOG_VERSION_V1, ZirCatalogEntry,
    ZirClassesMode, ZirEdgeInvertibility, ZirInjectivityCert, ZirProofGrade, ZirRemapOp,
    ZirWitnessDetail,
};
pub use reuse_loop::{
    ClosureAllocMode, FrameCallableAnalysis, FrameCallableSite, FuncEscapeSummary,
    MAX_NONESCAPING_PARAM_BITS, REFCOUNT_FRAME, REUSE_LOOP_CODEC_MAGIC, REUSE_LOOP_CODEC_VERSION,
    REUSE_LOOP_HASH_TAG, ReuseDispatchKind, ReuseLoopError, ReuseLoopPlan, ReuseLoopStats,
    ReuseScope, ReuseSitePlan, TrmcCandidate, TrmcHoleOp, TrmcLoweredFunc, ValueHoleEvalResult,
    ValueHoleEvalStats, ValueHoleNode, ValueHoleOp, ValueHoleProgram, analyze_frame_callables,
    compute_reuse_loop_digest, decode_reuse_loop_plan, detect_trmc_candidates,
    encode_reuse_loop_plan, eval_trmc_reference, eval_trmc_value_hole,
    eval_trmc_value_hole_in_place, lower_trmc_module, plan_reuse_loop, plan_reuse_loop_with_trmc,
    verify_reuse_loop_plan,
};
pub use scan::{
    AffineElem, AssociativeCombiner, AtomicCombiner, BlellochPhase, ExtInt, FsmMap, MAX_FSM_STATES,
    MAX_MATRIX_DIM, SCAN_LOWER_HASH_TAG, SCAN_PLAN_HASH_TAG, ScanAlgebraicProof, ScanCombineSlot,
    ScanDirection, ScanError, ScanExecutionStrategy, ScanIdentity, ScanLoweredIr, ScanMonoidOp,
    ScanPlan, ScanScalarCarrier, ScanSemiring, SemiringMatrix, affine_identity, apply_affine,
    apply_fsm, apply_matrix, blelloch_scan_monoid, canonical_monoid_identity, compose_affine,
    compose_fsm, compose_matrix, compute_scan_lowered_digest, compute_scan_plan_digest,
    fsm_identity, is_exact_associative_monoid, is_valid_monoid_pair, is_valid_semiring_carrier,
    lower_scan_plan_to_zir, matrix_identity, sequential_scan_monoid, validate_scan_plan,
};
pub use share::{
    FuncShareSummary, PromoteKind, PromoteSite, RcKind, ShareError, ShareMode, SharePlan,
    ShareRoots, ShareStats, analyze_share, verify_share_plan,
};
pub use stream_ir::{
    ARRANGEMENT_KEY_HASH_TAG, ArrangementKey, FusedChainStep, FusedTerminalFold, KeyExtractorOp,
    OrderTag, STREAM_CODEC_MAGIC, STREAM_CODEC_VERSION, STREAM_DEFAULT_OVERFLOW_ATOM,
    STREAM_IR_HASH_TAG, StreamEffect, StreamFoldOp, StreamInjectivityWitness, StreamIrError,
    StreamMapOp, StreamPlan, StreamPredOp, StreamStage, StreamStageId, StreamStageKind,
    WaveScopeDepth, compute_arrangement_key, compute_stage_alpha_digests,
    compute_stream_plan_digest, decode_stream_plan, encode_stream_plan, invertibility_meet,
    preserves_key_uniqueness, remap_stage_inputs, stage_inputs, stage_use_counts,
    validate_stream_plan,
};
pub use theta::{
    THETA_CODEC_MAGIC, THETA_CODEC_VERSION, THETA_LOWER_HASH_TAG, THETA_PLAN_HASH_TAG,
    ThetaBreakTrigger, ThetaCheckpointSlot, ThetaError, ThetaEvalInput, ThetaEvalResult,
    ThetaExitReason, ThetaFrameSnapshot, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaLoweredIr, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStepLocalSpec,
    ThetaStopKind, ThetaStopSpec, ThetaVal, ThetaWavefrontSpec, compute_theta_lowered_digest,
    compute_theta_plan_digest, decode_theta_plan, encode_theta_plan, eval_lowered_theta_zir,
    eval_theta_plan_ref, lower_theta_plan_to_zir, validate_theta_plan,
};
pub use tree_shake::{
    TreeShakeRoots, TreeShakeStats, compute_reachable_funcs, tree_shake_module,
    tree_shake_module_with_interner, tree_shake_with_rc,
};
pub use type_test::{
    TYPE_TEST_SPEC_MAGIC, TypeTestCarrier, TypeTestNode, TypeTestSpec, decode_type_test_spec_value,
    is_type_test_spec_bytes, type_test_spec_bytes,
};
pub use validate::validate_module;
