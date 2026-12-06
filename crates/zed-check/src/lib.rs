//! Local bidirectional R1 type checker, occurrence narrowing, failure-atom
//! bubbling, overload/UFCS resolution, and verified surface repair synthesis.
//!
//! All state is passed explicitly through [`TypeEnv`] with an `O(edits)`
//! undo-log [`TrialTx`]—zero global caches, zero interior mutability, zero
//! native AST recursion, and zero Unicode diagnostic sentinels.

#![forbid(unsafe_code)]

pub mod ad;
pub mod algebras;
mod atom_bubble;
pub mod block_check;
pub mod call_bound;
pub mod calls;
mod calls_builtin;
mod calls_match;
pub mod codec;
mod coll_methods;
mod coll_ops;
mod coll_seq;
pub mod compat;
pub mod cone;
mod cone_walk;
pub mod descent;
pub mod diag;
pub mod diag_constraints;
pub mod effects;
pub mod elab;
pub mod env;
pub mod error_bounds;
pub mod facet;
pub mod failure;
mod failure_else;
pub mod fix_check;
#[path = "gen.rs"]
pub mod gen_check;
pub mod group;
mod group_as_into;
mod group_parse;
pub mod infer;
mod infer_call;
mod infer_ctrl;
pub mod infer_decl;
mod infer_else;
mod infer_local_decl;
mod infer_step;
pub mod interp;
pub mod introspect;
pub mod join;
pub mod layout;
pub mod linalg;
pub mod lit;
mod match_bind;
mod match_check;
mod match_or;
mod match_pat;
mod match_repairs;
mod match_sound;
mod match_sound_rec;
pub mod narrow;
mod narrow_arith;
mod narrow_float;
pub mod ops;
mod ops_num;
pub mod order;
pub mod ports;
mod ports_consume;
pub mod rec;
pub mod rec_fold;
pub mod record;
mod record_ctor;
mod record_expr;
pub mod remap;
mod remap_filter;
mod remap_lit;
mod remap_ops;
mod remap_topdown;
pub mod repairs;
pub mod scan;
pub mod tensor;
pub mod tx;
pub mod ty_lower;
pub mod ufcs;
mod ufcs_buckets;
mod ufcs_coherence;
pub mod unit_check;
pub mod where_refine;
pub mod witness;

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, DefKind, PreludeConfig, ResolveError, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::{ParseOutput, parse_module};
use zed_types::TypeId;

pub use ad::{
    AdCheckError, AdShape, CheckedJvpSite, DiffClass, E_AD_ARITY_MISMATCH, E_AD_IMPURE_CALLEE,
    E_AD_NON_DIFFERENTIABLE_CALLEE, E_AD_NON_DIFFERENTIABLE_TYPE, E_AD_SHAPE_MISMATCH,
    E_AD_TANGENT_MISMATCH, E_AD_UNIT_MISMATCH, JvpCheckRequest, JvpTypedCall, JvpUnitMode,
    JvpUnitReport, check_jvp_call, check_jvp_shapes, check_jvp_units, check_unit_jvp_calls,
    classify_differentiability, jvp_curried_type, tangent_space_type,
};
pub use algebras::{
    AlgebraBinOp, AlgebraFlags, AlgebraType, AlgebraUnaryOp, AstAlgebraCheckReport, AstBindingType,
    CdInt, CdRat, DivisionAlgebraKind, E_ALG_CARRIER_MISMATCH, E_ALG_FLOAT_LAW_REASSOC,
    E_ALG_INT_DOMAIN, E_ALG_INVALID_OP, E_ALG_NONASSOC_REDUCTION, E_ALG_NONCOMMUTATIVE_DIV,
    E_ALG_REAL_DOMAIN_NO_COMPLEX, E_ALG_UNIT_MISMATCH, ElementaryCallResult, ElementaryFn,
    ExactIntOp, HurwitzCheck, ReductionDecision, ReductionKind, ReductionOp, ScalarCarrier,
    algebra_flags, check_algebra_binary, check_algebra_unary, check_ast_algebras,
    check_component_units, check_elementary_call, check_exact_int_domain_call,
    check_reassociation_allowed, check_reduction_op, embed_same_carrier, exact_ilog, exact_ilog2,
    exact_iroot, exact_isqrt, verify_hurwitz_int, verify_hurwitz_rat,
};
pub use atom_bubble::AtomBubblePolicy;
pub use block_check::{
    BlockForm, BlockTable, BranchShape, CheckConfig, E_BRANCH_BINDING_MISMATCH,
    E_BRANCH_SHAPE_MISMATCH, E_DEAD_EFFECTLESS_BLOCK, E_EMPTY_BLOCK_VALUE,
    E_MULTIPLE_BARE_EXPRESSIONS, E_UNMASKED_BLOCK_BINDING,
};
pub use call_bound::{CallBound, MemoryVerdict};
pub use codec::{
    CheckedViaPort, CodecClass, CodecCountUnit, CodecDiagnosticPos, CodecErrorMask,
    CodecFailureTypes, CodecProofRoute, CodecSpec, E_CODEC_CONTRACT, InvertibilityTier,
    LayerOffsetMap, OffsetMapError, OffsetSegment, OffsetStack, OpenRuleFrame, PortStreamType,
    ViaViewCheck, build_codec_failure_types, check_codec_class_requirement, check_port_via_codec,
    check_via_out_push, compose_codec_chain, compose_codec_then, is_standard_codec_failure_atom,
};
pub use compat::{CheckError, CheckSession, CheckedExpr};
pub use cone::{
    CheckStepOutput, DiscoveredPe, DynamicDemand, GuardDecision, KnownFacts, PePromotionKind,
    PendingPeBarrier, check_expr_frontier, check_guard_frontier, const_val_to_type,
    extract_singleton_const, find_pending_barriers,
};
pub use descent::{
    CycleWitness, CycleWitnessReason, DefTerminationVerdict, DescentOrigin, E_INVALID_FUEL,
    E_INVALID_MEASURE, E_PREALLOCATED_UNBOUNDED, E_TOTAL_UNPROVED_TERMINATION, EndingVerdict,
    LexRankLevel, LexRankSlot, SizeChangeEdge, SizeChangeGraph, SizeRel, TerminationProofKind,
    TerminationTable,
};
pub use effects::{EffectTable, ExternalEffects, analyze_unit_effects};
pub use elab::{
    ElabError, ElaboratedAsInto, ElaboratedUnit, KernelOracle, elaborate_checked,
    elaborate_module_source, elaborate_unit_checked, lower_as_into_to_zir_and_kernel,
    lower_cert_to_zir, lower_type_to_edge_fact,
};
pub use env::{FnSig, ParamSig, TypeEnv, TypedUnit};
pub use facet::{
    AttachmentResolution, AttachmentSite, CheckerStageProfile, E_FACET_CHECKER_STAGE,
    E_FACET_DUPLICATE_CONFLICT, E_FACET_INVALID_TARGET, E_FACET_INVALID_WITHOUT,
    E_FACET_LAW_VIOLATION, E_FACET_REDUCTION_NON_MONOTONE, ExportEntry, FacetLawKind,
    FiniteFacetSpec, LawCounterexample, ProofGrade, ReductionReport, apply_reductions,
    apply_type_change, apply_without_checked, attach_checked, attach_checked_with_validator,
    check_extension_stage, evidence_licenses_rewrite, is_reduction_monotone,
    validate_and_resolve_attachment, validate_export_repeatable_set, verify_facet_laws,
    verify_reduction_laws,
};
pub use fix_check::{
    E_FIX_NON_MONOTONE, FixClassification, FixDomainKind, GenForceReason, IterationOrder,
    classify_loop_iteration_order,
};
pub use gen_check::{
    BindingNodeInput, BoundFacetValidation, Boundary1D, BoundaryCollision, BoundaryCoverageResult,
    BoundaryReadReason, BreakCheckpointPlan, BreakDagInput, BreakNodeInput, CheckpointLevel,
    ClosedFormLen, DisjointnessProof, E_GEN_BOUNDARY_COLLISION, E_GEN_BREAK_INVALID,
    E_GEN_CARRY_FORWARD_KEYED, E_GEN_FORWARD_READ, E_GEN_GUARD_NOT_BOOL, E_GEN_INITIAL_SCOPE,
    E_GEN_INVALID_BOUND_FACET, E_GEN_MISSING_BOUNDARY, E_GEN_NON_DISJOINT_MUT,
    E_GEN_PIECEWISE_COLLISION, E_GEN_PRIMED_READ, E_GEN_SELF_LOOP_FIELD, E_GEN_UNBOUNDED_FRAMES,
    E_GEN_UNBOUNDED_LOOKBACK, E_GEN_UNPRIMED_LOOP_PUSH, E_GEN_UNUPDATED_RECURRENCE, ExclusiveArm,
    GenLoopPlan, GenTable, GenVarPlan, GuardPlan, GuardPos, IndexedDefKey, IndexedDefPlan,
    MultiDimBoundary, MultiDimObligation, MultiDimRead, MustAssignResult, NonKeyMutViolation,
    PiecewiseCollision, PiecewiseDomain, RelativeOffset, RetentionWindow, SelfRead1D,
    StepCountKind, StepCountPlan, StepLocalPlan, UncoveredRead1D, analyze_must_assign,
    check_1d_boundary_collisions, check_1d_boundary_coverage, check_multi_dim_boundaries,
    check_piecewise_disjointness, compute_break_checkpoints, find_non_key_mut_calls,
    validate_bound_facet,
};
pub use group::{
    AsIntoClause, CheckedAsInto, IntoKeyLevel, LevelNameSource, MorphismLevel,
    check_as_into_source, infer_nested_morphism, parse_as_into_clause, peel_morphism_levels,
    propagate_level_names, reduction_op_word,
};
pub use infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
pub use infer_ctrl::wild::{has_explicit_loose_atoms, tuple_slot_has_loose_atoms};
pub use introspect::{
    ArmCheckResult, CallableOperand, ConstraintsCell, DeclRefMeta, DoubleColonCategory,
    E_INTROSPECT_CYCLIC_CELL, E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_GENERIC_ARM_ERROR,
    E_INTROSPECT_GENERIC_SIGNATURE, E_INTROSPECT_NON_SUBTERM_REC, E_INTROSPECT_STAGE_VIOLATION,
    E_INTROSPECT_UNENUMERABLE, EntailmentVerdict, EnumValue, EvalStage, FieldDesc, IntrospectMeta,
    IntrospectShape, IntrospectStage, IntrospectiveGenericDef, IntrospectiveInstantiation,
    MemberAccessKind, NotReadableReason, ParamDesc, ParamKind, ZirNodeKindView, ZirRef,
    ZirRefReadability, ZirView, check_introspective_generic, classify_double_colon_read,
    collect_regular_subterms, extract_constraints_cell, read_callable_residual, read_callable_zir,
    read_constraints_checked, read_decl_name, read_level_names, read_type_fields,
    read_type_members, read_type_shape, read_type_values, validate_callable_introspect_operand,
};
pub use tensor::{
    AstTensorCheckReport, E_TENSOR_BINARY_MUL, E_TENSOR_CARRIER_ERROR, E_TENSOR_CROSS_DIM,
    E_TENSOR_INVALID_DIM, E_TENSOR_LEVEL_UNIT_ERROR, E_TENSOR_NONLINEAR_OBLIGATION,
    E_TENSOR_SHAPE_MISMATCH, EntrywiseOp, LevelUnitMap, LoweredTensorType, ScalarScaleOp,
    SizeVarScope, TensorCarrier, TensorType, check_ast_tensor_shapes,
    check_tensor_binary_mul_rejected, check_tensor_cross, check_tensor_dot, check_tensor_entrywise,
    check_tensor_inv, check_tensor_matmul, check_tensor_neg, check_tensor_norm,
    check_tensor_scalar_scale, check_tensor_solve, lower_shape_dim_expr, lower_shape_dims,
    lower_sized_array_type, shape_error_to_diag, shape_to_morphism_type_id,
};
pub use where_refine::{
    E_INTERFACE_CONTRACT_VIOLATION, E_WHERE_ALWAYS_FAILING, E_WHERE_FORWARD_REF,
    E_WHERE_INVALID_PREDICATE, E_WHERE_REFINEMENT_UNPROVED, ImplicationStore, InterfaceContract,
    InterfaceFieldContract, OpaqueAtom, OpaqueAtomId, OpaqueFormula, ProviderField, ProviderModel,
    RefineCoercionOutcome, RefinedType, RefinementFailure, RefinementScope, RepairKind,
    RepairOption, WhereBinOp, WhereExpr, WhereUnaryOp, are_refined_disjoint,
    check_provider_conformance, check_refine_coercion, check_refined_subtype,
    compute_opaque_atom_id, derive_outer_bound, normalize_where_refinement, refined_cover_base,
    validate_interface_defaults, validate_refinement_scope,
};
/// Checks a complete parsed and resolved compilation unit, returning an
/// immutable [`TypedUnit`] including checked generation loops and top-level
/// indexed definitions.
#[must_use]
pub fn check_unit(
    ast: &zed_syntax::ast::AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    source: Option<&str>,
) -> TypedUnit {
    check_unit_with_config(
        ast,
        top_decls,
        resolved,
        interner,
        source,
        CheckConfig::default(),
    )
}

/// Checks a complete parsed and resolved compilation unit using explicit
/// [`CheckConfig`] (e.g. [`CheckConfig::UNIFORM_BLOCKS`]).
#[must_use]
pub fn check_unit_with_config(
    ast: &zed_syntax::ast::AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    source: Option<&str>,
    config: CheckConfig,
) -> TypedUnit {
    let mut typed =
        infer_decl::check_unit_with_config(ast, top_decls, resolved, interner, source, config);
    gen_check::check_top_level_indexed_defs(&mut typed, ast, top_decls, resolved, interner, source);
    typed
}

/// Runs all unit-wide post-body static analyses on `env` after declaration
/// checking finishes: negative-recursive call collection, `loop`/`fix` order
/// classification, `@total`/`@fuel`/`@measure`/`@preallocated` termination and
/// static-memory checking, and overload coherence.
pub fn run_unit_post_checks(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[zed_syntax::ast::DeclId],
    fuel_exhaust_sym: SymId,
) {
    rec::collect_negative_rec_call_sites(env, inputs, top_decls);
    fix_check::classify_unit_loops(env, inputs, top_decls);
    descent::analyze_unit_termination(env, inputs, top_decls, fuel_exhaust_sym);
    check_unit_overload_coherence(env, inputs);
}

/// Checks top-level indexed definitions (`arr[i in ...] = ...`) and refreshes
/// dependent top-level declarations on an already-built [`TypedUnit`].
pub fn check_top_level_indexed_defs_unit(
    typed: &mut TypedUnit,
    ast: &zed_syntax::ast::AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    source: Option<&str>,
) {
    gen_check::check_top_level_indexed_defs(typed, ast, top_decls, resolved, interner, source);
}
pub use order::{
    ChunkByCertificate, ChunkByGrouping, E_UNPROVED_KEY_ORDER, Monotonicity, OrderDir, OrderKeyId,
    OrderRelation, RangeSliceKind, RangeSlicePlan, SeqOrderFact, SeqOrderPlan, SliceByKeyCheck,
    SliceByKeyDiagCtx, SortPruningDecision, SortPruningPlan, SortRequest, canonicalize_key_expr,
    check_slice_by_key_requirement, classify_key_expr_monotonicity,
    classify_piecewise_monotonicity, classify_witness_monotonicity, discharge_sort_pruning,
    propagate_monotone_order, synthesize_chunk_by_cert,
};
pub use ports::{
    Commutes, E_PORT_CONTRACT, E_UNCONSUMED_RESOURCE, MustConsumeDecl, PortCommitStrength,
    PortDirection, PortFailureAction, PortKind, PortOverflowPolicy, PortSpec, PureRegionKind,
    PushAckCheck, check_port_descriptor, check_port_purity, check_push_ack_bubbling,
    check_retry_or_hedge_allowed, check_zir_must_consume, parse_must_consume_facet,
};
pub use rec::{
    E_REC_BUDGET_EXCEEDED, E_REC_NON_CONTRACTIVE, E_REC_NON_MONOTONE, E_REC_NON_REGULAR, FnSccInfo,
    NonTotalCallSite, NonTotalReason, RecTypeSccInfo, RecUnitSummary, StructFieldSplitInfo,
    lower_all_type_sccs,
};
pub use rec_fold::{
    E_REC_FOLD_ALG_MISMATCH, E_REC_FOLD_INELIGIBLE, E_REC_FOLD_MISSING_MEMBER,
    E_REC_MAP_INELIGIBLE, FunctorLawFlags, RecFoldMemberAlg, RecFoldPlan, RecMapParamTransform,
    RecMapPlan,
};
pub use record::{
    StructFieldInfo, StructInfo, check_struct_defaults, lower_all_structs, register_struct_decl,
    resolve_named_receiver_ty,
};
pub use remap::{
    CollShape, ConservationOutcome, RemapOpKind, RemapPlan, build_widen_certificate,
    check_truncate_conservation, extract_collection_shape, type_empty_level_filter,
};
pub use scan::{
    CheckedScanPlan, E_SCAN_MISSING_IDENTITY, E_SCAN_NON_ASSOCIATIVE, E_SCAN_UNLIFTED_ATOMS,
    ScanMethodKind, ScanOrderInputs, ScanRefusalReason, ScanStrategyOverride, ScanSynthCtx,
    derive_scan_output_order, finite_state_cardinality, parse_scan_method_name,
    scalar_carrier_of_type, synthesize_scan_combiner,
};
pub use tx::{TrialTx, TxMark, UndoEntry};
pub use ty_lower::{lower_builtin_type_name, lower_type};
pub use ufcs::index_ufcs_candidates;
pub use ufcs_coherence::check_unit_overload_coherence;
pub use unit_check::{
    AssumedFlagOp, AssumedUnitPosition, AstUnitCheckReport, BinaryUnitOp, CheckedComparison,
    CheckedConversion, CheckedRescale, CheckedUnitExpr, CheckedUnitFn, E_UNIT_ASSUMED_POSITION,
    E_UNIT_COMPARISON_REJECTED, E_UNIT_CONVERSION_REJECTED, E_UNIT_DUPLICATE_CONFLICT,
    E_UNIT_INVALID_TEXT, E_UNIT_INVALID_WITHOUT, E_UNIT_MISMATCH, E_UNIT_POLYMORPHIC_ERROR,
    E_UNIT_RESCALE_REJECTED, E_UNIT_USER_FACET_LAW, FacetReadStage, InstantiatedCall,
    PolyParamSpec, PolyUnitScheme, PolyUnitType, PolyUnitUnifier, QuantityType, RescaleSite,
    TernaryUnitOp, UnaryUnitOp, UnitArena, UnitCheckContext, UnitCheckEnv, UnitCheckMode,
    UnitDeclAnnotation, UnitExpr, UnitExprId, UnitFnDecl, UnitFnParam, UnitFnParamDecl, UnitFnSig,
    UnitOrigin, UnitStructField, UnitStructSig, UserFacetChecker, VerifiedFacetRecord,
    check_arg_rescale, check_ast_unit_annotations, check_binary_op, check_decl_unit_spec,
    check_explicit_to, check_fn_sig_subtype, check_len_refinement, check_range_bounds,
    check_ternary_op, check_unary_op, check_unit_comparison, check_unit_expr, check_unit_fn_decl,
    check_with_units, check_without_units, fn_param_subtype_ok, fn_return_subtype_ok,
    instantiate_poly_call, propagate_assumed_flag,
};
pub use witness::{
    E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, InjectiveFnInfo, InjectivityCertificate,
    KeyMapCheckResult, LambdaCheckInputs, UniqueFieldInfo, WitnessContext, check_key_lambda,
    check_key_map_expr, collect_injective_annots, hash_witness_certificate, type_to_key_domain,
};

/// Builds the standard prelude augmented with built-in collection type names
/// (`Map`, `Set`, `Range`, `Vec`), constructors (`Map`, `Set`, `Bytes`), and
/// calculus-register remap/partition built-ins (`classes`, `reindex`, `discard`,
/// `discardTopDown`).
#[must_use]
pub fn standard_prelude_with_collections(interner: &mut Interner) -> PreludeConfig {
    let mut prelude = PreludeConfig::standard(interner);
    for name in ["Map", "Set", "Range", "Vec", "Seq", "NaN"] {
        prelude.types.push(interner.intern(name));
    }
    for name in [
        "Map",
        "Set",
        "Bytes",
        "Seq",
        "classes",
        "reindex",
        "discard",
        "discardTopDown",
        "joinN",
        "zipN",
        "intervalJoin",
        "rangeUnion",
        "rangeIntersect",
        "rangeDiff",
        "join3",
        "diff",
        "bitXor",
        "bitAnd",
        "bitOr",
        "shl",
        "shr",
    ] {
        prelude.funcs.push(interner.intern(name));
    }
    prelude
}

pub(crate) fn index_resolved_defs(env: &mut TypeEnv, resolved: &ResolvedUnit, interner: &Interner) {
    for (id, info) in resolved.defs.iter_enumerated() {
        let _ = env.def_names.insert(id, info.name);
        if matches!(info.kind, DefKind::Param | DefKind::Local | DefKind::Value) {
            env.binder_defs.insert((info.name, info.span), id);
        } else if matches!(info.kind, DefKind::Prelude { is_func: true })
            && let Some(n) = interner.resolve(info.name)
        {
            seed_prelude_func(env, id, info.name, n, info.span);
        }
    }
}

pub(crate) fn seed_prelude_func(
    env: &mut TypeEnv,
    def_id: DefId,
    sym: SymId,
    name: &str,
    span: Span,
) {
    let a = &mut env.arena;
    let (int_ty, f64_ty, f32_ty, str_ty, any_ty, unit_ty) =
        (a.int_ty, a.f64_ty, a.f32_ty, a.str_ty, a.any, a.unit);
    let non_neg_int = a.int_interval(Interval::at_least(Int::zero()));
    let num_ty = a.union([int_ty, a.rat_ty, f64_ty, f32_ty]);
    let (arr_any, set_any, map_any, rng_any) = (
        a.array(any_ty),
        a.set(any_ty),
        a.map(any_ty, any_ty),
        a.range(any_ty),
    );
    let len_arg = a.union([arr_any, set_any, map_any, rng_any, str_ty, a.bytes_ty]);

    let (param_tys, ret_ty): (Vec<TypeId>, TypeId) = match name {
        "abs" => (vec![int_ty], non_neg_int),
        "min" | "max" | "bitXor" | "bitAnd" | "bitOr" => (vec![int_ty, int_ty], int_ty),
        "shl" | "shr" => (vec![int_ty, non_neg_int], int_ty),
        "len" => (vec![len_arg], non_neg_int),
        "round" | "floor" | "ceil" | "trunc" => (vec![f64_ty], int_ty),
        "show" => (vec![any_ty], str_ty),
        "print" => (vec![any_ty], unit_ty),
        "int" => (vec![num_ty], int_ty),
        "f64" => (vec![num_ty], f64_ty),
        "f32" => (vec![num_ty], f32_ty),
        "Utf8String" => (vec![str_ty], str_ty),
        _ => return,
    };
    let fn_ty = env.arena.func(param_tys.iter().copied(), ret_ty);
    let params: Vec<ParamSig> = param_tys
        .into_iter()
        .map(|ty| ParamSig {
            name: sym,
            positional: true,
            ty,
            has_default: false,
            span,
        })
        .collect();
    let _ = env.def_types.insert(def_id, fn_ty);
    env.fn_sigs.insert(
        def_id,
        FnSig {
            def_id,
            name: sym,
            params,
            ret_ty,
            is_method: false,
            is_prelude: true,
            span,
            ret_span: None,
        },
    );
}

/// End-to-end pure convenience pipeline: parses `source`, resolves names against
/// the standard Zed prelude, and runs [`check_unit`], returning all three
/// immutable outputs.
#[must_use]
pub fn check_module_source(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> (ParseOutput, ResolvedUnit, TypedUnit) {
    check_module_source_with_config(file, source, interner, CheckConfig::default())
}

/// End-to-end pure convenience pipeline with explicit [`CheckConfig`].
#[must_use]
pub fn check_module_source_with_config(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    config: CheckConfig,
) -> (ParseOutput, ResolvedUnit, TypedUnit) {
    let parsed = parse_module(file, source, interner);
    let prelude = standard_prelude_with_collections(interner);
    let mut resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        interner,
        Some(source),
        config,
    );
    resolved.errors.retain(|err| {
        !matches!(
            err,
            ResolveError::UnresolvedName { span, .. }
                if typed.resolved_builtin_spans.contains(span)
        )
    });
    (parsed, resolved, typed)
}
