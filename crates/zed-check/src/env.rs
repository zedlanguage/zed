//! Flat `DenseMap`-backed typing environment ([`TypeEnv`]) and immutable [`TypedUnit`].

#![forbid(unsafe_code)]

mod tx_ops;

use zed_diag::{DiagBag, DiagDoc};
use zed_domains::ScalarDomain;
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId, PatId, TypeId as AstTypeId};
use zed_types::{TypeArena, TypeId};

use crate::atom_fields::AtomFieldTable;
use crate::block_check::{BlockTable, CheckConfig};
use crate::effects::EffectTable;
use crate::intrinsics::IntrinsicCheckConfig;
use crate::tx::{TrialTx, UndoEntry};
use crate::ufcs_buckets::{BucketCacheKey, OverloadBuckets};
pub use crate::{atom_bubble::AtomBubblePolicy, ops_num::type_to_scalar_domain};
use crate::{
    coll_ops::CollectionOp, descent::TerminationTable, diag_constraints::is_refined_domain_type,
    gen_check::GenTable, infer_step::PunSite, interp::InterpHolePlan, join::JoinTable,
    match_sound::PatGuardPlan, order::OrderTable, rec::RecUnitSummary, rec_fold::RecFoldTable,
    record::StructInfo, remap::RemapPlan, remap::RemapTable, repairs::DivZeroOrigin,
    scan::ScanTable, struct_import::StructImportCache,
};

/// Single parameter signature metadata stored on a callable definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamSig {
    /// Interned parameter name.
    pub name: SymId,
    /// Lowered semantic parameter type.
    pub ty: TypeId,
    /// True when a default value expression was supplied on the parameter.
    pub has_default: bool,
    /// Source span of the parameter declaration.
    pub span: Span,
}

/// Lowered callable signature metadata for functions, methods, and prelude funcs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnSig {
    /// Definition handle of this callable.
    pub def_id: DefId,
    /// Interned function or method name.
    pub name: SymId,
    /// Ordered parameter signatures (for methods, `params[0]` is the receiver).
    pub params: Vec<ParamSig>,
    /// Declared or inferred return type (`None` only before body inference finishes).
    pub ret_ty: TypeId,
    /// True when declared as `Type.method(...)`.
    pub is_method: bool,
    /// True only when defined by the compiler standard prelude (`DefKind::Prelude`).
    pub is_prelude: bool,
    /// Declaration source span.
    pub span: Span,
    /// Return-type annotation span when explicitly written.
    pub ret_span: Option<Span>,
}

/// Immutable checking result produced by [`crate::check_unit`] for elaboration and diagnostics.
#[derive(Clone, Debug)]
pub struct TypedUnit {
    /// Checked source facts retained for certificate generation and replay.
    pub contracts: crate::contracts::ContractEvidence,
    /// Checked algebraic `@theory`/`@model`/`#chain`/`@decides` summary (`None` on clean units).
    pub theories: Option<Box<crate::theories_wire::TheoriesWireSummary>>,
    /// Interned semantic type arena.
    pub arena: TypeArena,
    /// Synthesized/checked expression types keyed by `ExprId.0`.
    pub expr_types: DenseMap<u32, TypeId>,
    /// Definition types keyed by [`DefId`].
    pub def_types: DenseMap<DefId, TypeId>,
    /// Selected overload/UFCS callee handles keyed by `ExprId.0`.
    pub selected_calls: DenseMap<u32, DefId>,
    pub(crate) selected_puns: FastHashMap<PunSite, Option<DefId>>,
    /// Lowered `struct` definitions keyed by their [`DefId`].
    pub structs: FastHashMap<DefId, StructInfo>,
    pub(crate) ctor_arg_bubbles: FastHashMap<(ExprId, SymId), AtomBubblePolicy>,
    pub(crate) call_arg_bubbles: FastHashMap<ExprId, Vec<AtomBubblePolicy>>,
    pub(crate) indirect_call_arg_order: FastHashMap<ExprId, Vec<usize>>,
    pub(crate) interp_holes: FastHashMap<ExprId, Vec<InterpHolePlan>>,
    pub(crate) pat_guard_plans: FastHashMap<PatId, PatGuardPlan>,
    pub(crate) atom_fields: AtomFieldTable,
    pub(crate) coll_ops: FastHashMap<ExprId, CollectionOp>,
    pub(crate) is_test_types: FastHashMap<ExprId, TypeId>,
    pub(crate) pat_is_types: FastHashMap<PatId, TypeId>,
    pub(crate) remaps: FastHashMap<ExprId, RemapPlan>,
    pub(crate) remap_wire: crate::keypath_check::RemapWireTable,
    pub(crate) unit_rewrites: FastHashMap<ExprId, crate::unit_rewrite::UnitRewrite>,
    /// Inferred/checked physical unit display strings keyed by [`DefId`].
    pub def_units: FastHashMap<DefId, String>,
    /// Inferred/checked physical unit display strings keyed by [`ExprId`].
    pub expr_units: FastHashMap<ExprId, String>,
    pub(crate) user_facets: FastHashSet<SymId>,
    /// Checked `R7` `rt-compile`, `user-grammar`, and `persist-store` tables.
    pub r7: crate::r7_env::R7TypedState,
    pub(crate) orders: OrderTable,
    pub(crate) scans: ScanTable,
    pub(crate) joins: JoinTable,
    pub(crate) streams: crate::stream_ops::StreamTable,
    pub(crate) gen_plans: GenTable,
    pub(crate) rec_summary: RecUnitSummary,
    pub(crate) rec_fold: RecFoldTable,
    pub(crate) termination: TerminationTable,
    pub(crate) resolved_builtin_spans: FastHashSet<Span>,
    pub(crate) linalg_ad: crate::ad::wire::LinalgAdUnitData,
    /// Compiler-inferred `readsExternal`/`writesExternal` facts (`design/03-06 §6.1`).
    pub effects: EffectTable,
    /// Four-form block classifications (`design/03-02 §2.1`).
    pub blocks: BlockTable,
    /// Structured typed `?` hole records (`design/04-01 §1.1`, `R9-04c`).
    pub typed_holes: Vec<crate::typed_holes::TypedHoleRecord>,
    /// Unified post-check field and method/UFCS member resolution table.
    pub member_resolutions: crate::member_res::MemberResTable,
    /// Structured diagnostics and verified repair options.
    pub diags: DiagBag,
}

impl TypedUnit {
    /// Returns the lowered [`StructInfo`] for struct definition `def`, if any.
    #[must_use]
    pub fn struct_info(&self, def: DefId) -> Option<&StructInfo> {
        self.structs.get(&def)
    }
    /// Returns the checked [`RemapPlan`] for expression `eid`, if any.
    #[must_use]
    pub fn remap_plan(&self, eid: ExprId) -> Option<&RemapPlan> {
        self.remaps.get(&eid)
    }
    /// Returns per-parameter-slot runtime atom-bubbling policies for call `call_id`, if any.
    #[must_use]
    pub fn call_arg_bubbles(&self, call_id: ExprId) -> Option<&[AtomBubblePolicy]> {
        self.call_arg_bubbles.get(&call_id).map(Vec::as_slice)
    }
    /// Returns written-arg-index -> formal-slot permutation for reordered indirect/builtin calls.
    #[must_use]
    pub fn indirect_call_arg_order(&self, call_id: ExprId) -> Option<&[usize]> {
        self.indirect_call_arg_order
            .get(&call_id)
            .map(Vec::as_slice)
    }
    /// Returns the semantic [`TypeId`] assigned to `expr`, if any.
    #[must_use]
    pub fn expr_type(&self, expr: ExprId) -> Option<TypeId> {
        self.expr_types.get(expr.0).copied()
    }
    /// Returns the semantic [`TypeId`] assigned to `def`, if any.
    #[must_use]
    pub fn def_type(&self, def: DefId) -> Option<TypeId> {
        self.def_types.get(def).copied()
    }
    /// Returns the uniquely selected callable [`DefId`] for call/UFCS expression `expr`.
    #[must_use]
    pub fn selected_call(&self, expr: ExprId) -> Option<DefId> {
        self.selected_calls.get(expr.0).copied()
    }
    /// Returns the unified post-check [`crate::MemberResolution`] for member expression `expr`.
    #[must_use]
    pub fn member_resolution(&self, expr: ExprId) -> Option<&crate::member_res::MemberResolution> {
        self.member_resolutions.get(expr)
    }
    /// Returns `true` when checking emitted at least one error-severity diagnostic.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diags.has_errors()
    }
}

/// Explicit mutable checking environment backed by flat `DenseMap` tables and [`TrialTx`].
pub struct TypeEnv {
    pub(crate) codec_facts: crate::codec::surface::CodecFacts,
    /// Hash-consed semantic type arena.
    pub arena: TypeArena,
    /// Base definition types (`DefId -> TypeId`).
    pub def_types: DenseMap<DefId, TypeId>,
    /// Active branch-narrowed type overrides (`DefId -> TypeId`).
    pub narrowed: DenseMap<DefId, TypeId>,
    /// Active scalar refinement domains (`DefId -> ScalarDomain`).
    pub domains: DenseMap<DefId, ScalarDomain>,
    /// Synthesized/checked expression types keyed by `ExprId.0`.
    pub expr_types: DenseMap<u32, TypeId>,
    /// Selected overload/UFCS targets keyed by `ExprId.0`.
    pub selected_calls: DenseMap<u32, DefId>,
    pub(crate) selected_puns: FastHashMap<PunSite, Option<DefId>>,
    /// Lowered callable signatures keyed by [`DefId`].
    pub fn_sigs: FastHashMap<DefId, FnSig>,
    /// `O(1)` lookup from method/function name to all visible UFCS/overload candidates.
    pub ufcs_by_name: FastHashMap<SymId, Vec<DefId>>,
    pub(crate) overload_set_tys: FastHashMap<u32, TypeId>,
    pub(crate) overload_buckets: FastHashMap<BucketCacheKey, OverloadBuckets>,
    /// AST `struct` declaration handles (`DefId -> DeclId`) for lazy/ordered lowering.
    pub struct_ast_decls: FastHashMap<DefId, DeclId>,
    /// `O(1)` lookup from struct name symbol to its `DefId`.
    pub struct_by_name: FastHashMap<SymId, DefId>,
    /// Lowered structural `struct` metadata (`DefId -> StructInfo`).
    pub struct_defs: FastHashMap<DefId, StructInfo>,
    pub(crate) struct_import_cache: StructImportCache,
    pub(crate) ctor_arg_bubbles: FastHashMap<(ExprId, SymId), AtomBubblePolicy>,
    pub(crate) call_arg_bubbles: FastHashMap<ExprId, Vec<AtomBubblePolicy>>,
    pub(crate) interp_holes: FastHashMap<ExprId, Vec<InterpHolePlan>>,
    pub(crate) pat_guard_plans: FastHashMap<PatId, PatGuardPlan>,
    pub(crate) atom_fields: AtomFieldTable,
    pub(crate) coll_ops: FastHashMap<ExprId, CollectionOp>,
    pub(crate) is_test_types: FastHashMap<ExprId, TypeId>,
    pub(crate) pat_is_types: FastHashMap<PatId, TypeId>,
    pub(crate) const_maps: crate::coll_ops::map_guarantee::ConstMapTable,
    pub(crate) r7: crate::r7_env::R7EnvState,
    pub(crate) remaps: RemapTable,
    pub(crate) orders: OrderTable,
    pub(crate) scans: ScanTable,
    pub(crate) joins: JoinTable,
    pub(crate) streams: crate::stream_ops::StreamTable,
    pub(crate) gen_plans: GenTable,
    pub(crate) rec: RecUnitSummary,
    pub(crate) rec_fold: RecFoldTable,
    pub(crate) termination: TerminationTable,
    pub(crate) resolved_builtin_spans: FastHashSet<Span>,
    pub(crate) linalg_ad: crate::ad::wire::LinalgAdUnitData,
    pub(crate) effects: EffectTable,
    pub(crate) blocks: BlockTable,
    pub(crate) config: CheckConfig,
    /// Authority settings for `@intrinsic(...)` declaration checking (`R9-04b`).
    pub intrinsic_config: IntrinsicCheckConfig,
    /// Cycle guard while lowering mutually importing `struct` declarations.
    pub active_structs: FastHashSet<DefId>,
    /// AST type-alias definitions (`DefId -> AstTypeId`) for lazy alias expansion.
    pub type_aliases: FastHashMap<DefId, AstTypeId>,
    /// `O(1)` lookup from type-alias name symbol to its `DefId` (for method receivers).
    pub type_alias_by_name: FastHashMap<SymId, DefId>,
    /// Cached lowered type-alias bodies (`DefId -> TypeId`).
    pub lowered_aliases: FastHashMap<DefId, TypeId>,
    pub(crate) member_bounds: FastHashMap<AstTypeId, TypeId>,
    pub(crate) refined_metas: FastHashMap<AstTypeId, crate::where_refine::ExtraRefinement>,
    pub(crate) alias_refined: FastHashMap<DefId, crate::where_refine::ExtraRefinement>,
    pub(crate) def_refined: FastHashMap<DefId, crate::where_refine::ExtraRefinement>,
    pub(crate) expr_refined: FastHashMap<ExprId, crate::where_refine::ExtraRefinement>,
    pub(crate) param_refined: FastHashMap<(DefId, usize), crate::where_refine::ExtraRefinement>,
    pub(crate) fn_ret_refined: FastHashMap<DefId, crate::where_refine::ExtraRefinement>,
    pub(crate) struct_field_refined:
        FastHashMap<(DefId, SymId), crate::where_refine::ExtraRefinement>,
    pub(crate) bind_refined: FastHashMap<Span, crate::where_refine::ExtraRefinement>,
    /// Declared element type `E` for each top-level `name: Facet(E, V) = ...`.
    pub(crate) user_facet_elem_types: FastHashMap<SymId, TypeId>,
    pub(crate) arrow_shapes: crate::arrow_names::ArrowShapeTable,
    pub(crate) active_fn_def: Option<DefId>,
    /// `O(1)` lookup from `(name, span)` to resolver-allocated `Param`/`Local` `DefId`.
    pub binder_defs: FastHashMap<(SymId, Span), DefId>,
    /// Active lexical `SymId -> DefId` table (undo-tracked for punned args).
    pub scope_syms: FastHashMap<SymId, DefId>,
    pub(crate) def_names: DenseMap<DefId, SymId>,
    pub(crate) narrowed_stack: Vec<DefId>,
    pub(crate) refined_local_stack: Vec<(SymId, DefId)>,
    pub(crate) holes: crate::typed_holes::HoleEnvState,
    pub(crate) member_origins: crate::member_res::MemberOriginState,
    /// `O(1)` lookup for division-by-zero origin spans (feeds verified repairs).
    pub div_origins: FastHashMap<u32, DivZeroOrigin>,
    /// Pre-interned `#divByZero` symbol.
    pub div_by_zero_sym: SymId,
    /// Pre-interned `#divByZero` atom type.
    pub div_by_zero_ty: TypeId,
    /// Pre-interned `#outOfBounds` symbol.
    pub out_of_bounds_sym: SymId,
    /// Pre-interned `#outOfBounds` atom type.
    pub out_of_bounds_ty: TypeId,
    /// Pre-interned `#notFound` symbol.
    pub not_found_sym: SymId,
    /// Pre-interned `#notFound` atom type.
    pub not_found_ty: TypeId,
    /// Pre-interned `#empty` symbol.
    pub empty_sym: SymId,
    /// Pre-interned `#empty` atom type.
    pub empty_ty: TypeId,
    /// Pre-interned `#badEncoding` symbol.
    pub bad_encoding_sym: SymId,
    /// Pre-interned `#badEncoding` atom type.
    pub bad_encoding_ty: TypeId,
    /// Pre-interned `#notFinite` symbol.
    pub not_finite_sym: SymId,
    /// Pre-interned `#notFinite` atom type.
    pub not_finite_ty: TypeId,
    /// Pre-interned `#errs` multi-failure atom symbol.
    pub errs_sym: SymId,
    /// Pre-interned canonical branded `IntervalSet` structural type.
    pub interval_set_ty: TypeId,
    /// Pre-interned structural record type for prelude `MainArgs` (`design/03-06 §6.4`).
    pub main_args_ty: TypeId,
    /// True when the active narrowed branch is statically unreachable.
    pub unreachable: bool,
    /// Collected structured diagnostics (stored as flat `Vec` for `O(1)` tx truncation).
    pub diags: Vec<DiagDoc>,
    /// Undo-trail transaction log.
    tx: TrialTx,
}

impl TypeEnv {
    /// Creates a checking environment seeded from `resolved` and standard prelude signatures.
    #[must_use]
    pub fn new(resolved: &ResolvedUnit, interner: &mut Interner) -> Self {
        let mut env = Self::with_builtins(interner);
        crate::index_resolved_defs(&mut env, resolved, interner);
        crate::ufcs::index_ufcs_candidates(&mut env);
        env
    }

    fn with_builtins(interner: &mut Interner) -> Self {
        let mut b = crate::prelude_seed::init_env_builtins(interner);
        let r7 = crate::r7_env::R7EnvState::init(&mut b.arena, interner);
        Self {
            arena: b.arena,
            codec_facts: Default::default(),
            linalg_ad: Default::default(),
            def_types: DenseMap::new(),
            narrowed: DenseMap::new(),
            domains: DenseMap::new(),
            expr_types: DenseMap::new(),
            selected_calls: DenseMap::new(),
            selected_puns: FastHashMap::default(),
            fn_sigs: FastHashMap::default(),
            ufcs_by_name: FastHashMap::default(),
            overload_set_tys: FastHashMap::default(),
            overload_buckets: FastHashMap::default(),
            struct_ast_decls: FastHashMap::default(),
            struct_by_name: FastHashMap::default(),
            struct_defs: FastHashMap::default(),
            struct_import_cache: StructImportCache::default(),
            ctor_arg_bubbles: FastHashMap::default(),
            call_arg_bubbles: FastHashMap::default(),
            interp_holes: FastHashMap::default(),
            pat_guard_plans: FastHashMap::default(),
            atom_fields: AtomFieldTable::new(interner),
            coll_ops: FastHashMap::default(),
            const_maps: Default::default(),
            is_test_types: FastHashMap::default(),
            pat_is_types: FastHashMap::default(),
            r7,
            remaps: b.remaps,
            orders: OrderTable::new(),
            scans: ScanTable::new(),
            joins: JoinTable::new(interner),
            streams: b.streams,
            gen_plans: b.gen_plans,
            rec: RecUnitSummary::default(),
            rec_fold: RecFoldTable::default(),
            termination: TerminationTable::default(),
            resolved_builtin_spans: FastHashSet::default(),
            effects: EffectTable::default(),
            blocks: BlockTable::default(),
            config: CheckConfig::default(),
            intrinsic_config: IntrinsicCheckConfig::default(),
            active_structs: FastHashSet::default(),
            type_aliases: FastHashMap::default(),
            type_alias_by_name: FastHashMap::default(),
            lowered_aliases: FastHashMap::default(),
            member_bounds: FastHashMap::default(),
            refined_metas: FastHashMap::default(),
            alias_refined: FastHashMap::default(),
            def_refined: FastHashMap::default(),
            expr_refined: FastHashMap::default(),
            param_refined: FastHashMap::default(),
            fn_ret_refined: FastHashMap::default(),
            struct_field_refined: FastHashMap::default(),
            bind_refined: FastHashMap::default(),
            user_facet_elem_types: FastHashMap::default(),
            arrow_shapes: crate::arrow_names::ArrowShapeTable::new(interner.intern("_")),
            active_fn_def: None,
            binder_defs: FastHashMap::default(),
            scope_syms: FastHashMap::default(),
            def_names: DenseMap::new(),
            narrowed_stack: Vec::new(),
            refined_local_stack: Vec::new(),
            holes: crate::typed_holes::HoleEnvState::default(),
            member_origins: crate::member_res::MemberOriginState::default(),
            div_origins: FastHashMap::default(),
            div_by_zero_sym: b.atoms[0].0,
            div_by_zero_ty: b.atoms[0].1,
            out_of_bounds_sym: b.atoms[1].0,
            out_of_bounds_ty: b.atoms[1].1,
            not_found_sym: b.atoms[2].0,
            not_found_ty: b.atoms[2].1,
            empty_sym: b.atoms[3].0,
            empty_ty: b.atoms[3].1,
            bad_encoding_sym: b.atoms[4].0,
            bad_encoding_ty: b.atoms[4].1,
            not_finite_sym: b.atoms[5].0,
            not_finite_ty: b.atoms[5].1,
            errs_sym: b.errs_sym,
            interval_set_ty: b.interval_set_ty,
            main_args_ty: b.main_args_ty,
            unreachable: false,
            diags: Vec::new(),
            tx: TrialTx::new(),
        }
    }

    /// Looks up the resolver [`DefId`] for a parameter or local binder by `(name, span)`.
    #[must_use]
    pub fn binder_def(&self, name: SymId, span: Span) -> Option<DefId> {
        self.binder_defs.get(&(name, span)).copied()
    }

    /// Binds `sym -> def` in the active lexical scope (undo-tracked by `TrialTx`).
    pub fn bind_scope_sym(&mut self, sym: SymId, def: DefId) {
        let prev = self.scope_syms.insert(sym, def);
        self.tx.record(UndoEntry::ScopeSym { sym, prev });
        let is_ref = |&ty| is_refined_domain_type(&self.arena, ty);
        if self.tx.is_active() {
            self.holes.local_scope_stack.push((sym, def));
            if self.def_types.get(def).is_some_and(is_ref) {
                self.refined_local_stack.push((sym, def));
            }
        }
    }

    /// Resolves the innermost lexically visible [`DefId`] for `sym`, if any.
    #[must_use]
    pub fn lookup_scope_sym(&self, sym: SymId) -> Option<DefId> {
        self.scope_syms.get(&sym).copied()
    }

    /// Returns the effective type of `def` (branch narrowing if active, else base type).
    #[must_use]
    pub fn effective_type(&self, def: DefId) -> Option<TypeId> {
        self.narrowed
            .get(def)
            .copied()
            .or_else(|| self.def_types.get(def).copied())
    }

    /// Returns the active [`ScalarDomain`] for `def`, derived from its type when absent.
    #[must_use]
    pub fn scalar_domain(&self, def: DefId) -> ScalarDomain {
        self.domains.get(def).cloned().unwrap_or_else(|| {
            self.effective_type(def).map_or(ScalarDomain::Top, |ty| {
                type_to_scalar_domain(&self.arena, ty)
            })
        })
    }

    /// Consumes this session and returns the immutable [`TypedUnit`].
    #[must_use]
    pub fn into_typed_unit(self) -> TypedUnit {
        let mut diags = DiagBag::new();
        self.diags.into_iter().for_each(|d| diags.push(d));
        let mut linalg_ad = self.linalg_ad;
        linalg_ad.trusted_prelude_start = self.intrinsic_config.trusted_prelude_start;
        TypedUnit {
            contracts: Default::default(),
            theories: None,
            arena: self.arena,
            expr_types: self.expr_types,
            def_types: self.def_types,
            selected_calls: self.selected_calls,
            selected_puns: self.selected_puns,
            structs: self.struct_defs,
            ctor_arg_bubbles: self.ctor_arg_bubbles,
            call_arg_bubbles: self.call_arg_bubbles,
            indirect_call_arg_order: self.arrow_shapes.indirect_call_arg_order,
            interp_holes: self.interp_holes,
            pat_guard_plans: self.pat_guard_plans,
            atom_fields: self.atom_fields,
            coll_ops: self.coll_ops,
            is_test_types: self.is_test_types,
            pat_is_types: self.pat_is_types,
            remaps: self.remaps.plans,
            remap_wire: self.remaps.wire,
            unit_rewrites: FastHashMap::default(),
            def_units: FastHashMap::default(),
            expr_units: FastHashMap::default(),
            user_facets: FastHashSet::default(),
            r7: self.r7.into_typed(),
            orders: self.orders,
            scans: self.scans,
            joins: self.joins,
            streams: self.streams,
            gen_plans: self.gen_plans,
            rec_summary: self.rec,
            rec_fold: self.rec_fold,
            termination: self.termination,
            resolved_builtin_spans: self.resolved_builtin_spans,
            linalg_ad,
            effects: self.effects,
            blocks: self.blocks,
            typed_holes: self.holes.records,
            member_resolutions: self.member_origins.table,
            diags,
        }
    }
}
