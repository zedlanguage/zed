//! Flat owning arena AST with `Copy` `u32` handles for Zed L0–L2+ syntax.
//!
//! Zero `Box<Expr>` recursion and zero `Rc`/`Arc`: dropping an [`AstArena`]
//! frees flat `Vec` buffers in `O(1)` stack space, eliminating mutual-recursion
//! `Drop` stack overflows by construction.

mod decl;
mod dot_assign;
mod expr;
#[path = "gen.rs"]
mod gen_ast;
mod gen_dot;
mod gen_walk;
mod gen_walk_expr;
mod spec_meta;
mod ty_pat;

use zed_intern::SymId;
use zed_span::Span;

pub use decl::{
    Annot, BindTarget, Decl, ImportKind, InterfaceMember, PushTarget, Stmt, StructField, TestCase,
    TypeParamDecl,
};
pub use dot_assign::{BindDestructShape, DotBindMeta, IfStyle, RecDestructField, SyntaxMode};
pub use expr::{
    BinOp, CallArg, DisplayExpr, ElseArm, Expr, FieldUpdate, ForGen, MatchArm, ParBoolOp, Param,
    RangeKind, RecordField, SortDir, StringPart, UnaryOp,
};
pub use gen_ast::{
    BoundaryItem, FrameLookbackSite, GenVarUpdate, GenVarUpdateKind, IndexKey, InitTarget,
    InitialInfo, LoopKind, LoopSyntaxSummary, StepLocalInfo, StopKind, StopSite,
    analyze_loop_syntax, extract_mut_root_var, is_primed_name, primed_base_name,
};
pub use gen_dot::{DotLoopSyntaxSummary, analyze_loop_syntax_ext};
pub use spec_meta::StructLaw;
pub use ty_pat::{
    ArrowParam, BracketRefineItem, FloatClass, MeasureConstraint, Pat, PatField, RefineCmpOp,
    RefineMeasure, ShapeDim, Type, TypeArg, TypeBound, TypeFacet, TypeField, TypeWhereRefine,
};

/// Compact `Copy` handle for an [`Expr`] node in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub u32);

/// Compact `Copy` handle for a [`Type`] node in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub u32);

/// Compact `Copy` handle for a [`Pat`] node in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PatId(pub u32);

/// Compact `Copy` handle for a [`Stmt`] node in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StmtId(pub u32);

/// Compact `Copy` handle for a [`Decl`] node in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeclId(pub u32);

/// Flat owning arena storing all AST nodes and parallel span tables.
#[derive(Clone, Debug, Default)]
pub struct AstArena {
    exprs: Vec<Expr>,
    expr_spans: Vec<Span>,
    types: Vec<Type>,
    type_spans: Vec<Span>,
    pats: Vec<Pat>,
    pat_spans: Vec<Span>,
    stmts: Vec<Stmt>,
    stmt_spans: Vec<Span>,
    decls: Vec<Decl>,
    decl_spans: Vec<Span>,
    import_pin_annots: Vec<(DeclId, SymId)>,
    struct_grammars: Vec<(DeclId, SymId)>,
    type_matching_grammars: Vec<(TypeId, SymId)>,
    array_type_dims: Vec<(TypeId, Vec<ShapeDim>)>,
    arrow_domain_upper: Vec<(TypeId, TypeId)>,
    any_tuple_types: Vec<TypeId>,
    any_payload_atoms: Vec<TypeId>,
    type_bounds: Vec<(TypeId, Vec<TypeBound>)>,
    type_facets: Vec<(TypeId, Vec<TypeFacet>)>,
    call_arg_sort_dirs: Vec<((ExprId, u32), SortDir)>,
    annot_arg_sort_dirs: Vec<((DeclId, u32, u32), SortDir)>,
    annot_expr_arg_sort_dirs: Vec<((ExprId, u32, u32), SortDir)>,
    expr_param_pats: Vec<((ExprId, u32), PatId)>,
    decl_param_pats: Vec<((DeclId, u32), PatId)>,
    dot_assign: dot_assign::DotAssignTables,
    type_refines: ty_pat::TypeRefineTables,
    spec_meta: spec_meta::SpecMetaTables,
}

impl AstArena {
    /// Creates an empty AST arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            exprs: Vec::new(),
            expr_spans: Vec::new(),
            types: Vec::new(),
            type_spans: Vec::new(),
            pats: Vec::new(),
            pat_spans: Vec::new(),
            stmts: Vec::new(),
            stmt_spans: Vec::new(),
            decls: Vec::new(),
            decl_spans: Vec::new(),
            import_pin_annots: Vec::new(),
            struct_grammars: Vec::new(),
            type_matching_grammars: Vec::new(),
            array_type_dims: Vec::new(),
            arrow_domain_upper: Vec::new(),
            any_tuple_types: Vec::new(),
            any_payload_atoms: Vec::new(),
            type_bounds: Vec::new(),
            type_facets: Vec::new(),
            call_arg_sort_dirs: Vec::new(),
            annot_arg_sort_dirs: Vec::new(),
            annot_expr_arg_sort_dirs: Vec::new(),
            expr_param_pats: Vec::new(),
            decl_param_pats: Vec::new(),
            dot_assign: dot_assign::DotAssignTables::new(),
            type_refines: ty_pat::TypeRefineTables::new(),
            spec_meta: spec_meta::SpecMetaTables::new(),
        }
    }

    /// Allocates an [`Expr`] node and returns its [`ExprId`].
    pub fn alloc_expr(&mut self, node: Expr, span: Span) -> ExprId {
        let id = ExprId(u32::try_from(self.exprs.len()).unwrap_or(u32::MAX));
        self.exprs.push(node);
        self.expr_spans.push(span);
        id
    }

    /// Allocates a [`Type`] node and returns its [`TypeId`].
    pub fn alloc_type(&mut self, node: Type, span: Span) -> TypeId {
        let id = TypeId(u32::try_from(self.types.len()).unwrap_or(u32::MAX));
        self.types.push(node);
        self.type_spans.push(span);
        id
    }

    /// Allocates a [`Pat`] node and returns its [`PatId`].
    pub fn alloc_pat(&mut self, node: Pat, span: Span) -> PatId {
        let id = PatId(u32::try_from(self.pats.len()).unwrap_or(u32::MAX));
        self.pats.push(node);
        self.pat_spans.push(span);
        id
    }

    /// Allocates a [`Stmt`] node and returns its [`StmtId`].
    pub fn alloc_stmt(&mut self, node: Stmt, span: Span) -> StmtId {
        let id = StmtId(u32::try_from(self.stmts.len()).unwrap_or(u32::MAX));
        self.stmts.push(node);
        self.stmt_spans.push(span);
        id
    }

    /// Allocates a [`Decl`] node and returns its [`DeclId`].
    pub fn alloc_decl(&mut self, node: Decl, span: Span) -> DeclId {
        let id = DeclId(u32::try_from(self.decls.len()).unwrap_or(u32::MAX));
        self.decls.push(node);
        self.decl_spans.push(span);
        id
    }

    /// Borrows an [`Expr`] by handle.
    #[must_use]
    pub fn expr(&self, id: ExprId) -> Option<&Expr> {
        self.exprs.get(id.0 as usize)
    }

    /// Returns the source [`Span`] of an [`ExprId`].
    #[must_use]
    pub fn expr_span(&self, id: ExprId) -> Option<Span> {
        self.expr_spans.get(id.0 as usize).copied()
    }

    /// Borrows a [`Type`] by handle.
    #[must_use]
    pub fn ty(&self, id: TypeId) -> Option<&Type> {
        self.types.get(id.0 as usize)
    }

    /// Returns the source [`Span`] of a [`TypeId`].
    #[must_use]
    pub fn type_span(&self, id: TypeId) -> Option<Span> {
        self.type_spans.get(id.0 as usize).copied()
    }

    /// Borrows a [`Pat`] by handle.
    #[must_use]
    pub fn pat(&self, id: PatId) -> Option<&Pat> {
        self.pats.get(id.0 as usize)
    }

    /// Returns the source [`Span`] of a [`PatId`].
    #[must_use]
    pub fn pat_span(&self, id: PatId) -> Option<Span> {
        self.pat_spans.get(id.0 as usize).copied()
    }

    /// Borrows a [`Stmt`] by handle.
    #[must_use]
    pub fn stmt(&self, id: StmtId) -> Option<&Stmt> {
        self.stmts.get(id.0 as usize)
    }

    /// Returns the source [`Span`] of a [`StmtId`].
    #[must_use]
    pub fn stmt_span(&self, id: StmtId) -> Option<Span> {
        self.stmt_spans.get(id.0 as usize).copied()
    }

    /// Borrows a [`Decl`] by handle.
    #[must_use]
    pub fn decl(&self, id: DeclId) -> Option<&Decl> {
        self.decls.get(id.0 as usize)
    }

    /// Returns the source [`Span`] of a [`DeclId`].
    #[must_use]
    pub fn decl_span(&self, id: DeclId) -> Option<Span> {
        self.decl_spans.get(id.0 as usize).copied()
    }

    /// Associates a custom import pin annotation name (e.g. `@blake3(...)`)
    /// with an import declaration without altering [`Decl::Import`].
    pub fn set_import_pin_annot(&mut self, id: DeclId, annot: SymId) {
        insert_sorted_kv(&mut self.import_pin_annots, id, annot);
    }

    /// Returns the preserved import pin annotation name for `id`, if recorded.
    #[must_use]
    pub fn import_pin_annot(&self, id: DeclId) -> Option<SymId> {
        self.import_pin_annots
            .binary_search_by_key(&id, |&(decl_id, _)| decl_id)
            .ok()
            .map(|idx| self.import_pin_annots[idx].1)
    }

    /// Associates a normalized `L20` `struct Name grammar { GAlt }` body with `id`.
    pub fn set_struct_grammar(&mut self, id: DeclId, body: SymId) {
        insert_sorted_kv(&mut self.struct_grammars, id, body);
    }

    /// Returns the normalized `struct Name grammar { GAlt }` body for `id`, if recorded.
    #[must_use]
    pub fn struct_grammar(&self, id: DeclId) -> Option<SymId> {
        self.struct_grammars
            .binary_search_by_key(&id, |&(decl_id, _)| decl_id)
            .ok()
            .map(|idx| self.struct_grammars[idx].1)
    }

    /// Associates a normalized `L20` `T matching grammar { GAlt }` body with `id`.
    pub fn set_type_matching_grammar(&mut self, id: TypeId, body: SymId) {
        insert_sorted_kv(&mut self.type_matching_grammars, id, body);
    }

    /// Returns the normalized `T matching grammar { GAlt }` body for `id`, if recorded.
    #[must_use]
    pub fn type_matching_grammar(&self, id: TypeId) -> Option<SymId> {
        self.type_matching_grammars
            .binary_search_by_key(&id, |&(tid, _)| tid)
            .ok()
            .map(|idx| self.type_matching_grammars[idx].1)
    }

    /// Attaches fixed-shape dimension specifiers (`[T; N, ...]`) to a [`Type::Array`] node.
    pub fn set_array_type_dims(&mut self, id: TypeId, dims: Vec<ShapeDim>) {
        insert_sorted_kv(&mut self.array_type_dims, id, dims);
    }

    /// Returns fixed-shape dimension specifiers for a [`Type::Array`] node, if present.
    #[must_use]
    pub fn array_type_dims(&self, id: TypeId) -> Option<&[ShapeDim]> {
        self.array_type_dims
            .binary_search_by_key(&id, |&(tid, _)| tid)
            .ok()
            .map(|idx| self.array_type_dims[idx].1.as_slice())
    }

    /// Attaches the upper domain type `U` of a ranged arrow `L .. U -> R` to a [`Type::Arrow`] node.
    pub fn set_arrow_domain_upper(&mut self, id: TypeId, upper: TypeId) {
        insert_sorted_kv(&mut self.arrow_domain_upper, id, upper);
    }

    /// Returns the upper domain type `U` of a ranged arrow `L .. U -> R`, if present.
    #[must_use]
    pub fn arrow_domain_upper(&self, id: TypeId) -> Option<TypeId> {
        self.arrow_domain_upper
            .binary_search_by_key(&id, |&(tid, _)| tid)
            .ok()
            .map(|idx| self.arrow_domain_upper[idx].1)
    }

    /// Marks a [`Type::Tuple`] node as the open any-tuple type `(..)`.
    pub fn mark_any_tuple_type(&mut self, id: TypeId) {
        insert_sorted_id(&mut self.any_tuple_types, id);
    }

    /// Returns `true` when `id` represents the open any-tuple type `(..)`.
    #[must_use]
    pub fn is_any_tuple_type(&self, id: TypeId) -> bool {
        self.any_tuple_types.binary_search(&id).is_ok()
    }

    /// Marks a [`Type::AtomApply`] node as wildcard-payload `#tag(..)`.
    pub fn mark_any_payload_atom(&mut self, id: TypeId) {
        insert_sorted_id(&mut self.any_payload_atoms, id);
    }

    /// Returns `true` when `id` represents a wildcard-payload atom type `#tag(..)`.
    #[must_use]
    pub fn is_any_payload_atom(&self, id: TypeId) -> bool {
        self.any_payload_atoms.binary_search(&id).is_ok()
    }

    /// Attaches `TypeBounds` (`for A in U, ...`) to a [`Type`] node.
    pub fn set_type_bounds(&mut self, id: TypeId, bounds: Vec<TypeBound>) {
        insert_sorted_kv(&mut self.type_bounds, id, bounds);
    }

    /// Returns `TypeBounds` (`for A in U, ...`) attached to `id`, if present.
    #[must_use]
    pub fn type_bounds(&self, id: TypeId) -> Option<&[TypeBound]> {
        self.type_bounds
            .binary_search_by_key(&id, |&(tid, _)| tid)
            .ok()
            .map(|idx| self.type_bounds[idx].1.as_slice())
    }

    /// Attaches `TypeFacet` clauses (`with facet(...)`) to a [`Type`] node.
    pub fn set_type_facets(&mut self, id: TypeId, facets: Vec<TypeFacet>) {
        insert_sorted_kv(&mut self.type_facets, id, facets);
    }

    /// Returns `TypeFacet` clauses (`with facet(...)`) attached to `id`, if present.
    #[must_use]
    pub fn type_facets(&self, id: TypeId) -> Option<&[TypeFacet]> {
        self.type_facets
            .binary_search_by_key(&id, |&(tid, _)| tid)
            .ok()
            .map(|idx| self.type_facets[idx].1.as_slice())
    }

    /// Attaches a [`SortDir`] (`asc` / `desc`) to argument `arg_idx` of call expression `expr`.
    pub fn set_call_arg_sort_dir(&mut self, expr: ExprId, arg_idx: u32, dir: SortDir) {
        insert_sorted_kv(&mut self.call_arg_sort_dirs, (expr, arg_idx), dir);
    }

    /// Returns the [`SortDir`] attached to argument `arg_idx` of call expression `expr`, if any.
    #[must_use]
    pub fn call_arg_sort_dir(&self, expr: ExprId, arg_idx: u32) -> Option<SortDir> {
        self.call_arg_sort_dirs
            .binary_search_by_key(&(expr, arg_idx), |&(k, _)| k)
            .ok()
            .map(|idx| self.call_arg_sort_dirs[idx].1)
    }

    /// Attaches a [`SortDir`] (`asc` / `desc`) to argument `arg_idx` of annotation `annot_idx` on `decl`.
    pub fn set_annot_arg_sort_dir(
        &mut self,
        decl: DeclId,
        annot_idx: u32,
        arg_idx: u32,
        dir: SortDir,
    ) {
        insert_sorted_kv(
            &mut self.annot_arg_sort_dirs,
            (decl, annot_idx, arg_idx),
            dir,
        );
    }

    /// Returns the [`SortDir`] attached to argument `arg_idx` of annotation `annot_idx` on `decl`, if any.
    #[must_use]
    pub fn annot_arg_sort_dir(
        &self,
        decl: DeclId,
        annot_idx: u32,
        arg_idx: u32,
    ) -> Option<SortDir> {
        self.annot_arg_sort_dirs
            .binary_search_by_key(&(decl, annot_idx, arg_idx), |&(k, _)| k)
            .ok()
            .map(|idx| self.annot_arg_sort_dirs[idx].1)
    }

    /// Attaches a [`SortDir`] (`asc` / `desc`) to argument `arg_idx` of annotation `annot_idx` on expression `expr`.
    pub fn set_annot_expr_arg_sort_dir(
        &mut self,
        expr: ExprId,
        annot_idx: u32,
        arg_idx: u32,
        dir: SortDir,
    ) {
        insert_sorted_kv(
            &mut self.annot_expr_arg_sort_dirs,
            (expr, annot_idx, arg_idx),
            dir,
        );
    }

    /// Returns the [`SortDir`] attached to argument `arg_idx` of annotation `annot_idx` on expression `expr`, if any.
    #[must_use]
    pub fn annot_expr_arg_sort_dir(
        &self,
        expr: ExprId,
        annot_idx: u32,
        arg_idx: u32,
    ) -> Option<SortDir> {
        self.annot_expr_arg_sort_dirs
            .binary_search_by_key(&(expr, annot_idx, arg_idx), |&(k, _)| k)
            .ok()
            .map(|idx| self.annot_expr_arg_sort_dirs[idx].1)
    }

    /// Attaches a tuple-destructuring parameter [`PatId`] to parameter `param_idx` of lambda `expr`.
    pub fn set_expr_param_pat(&mut self, expr: ExprId, param_idx: u32, pat: PatId) {
        insert_sorted_kv(&mut self.expr_param_pats, (expr, param_idx), pat);
    }

    /// Returns the tuple-destructuring parameter [`PatId`] for parameter `param_idx` of lambda `expr`.
    #[must_use]
    pub fn expr_param_pat(&self, expr: ExprId, param_idx: u32) -> Option<PatId> {
        self.expr_param_pats
            .binary_search_by_key(&(expr, param_idx), |&(k, _)| k)
            .ok()
            .map(|idx| self.expr_param_pats[idx].1)
    }

    /// Attaches a tuple-destructuring parameter [`PatId`] to parameter `param_idx` of callable `decl`.
    pub fn set_decl_param_pat(&mut self, decl: DeclId, param_idx: u32, pat: PatId) {
        insert_sorted_kv(&mut self.decl_param_pats, (decl, param_idx), pat);
    }

    /// Returns the tuple-destructuring parameter [`PatId`] for parameter `param_idx` of callable `decl`.
    #[must_use]
    pub fn decl_param_pat(&self, decl: DeclId, param_idx: u32) -> Option<PatId> {
        self.decl_param_pats
            .binary_search_by_key(&(decl, param_idx), |&(k, _)| k)
            .ok()
            .map(|idx| self.decl_param_pats[idx].1)
    }

    /// Returns total allocated expression nodes.
    #[must_use]
    pub fn expr_count(&self) -> usize {
        self.exprs.len()
    }

    /// Returns total allocated type nodes.
    #[must_use]
    pub fn type_count(&self) -> usize {
        self.types.len()
    }

    /// Returns total allocated pattern nodes.
    #[must_use]
    pub fn pat_count(&self) -> usize {
        self.pats.len()
    }

    /// Returns total allocated statement nodes.
    #[must_use]
    pub fn stmt_count(&self) -> usize {
        self.stmts.len()
    }

    /// Returns total allocated declaration nodes.
    #[must_use]
    pub fn decl_count(&self) -> usize {
        self.decls.len()
    }
}

fn insert_sorted_kv<K: Copy + Ord, V>(table: &mut Vec<(K, V)>, key: K, val: V) {
    if table.last().is_none_or(|(last, _)| *last < key) {
        table.push((key, val));
        return;
    }
    match table.binary_search_by_key(&key, |&(k, _)| k) {
        Ok(idx) => table[idx].1 = val,
        Err(idx) => table.insert(idx, (key, val)),
    }
}

fn insert_sorted_id<K: Ord>(table: &mut Vec<K>, key: K) {
    if table.last().is_none_or(|last| *last < key) {
        table.push(key);
        return;
    }
    if let Err(idx) = table.binary_search(&key) {
        table.insert(idx, key);
    }
}
