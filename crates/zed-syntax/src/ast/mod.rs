//! Flat owning arena AST with `Copy` `u32` handles for Zed L0–L2+ syntax.
//!
//! Zero `Box<Expr>` recursion and zero `Rc`/`Arc`: dropping an [`AstArena`]
//! frees flat `Vec` buffers in `O(1)` stack space, eliminating mutual-recursion
//! `Drop` stack overflows by construction.

mod decl;
mod expr;
#[path = "gen.rs"]
mod gen_ast;
mod gen_walk;
mod gen_walk_expr;
mod ty_pat;

use zed_intern::SymId;
use zed_span::Span;

pub use decl::{
    Annot, BindTarget, Decl, ImportKind, PushTarget, Stmt, StructField, TestCase, TypeParamDecl,
};
pub use expr::{
    BinOp, CallArg, DisplayExpr, ElseArm, Expr, FieldUpdate, ForGen, MatchArm, Param, RangeKind,
    RecordField, StringPart, UnaryOp,
};
pub use gen_ast::{
    BoundaryItem, FrameLookbackSite, GenVarUpdate, GenVarUpdateKind, IndexKey, InitTarget,
    InitialInfo, LoopKind, LoopSyntaxSummary, StepLocalInfo, StopKind, StopSite,
    analyze_loop_syntax, extract_mut_root_var, is_primed_name, primed_base_name,
};
pub use ty_pat::{ArrowParam, Pat, PatField, Type, TypeArg, TypeField};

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
        match self
            .import_pin_annots
            .binary_search_by_key(&id, |&(decl_id, _)| decl_id)
        {
            Ok(idx) => self.import_pin_annots[idx].1 = annot,
            Err(idx) => self.import_pin_annots.insert(idx, (id, annot)),
        }
    }

    /// Returns the preserved import pin annotation name for `id`, if recorded.
    #[must_use]
    pub fn import_pin_annot(&self, id: DeclId) -> Option<SymId> {
        self.import_pin_annots
            .binary_search_by_key(&id, |&(decl_id, _)| decl_id)
            .ok()
            .map(|idx| self.import_pin_annots[idx].1)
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
