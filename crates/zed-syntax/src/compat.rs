//! Minimal Wave-0 scaffold compatibility AST retained at the crate root so
//! downstream Wave-0 crates (`zed-check`) continue compiling unchanged while
//! full L0–L2+ parsing lives in [`crate::ast`].

use zed_intern::SymId;
use zed_span::Span;

/// Compact arena handle for a Wave-0 expression node in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub u32);

/// Compact arena handle for a Wave-0 top-level declaration in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeclId(pub u32);

/// Binary arithmetic operator on Wave-0 scaffold expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
}

/// Wave-0 scaffold surface expression node stored in [`AstArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// Integer literal parsed from source.
    Int(i64),
    /// Boolean literal.
    Bool(bool),
    /// Variable reference.
    Name(SymId),
    /// Atom literal (`#name`).
    Atom(SymId),
    /// Binary arithmetic expression.
    Binary {
        /// Operator kind.
        op: BinOp,
        /// Left operand handle.
        lhs: ExprId,
        /// Right operand handle.
        rhs: ExprId,
    },
}

/// Wave-0 scaffold top-level binding declaration `name = expr;`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decl {
    /// Declared symbol name.
    pub name: SymId,
    /// Body expression handle.
    pub body: ExprId,
    /// Span covering the declaration.
    pub span: Span,
}

/// Flat owning arena storing Wave-0 scaffold expressions and declarations.
#[derive(Clone, Debug, Default)]
pub struct AstArena {
    exprs: Vec<Expr>,
    expr_spans: Vec<Span>,
    decls: Vec<Decl>,
}

impl AstArena {
    /// Creates an empty Wave-0 AST arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            exprs: Vec::new(),
            expr_spans: Vec::new(),
            decls: Vec::new(),
        }
    }

    /// Allocates an expression node with its source span.
    pub fn alloc_expr(&mut self, expr: Expr, span: Span) -> ExprId {
        let id = ExprId(u32::try_from(self.exprs.len()).unwrap_or(u32::MAX));
        self.exprs.push(expr);
        self.expr_spans.push(span);
        id
    }

    /// Allocates a top-level declaration.
    pub fn alloc_decl(&mut self, decl: Decl) -> DeclId {
        let id = DeclId(u32::try_from(self.decls.len()).unwrap_or(u32::MAX));
        self.decls.push(decl);
        id
    }

    /// Borrows an expression by handle.
    #[must_use]
    pub fn expr(&self, id: ExprId) -> Option<&Expr> {
        self.exprs.get(id.0 as usize)
    }

    /// Returns the source span of an expression handle.
    #[must_use]
    pub fn expr_span(&self, id: ExprId) -> Option<Span> {
        self.expr_spans.get(id.0 as usize).copied()
    }

    /// Returns all declarations in source order.
    #[must_use]
    pub fn decls(&self) -> &[Decl] {
        &self.decls
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;

    use super::*;

    #[test]
    fn compat_arena_allocates_and_reads_handles() {
        let mut arena = AstArena::new();
        let mut interner = Interner::new();
        let lhs = arena.alloc_expr(Expr::Int(40), Span::synthetic());
        let rhs = arena.alloc_expr(Expr::Int(2), Span::synthetic());
        let sum = arena.alloc_expr(
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            },
            Span::synthetic(),
        );
        let main = interner.intern("main");
        let decl_id = arena.alloc_decl(Decl {
            name: main,
            body: sum,
            span: Span::synthetic(),
        });
        assert_eq!(decl_id, DeclId(0));
        assert_eq!(arena.decls().len(), 1);
        assert!(matches!(
            arena.expr(sum),
            Some(Expr::Binary { op: BinOp::Add, .. })
        ));
        assert_eq!(arena.expr_span(sum), Some(Span::synthetic()));
        assert_eq!(arena.expr(ExprId(99)), None);
        assert_eq!(arena.expr_span(ExprId(99)), None);
    }
}
