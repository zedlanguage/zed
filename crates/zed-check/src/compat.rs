//! Backwards-compatible minimal checking session retained for legacy callers
//! (`CheckSession`, `CheckError`, `CheckedExpr`).

use thiserror::Error;
use zed_diag::{Diagnostic, DiagnosticBag};
use zed_domains::Interval;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_kernel::{Prim, Term, TermArena, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::{AstArena, BinOp, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode};

/// Errors emitted when checking or elaborating a legacy compat expression fails fatally.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CheckError {
    /// Missing AST expression node.
    #[error("missing AST expression {0:?}")]
    MissingExpr(ExprId),
}

/// Result of checking and elaborating a single legacy compat expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedExpr {
    /// Inferred semantic type handle.
    pub ty: TypeId,
    /// Elaborated kernel term handle.
    pub term: TermId,
}

/// Explicit mutable session owning type, kernel-term, and diagnostic arenas.
#[derive(Debug, Default)]
pub struct CheckSession {
    /// Interned type arena.
    pub types: TypeArena,
    /// Elaborated kernel term arena.
    pub terms: TermArena,
    /// Collected diagnostics.
    pub diagnostics: DiagnosticBag,
    env: FastHashMap<SymId, TypeId>,
}

impl CheckSession {
    /// Creates an empty checking session.
    #[must_use]
    pub fn new() -> Self {
        Self {
            types: TypeArena::new(),
            terms: TermArena::new(),
            diagnostics: DiagnosticBag::new(),
            env: FastHashMap::default(),
        }
    }

    /// Binds a symbol to a known type in the session environment.
    pub fn bind(&mut self, name: SymId, ty: TypeId) {
        self.env.insert(name, ty);
    }

    /// Checks and elaborates an AST expression into a kernel term and inferred type.
    pub fn check_expr(
        &mut self,
        ast: &AstArena,
        interner: &mut Interner,
        expr_id: ExprId,
    ) -> Result<CheckedExpr, CheckError> {
        let expr = ast.expr(expr_id).ok_or(CheckError::MissingExpr(expr_id))?;
        let span = ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
        match expr {
            Expr::Int(n) => {
                let int_val = Int::from(*n);
                let ty = self
                    .types
                    .int_interval(Interval::singleton(int_val.clone()));
                let term = self.terms.alloc(Term::Lit(Value::Int(int_val)));
                Ok(CheckedExpr { ty, term })
            }
            Expr::Bool(b) => {
                let term = self.terms.alloc(Term::Lit(Value::Bool(*b)));
                Ok(CheckedExpr {
                    ty: self.types.bool_ty,
                    term,
                })
            }
            Expr::Atom(sym) => {
                let ty = self.types.intern(TypeNode::Atom(*sym));
                let term = self.terms.alloc(Term::Lit(Value::Atom {
                    name: *sym,
                    payload: Vec::new(),
                }));
                Ok(CheckedExpr { ty, term })
            }
            Expr::Name(sym) => {
                let ty = self.env.get(sym).copied().unwrap_or_else(|| {
                    let name = interner.resolve(*sym).unwrap_or("?");
                    self.diagnostics.push(Diagnostic::error(
                        "E_UNBOUND",
                        span,
                        format!("unknown name `{name}`"),
                    ));
                    self.types.never
                });
                let term = self.terms.alloc(Term::Var(*sym));
                Ok(CheckedExpr { ty, term })
            }
            Expr::Binary { op, lhs, rhs } => {
                let left = self.check_expr(ast, interner, *lhs)?;
                let right = self.check_expr(ast, interner, *rhs)?;
                let prim = match op {
                    BinOp::Add => Prim::Add,
                    BinOp::Sub => Prim::Sub,
                    BinOp::Mul => Prim::Mul,
                    BinOp::Div => Prim::Div,
                };
                let base_ty = self.types.int_ty;
                let ty = if matches!(op, BinOp::Div) {
                    let div0 = self
                        .types
                        .intern(TypeNode::Atom(interner.intern("divByZero")));
                    self.types.union(vec![base_ty, div0])
                } else {
                    base_ty
                };
                let term = self.terms.alloc(Term::Prim {
                    prim,
                    args: vec![left.term, right.term],
                });
                Ok(CheckedExpr { ty, term })
            }
        }
    }
}
