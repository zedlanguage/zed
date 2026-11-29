//! Local bidirectional type checker, refinement narrowing, and kernel elaboration.
//!
//! All state is passed explicitly through [`CheckSession`]—zero global caches
//! or ambient type-ordering toggles.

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

/// Errors emitted when checking or elaborating a unit fails fatally.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CheckError {
    /// Missing AST expression node.
    #[error("missing AST expression {0:?}")]
    MissingExpr(ExprId),
}

/// Result of checking and elaborating a single expression.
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_all_expr_variants_bindings_and_errors() {
        let mut interner = Interner::new();
        let mut ast = AstArena::new();
        let a = ast.alloc_expr(Expr::Int(10), Span::synthetic());
        let b = ast.alloc_expr(Expr::Int(2), Span::synthetic());
        let add = ast.alloc_expr(
            Expr::Binary {
                op: BinOp::Add,
                lhs: a,
                rhs: b,
            },
            Span::synthetic(),
        );
        let sub = ast.alloc_expr(
            Expr::Binary {
                op: BinOp::Sub,
                lhs: a,
                rhs: b,
            },
            Span::synthetic(),
        );
        let mul = ast.alloc_expr(
            Expr::Binary {
                op: BinOp::Mul,
                lhs: a,
                rhs: b,
            },
            Span::synthetic(),
        );
        let div = ast.alloc_expr(
            Expr::Binary {
                op: BinOp::Div,
                lhs: a,
                rhs: b,
            },
            Span::synthetic(),
        );
        let flag = ast.alloc_expr(Expr::Bool(true), Span::synthetic());
        let ok_sym = interner.intern("ok");
        let atom = ast.alloc_expr(Expr::Atom(ok_sym), Span::synthetic());
        let x_sym = interner.intern("x");
        let missing_sym = interner.intern("missing");
        let bound_name = ast.alloc_expr(Expr::Name(x_sym), Span::synthetic());
        let unbound_name = ast.alloc_expr(Expr::Name(missing_sym), Span::synthetic());

        let mut session = CheckSession::new();
        session.bind(x_sym, session.types.int_ty);

        assert_eq!(
            session.check_expr(&ast, &mut interner, add).unwrap().ty,
            session.types.int_ty
        );
        assert_eq!(
            session.check_expr(&ast, &mut interner, sub).unwrap().ty,
            session.types.int_ty
        );
        assert_eq!(
            session.check_expr(&ast, &mut interner, mul).unwrap().ty,
            session.types.int_ty
        );
        let checked_div = session.check_expr(&ast, &mut interner, div).unwrap();
        assert_eq!(
            session.types.format_type(checked_div.ty, &interner),
            "int | #divByZero"
        );
        assert_eq!(
            session.check_expr(&ast, &mut interner, flag).unwrap().ty,
            session.types.bool_ty
        );
        let checked_atom = session.check_expr(&ast, &mut interner, atom).unwrap();
        assert_eq!(session.types.format_type(checked_atom.ty, &interner), "#ok");
        assert_eq!(
            session
                .check_expr(&ast, &mut interner, bound_name)
                .unwrap()
                .ty,
            session.types.int_ty
        );
        assert!(!session.diagnostics.has_errors());

        let checked_unbound = session
            .check_expr(&ast, &mut interner, unbound_name)
            .unwrap();
        assert_eq!(checked_unbound.ty, session.types.never);
        assert!(session.diagnostics.has_errors());

        assert_eq!(
            session.check_expr(&ast, &mut interner, ExprId(999)),
            Err(CheckError::MissingExpr(ExprId(999)))
        );
    }
}
