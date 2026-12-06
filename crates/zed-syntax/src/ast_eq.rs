//! Strictly iterative, span- and trivia-insensitive structural AST equality
//! across independent `(AstArena, Interner)` pairs (`R9-01b/canon-fmt`,
//! `design/02-03 §7(2)`).
//!
//! Compares every declaration, statement, expression, pattern, type,
//! annotation, operator, binder, literal spelling, resolved symbol name, and
//! every `AstArena` side-table (`import_pin_annot`, `array_type_dims`,
//! `arrow_domain_upper`, `any_tuple_types`, `any_payload_atoms`,
//! `type_bounds`, `type_facets`, `call_arg_sort_dirs`, `annot_arg_sort_dirs`,
//! `expr_param_pats`, `decl_param_pats`) while ignoring solely byte spans,
//! line numbers, whitespace, and comments.

#![forbid(unsafe_code)]

mod decl;
mod expr;
mod expr_ctrl;
mod stmt;
mod ty_pat;

use std::fmt;

use zed_intern::{Interner, SymId};

use crate::ast::{AstArena, CallArg, DeclId, ExprId, PatId, StmtId, TypeId};

/// Concrete structural discrepancy discovered by [`check_modules_structurally_equal`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstMismatch {
    /// Coarse node category where divergence occurred (`"module"`, `"decl"`, `"stmt"`, `"expr"`, `"type"`, `"pat"`).
    pub kind: &'static str,
    /// Human-readable description of the structural difference.
    pub detail: String,
}

impl fmt::Display for AstMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AST mismatch in {}: {}", self.kind, self.detail)
    }
}

impl std::error::Error for AstMismatch {}

#[derive(Clone, Copy)]
pub(super) enum EqTask {
    Decl(DeclId, DeclId),
    Stmt(StmtId, StmtId),
    Expr(ExprId, ExprId),
    Type(TypeId, TypeId),
    Pat(PatId, PatId),
}

pub(super) struct EqCtx<'a> {
    pub(super) a: &'a AstArena,
    pub(super) ia: &'a Interner,
    pub(super) b: &'a AstArena,
    pub(super) ib: &'a Interner,
    pub(super) work: Vec<EqTask>,
}

impl<'a> EqCtx<'a> {
    pub(super) fn new(
        a: &'a AstArena,
        ia: &'a Interner,
        b: &'a AstArena,
        ib: &'a Interner,
    ) -> Self {
        Self {
            a,
            ia,
            b,
            ib,
            work: Vec::new(),
        }
    }

    pub(super) fn sym_eq(&self, s1: SymId, s2: SymId) -> bool {
        match (self.ia.resolve(s1), self.ib.resolve(s2)) {
            (Some(x), Some(y)) => x == y,
            _ => false,
        }
    }

    pub(super) fn opt_sym_eq(&self, s1: Option<SymId>, s2: Option<SymId>) -> bool {
        match (s1, s2) {
            (None, None) => true,
            (Some(x), Some(y)) => self.sym_eq(x, y),
            _ => false,
        }
    }

    pub(super) fn sym_slice_eq(&self, xs: &[SymId], ys: &[SymId]) -> bool {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| self.sym_eq(x, y))
    }

    pub(super) fn push_opt_expr(&mut self, e1: Option<ExprId>, e2: Option<ExprId>) -> bool {
        match (e1, e2) {
            (None, None) => true,
            (Some(x), Some(y)) => {
                self.work.push(EqTask::Expr(x, y));
                true
            }
            _ => false,
        }
    }

    pub(super) fn push_opt_ty(&mut self, t1: Option<TypeId>, t2: Option<TypeId>) -> bool {
        match (t1, t2) {
            (None, None) => true,
            (Some(x), Some(y)) => {
                self.work.push(EqTask::Type(x, y));
                true
            }
            _ => false,
        }
    }

    pub(super) fn push_opt_pat(&mut self, p1: Option<PatId>, p2: Option<PatId>) -> bool {
        match (p1, p2) {
            (None, None) => true,
            (Some(x), Some(y)) => {
                self.work.push(EqTask::Pat(x, y));
                true
            }
            _ => false,
        }
    }

    pub(super) fn push_call_args_plain(&mut self, a1: &[CallArg], a2: &[CallArg]) -> bool {
        a1.len() == a2.len()
            && a1.iter().zip(a2).all(|(x, y)| {
                self.opt_sym_eq(x.label, y.label) && self.push_opt_expr(x.value, y.value)
            })
    }

    pub(super) fn run(&mut self) -> Result<(), AstMismatch> {
        while let Some(task) = self.work.pop() {
            match task {
                EqTask::Decl(x, y) => self.step_decl(x, y)?,
                EqTask::Stmt(x, y) => self.step_stmt(x, y)?,
                EqTask::Expr(x, y) => self.step_expr(x, y)?,
                EqTask::Type(x, y) => self.step_ty(x, y)?,
                EqTask::Pat(x, y) => self.step_pat(x, y)?,
            }
        }
        Ok(())
    }
}

pub(super) fn mismatch(kind: &'static str, detail: impl Into<String>) -> AstMismatch {
    AstMismatch {
        kind,
        detail: detail.into(),
    }
}

/// Checks exact structural AST equality between two parsed modules across
/// independent `(AstArena, Interner)` pairs, ignoring solely spans and trivia.
pub fn check_modules_structurally_equal(
    a: &AstArena,
    ia: &Interner,
    da: &[DeclId],
    b: &AstArena,
    ib: &Interner,
    db: &[DeclId],
) -> Result<(), AstMismatch> {
    if da.len() != db.len() {
        return Err(mismatch(
            "module",
            format!("top-level declaration count {} != {}", da.len(), db.len()),
        ));
    }
    let mut ctx = EqCtx::new(a, ia, b, ib);
    for (&d1, &d2) in da.iter().zip(db) {
        ctx.work.push(EqTask::Decl(d1, d2));
        ctx.run()?;
    }
    Ok(())
}

/// Returns `true` iff two parsed modules are structurally identical ignoring
/// spans, line numbers, whitespace, and comments.
#[must_use]
pub fn ast_structurally_equal(
    a: &AstArena,
    ia: &Interner,
    da: &[DeclId],
    b: &AstArena,
    ib: &Interner,
    db: &[DeclId],
) -> bool {
    check_modules_structurally_equal(a, ia, da, b, ib, db).is_ok()
}

/// Checks exact structural AST equality between two expressions across
/// independent `(AstArena, Interner)` pairs.
pub fn check_exprs_structurally_equal(
    a: &AstArena,
    ia: &Interner,
    ea: ExprId,
    b: &AstArena,
    ib: &Interner,
    eb: ExprId,
) -> Result<(), AstMismatch> {
    let mut ctx = EqCtx::new(a, ia, b, ib);
    ctx.work.push(EqTask::Expr(ea, eb));
    ctx.run()
}
