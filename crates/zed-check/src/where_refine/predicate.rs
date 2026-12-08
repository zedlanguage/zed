//! Structured `where` refinement predicate AST and iterative scope-order
//! validator (`design/04-02 §1.2`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{Digest, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::lit::{parse_float_lexeme, parse_int_lexeme, unescape_string_lit};
use crate::ty_lower::lower_type;

use super::E_WHERE_FORWARD_REF;
use super::opaque_hash::{ast_binop_to_where, step_ast_pred_in_or_call, wrap_where_neg};

/// Unary operators permitted inside a `where` refinement predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WhereUnaryOp {
    /// Arithmetic negation (`-e`).
    Neg,
    /// Boolean negation (`!e`).
    Not,
}

/// Binary operators permitted inside a `where` refinement predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WhereBinOp {
    /// Addition (`a + b`).
    Add,
    /// Subtraction (`a - b`).
    Sub,
    /// Multiplication (`a * b`).
    Mul,
    /// Euclidean integer division (`a div b`).
    Div,
    /// Euclidean integer modulo (`a mod b`).
    Mod,
    /// Equality (`a == b`).
    Eq,
    /// Inequality (`a != b`).
    Ne,
    /// Strict less-than (`a < b`).
    Lt,
    /// Less-or-equal (`a <= b`).
    Le,
    /// Strict greater-than (`a > b`).
    Gt,
    /// Greater-or-equal (`a >= b`).
    Ge,
    /// Logical conjunction (`a && b`).
    And,
    /// Logical disjunction (`a || b`).
    Or,
}

impl WhereBinOp {
    /// Returns the negated comparison operator when `self` is a comparison.
    #[must_use]
    pub const fn negate_cmp(self) -> Option<Self> {
        match self {
            Self::Eq => Some(Self::Ne),
            Self::Ne => Some(Self::Eq),
            Self::Lt => Some(Self::Ge),
            Self::Le => Some(Self::Gt),
            Self::Gt => Some(Self::Le),
            Self::Ge => Some(Self::Lt),
            _ => None,
        }
    }

    /// Swaps operand order for a comparison operator (`a op b` <=> `b flip(op) a`).
    #[must_use]
    pub const fn flip_cmp(self) -> Option<Self> {
        match self {
            Self::Eq => Some(Self::Eq),
            Self::Ne => Some(Self::Ne),
            Self::Lt => Some(Self::Gt),
            Self::Le => Some(Self::Ge),
            Self::Gt => Some(Self::Lt),
            Self::Ge => Some(Self::Le),
            _ => None,
        }
    }
}

/// Resolved predicate expression inside `t where p` or `x.refine(p)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WhereExpr {
    /// Reference to the refined binder or an in-scope name/field.
    Var(SymId),
    /// Exact integer literal.
    IntLit(Int),
    /// Canonical `f64` literal.
    FloatLit(CanonF64),
    /// Boolean literal.
    BoolLit(bool),
    /// UTF-8 string literal.
    StrLit(String),
    /// Bare atom literal `#tag`.
    AtomLit(SymId),
    /// Length/cardinality read (`s::len`, `s.len`, `x.count`).
    Len(Box<WhereExpr>),
    /// Non-length field projection (`x.field`) — treated as opaque.
    Field(Box<WhereExpr>, SymId),
    /// Unary operation.
    Unary(WhereUnaryOp, Box<WhereExpr>),
    /// Binary operation.
    Binary(WhereBinOp, Box<WhereExpr>, Box<WhereExpr>),
    /// Range membership (`x in lo..<hi` or `x in lo..=hi`).
    InRange {
        /// Tested value expression.
        target: Box<WhereExpr>,
        /// Inclusive lower bound.
        lo: Int,
        /// Upper bound (inclusive iff `inclusive == true`, exclusive otherwise).
        hi: Int,
        /// Whether `hi` is inclusive (`..=`) or exclusive (`..<`).
        inclusive: bool,
    },
    /// Finite literal-set membership (`x in { c1, ..., ck }`).
    InSet {
        /// Tested value expression.
        target: Box<WhereExpr>,
        /// Allowed exact integer literals.
        elems: Vec<Int>,
    },
    /// Set-theoretic type test (`x is U`).
    IsType {
        /// Tested value expression.
        target: Box<WhereExpr>,
        /// Target canonical type.
        ty: TypeId,
    },
    /// Resolved function call (callee identified by its canonical content address).
    Call {
        /// Display name of the resolved callee.
        callee_name: SymId,
        /// Canonical BLAKE3 content address of the resolved callee.
        callee_digest: Digest,
        /// Call arguments.
        args: Vec<WhereExpr>,
    },
}

impl Drop for WhereExpr {
    fn drop(&mut self) {
        let mut stack: Vec<Self> = Vec::new();
        drain_where_children(self, &mut stack);
        while let Some(mut cur) = stack.pop() {
            drain_where_children(&mut cur, &mut stack);
        }
    }
}

fn drain_where_children(node: &mut WhereExpr, stack: &mut Vec<WhereExpr>) {
    match node {
        WhereExpr::Len(inner)
        | WhereExpr::Field(inner, _)
        | WhereExpr::Unary(_, inner)
        | WhereExpr::InRange { target: inner, .. }
        | WhereExpr::InSet { target: inner, .. }
        | WhereExpr::IsType { target: inner, .. } => {
            stack.push(std::mem::replace(inner.as_mut(), WhereExpr::BoolLit(false)));
        }
        WhereExpr::Binary(_, lhs, rhs) => {
            stack.push(std::mem::replace(lhs.as_mut(), WhereExpr::BoolLit(false)));
            stack.push(std::mem::replace(rhs.as_mut(), WhereExpr::BoolLit(false)));
        }
        WhereExpr::Call { args, .. } => {
            stack.append(args);
        }
        WhereExpr::Var(_)
        | WhereExpr::IntLit(_)
        | WhereExpr::FloatLit(_)
        | WhereExpr::BoolLit(_)
        | WhereExpr::StrLit(_)
        | WhereExpr::AtomLit(_) => {}
    }
}

/// Scope names available at a refinement site (`design/04-02 §1.2.3`).
#[derive(Clone, Debug)]
pub struct RefinementScope {
    /// The binder naming the refined value itself.
    pub self_binder: SymId,
    /// Earlier parameters, earlier struct/interface fields, enclosing bindings,
    /// and acyclic top-level constants allowed in the predicate.
    pub earlier_names: FastHashSet<SymId>,
    /// Later parameters or struct/interface fields whose reference is a compile error.
    pub later_names: FastHashSet<SymId>,
}

/// Iteratively validates refinement scope order, rejecting any forward
/// reference to a later parameter or struct/interface field (`design/04-02 §1.2.3`).
pub fn validate_refinement_scope(
    expr: &WhereExpr,
    scope: &RefinementScope,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    validate_refinement_later(
        expr,
        scope.self_binder,
        |sym| scope.later_names.contains(&sym),
        interner,
        span,
    )
}

/// Shared iterative forward-reference validator allowing callers (such as
/// `validate_interface_defaults`) to reuse a single `O(F)` remaining-field map.
pub(crate) fn validate_refinement_later(
    expr: &WhereExpr,
    self_binder: SymId,
    is_later: impl Fn(SymId) -> bool,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let mut stack: Vec<&WhereExpr> = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            WhereExpr::Var(sym) => {
                if *sym != self_binder && is_later(*sym) {
                    let name = interner.resolve(*sym).unwrap_or("_");
                    return Err(Box::new(
                        DiagDoc::error(
                            E_WHERE_FORWARD_REF,
                            span,
                            format!(
                                "refinement predicate cannot reference later declaration `{name}`"
                            ),
                        )
                        .with_note(
                            "refinement predicates may only reference the refined value, earlier parameters/fields, or enclosing bindings",
                        ),
                    ));
                }
            }
            WhereExpr::Len(inner) | WhereExpr::Field(inner, _) | WhereExpr::Unary(_, inner) => {
                stack.push(inner);
            }
            WhereExpr::Binary(_, lhs, rhs) => {
                stack.push(rhs);
                stack.push(lhs);
            }
            WhereExpr::InRange { target, .. }
            | WhereExpr::InSet { target, .. }
            | WhereExpr::IsType { target, .. } => {
                stack.push(target);
            }
            WhereExpr::Call { args, .. } => {
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
            WhereExpr::IntLit(_)
            | WhereExpr::FloatLit(_)
            | WhereExpr::BoolLit(_)
            | WhereExpr::StrLit(_)
            | WhereExpr::AtomLit(_) => {}
        }
    }
    Ok(())
}

pub(super) enum AstPredStep {
    Eval(ExprId),
    FinishUnary(WhereUnaryOp),
    FinishBin(WhereBinOp),
    FinishLen,
    FinishField(SymId),
    FinishCall(SymId, Digest, usize),
    FinishIs(TypeId, bool),
    FinishInRange {
        lo: Int,
        hi: Int,
        inclusive: bool,
        neg: bool,
    },
    FinishInSet {
        elems: Vec<Int>,
        neg: bool,
    },
}

/// Iteratively lowers a surface `where` predicate expression into [`WhereExpr`]
/// for transparent/opaque refinement normalization (`design/04-02 §1.2`).
pub(crate) fn ast_expr_to_where_expr(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
) -> Option<WhereExpr> {
    let mut work = vec![AstPredStep::Eval(root)];
    let mut vals: Vec<WhereExpr> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            AstPredStep::Eval(eid) => {
                step_ast_pred_eval(env, ast, resolved, interner, eid, &mut work, &mut vals)?;
            }
            AstPredStep::FinishUnary(op) => {
                let inner = vals.pop().unwrap_or(WhereExpr::BoolLit(false));
                vals.push(WhereExpr::Unary(op, Box::new(inner)));
            }
            AstPredStep::FinishBin(op) => {
                let rhs = vals.pop().unwrap_or(WhereExpr::BoolLit(false));
                let lhs = vals.pop().unwrap_or(WhereExpr::BoolLit(false));
                vals.push(WhereExpr::Binary(op, Box::new(lhs), Box::new(rhs)));
            }
            AstPredStep::FinishLen => {
                let inner = vals.pop().unwrap_or(WhereExpr::BoolLit(false));
                vals.push(WhereExpr::Len(Box::new(inner)));
            }
            AstPredStep::FinishField(sym) => {
                let inner = vals.pop().unwrap_or(WhereExpr::BoolLit(false));
                vals.push(WhereExpr::Field(Box::new(inner), sym));
            }
            AstPredStep::FinishCall(name, digest, count) => {
                let start = vals.len().saturating_sub(count);
                let args = vals.drain(start..).collect();
                vals.push(WhereExpr::Call {
                    callee_name: name,
                    callee_digest: digest,
                    args,
                });
            }
            AstPredStep::FinishIs(ty, neg) => {
                let node = WhereExpr::IsType {
                    target: Box::new(vals.pop().unwrap_or(WhereExpr::BoolLit(false))),
                    ty,
                };
                vals.push(wrap_where_neg(node, neg));
            }
            AstPredStep::FinishInRange {
                lo,
                hi,
                inclusive,
                neg,
            } => {
                let node = WhereExpr::InRange {
                    target: Box::new(vals.pop().unwrap_or(WhereExpr::BoolLit(false))),
                    lo,
                    hi,
                    inclusive,
                };
                vals.push(wrap_where_neg(node, neg));
            }
            AstPredStep::FinishInSet { elems, neg } => {
                let node = WhereExpr::InSet {
                    target: Box::new(vals.pop().unwrap_or(WhereExpr::BoolLit(false))),
                    elems,
                };
                vals.push(wrap_where_neg(node, neg));
            }
        }
    }
    vals.pop()
}

fn step_ast_pred_eval(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    eid: ExprId,
    work: &mut Vec<AstPredStep>,
    vals: &mut Vec<WhereExpr>,
) -> Option<()> {
    match ast.expr(eid)? {
        Expr::Name(s) => vals.push(WhereExpr::Var(*s)),
        Expr::Int(s) => vals.push(WhereExpr::IntLit(
            interner
                .resolve(*s)
                .and_then(|t| parse_int_lexeme(t, false))?,
        )),
        Expr::Float(s) => {
            let (v, _) = interner
                .resolve(*s)
                .and_then(|t| parse_float_lexeme(t, false))?;
            vals.push(WhereExpr::FloatLit(CanonF64::new(v)));
        }
        Expr::Bool(b) => vals.push(WhereExpr::BoolLit(*b)),
        Expr::String(s) => vals.push(WhereExpr::StrLit(
            interner.resolve(*s).and_then(unescape_string_lit)?,
        )),
        Expr::Atom(s) => vals.push(WhereExpr::AtomLit(*s)),
        Expr::Unary { op, operand } => {
            let wop = match op {
                UnaryOp::Neg => WhereUnaryOp::Neg,
                UnaryOp::Not => WhereUnaryOp::Not,
            };
            work.push(AstPredStep::FinishUnary(wop));
            work.push(AstPredStep::Eval(*operand));
        }
        Expr::Binary {
            op: BinOp::In | BinOp::NotIn,
            ..
        }
        | Expr::MethodCall { .. }
        | Expr::Call { .. } => step_ast_pred_in_or_call(ast, resolved, interner, eid, work)?,
        Expr::Binary { op, lhs, rhs } => {
            let wop = ast_binop_to_where(*op)?;
            work.push(AstPredStep::FinishBin(wop));
            work.push(AstPredStep::Eval(*rhs));
            work.push(AstPredStep::Eval(*lhs));
        }
        Expr::Field { receiver, field }
        | Expr::ReadFacet {
            receiver,
            facet: field,
        } => {
            let step = if matches!(interner.resolve(*field), Some("len" | "count")) {
                AstPredStep::FinishLen
            } else {
                AstPredStep::FinishField(*field)
            };
            work.push(step);
            work.push(AstPredStep::Eval(*receiver));
        }
        Expr::Is { expr, negated, ty } => {
            let lowered = lower_type(env, ast, resolved, interner, *ty);
            work.push(AstPredStep::FinishIs(lowered, *negated));
            work.push(AstPredStep::Eval(*expr));
        }
        _ => return None,
    }
    Some(())
}

pub(super) fn unwrap_annot_or_block(ast: &AstArena, mut expr: ExprId) -> ExprId {
    while let Some(
        Expr::Annotated { expr: inner, .. }
        | Expr::Block {
            tail: Some(inner), ..
        },
    ) = ast.expr(expr)
    {
        expr = *inner;
    }
    expr
}

pub(super) fn eval_static_len(inputs: &crate::infer::CheckInputs<'_>, expr: ExprId) -> Option<u64> {
    match inputs.ast.expr(unwrap_annot_or_block(inputs.ast, expr))? {
        Expr::String(sym) => {
            let s = unescape_string_lit(inputs.interner.resolve(*sym)?)?;
            u64::try_from(s.len()).ok()
        }
        Expr::Call { callee, args } if matches!(inputs.ast.expr(*callee), Some(Expr::Name(n)) if inputs.interner.resolve(*n) == Some("Bytes")) => {
            u64::try_from(args.len()).ok()
        }
        _ => None,
    }
}

pub(super) fn eval_static_card(ast: &AstArena, expr: ExprId) -> Option<u64> {
    use zed_syntax::ast::DisplayExpr;
    match ast.expr(unwrap_annot_or_block(ast, expr))? {
        Expr::Display(DisplayExpr::Set(items)) => u64::try_from(items.len()).ok(),
        Expr::Display(DisplayExpr::Map(entries)) => u64::try_from(entries.len()).ok(),
        _ => None,
    }
}

pub(crate) fn record_bind_refinement(
    env: &mut TypeEnv,
    tid: zed_syntax::ast::TypeId,
    stmt_span: Span,
) {
    if let Some(ex) = env.refined_metas.get(&tid).cloned() {
        env.bind_refined.insert(stmt_span, ex);
    }
}

/// Copies a callable parameter's recorded residual refinement onto `pdef`, if any.
pub fn bind_param_refinement(
    env: &mut TypeEnv,
    fn_def: Option<zed_resolve::DefId>,
    slot: usize,
    pdef: zed_resolve::DefId,
) {
    if let Some(fdef) = fn_def
        && let Some(ex) = env.param_refined.get(&(fdef, slot)).cloned()
    {
        env.def_refined.insert(pdef, ex);
    }
}
