//! Structured `where` refinement predicate AST and iterative scope-order
//! validator (`design/04-02 §1.2`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{Digest, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_types::TypeId;

use super::E_WHERE_FORWARD_REF;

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
