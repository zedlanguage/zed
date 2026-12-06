//! Expression, value, path, and rewrite-direction types for algebraic theory
//! laws and `#chain` derivations (`design/04-01 §8`, `design/04-06 §4.1`).
//!
//! Strictly iterative `Drop`, `Clone`, `PartialEq`, and `Hash` implementations
//! live in the sibling `expr_traits` module; hashing, substitution, and path
//! rewriting live in `expr_subst`.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;

/// Unary operator in theory laws and `#chain` derivations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheoryUnOp {
    /// Exact integer/algebraic negation `-x`.
    Neg,
    /// Boolean negation `!b`.
    Not,
    /// Exact absolute value `|x|`.
    Abs,
}

/// Binary operator in theory laws and `#chain` derivations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheoryBinOp {
    /// Addition `a + b`.
    Add,
    /// Subtraction `a - b`.
    Sub,
    /// Multiplication `a * b`.
    Mul,
    /// Euclidean integer quotient `a div b`.
    DivEuclid,
    /// Euclidean integer remainder `a mod b`.
    ModEuclid,
    /// Structural equality `a == b`.
    Eq,
    /// Structural inequality `a != b`.
    Ne,
    /// Strict less-than `a < b`.
    Lt,
    /// Less-than-or-equal `a <= b`.
    Le,
    /// Strict greater-than `a > b`.
    Gt,
    /// Greater-than-or-equal `a >= b`.
    Ge,
    /// Short-circuit conjunction `a && b`.
    And,
    /// Short-circuit disjunction `a || b`.
    Or,
    /// Short-circuit implication `a => b`.
    Implies,
}

/// Ground value carried inside [`TheoryExpr::Val`].
#[derive(Debug, Eq)]
pub enum TheoryVal {
    /// Boolean literal.
    Bool(bool),
    /// Exact arbitrary-precision integer.
    Int(Int),
    /// Interned atom tag.
    Atom(SymId),
    /// Finite product tuple.
    Tuple(Vec<TheoryVal>),
}

/// Expression AST for algebraic theory laws, partial-op guards, and `#chain` claims.
///
/// Implements strictly iterative `Drop`, `Clone`, `PartialEq`, and `Hash` so
/// arbitrarily deep expressions never overflow the native call stack.
#[derive(Debug, Eq)]
pub enum TheoryExpr {
    /// Ground literal value.
    Val(TheoryVal),
    /// Variable reference.
    Var(SymId),
    /// Unary operation.
    Unary {
        /// Unary operator.
        op: TheoryUnOp,
        /// Operand expression.
        arg: Box<TheoryExpr>,
    },
    /// Binary operation.
    Binary {
        /// Binary operator.
        op: TheoryBinOp,
        /// Left operand.
        lhs: Box<TheoryExpr>,
        /// Right operand.
        rhs: Box<TheoryExpr>,
    },
    /// Conditional expression `if cond { then_branch } else { else_branch }`.
    If {
        /// Boolean condition.
        cond: Box<TheoryExpr>,
        /// True branch.
        then_branch: Box<TheoryExpr>,
        /// False branch.
        else_branch: Box<TheoryExpr>,
    },
    /// Tuple constructor.
    Tuple(Vec<TheoryExpr>),
    /// Application of a theory operation or function symbol.
    Call {
        /// Operation or function name.
        func: SymId,
        /// Positional arguments.
        args: Vec<TheoryExpr>,
    },
    /// Scoped local binding `let name = value in body`.
    Let {
        /// Bound symbol.
        name: SymId,
        /// Initializer expression.
        value: Box<TheoryExpr>,
        /// Body expression.
        body: Box<TheoryExpr>,
    },
}

/// One structural navigation step into a [`TheoryExpr`] for `#rewrite`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheoryPathStep {
    /// Descend into the argument of [`TheoryExpr::Unary`].
    UnaryArg,
    /// Descend into the left operand of [`TheoryExpr::Binary`].
    BinaryLhs,
    /// Descend into the right operand of [`TheoryExpr::Binary`].
    BinaryRhs,
    /// Descend into the condition of [`TheoryExpr::If`].
    IfCond,
    /// Descend into the then-branch of [`TheoryExpr::If`].
    IfThen,
    /// Descend into the else-branch of [`TheoryExpr::If`].
    IfElse,
    /// Descend into [`TheoryExpr::Tuple`] element `index`.
    TupleElem(u32),
    /// Descend into [`TheoryExpr::Call`] argument `index`.
    CallArg(u32),
    /// Descend into the bound value of [`TheoryExpr::Let`].
    LetValue,
    /// Descend into the body of [`TheoryExpr::Let`].
    LetBody,
}

/// Ordered sequence of navigation steps from an expression root to a subterm.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct TheoryPath(pub Vec<TheoryPathStep>);

/// Direction in which an equational law `lhs == rhs` is applied.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheoryRewriteDir {
    /// Replace `lhs` with `rhs`.
    LeftToRight,
    /// Replace `rhs` with `lhs`.
    RightToLeft,
}

impl TheoryExpr {
    /// Constructs a boolean literal expression.
    #[must_use]
    pub const fn bool_lit(value: bool) -> Self {
        Self::Val(TheoryVal::Bool(value))
    }

    /// Constructs an integer literal expression from `i64`.
    #[must_use]
    pub fn int_lit(value: i64) -> Self {
        Self::Val(TheoryVal::Int(Int::from(value)))
    }

    /// Constructs an atom literal expression.
    #[must_use]
    pub const fn atom_lit(atom: SymId) -> Self {
        Self::Val(TheoryVal::Atom(atom))
    }

    /// Constructs a variable reference.
    #[must_use]
    pub const fn var(sym: SymId) -> Self {
        Self::Var(sym)
    }

    /// Constructs a unary expression.
    #[must_use]
    pub fn unary(op: TheoryUnOp, arg: Self) -> Self {
        Self::Unary {
            op,
            arg: Box::new(arg),
        }
    }

    /// Constructs a binary expression.
    #[must_use]
    pub fn binary(op: TheoryBinOp, lhs: Self, rhs: Self) -> Self {
        Self::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    /// Constructs `lhs == rhs`.
    #[must_use]
    pub fn eq(lhs: Self, rhs: Self) -> Self {
        Self::binary(TheoryBinOp::Eq, lhs, rhs)
    }

    /// Constructs `lhs != rhs`.
    #[must_use]
    pub fn ne(lhs: Self, rhs: Self) -> Self {
        Self::binary(TheoryBinOp::Ne, lhs, rhs)
    }

    /// Constructs `lhs => rhs`.
    #[must_use]
    pub fn implies(lhs: Self, rhs: Self) -> Self {
        Self::binary(TheoryBinOp::Implies, lhs, rhs)
    }

    /// Constructs `func(args...)`.
    #[must_use]
    pub const fn call(func: SymId, args: Vec<Self>) -> Self {
        Self::Call { func, args }
    }
}

/// Counts total nodes in `expr` strictly iteratively.
#[must_use]
pub fn expr_node_count(expr: &TheoryExpr) -> usize {
    let mut count = 0usize;
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        count += 1;
        match node {
            TheoryExpr::Val(_) | TheoryExpr::Var(_) => {}
            TheoryExpr::Unary { arg, .. } => stack.push(arg),
            TheoryExpr::Binary { lhs, rhs, .. } => {
                stack.push(rhs);
                stack.push(lhs);
            }
            TheoryExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.push(else_branch);
                stack.push(then_branch);
                stack.push(cond);
            }
            TheoryExpr::Tuple(elems) | TheoryExpr::Call { args: elems, .. } => {
                for e in elems.iter().rev() {
                    stack.push(e);
                }
            }
            TheoryExpr::Let { value, body, .. } => {
                stack.push(body);
                stack.push(value);
            }
        }
    }
    count
}

/// Returns the leading operation/function symbol of an expression (or equation LHS/RHS)
/// for `O(1)` proof-hole candidate indexing (`design/04-06 §4.4`).
#[must_use]
pub fn leading_symbol(expr: &TheoryExpr) -> Option<SymId> {
    let mut cur = expr;
    loop {
        match cur {
            TheoryExpr::Call { func, .. } => return Some(*func),
            TheoryExpr::Binary {
                op: TheoryBinOp::Eq | TheoryBinOp::Implies,
                lhs,
                rhs,
            } => {
                if let TheoryExpr::Call { func, .. } = lhs.as_ref() {
                    return Some(*func);
                }
                if let TheoryExpr::Call { func, .. } = rhs.as_ref() {
                    return Some(*func);
                }
                cur = lhs;
            }
            TheoryExpr::Unary { arg, .. } => cur = arg,
            _ => return None,
        }
    }
}

pub(super) fn pop_expr(stack: &mut Vec<TheoryExpr>) -> TheoryExpr {
    stack
        .pop()
        .unwrap_or(TheoryExpr::Val(TheoryVal::Bool(false)))
}

pub(super) fn pop_many(stack: &mut Vec<TheoryExpr>, len: usize) -> Vec<TheoryExpr> {
    let start = stack.len().saturating_sub(len);
    stack.split_off(start)
}
