//! Self-contained expression and proposition AST checked by
//! [`crate::proof_kernel::ProofKernel`].
//!
//! Iterative `Drop`, `Clone`, `PartialEq`, and `Hash` implementations for
//! [`ProofVal`] and [`ProofExpr`] live in [`crate::proof_kernel::expr_ops`] so
//! arbitrarily deep untrusted ASTs never overflow the native call stack.

use zed_intern::SymId;
use zed_num::Int;

/// Unary operators supported by the tiny-TCB expression language.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// Exact integer negation `-x`.
    Neg,
    /// Boolean negation `!b`.
    Not,
    /// Exact integer absolute value `|x|`.
    Abs,
}

/// Binary operators supported by the tiny-TCB expression language.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    /// Exact integer addition `a + b`.
    Add,
    /// Exact integer subtraction `a - b`.
    Sub,
    /// Exact integer multiplication `a * b`.
    Mul,
    /// Exact Euclidean integer quotient `a div b` (fails closed on `b == 0`).
    DivEuclid,
    /// Exact Euclidean integer remainder `a mod b` (fails closed on `b == 0`).
    ModEuclid,
    /// Structural value equality `a == b`.
    Eq,
    /// Structural value inequality `a != b`.
    Ne,
    /// Exact integer strict less-than `a < b`.
    Lt,
    /// Exact integer less-than-or-equal `a <= b`.
    Le,
    /// Exact integer strict greater-than `a > b`.
    Gt,
    /// Exact integer greater-than-or-equal `a >= b`.
    Ge,
    /// Short-circuiting boolean conjunction `a && b`.
    And,
    /// Short-circuiting boolean disjunction `a || b`.
    Or,
    /// Short-circuiting implication `!a || b`.
    Implies,
}

/// Ground runtime value evaluated inside the proof kernel.
#[derive(Debug, Eq)]
pub enum ProofVal {
    /// Boolean truth value.
    Bool(bool),
    /// Exact arbitrary-precision integer.
    Int(Int),
    /// Interned atom tag.
    Atom(SymId),
    /// Finite product tuple.
    Tuple(Vec<ProofVal>),
}

/// Self-contained expression and proposition AST checked by
/// [`crate::proof_kernel::ProofKernel`].
#[derive(Debug, Eq)]
pub enum ProofExpr {
    /// Ground literal value.
    Val(ProofVal),
    /// Variable reference.
    Var(SymId),
    /// Unary operation.
    Unary {
        /// Operator kind.
        op: UnOp,
        /// Operand expression.
        arg: Box<ProofExpr>,
    },
    /// Binary operation.
    Binary {
        /// Operator kind.
        op: BinOp,
        /// Left operand.
        lhs: Box<ProofExpr>,
        /// Right operand.
        rhs: Box<ProofExpr>,
    },
    /// Conditional branch `if cond { then_branch } else { else_branch }`.
    If {
        /// Boolean guard.
        cond: Box<ProofExpr>,
        /// Branch evaluated when `cond == true`.
        then_branch: Box<ProofExpr>,
        /// Branch evaluated when `cond == false`.
        else_branch: Box<ProofExpr>,
    },
    /// Tuple constructor.
    Tuple(Vec<ProofExpr>),
    /// Application of an uninterpreted or axiomatized function symbol.
    Call {
        /// Function symbol.
        func: SymId,
        /// Positional argument expressions.
        args: Vec<ProofExpr>,
    },
    /// Scoped local binding `let name = value in body`.
    Let {
        /// Bound variable symbol.
        name: SymId,
        /// Bound value expression.
        value: Box<ProofExpr>,
        /// Body expression where `name` is in scope.
        body: Box<ProofExpr>,
    },
}

impl ProofExpr {
    /// Constructs a boolean literal expression.
    #[must_use]
    pub const fn bool_lit(value: bool) -> Self {
        Self::Val(ProofVal::Bool(value))
    }

    /// Constructs an integer literal expression from `i64`.
    #[must_use]
    pub fn int_lit(value: i64) -> Self {
        Self::Val(ProofVal::Int(Int::from(value)))
    }

    /// Constructs an atom literal expression.
    #[must_use]
    pub const fn atom_lit(atom: SymId) -> Self {
        Self::Val(ProofVal::Atom(atom))
    }

    /// Constructs a variable reference expression.
    #[must_use]
    pub const fn var(sym: SymId) -> Self {
        Self::Var(sym)
    }

    /// Constructs a unary expression.
    #[must_use]
    pub fn unary(op: UnOp, arg: Self) -> Self {
        Self::Unary {
            op,
            arg: Box::new(arg),
        }
    }

    /// Constructs a binary expression.
    #[must_use]
    pub fn binary(op: BinOp, lhs: Self, rhs: Self) -> Self {
        Self::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    /// Constructs `lhs == rhs`.
    #[must_use]
    pub fn eq(lhs: Self, rhs: Self) -> Self {
        Self::binary(BinOp::Eq, lhs, rhs)
    }

    /// Constructs `lhs <= rhs`.
    #[must_use]
    pub fn le(lhs: Self, rhs: Self) -> Self {
        Self::binary(BinOp::Le, lhs, rhs)
    }

    /// Constructs `lhs => rhs`.
    #[must_use]
    pub fn implies(lhs: Self, rhs: Self) -> Self {
        Self::binary(BinOp::Implies, lhs, rhs)
    }

    /// Constructs `lhs && rhs`.
    #[must_use]
    pub fn and(lhs: Self, rhs: Self) -> Self {
        Self::binary(BinOp::And, lhs, rhs)
    }

    /// Constructs `lhs || rhs`.
    #[must_use]
    pub fn or(lhs: Self, rhs: Self) -> Self {
        Self::binary(BinOp::Or, lhs, rhs)
    }

    /// Constructs `func(args...)`.
    #[must_use]
    pub const fn call(func: SymId, args: Vec<Self>) -> Self {
        Self::Call { func, args }
    }
}
