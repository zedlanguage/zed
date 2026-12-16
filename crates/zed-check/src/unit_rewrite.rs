//! Runtime rewrites the unit pass attaches to expressions (`design/04-04`
//! `§4.7` implicit argument rescaling, `§4.9` explicit `.to`, `§4.10` affine
//! point scales, `§4.11` cross-unit comparisons).
//!
//! A rewrite is a small straight-line program over the expression's operands.
//! Both elaborators (ZIR and kernel) emit it node by node, so the four
//! execution paths compute the same values. Programs use only exact integer
//! and rational arithmetic, or the float operations whose rounding the unit
//! planner already fixed (`x * s + o`, two roundings when `o != 0`, matching
//! `zed_domains::units_affine::apply_conversion`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::{Int, Rat};
use zed_syntax::ast::ExprId;
use zed_types::TypeId;

/// A constant operand of a rewrite program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RwConst {
    /// Exact integer.
    Int(Int),
    /// Exact rational.
    Rat(Rat),
    /// IEEE binary64 bit pattern.
    F64(u64),
    /// IEEE binary32 bit pattern.
    F32(u32),
    /// Boolean.
    Bool(bool),
    /// String (the static unit text of an `x::units` read).
    Str(String),
    /// Atom (the static facet element of a `::facet` read).
    Atom(SymId),
}

/// A primitive operation of a rewrite program. Integer `Div` is floor
/// division, as in the source language.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RwOp {
    Add,
    Mul,
    Div,
    Neg,
    Lt,
    Le,
    Eq,
    Ne,
}

impl RwOp {
    /// `true` when the result is a boolean rather than a carrier number.
    pub(crate) const fn yields_bool(self) -> bool {
        matches!(self, Self::Lt | Self::Le | Self::Eq | Self::Ne)
    }

    /// `true` for one-operand operations.
    pub(crate) const fn is_unary(self) -> bool {
        matches!(self, Self::Neg)
    }
}

/// One node of a rewrite program; operands name earlier nodes by index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RwNode {
    /// The `i`-th evaluated operand of the rewritten expression.
    Input(u8),
    /// A constant.
    Const(RwConst),
    /// A primitive applied to earlier nodes (`b` is ignored for unary ops).
    Prim(RwOp, u16, u16),
}

/// A straight-line program whose last node is the rewritten value.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct RwProgram {
    pub(crate) nodes: Vec<RwNode>,
}

impl RwProgram {
    /// Appends `node` and returns its index.
    pub(crate) fn push(&mut self, node: RwNode) -> u16 {
        self.nodes.push(node);
        u16::try_from(self.nodes.len() - 1).unwrap_or(u16::MAX)
    }

    /// Appends a constant node.
    pub(crate) fn konst(&mut self, c: RwConst) -> u16 {
        self.push(RwNode::Const(c))
    }

    /// Appends a binary primitive node.
    pub(crate) fn bin(&mut self, op: RwOp, a: u16, b: u16) -> u16 {
        self.push(RwNode::Prim(op, a, b))
    }

    /// Appends a unary primitive node.
    pub(crate) fn un(&mut self, op: RwOp, a: u16) -> u16 {
        self.push(RwNode::Prim(op, a, a))
    }

    /// `true` when the program returns its first input unchanged.
    pub(crate) fn is_identity(&self) -> bool {
        matches!(self.nodes.as_slice(), [RwNode::Input(0)])
    }
}

/// How elaboration replaces one expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum UnitRewrite {
    /// Evaluate the expression as usual, then apply `prog` to its value
    /// (input 0). Used for rescaled call arguments and point-scale results.
    Value { carrier: TypeId, prog: RwProgram },
    /// `receiver.to("unit")`: evaluate only `receiver`, then apply `prog`.
    Receiver {
        receiver: ExprId,
        carrier: TypeId,
        prog: RwProgram,
    },
    /// A cross-unit comparison: evaluate `lhs` then `rhs` (inputs 0 and 1),
    /// then apply `prog`, whose result is boolean.
    Compare {
        lhs: ExprId,
        rhs: ExprId,
        carrier: TypeId,
        prog: RwProgram,
    },
    /// A static read (`x::units`): emit `prog`, which has no inputs, without
    /// evaluating any operand.
    Static { carrier: TypeId, prog: RwProgram },
}

impl UnitRewrite {
    /// The numeric carrier type every non-boolean node has.
    pub(crate) fn carrier(&self) -> TypeId {
        match self {
            Self::Value { carrier, .. }
            | Self::Receiver { carrier, .. }
            | Self::Compare { carrier, .. }
            | Self::Static { carrier, .. } => *carrier,
        }
    }

    /// The program to emit.
    pub(crate) fn prog(&self) -> &RwProgram {
        match self {
            Self::Value { prog, .. }
            | Self::Receiver { prog, .. }
            | Self::Compare { prog, .. }
            | Self::Static { prog, .. } => prog,
        }
    }

    /// Mutable access to the program to emit (for rewrite composition).
    pub(crate) fn prog_mut(&mut self) -> &mut RwProgram {
        match self {
            Self::Value { prog, .. }
            | Self::Receiver { prog, .. }
            | Self::Compare { prog, .. }
            | Self::Static { prog, .. } => prog,
        }
    }

    /// Operand expressions evaluated in place of the rewritten expression, in
    /// order (empty for [`UnitRewrite::Value`], which evaluates the expression
    /// itself, and for [`UnitRewrite::Static`], which evaluates nothing).
    pub(crate) fn operands(&self) -> Vec<ExprId> {
        match self {
            Self::Value { .. } | Self::Static { .. } => Vec::new(),
            Self::Receiver { receiver, .. } => vec![*receiver],
            Self::Compare { lhs, rhs, .. } => vec![*lhs, *rhs],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_rewrite_helpers_and_operands() {
        assert!(RwOp::Lt.yields_bool());
        assert!(RwOp::Le.yields_bool());
        assert!(RwOp::Eq.yields_bool());
        assert!(RwOp::Ne.yields_bool());
        assert!(!RwOp::Add.yields_bool());
        assert!(RwOp::Neg.is_unary());
        assert!(!RwOp::Mul.is_unary());

        let mut prog = RwProgram::default();
        let i0 = prog.push(RwNode::Input(0));
        assert!(prog.is_identity());
        let c = prog.konst(RwConst::Int(Int::from(2)));
        let m = prog.bin(RwOp::Mul, i0, c);
        let _ = prog.un(RwOp::Neg, m);
        assert!(!prog.is_identity());

        let tid = TypeId(7);
        let mut v = UnitRewrite::Value {
            carrier: tid,
            prog: prog.clone(),
        };
        assert_eq!(v.carrier(), tid);
        assert_eq!(v.prog().nodes.len(), 4);
        assert!(v.operands().is_empty());
        v.prog_mut().konst(RwConst::Bool(true));

        let mut r = UnitRewrite::Receiver {
            receiver: ExprId(3),
            carrier: tid,
            prog: prog.clone(),
        };
        assert_eq!(r.carrier(), tid);
        assert_eq!(r.operands(), vec![ExprId(3)]);
        assert_eq!(r.prog().nodes.len(), 4);
        r.prog_mut().konst(RwConst::F64(0));

        let mut cmp = UnitRewrite::Compare {
            lhs: ExprId(1),
            rhs: ExprId(2),
            carrier: tid,
            prog: prog.clone(),
        };
        assert_eq!(cmp.carrier(), tid);
        assert_eq!(cmp.operands(), vec![ExprId(1), ExprId(2)]);
        assert_eq!(cmp.prog().nodes.len(), 4);
        cmp.prog_mut().konst(RwConst::F32(0));

        let mut st = UnitRewrite::Static { carrier: tid, prog };
        assert_eq!(st.carrier(), tid);
        assert!(st.operands().is_empty());
        assert_eq!(st.prog().nodes.len(), 4);
        st.prog_mut().konst(RwConst::Str("m".to_owned()));
    }
}
