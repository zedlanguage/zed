//! Iterative DAG queries and deterministic positional formatting for [`SymArena`].

use std::fmt::Write as _;

use zed_hash::FastHashSet;

use super::arena::{SymArena, SymNode};
use super::{BinderAssumptions, SymCarrier, SymId};

enum FormatStep {
    Visit(SymId),
    Emit(&'static str),
}

impl SymArena {
    /// Counts distinct reachable DAG nodes rooted at `root` iteratively.
    #[must_use]
    pub fn node_count(&self, root: SymId) -> usize {
        let mut seen: FastHashSet<SymId> = FastHashSet::default();
        let mut stack = vec![root];
        let mut children = Vec::with_capacity(2);
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if let Some(node) = self.get(cur) {
                children.clear();
                node.push_children(&mut children);
                stack.extend(children.iter().copied());
            }
        }
        seen.len()
    }

    /// Returns `true` iff any reachable node in `root` carries `F64` or `F32`.
    #[must_use]
    pub fn contains_float(&self, root: SymId) -> bool {
        let mut seen: FastHashSet<SymId> = FastHashSet::default();
        let mut stack = vec![root];
        let mut children = Vec::with_capacity(2);
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if self.carrier(cur).is_some_and(SymCarrier::is_float) {
                return true;
            }
            if let Some(node) = self.get(cur) {
                children.clear();
                node.push_children(&mut children);
                stack.extend(children.iter().copied());
            }
        }
        false
    }

    /// Returns `true` iff evaluating `root` may yield a failure atom given `assumptions`.
    #[must_use]
    pub fn may_fail_expr(&self, root: SymId, assumptions: &BinderAssumptions) -> bool {
        let mut seen: FastHashSet<SymId> = FastHashSet::default();
        let mut stack = vec![root];
        let mut children = Vec::with_capacity(2);
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            let Some(node) = self.get(cur) else {
                return true;
            };
            let risky = match *node {
                SymNode::Var { index, .. } => assumptions.may_fail(index),
                SymNode::Div(_, rhs) => {
                    !super::simplify::domain_proves_nonzero(self, rhs, assumptions)
                }
                SymNode::Mod(_, rhs) => !expr_proves_positive(self, rhs, assumptions),
                SymNode::Log(_) => true,
                SymNode::Pow(_, exp) => !self.is_const_nonneg_int(exp),
                _ => false,
            };
            if risky {
                return true;
            }
            children.clear();
            node.push_children(&mut children);
            stack.extend(children.iter().copied());
        }
        false
    }

    /// Returns `true` when `id` is a non-negative integer constant.
    #[must_use]
    pub fn is_const_nonneg_int(&self, id: SymId) -> bool {
        match self.get(id) {
            Some(SymNode::ConstInt(n)) => !n.is_negative(),
            Some(SymNode::ConstRat(r)) => r.is_integer() && !r.is_negative(),
            _ => false,
        }
    }
}

/// Returns `true` iff `root` is statically proved strictly positive (`> 0`)
/// under `assumptions` (required for Zed `rem_positive` `mod` safety).
#[must_use]
pub(crate) fn expr_proves_positive(
    arena: &SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
) -> bool {
    let mut visited: FastHashSet<SymId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        match arena.get(id) {
            Some(SymNode::ConstInt(n)) if n.is_positive() => {}
            Some(SymNode::Var { index, .. }) if assumptions.is_positive(*index) => {}
            Some(SymNode::Mul(a, b)) if arena.carrier(id) == Some(SymCarrier::Int) => {
                stack.push(*a);
                stack.push(*b);
            }
            Some(SymNode::Pow(base, exp))
                if arena.carrier(id) == Some(SymCarrier::Int)
                    && arena.is_const_nonneg_int(*exp) =>
            {
                stack.push(*base);
            }
            _ => return false,
        }
    }
    true
}

impl SymArena {
    /// Formats `root` iteratively in deterministic positional syntax (`v0`, `v1`, ...).
    #[must_use]
    pub fn format_expr(&self, root: SymId) -> String {
        let mut out = String::new();
        let mut work = vec![FormatStep::Visit(root)];
        while let Some(step) = work.pop() {
            match step {
                FormatStep::Emit(s) => out.push_str(s),
                FormatStep::Visit(id) => match self.get(id) {
                    None => out.push('?'),
                    Some(node) => format_node_step(node, &mut out, &mut work),
                },
            }
        }
        out
    }
}

fn format_node_step(node: &SymNode, out: &mut String, work: &mut Vec<FormatStep>) {
    match node {
        SymNode::Var { index, .. } => {
            let _ = write!(out, "v{index}");
        }
        SymNode::ConstInt(n) => {
            let _ = write!(out, "{n}");
        }
        SymNode::ConstRat(r) => {
            let _ = write!(out, "{r}");
        }
        SymNode::ConstF64(f) => {
            let _ = write!(out, "{}f64", f.get());
        }
        SymNode::ConstF32(f) => {
            let _ = write!(out, "{}f32", f.get());
        }
        SymNode::ConstBool(b) => {
            let _ = write!(out, "{b}");
        }
        SymNode::Neg(a)
        | SymNode::Exp(a)
        | SymNode::Log(a)
        | SymNode::Sin(a)
        | SymNode::Cos(a)
        | SymNode::Not(a) => {
            let (pre, post) = unary_delims(node);
            work.push(FormatStep::Emit(post));
            work.push(FormatStep::Visit(*a));
            work.push(FormatStep::Emit(pre));
        }
        SymNode::Add(a, b)
        | SymNode::Sub(a, b)
        | SymNode::Mul(a, b)
        | SymNode::Div(a, b)
        | SymNode::Mod(a, b)
        | SymNode::Pow(a, b)
        | SymNode::And(a, b)
        | SymNode::Or(a, b)
        | SymNode::Xor(a, b) => {
            work.push(FormatStep::Emit(")"));
            work.push(FormatStep::Visit(*b));
            work.push(FormatStep::Emit(binary_op_str(node)));
            work.push(FormatStep::Visit(*a));
            work.push(FormatStep::Emit("("));
        }
    }
}

const fn unary_delims(node: &SymNode) -> (&'static str, &'static str) {
    match node {
        SymNode::Neg(_) => ("(-", ")"),
        SymNode::Exp(_) => ("exp(", ")"),
        SymNode::Log(_) => ("log(", ")"),
        SymNode::Sin(_) => ("sin(", ")"),
        SymNode::Cos(_) => ("cos(", ")"),
        _ => ("(!", ")"),
    }
}

const fn binary_op_str(node: &SymNode) -> &'static str {
    match node {
        SymNode::Add(_, _) => " + ",
        SymNode::Sub(_, _) => " - ",
        SymNode::Mul(_, _) => " * ",
        SymNode::Div(_, _) => " / ",
        SymNode::Mod(_, _) => " mod ",
        SymNode::Pow(_, _) => "^",
        SymNode::And(_, _) => " && ",
        SymNode::Or(_, _) => " || ",
        _ => " xor ",
    }
}
