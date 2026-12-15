//! Cost models, extracted post-order DAG arena, structured errors, deterministic
//! tie-breaking, and iterative acyclicity verification (`R7-02a/cost-extract`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::fmt;

use thiserror::Error;
use zed_ds::Id;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::super::node::{EAcOp, EBinOp, EClassId, ENode, EUnaryOp};

/// Compact `Copy` handle to a node inside an [`ExtractedDag`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExtractedId(pub u32);

impl Id for ExtractedId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for ExtractedId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "x{}", self.0)
    }
}

/// Resource and refinement settings for e-graph extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExtractConfig {
    /// Maximum extracted DAG nodes permitted before failing closed.
    pub max_nodes: usize,
    /// Number of bottom-up DAG-sharing refinement passes in `extract_dag_aware`.
    pub dag_refine_passes: usize,
}

impl Default for ExtractConfig {
    fn default() -> Self {
        Self {
            max_nodes: 100_000,
            dag_refine_passes: 4,
        }
    }
}

impl ExtractConfig {
    /// Validates that resource caps are strictly positive.
    pub fn validate(&self) -> Result<(), ExtractError> {
        if self.max_nodes == 0 {
            return Err(ExtractError::InvalidConfig { field: "max_nodes" });
        }
        Ok(())
    }
}

/// Structured fail-closed errors returned by extraction and DAG verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ExtractError {
    /// Input `EGraph` has pending un-rebuilt merges (`!eg.is_clean()`).
    #[error("e-graph has pending un-rebuilt merges; call rebuild() before extracting")]
    DirtyEGraph,
    /// Requested root e-class handle lies outside the e-graph arena.
    #[error("invalid root e-class {id} (class count: {class_count})")]
    InvalidRootClass {
        /// Out-of-bounds e-class handle.
        id: EClassId,
        /// Arena length.
        class_count: usize,
    },
    /// Extraction configuration contained a zero limit.
    #[error("extract config `{field}` must be at least 1")]
    InvalidConfig {
        /// Name of the invalid field.
        field: &'static str,
    },
    /// Target e-class contains zero e-nodes.
    #[error("e-class {class} contains no e-nodes")]
    EmptyClass {
        /// Empty canonical e-class.
        class: EClassId,
    },
    /// Root e-class has no finite-cost acyclic (and `Wipe`-preserving) representative.
    #[error("no acyclic representative exists for e-class {root}")]
    NoAcyclicRepresentative {
        /// Unextractable canonical root class.
        root: EClassId,
    },
    /// Extracted DAG exceeded `ExtractConfig::max_nodes`.
    #[error("extracted DAG exceeded node limit {limit}")]
    NodeLimitExceeded {
        /// Configured upper bound on extracted nodes.
        limit: usize,
    },
    /// Extracted DAG verification detected an out-of-bounds handle or cycle.
    #[error("extracted DAG is cyclic or malformed at {node}")]
    CyclicExtractedDag {
        /// Node where the cycle or invalid child handle was detected.
        node: ExtractedId,
    },
}

/// Target cost model for superior-function Knuth–Dijkstra and DAG-aware extraction.
///
/// Implementations must be monotone and superior (`node_cost(node, children) >= children[i]`
/// for every child `i`, using saturating arithmetic so costs never wrap).
pub trait CostModel {
    /// Intrinsic local cost of materializing `node` itself (excluding children).
    fn op_cost(&self, node: &ENode) -> u64;

    /// Total tree cost of `node` given the settled optimal costs of its direct children.
    fn node_cost(&self, node: &ENode, child_costs: &[u64]) -> u64 {
        let mut total = self.op_cost(node);
        for &c in child_costs {
            total = total.saturating_add(c);
        }
        total
    }
}

/// Configurable additive target cost model weighing ops, constants, AC arity, and `Wipe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DefaultCostModel {
    /// Cost of a literal constant node (`ConstInt`/`ConstRat`/`ConstF64`/`ConstF32`/`ConstBool`).
    pub const_cost: u64,
    /// Cost of an opaque variable leaf (`Var`).
    pub var_cost: u64,
    /// Cost of a standard unary operator (`Neg`/`Not`/`Abs`/etc.).
    pub unary_cost: u64,
    /// Cost of a `@cryptosafe` `Wipe` barrier node.
    pub wipe_cost: u64,
    /// Cost of a cheap non-AC binary operator (`Sub`/`Shl`/`Shr`/comparisons).
    pub binary_cost: u64,
    /// Cost of division or modulo (`EBinOp::Div` / `EBinOp::Mod`).
    pub div_mod_cost: u64,
    /// Cost of exponentiation (`EBinOp::Pow`).
    pub pow_cost: u64,
    /// Base cost of a lightweight associative-commutative `AcMulti` operator (`Add`/bitwise/etc.).
    pub ac_base_cost: u64,
    /// Base cost of an associative-commutative multiplication (`EAcOp::Mul`).
    pub mul_base_cost: u64,
    /// Marginal cost per operand of an `AcMulti` operator.
    pub ac_per_arg_cost: u64,
    /// Cost of a branch-free `CtSelect` operator.
    pub ct_select_cost: u64,
    /// Base cost of an extensible tagged `Op` node.
    pub op_base_cost: u64,
    /// Marginal cost per operand of an extensible tagged `Op` node.
    pub op_per_arg_cost: u64,
}

impl Default for DefaultCostModel {
    fn default() -> Self {
        Self {
            const_cost: 1,
            var_cost: 1,
            unary_cost: 2,
            wipe_cost: 2,
            binary_cost: 3,
            div_mod_cost: 12,
            pow_cost: 16,
            ac_base_cost: 1,
            mul_base_cost: 3,
            ac_per_arg_cost: 1,
            ct_select_cost: 3,
            op_base_cost: 3,
            op_per_arg_cost: 1,
        }
    }
}

impl CostModel for DefaultCostModel {
    fn op_cost(&self, node: &ENode) -> u64 {
        match node {
            ENode::ConstInt(_)
            | ENode::ConstRat(_)
            | ENode::ConstF64(_)
            | ENode::ConstF32(_)
            | ENode::ConstBool(_) => self.const_cost,
            ENode::Var(_) => self.var_cost,
            ENode::Unary(EUnaryOp::Wipe, _) => self.wipe_cost,
            ENode::Unary(_, _) => self.unary_cost,
            ENode::Binary(EBinOp::Div | EBinOp::Mod, _, _) => self.div_mod_cost,
            ENode::Binary(EBinOp::Pow, _, _) => self.pow_cost,
            ENode::Binary(_, _, _) => self.binary_cost,
            ENode::AcMulti(op, args) => {
                let base = if *op == EAcOp::Mul {
                    self.mul_base_cost
                } else {
                    self.ac_base_cost
                };
                base.saturating_add(self.ac_per_arg_cost.saturating_mul(args.len() as u64))
            }
            ENode::CtSelect { .. } => self.ct_select_cost,
            ENode::Op { args, .. } => self
                .op_base_cost
                .saturating_add(self.op_per_arg_cost.saturating_mul(args.len() as u64)),
        }
    }
}

/// One node inside a strictly acyclic [`ExtractedDag`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExtractedNode {
    /// Opaque input variable.
    Var(u32),
    /// Exact integer constant.
    ConstInt(Int),
    /// Exact rational constant.
    ConstRat(Rat),
    /// Canonical IEEE `f64` constant.
    ConstF64(CanonF64),
    /// Canonical IEEE `f32` constant.
    ConstF32(CanonF32),
    /// Boolean literal constant.
    ConstBool(bool),
    /// Unary operator referencing a strictly earlier [`ExtractedId`].
    Unary(EUnaryOp, ExtractedId),
    /// Non-AC binary operator.
    Binary(EBinOp, ExtractedId, ExtractedId),
    /// Associative-commutative n-ary operator.
    AcMulti(EAcOp, Vec<ExtractedId>),
    /// `@cryptosafe` branch-free conditional selection.
    CtSelect {
        /// Selector condition node.
        cond: ExtractedId,
        /// True-branch node.
        then_val: ExtractedId,
        /// False-branch node.
        else_val: ExtractedId,
    },
    /// Extensible tagged n-ary operator.
    Op {
        /// Stable operator tag.
        tag: u32,
        /// Ordered operand handles.
        args: Vec<ExtractedId>,
    },
}

impl ExtractedNode {
    /// Invokes `visit` for every direct child [`ExtractedId`] in left-to-right order.
    pub fn for_each_child(&self, mut visit: impl FnMut(ExtractedId)) {
        match self {
            Self::Var(_)
            | Self::ConstInt(_)
            | Self::ConstRat(_)
            | Self::ConstF64(_)
            | Self::ConstF32(_)
            | Self::ConstBool(_) => {}
            Self::Unary(_, a) => visit(*a),
            Self::Binary(_, a, b) => {
                visit(*a);
                visit(*b);
            }
            Self::CtSelect {
                cond,
                then_val,
                else_val,
            } => {
                visit(*cond);
                visit(*then_val);
                visit(*else_val);
            }
            Self::AcMulti(_, args) | Self::Op { args, .. } => {
                for &arg in args {
                    visit(arg);
                }
            }
        }
    }

    /// Returns `true` when this extracted node is a `@cryptosafe` `Wipe` barrier.
    #[must_use]
    pub const fn is_wipe(&self) -> bool {
        matches!(self, Self::Unary(EUnaryOp::Wipe, _))
    }
}

/// Strictly acyclic, topologically post-ordered extracted DAG arena.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedDag {
    /// Post-ordered nodes (`for every i, every child c satisfies c.0 < i`).
    pub nodes: Vec<ExtractedNode>,
    /// Canonical source [`EClassId`] for each extracted node (`1:1` with `nodes`).
    pub source_classes: Vec<EClassId>,
    /// Root handle of the extracted expression.
    pub root: ExtractedId,
    /// Tree cost (counting shared subexpressions per occurrence).
    pub total_tree_cost: u64,
    /// True DAG cost (counting each shared materialized node exactly once).
    pub total_dag_cost: u64,
    /// `true` iff the canonical root e-class carries the `@cryptosafe` secret bit.
    pub root_is_secret: bool,
    /// `true` iff the extracted DAG contains at least one `@cryptosafe` `Wipe` barrier.
    pub contains_wipe: bool,
}

impl ExtractedDag {
    /// Returns `true` iff every node in `self.nodes` strictly precedes all its parents
    /// (`c.0 < i`) and `self.root` is in bounds.
    #[must_use]
    pub fn is_postorder(&self) -> bool {
        let len = self.nodes.len();
        if len == 0 || (self.root.0 as usize) >= len || self.source_classes.len() != len {
            return false;
        }
        for (i, node) in self.nodes.iter().enumerate() {
            let mut ok = true;
            node.for_each_child(|c| {
                if (c.0 as usize) >= i {
                    ok = false;
                }
            });
            if !ok {
                return false;
            }
        }
        true
    }
}

/// Verifies strictly iteratively in `O(V + E)` time that `dag` is non-empty,
/// well-formed, bounds-safe, and free of any directed cycle.
pub fn verify_extracted_dag_acyclic(dag: &ExtractedDag) -> Result<(), ExtractError> {
    let len = dag.nodes.len();
    if len == 0 || (dag.root.0 as usize) >= len || dag.source_classes.len() != len {
        return Err(ExtractError::CyclicExtractedDag { node: dag.root });
    }
    for (i, node) in dag.nodes.iter().enumerate() {
        let mut bad = false;
        node.for_each_child(|c| {
            if (c.0 as usize) >= len {
                bad = true;
            }
        });
        if bad {
            return Err(ExtractError::CyclicExtractedDag {
                node: ExtractedId(u32::try_from(i).unwrap_or(u32::MAX)),
            });
        }
    }
    // Iterative 3-color DFS across all nodes: 0 = unvisited, 1 = on-path, 2 = done.
    let mut color = vec![0u8; len];
    let mut stack: Vec<(usize, bool)> = Vec::new();
    let mut children = Vec::new();
    for start in 0..len {
        if color[start] != 0 {
            continue;
        }
        stack.push((start, false));
        while let Some((idx, exiting)) = stack.pop() {
            if exiting {
                color[idx] = 2;
                continue;
            }
            if color[idx] == 2 {
                continue;
            }
            color[idx] = 1;
            stack.push((idx, true));
            children.clear();
            dag.nodes[idx].for_each_child(|c| children.push(c.0 as usize));
            for &c_idx in children.iter().rev() {
                if color[c_idx] == 1 {
                    return Err(ExtractError::CyclicExtractedDag {
                        node: ExtractedId(u32::try_from(c_idx).unwrap_or(u32::MAX)),
                    });
                }
                if color[c_idx] == 0 {
                    stack.push((c_idx, false));
                }
            }
        }
    }
    Ok(())
}

/// Deterministic, hash-independent total ordering over canonical [`ENode`]s for
/// tie-breaking `(op_tag, arity, payload, child_classes)`.
pub(crate) fn cmp_enode_canonical(a: &ENode, b: &ENode) -> Ordering {
    let tag = |n: &ENode| -> u8 {
        match n {
            ENode::ConstBool(_) => 0,
            ENode::ConstInt(_) => 1,
            ENode::ConstRat(_) => 2,
            ENode::ConstF32(_) => 3,
            ENode::ConstF64(_) => 4,
            ENode::Var(_) => 5,
            ENode::Unary(_, _) => 6,
            ENode::Binary(_, _, _) => 7,
            ENode::CtSelect { .. } => 8,
            ENode::AcMulti(_, _) => 9,
            ENode::Op { .. } => 10,
        }
    };
    let ord = tag(a).cmp(&tag(b));
    if ord != Ordering::Equal {
        return ord;
    }
    match (a, b) {
        (ENode::ConstBool(x), ENode::ConstBool(y)) => x.cmp(y),
        (ENode::ConstInt(x), ENode::ConstInt(y)) => x.cmp(y),
        (ENode::ConstRat(x), ENode::ConstRat(y)) => x.cmp(y),
        (ENode::ConstF32(x), ENode::ConstF32(y)) => x.to_bits().cmp(&y.to_bits()),
        (ENode::ConstF64(x), ENode::ConstF64(y)) => x.to_bits().cmp(&y.to_bits()),
        (ENode::Var(x), ENode::Var(y)) => x.cmp(y),
        (ENode::Unary(oa, ca), ENode::Unary(ob, cb)) => (oa, ca).cmp(&(ob, cb)),
        (ENode::Binary(oa, la, ra), ENode::Binary(ob, lb, rb)) => (oa, la, ra).cmp(&(ob, lb, rb)),
        (
            ENode::CtSelect {
                cond: ca,
                then_val: ta,
                else_val: ea,
            },
            ENode::CtSelect {
                cond: cb,
                then_val: tb,
                else_val: eb,
            },
        ) => (ca, ta, ea).cmp(&(cb, tb, eb)),
        (ENode::AcMulti(oa, aa), ENode::AcMulti(ob, ab)) => {
            (oa, aa.len(), aa).cmp(&(ob, ab.len(), ab))
        }
        (ENode::Op { tag: ta, args: aa }, ENode::Op { tag: tb, args: ab }) => {
            (ta, aa.len(), aa).cmp(&(tb, ab.len(), ab))
        }
        _ => Ordering::Equal,
    }
}
