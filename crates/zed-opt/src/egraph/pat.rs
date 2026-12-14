//! Flat-arena pattern AST (`EPat`), strict validation, and iterative RHS
//! instantiation for e-graph equality saturation (`R7-02a/ematch-rules`).
//!
//! Every [`EPat`] is validated strictly iteratively for non-emptiness, size
//! bounds, handle bounds, acyclicity, and (for rewrite RHS patterns) absence of
//! unbound pattern variables.

#![forbid(unsafe_code)]

use std::fmt;

use thiserror::Error;
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::analysis::MergeReason;
use super::core::EGraph;
use super::node::{EAcOp, EBinOp, EClassId, EGraphError, ENode, EUnaryOp};

/// Default maximum node count permitted in any single [`EPat`].
pub const DEFAULT_MAX_PAT_NODES: usize = 128;

/// Compact `Copy` handle to a node inside an [`EPat`] arena.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PatId(pub u32);

impl Id for PatId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for PatId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "pat{}", self.0)
    }
}

/// Compact `Copy` identifier for a pattern metavariable (`?v0`, `?v1`, ...).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PatVar(pub u32);

impl Id for PatVar {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for PatVar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "?v{}", self.0)
    }
}

/// Errors returned by pattern validation, compilation, and e-matcher config checks.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EmatchError {
    /// Pattern contained zero nodes.
    #[error("pattern must contain at least one node")]
    EmptyPattern,
    /// Pattern exceeded the configured maximum node bound.
    #[error("pattern node count {len} exceeds limit {limit}")]
    PatternTooLarge {
        /// Actual node count.
        len: usize,
        /// Configured node limit.
        limit: usize,
    },
    /// Pattern referenced an out-of-bounds [`PatId`].
    #[error("invalid pattern node id {id} (pattern len: {len})")]
    InvalidPatId {
        /// Out-of-bounds pattern handle.
        id: PatId,
        /// Arena length.
        len: usize,
    },
    /// Pattern graph contained a cycle reachable from its root.
    #[error("cyclic pattern reference at {id}")]
    CyclicPattern {
        /// Node on the detected cycle.
        id: PatId,
    },
    /// Rewrite RHS referenced a pattern variable not bound in the LHS.
    #[error("unbound RHS pattern variable {var}")]
    UnboundRhsVar {
        /// Unbound variable handle.
        var: PatVar,
    },
    /// E-matcher or scheduler limit parameter was zero.
    #[error("e-matcher limit `{field}` must be at least 1")]
    InvalidLimit {
        /// Name of the invalid configuration field.
        field: &'static str,
    },
}

/// Structural node inside a flat-arena [`EPat`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum EPatNode {
    /// Pattern metavariable binding any canonical [`EClassId`].
    Var(PatVar),
    /// Exact integer literal pattern.
    ConstInt(Int),
    /// Exact rational literal pattern.
    ConstRat(Rat),
    /// Canonical `f64` literal pattern.
    ConstF64(CanonF64),
    /// Canonical `f32` literal pattern.
    ConstF32(CanonF32),
    /// Boolean literal pattern.
    ConstBool(bool),
    /// Unary operator pattern.
    Unary(EUnaryOp, PatId),
    /// Ordered binary operator pattern.
    Binary(EBinOp, PatId, PatId),
    /// Associative-commutative multiset pattern (`[ACEqSat]`/`[ACMatch]`).
    AcMulti(EAcOp, Vec<PatId>),
    /// `@cryptosafe` branch-free selection pattern.
    CtSelect {
        /// Selector condition sub-pattern.
        cond: PatId,
        /// True-branch sub-pattern.
        then_val: PatId,
        /// False-branch sub-pattern.
        else_val: PatId,
    },
    /// Extensible tagged n-ary operator pattern.
    Op {
        /// Stable operator discriminant.
        tag: u32,
        /// Ordered operand sub-patterns.
        args: Vec<PatId>,
    },
}

impl EPatNode {
    /// Invokes `visit` once for each direct child [`PatId`] in left-to-right order.
    pub fn for_each_child(&self, mut visit: impl FnMut(PatId)) {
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
}

/// Validated flat-arena pattern AST with explicit root handle.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EPat {
    nodes: Vec<EPatNode>,
    root: PatId,
}

impl EPat {
    /// Constructs and validates an [`EPat`] from raw flat-arena nodes and `root`.
    pub fn from_nodes(nodes: Vec<EPatNode>, root: PatId) -> Result<Self, EmatchError> {
        let pat = Self { nodes, root };
        pat.validate(DEFAULT_MAX_PAT_NODES)?;
        Ok(pat)
    }

    /// Returns all nodes stored in this pattern arena.
    #[must_use]
    pub fn nodes(&self) -> &[EPatNode] {
        &self.nodes
    }

    /// Returns the root [`PatId`] of this pattern.
    #[must_use]
    pub const fn root(&self) -> PatId {
        self.root
    }

    /// Returns the root [`EPatNode`] of this pattern.
    #[must_use]
    pub fn root_node(&self) -> &EPatNode {
        &self.nodes[self.root.0 as usize]
    }

    /// Validates non-emptiness, node limit, child bounds, and strict acyclicity
    /// iteratively (zero recursion).
    pub fn validate(&self, max_nodes: usize) -> Result<(), EmatchError> {
        if self.nodes.is_empty() {
            return Err(EmatchError::EmptyPattern);
        }
        if self.nodes.len() > max_nodes {
            return Err(EmatchError::PatternTooLarge {
                len: self.nodes.len(),
                limit: max_nodes,
            });
        }
        let len = self.nodes.len();
        if (self.root.0 as usize) >= len {
            return Err(EmatchError::InvalidPatId { id: self.root, len });
        }
        let mut bad_child: Option<PatId> = None;
        for node in &self.nodes {
            node.for_each_child(|cid| {
                if bad_child.is_none() && (cid.0 as usize) >= len {
                    bad_child = Some(cid);
                }
            });
        }
        if let Some(id) = bad_child {
            return Err(EmatchError::InvalidPatId { id, len });
        }
        self.validate_acyclic_and_size(max_nodes)
    }

    fn validate_acyclic_and_size(&self, max_nodes: usize) -> Result<(), EmatchError> {
        let mut color = vec![0u8; self.nodes.len()];
        let mut tree_size = vec![0usize; self.nodes.len()];
        let mut stack: Vec<(PatId, bool)> = vec![(self.root, false)];
        let mut children = Vec::new();
        while let Some((pid, exiting)) = stack.pop() {
            let idx = pid.0 as usize;
            if exiting {
                color[idx] = 2;
                let mut sz = 1usize;
                self.nodes[idx].for_each_child(|c| sz = sz.saturating_add(tree_size[c.0 as usize]));
                if sz > max_nodes {
                    return Err(EmatchError::PatternTooLarge {
                        len: sz,
                        limit: max_nodes,
                    });
                }
                tree_size[idx] = sz;
                continue;
            }
            if color[idx] == 2 {
                continue;
            }
            color[idx] = 1;
            stack.push((pid, true));
            children.clear();
            self.nodes[idx].for_each_child(|c| children.push(c));
            for &c in children.iter().rev() {
                let c_idx = c.0 as usize;
                if color[c_idx] == 1 {
                    return Err(EmatchError::CyclicPattern { id: c });
                }
                if color[c_idx] == 0 {
                    stack.push((c, false));
                }
            }
        }
        Ok(())
    }

    /// Collects all distinct [`PatVar`]s reachable from `self.root` in ascending order.
    #[must_use]
    pub fn collect_vars(&self) -> Vec<PatVar> {
        let mut visited = vec![false; self.nodes.len()];
        let mut stack = vec![self.root];
        let mut vars = Vec::new();
        while let Some(pid) = stack.pop() {
            let idx = pid.0 as usize;
            if visited[idx] {
                continue;
            }
            visited[idx] = true;
            if let EPatNode::Var(v) = self.nodes[idx] {
                vars.push(v);
            } else {
                self.nodes[idx].for_each_child(|c| stack.push(c));
            }
        }
        vars.sort_unstable();
        vars.dedup();
        vars
    }

    /// Verifies that every [`PatVar`] reachable in `self` (an RHS) is bound in `lhs`.
    pub fn validate_rhs_vars(&self, lhs: &Self) -> Result<(), EmatchError> {
        let lhs_vars = lhs.collect_vars();
        for v in self.collect_vars() {
            if lhs_vars.binary_search(&v).is_err() {
                return Err(EmatchError::UnboundRhsVar { var: v });
            }
        }
        Ok(())
    }

    /// Instantiates this pattern into `eg` under variable substitution `subst`
    /// strictly iteratively in postorder (flattening [`EPatNode::AcMulti`] nodes).
    pub(crate) fn instantiate(
        &self,
        eg: &mut EGraph,
        subst: &[EClassId],
        var_slots: &FastHashMap<PatVar, usize>,
    ) -> Result<EClassId, EGraphError> {
        let mut memo: Vec<Option<EClassId>> = vec![None; self.nodes.len()];
        let mut stack: Vec<(PatId, bool)> = vec![(self.root, false)];
        let mut children = Vec::new();
        while let Some((pid, ready)) = stack.pop() {
            let idx = pid.0 as usize;
            if memo[idx].is_some() {
                continue;
            }
            if !ready {
                stack.push((pid, true));
                children.clear();
                self.nodes[idx].for_each_child(|c| children.push(c));
                for &c in children.iter().rev() {
                    if memo[c.0 as usize].is_none() {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let cid = instantiate_node(&self.nodes[idx], eg, &memo, subst, var_slots)?;
            memo[idx] = Some(cid);
        }
        Ok(memo[self.root.0 as usize].unwrap_or(EClassId(0)))
    }
}

fn instantiate_node(
    node: &EPatNode,
    eg: &mut EGraph,
    memo: &[Option<EClassId>],
    subst: &[EClassId],
    var_slots: &FastHashMap<PatVar, usize>,
) -> Result<EClassId, EGraphError> {
    match node {
        EPatNode::Var(v) => {
            let slot = var_slots.get(v).copied().unwrap_or(0);
            eg.find(subst[slot])
        }
        EPatNode::ConstInt(n) => eg.add(ENode::ConstInt(n.clone())),
        EPatNode::ConstRat(r) => eg.add(ENode::ConstRat(r.clone())),
        EPatNode::ConstF64(f) => eg.add(ENode::ConstF64(*f)),
        EPatNode::ConstF32(f) => eg.add(ENode::ConstF32(*f)),
        EPatNode::ConstBool(b) => eg.add(ENode::ConstBool(*b)),
        EPatNode::Unary(op, a) => {
            let ca = memo[a.0 as usize].unwrap_or(EClassId(0));
            eg.add(ENode::Unary(*op, ca))
        }
        EPatNode::Binary(op, a, b) => {
            let ca = memo[a.0 as usize].unwrap_or(EClassId(0));
            let cb = memo[b.0 as usize].unwrap_or(EClassId(0));
            eg.add(ENode::Binary(*op, ca, cb))
        }
        EPatNode::AcMulti(op, args) => {
            let resolved: Vec<EClassId> = args
                .iter()
                .map(|a| memo[a.0 as usize].unwrap_or(EClassId(0)))
                .collect();
            let exact = eg.add(ENode::AcMulti(*op, resolved.clone()))?;
            let flat = eg.add_ac_flattened(*op, &resolved)?;
            if eg.find(exact)? != eg.find(flat)? {
                let _ = eg.union(exact, flat, MergeReason::AcCanonicalize)?;
            }
            eg.find(flat)
        }
        EPatNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => eg.add(ENode::CtSelect {
            cond: memo[cond.0 as usize].unwrap_or(EClassId(0)),
            then_val: memo[then_val.0 as usize].unwrap_or(EClassId(0)),
            else_val: memo[else_val.0 as usize].unwrap_or(EClassId(0)),
        }),
        EPatNode::Op { tag, args } => eg.add(ENode::Op {
            tag: *tag,
            args: args
                .iter()
                .map(|a| memo[a.0 as usize].unwrap_or(EClassId(0)))
                .collect(),
        }),
    }
}

/// Ergonomic builder for constructing validated [`EPat`] arenas.
#[derive(Clone, Debug, Default)]
pub struct EPatBuilder {
    nodes: Vec<EPatNode>,
}

impl EPatBuilder {
    /// Creates an empty pattern builder.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    fn push(&mut self, node: EPatNode) -> PatId {
        let id = PatId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node);
        id
    }

    /// Adds a pattern variable `?v{idx}`.
    pub fn var(&mut self, idx: u32) -> PatId {
        self.push(EPatNode::Var(PatVar(idx)))
    }

    /// Adds an exact integer constant node.
    pub fn const_int(&mut self, value: Int) -> PatId {
        self.push(EPatNode::ConstInt(value))
    }

    /// Adds an exact rational constant node.
    pub fn const_rat(&mut self, value: Rat) -> PatId {
        self.push(EPatNode::ConstRat(value))
    }

    /// Adds a canonical `f64` constant node.
    pub fn const_f64(&mut self, value: CanonF64) -> PatId {
        self.push(EPatNode::ConstF64(value))
    }

    /// Adds a canonical `f32` constant node.
    pub fn const_f32(&mut self, value: CanonF32) -> PatId {
        self.push(EPatNode::ConstF32(value))
    }

    /// Adds a Boolean constant node.
    pub fn const_bool(&mut self, value: bool) -> PatId {
        self.push(EPatNode::ConstBool(value))
    }

    /// Adds a unary operator node.
    pub fn unary(&mut self, op: EUnaryOp, arg: PatId) -> PatId {
        self.push(EPatNode::Unary(op, arg))
    }

    /// Adds a non-AC binary operator node.
    pub fn binary(&mut self, op: EBinOp, lhs: PatId, rhs: PatId) -> PatId {
        self.push(EPatNode::Binary(op, lhs, rhs))
    }

    /// Adds an associative-commutative multiset node.
    pub fn ac_multi(&mut self, op: EAcOp, args: Vec<PatId>) -> PatId {
        self.push(EPatNode::AcMulti(op, args))
    }

    /// Adds a constant-time `CtSelect` node.
    pub fn ct_select(&mut self, cond: PatId, then_val: PatId, else_val: PatId) -> PatId {
        self.push(EPatNode::CtSelect {
            cond,
            then_val,
            else_val,
        })
    }

    /// Adds an extensible tagged n-ary `Op` node.
    pub fn op(&mut self, tag: u32, args: Vec<PatId>) -> PatId {
        self.push(EPatNode::Op { tag, args })
    }

    /// Finalizes and validates the built [`EPat`] rooted at `root`.
    pub fn finish(self, root: PatId) -> Result<EPat, EmatchError> {
        EPat::from_nodes(self.nodes, root)
    }

    pub(crate) fn finish_valid(self, root: PatId) -> EPat {
        EPat {
            nodes: self.nodes,
            root,
        }
    }
}
