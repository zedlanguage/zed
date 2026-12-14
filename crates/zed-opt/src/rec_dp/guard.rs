//! Path-condition guard formulas over recursion indices and their exact
//! representative-point decision procedure for recursive-to-DP lowering
//! (`Wave O22A`).
//!
//! Guards are boolean combinations of single-index threshold atoms
//! `q_r <op> c` parsed from `Gamma` predicates (including short-circuit
//! `&&`/`||` `Gamma` chains). Every atom on index `r` only changes truth at its
//! constant `c`, so the integer line of each index splits into finitely many
//! classes (`(-inf, c_0 - 1]`, `{c_0}`, `[c_0 + 1, c_1 - 1]`, ...). One
//! representative per non-empty class intersected with a query interval is a
//! complete witness set, which makes `forall q in box: !g(q)` decidable exactly
//! by enumerating the product of representatives.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

/// Largest constant magnitude admitted in a threshold atom (keeps `c +/- lag` exact).
const MAX_ATOM_CONST: i64 = 1 << 40;
/// Maximum representative-product size enumerated before refusing (fail closed).
const MAX_REPRESENTATIVES: usize = 4096;
/// Maximum predicate nesting depth parsed before refusing (fail closed).
const MAX_PARSE_DEPTH: u32 = 32;

/// Integer comparison operator of a threshold atom `q_r <op> c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl CmpOp {
    const fn eval(self, x: i64, c: i64) -> bool {
        match self {
            Self::Lt => x < c,
            Self::Le => x <= c,
            Self::Gt => x > c,
            Self::Ge => x >= c,
            Self::Eq => x == c,
            Self::Ne => x != c,
        }
    }

    /// Operator for `c <op'> x` written as `x <op> c`.
    const fn flipped(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
        }
    }

    const fn from_prim(op: PrimOp) -> Option<Self> {
        match op {
            PrimOp::Lt => Some(Self::Lt),
            PrimOp::Le => Some(Self::Le),
            PrimOp::Gt => Some(Self::Gt),
            PrimOp::Ge => Some(Self::Ge),
            PrimOp::Eq => Some(Self::Eq),
            PrimOp::Ne => Some(Self::Ne),
            _ => None,
        }
    }
}

/// One node of a bottom-up guard arena (children always precede parents).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GuardNode {
    Const(bool),
    Atom { dim: usize, op: CmpOp, c: i64 },
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
}

/// Inclusive integer interval (`None` = unbounded side).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct DimRange {
    pub(crate) lo: Option<i64>,
    pub(crate) hi: Option<i64>,
}

impl DimRange {
    pub(crate) const FULL: Self = Self { lo: None, hi: None };

    pub(crate) const fn closed(lo: i64, hi: i64) -> Self {
        Self {
            lo: Some(lo),
            hi: Some(hi),
        }
    }

    /// Intersection of two intervals.
    pub(crate) fn meet(self, other: Self) -> Self {
        let lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        Self { lo, hi }
    }

    pub(crate) fn is_empty(self) -> bool {
        matches!((self.lo, self.hi), (Some(a), Some(b)) if a > b)
    }
}

/// Bottom-up arena of guard formulas over `dims` recursion indices.
#[derive(Clone, Debug, Default)]
pub(crate) struct GuardArena {
    nodes: Vec<GuardNode>,
}

impl GuardArena {
    pub(crate) fn push(&mut self, node: GuardNode) -> u32 {
        self.nodes.push(node);
        u32::try_from(self.nodes.len() - 1).unwrap_or(u32::MAX)
    }

    pub(crate) fn not(&mut self, g: u32) -> u32 {
        self.push(GuardNode::Not(g))
    }

    pub(crate) fn and(&mut self, a: u32, b: u32) -> u32 {
        self.push(GuardNode::And(a, b))
    }

    /// Evaluates guard `root` at integer point `q`.
    pub(crate) fn eval(&self, root: u32, q: &[i64]) -> bool {
        if self.nodes.is_empty() {
            return false;
        }
        let upto = (root as usize).min(self.nodes.len() - 1);
        let mut vals = Vec::with_capacity(upto + 1);
        for node in &self.nodes[..=upto] {
            let at = |i: u32| vals.get(i as usize).copied().unwrap_or(false);
            let v = match *node {
                GuardNode::Const(b) => b,
                GuardNode::Atom { dim, op, c } => q.get(dim).is_some_and(|&x| op.eval(x, c)),
                GuardNode::Not(a) => !at(a),
                GuardNode::And(a, b) => at(a) && at(b),
                GuardNode::Or(a, b) => at(a) || at(b),
            };
            vals.push(v);
        }
        vals.last().copied().unwrap_or(false)
    }

    /// Sorted unique atom constants appearing on index `dim`.
    fn consts_on(&self, dim: usize) -> Vec<i64> {
        let mut cs: Vec<i64> = self
            .nodes
            .iter()
            .filter_map(|n| match *n {
                GuardNode::Atom { dim: d, c, .. } if d == dim => Some(c),
                _ => None,
            })
            .collect();
        cs.sort_unstable();
        cs.dedup();
        cs
    }

    /// Sorted unique atom constants on `dim` (public view for anchor candidates).
    pub(crate) fn anchor_consts(&self, dim: usize) -> Vec<i64> {
        self.consts_on(dim)
    }

    /// Decides `forall q in prod(ranges): !g(q)` exactly; `None` when the
    /// representative product exceeds the refusal budget.
    pub(crate) fn forall_not(&self, g: u32, ranges: &[DimRange]) -> Option<bool> {
        if ranges.iter().any(|r| r.is_empty()) {
            return Some(true);
        }
        let reps: Vec<Vec<i64>> = (0..ranges.len())
            .map(|r| representatives(&self.consts_on(r), ranges[r]))
            .collect();
        let total = reps
            .iter()
            .try_fold(1usize, |acc, r| acc.checked_mul(r.len()))?;
        if total > MAX_REPRESENTATIVES {
            return None;
        }
        let mut cursor = vec![0usize; reps.len()];
        let mut q: Vec<i64> = reps
            .iter()
            .map(|r| r.first().copied().unwrap_or(0))
            .collect();
        loop {
            if self.eval(g, &q) {
                return Some(false);
            }
            let mut r = reps.len();
            loop {
                if r == 0 {
                    return Some(true);
                }
                r -= 1;
                cursor[r] += 1;
                if cursor[r] < reps[r].len() {
                    q[r] = reps[r][cursor[r]];
                    break;
                }
                cursor[r] = 0;
                q[r] = reps[r].first().copied().unwrap_or(0);
            }
        }
    }

    /// Decides `forall q in prod(ranges): g(q)` exactly (see [`Self::forall_not`]).
    pub(crate) fn forall_holds(&mut self, g: u32, ranges: &[DimRange]) -> Option<bool> {
        let ng = self.not(g);
        self.forall_not(ng, ranges)
    }
}

/// One representative per non-empty atom-truth class of `range`.
fn representatives(consts: &[i64], range: DimRange) -> Vec<i64> {
    let mut classes: Vec<DimRange> = Vec::with_capacity(2 * consts.len() + 1);
    let mut prev_hi: Option<i64> = None;
    for &c in consts {
        let lo = prev_hi.map(|p| p + 1);
        if lo.is_none_or(|l| l < c) {
            classes.push(DimRange {
                lo,
                hi: Some(c - 1),
            });
        }
        classes.push(DimRange::closed(c, c));
        prev_hi = Some(c);
    }
    classes.push(DimRange {
        lo: prev_hi.map(|p| p + 1),
        hi: None,
    });
    classes
        .into_iter()
        .map(|cl| cl.meet(range))
        .filter(|cl| !cl.is_empty())
        .map(|cl| cl.lo.or(cl.hi).unwrap_or(0))
        .collect()
}

/// Read-only context for parsing `Gamma` predicates into guard atoms.
pub(crate) struct GuardCtx<'a> {
    pub(crate) module: &'a ZirModule,
    /// Function parameter values per recursion index (`dims` entries).
    pub(crate) rec_params: &'a [ValueId],
    /// Resolves a value through `LoadParam` and `Gamma` branch parameters.
    pub(crate) resolve: &'a dyn Fn(ValueId) -> ValueId,
}

impl GuardCtx<'_> {
    /// Parses boolean value `v` into a guard node, or `None` when unanalyzable.
    pub(crate) fn parse(&self, arena: &mut GuardArena, v: ValueId) -> Option<u32> {
        self.parse_depth(arena, v, 0)
    }

    fn parse_depth(&self, arena: &mut GuardArena, v: ValueId, depth: u32) -> Option<u32> {
        if depth > MAX_PARSE_DEPTH {
            return None;
        }
        let v = (self.resolve)(v);
        let ValueOrigin::NodeOutput { node, index } = self.module.values.get(v)?.origin else {
            return None;
        };
        let kind = self.module.nodes.get(node)?.kind;
        let ins = self.module.node_inputs(node)?;
        match kind {
            NodeKind::Const(cid) => match self.module.const_val(cid)? {
                ConstVal::Bool(b) => Some(arena.push(GuardNode::Const(*b))),
                _ => None,
            },
            NodeKind::Prim(PrimOp::Not) => {
                let a = self.parse_depth(arena, *ins.first()?, depth + 1)?;
                Some(arena.not(a))
            }
            NodeKind::Prim(op @ (PrimOp::And | PrimOp::Or)) => {
                let a = self.parse_depth(arena, *ins.first()?, depth + 1)?;
                let b = self.parse_depth(arena, *ins.get(1)?, depth + 1)?;
                Some(arena.push(if op == PrimOp::And {
                    GuardNode::And(a, b)
                } else {
                    GuardNode::Or(a, b)
                }))
            }
            NodeKind::Prim(op) => self.parse_atom(arena, CmpOp::from_prim(op)?, ins),
            NodeKind::Gamma { branches } => {
                self.parse_bool_gamma(arena, ins, branches, index, depth)
            }
            _ => None,
        }
    }

    fn parse_atom(&self, arena: &mut GuardArena, op: CmpOp, ins: &[ValueId]) -> Option<u32> {
        let (a, b) = ((self.resolve)(*ins.first()?), (self.resolve)(*ins.get(1)?));
        let (dim, c, op) = if let Some(d) = self.rec_params.iter().position(|&p| p == a) {
            (d, self.const_int(b)?, op)
        } else {
            let d = self.rec_params.iter().position(|&p| p == b)?;
            (d, self.const_int(a)?, op.flipped())
        };
        Some(arena.push(GuardNode::Atom { dim, op, c }))
    }

    /// `Gamma(p, [b0, b1])` yielding a bool: `(!p && R0) || (p && R1)`.
    fn parse_bool_gamma(
        &self,
        arena: &mut GuardArena,
        ins: &[ValueId],
        branches: zed_zir::IdSpan,
        out_index: u32,
        depth: u32,
    ) -> Option<u32> {
        let brs = self.module.gamma_branches(branches)?;
        let pred = *ins.first()?;
        if brs.len() != 2 || !self.is_bool(pred) {
            return None;
        }
        let r0 = *self
            .module
            .regions
            .get(brs[0])?
            .results
            .get(out_index as usize)?;
        let r1 = *self
            .module
            .regions
            .get(brs[1])?
            .results
            .get(out_index as usize)?;
        let p = self.parse_depth(arena, pred, depth + 1)?;
        let g0 = self.parse_depth(arena, r0, depth + 1)?;
        let g1 = self.parse_depth(arena, r1, depth + 1)?;
        let np = arena.not(p);
        let left = arena.and(np, g0);
        let right = arena.and(p, g1);
        Some(arena.push(GuardNode::Or(left, right)))
    }

    pub(crate) fn is_bool(&self, v: ValueId) -> bool {
        self.module
            .edge_fact(v)
            .is_some_and(|f| f.ty == ZirType::Bool)
    }

    /// Exact small integer constant behind `v` (`|c| <= 2^40`).
    pub(crate) fn const_int(&self, v: ValueId) -> Option<i64> {
        const_int_of(self.module, (self.resolve)(v))
    }
}

/// Exact small integer constant produced by a `Const` node (`|c| <= 2^40`).
pub(crate) fn const_int_of(module: &ZirModule, v: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(v)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    let ConstVal::Int(i) = module.const_val(cid)? else {
        return None;
    };
    let c = Int::to_i64(i)?;
    (c.abs() <= MAX_ATOM_CONST).then_some(c)
}
