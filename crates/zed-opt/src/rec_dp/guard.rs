//! Path-condition guard formulas (`q_r <op> c`) over recursion indices and
//! exact representative-point witness evaluation (`Wave O22A`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

const MAX_ATOM_CONST: i64 = 1 << 40;
const MAX_REPRESENTATIVES: usize = 4096;
const MAX_PARSE_DEPTH: u32 = 32;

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

    const fn flipped(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            Self::Eq | Self::Ne => self,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GuardNode {
    Const(bool),
    Atom { dim: usize, op: CmpOp, c: i64 },
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
}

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

    pub(crate) fn anchor_consts(&self, dim: usize) -> Vec<i64> {
        self.consts_on(dim)
    }

    pub(crate) fn forall_not(&self, g: u32, ranges: &[DimRange]) -> Option<bool> {
        if ranges.iter().any(|r| r.is_empty()) {
            return Some(true);
        }
        let reps: Vec<Vec<i64>> = (0..ranges.len())
            .map(|r| representatives(&self.consts_on(r), ranges[r]))
            .collect();
        if reps
            .iter()
            .try_fold(1usize, |acc, r| acc.checked_mul(r.len()))?
            > MAX_REPRESENTATIVES
        {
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

    pub(crate) fn forall_holds(&mut self, g: u32, ranges: &[DimRange]) -> Option<bool> {
        let ng = self.not(g);
        self.forall_not(ng, ranges)
    }
}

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

pub(crate) struct GuardCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) rec_params: &'a [ValueId],
    pub(crate) resolve: &'a dyn Fn(ValueId) -> ValueId,
}

impl GuardCtx<'_> {
    pub(crate) fn parse(&self, arena: &mut GuardArena, v: ValueId) -> Option<u32> {
        self.parse_depth(arena, v, 0)
    }

    fn parse_depth(&self, arena: &mut GuardArena, v: ValueId, depth: u32) -> Option<u32> {
        if depth > MAX_PARSE_DEPTH {
            return None;
        }
        let ValueOrigin::NodeOutput { node, index } =
            self.module.values.get((self.resolve)(v))?.origin
        else {
            return None;
        };
        let (kind, ins) = (
            self.module.nodes.get(node)?.kind,
            self.module.node_inputs(node)?,
        );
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
                let node = if op == PrimOp::And {
                    GuardNode::And(a, b)
                } else {
                    GuardNode::Or(a, b)
                };
                Some(arena.push(node))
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

    fn parse_bool_gamma(
        &self,
        arena: &mut GuardArena,
        ins: &[ValueId],
        branches: zed_zir::IdSpan,
        out_index: u32,
        depth: u32,
    ) -> Option<u32> {
        let (brs, pred) = (self.module.gamma_branches(branches)?, *ins.first()?);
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
        let (left, right) = (arena.and(np, g0), arena.and(p, g1));
        Some(arena.push(GuardNode::Or(left, right)))
    }

    pub(crate) fn is_bool(&self, v: ValueId) -> bool {
        self.module
            .edge_fact(v)
            .is_some_and(|f| f.ty == ZirType::Bool)
    }

    pub(crate) fn const_int(&self, v: ValueId) -> Option<i64> {
        const_int_of(self.module, (self.resolve)(v))
    }
}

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
    Int::to_i64(i).filter(|c| c.abs() <= MAX_ATOM_CONST)
}

pub(super) mod ring2_match {
    use zed_hash::FastHashMap;
    use zed_zir::{NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};

    use super::const_int_of;
    use crate::rec_dp::resolve_alias;

    pub(in crate::rec_dp) fn prim_of(
        src: &ZirModule,
        vid: ValueId,
    ) -> Option<(NodeId, PrimOp, &[ValueId])> {
        let ValueOrigin::NodeOutput { node, index: 0 } = src.values.get(vid)?.origin else {
            return None;
        };
        let NodeKind::Prim(op) = src.nodes.get(node)?.kind else {
            return None;
        };
        Some((node, op, src.node_inputs(node).unwrap_or(&[])))
    }

    pub(in crate::rec_dp) fn same_int_expr(src: &ZirModule, a: ValueId, b: ValueId, d: u8) -> bool {
        if a == b || const_int_of(src, a).is_some_and(|x| Some(x) == const_int_of(src, b)) {
            return true;
        }
        let (Some(va), Some(vb)) = (src.values.get(a), src.values.get(b)) else {
            return false;
        };
        let (
            ValueOrigin::NodeOutput { node: na, index: x },
            ValueOrigin::NodeOutput { node: nb, index: y },
        ) = (va.origin, vb.origin)
        else {
            return false;
        };
        if d == 0 || va.region != vb.region || x != y {
            return false;
        }
        match (
            src.nodes.get(na).map(|n| n.kind),
            src.nodes.get(nb).map(|n| n.kind),
        ) {
            (Some(NodeKind::LoadParam { index: i }), Some(NodeKind::LoadParam { index: j })) => {
                i == j
            }
            (Some(NodeKind::Prim(oa)), Some(NodeKind::Prim(ob))) if oa == ob => {
                let (ia, ib) = (
                    src.node_inputs(na).unwrap_or(&[]),
                    src.node_inputs(nb).unwrap_or(&[]),
                );
                ia.len() == ib.len()
                    && ia
                        .iter()
                        .zip(ib)
                        .all(|(&u, &v)| same_int_expr(src, u, v, d - 1))
            }
            _ => false,
        }
    }

    pub(in crate::rec_dp) fn is_plus_c(
        src: &ZirModule,
        vid: ValueId,
        base: ValueId,
        c: i64,
    ) -> bool {
        const_int_of(src, base)
            .zip(const_int_of(src, vid))
            .is_some_and(|(b, v)| b.checked_add(c) == Some(v))
            || prim_of(src, vid).is_some_and(|(_, op, ins)| {
                op == PrimOp::Add
                    && ins.len() == 2
                    && ((same_int_expr(src, ins[0], base, 2)
                        && const_int_of(src, ins[1]) == Some(c))
                        || (same_int_expr(src, ins[1], base, 2)
                            && const_int_of(src, ins[0]) == Some(c)))
            })
    }

    pub(in crate::rec_dp) fn match_ge_pred(
        src: &ZirModule,
        pred: ValueId,
        lo: i64,
    ) -> Option<ValueId> {
        let (_, op, ins) = prim_of(src, pred)?;
        (ins.len() == 2)
            .then(|| match op {
                PrimOp::Le if const_int_of(src, ins[0]) == Some(lo) => Some(ins[1]),
                PrimOp::Ge if const_int_of(src, ins[1]) == Some(lo) => Some(ins[0]),
                PrimOp::Lt if const_int_of(src, ins[0]) == Some(lo - 1) => Some(ins[1]),
                PrimOp::Gt if const_int_of(src, ins[1]) == Some(lo - 1) => Some(ins[0]),
                _ => None,
            })
            .flatten()
    }

    pub(in crate::rec_dp) fn match_le_bound(
        src: &ZirModule,
        cont: ValueId,
        next_v: ValueId,
    ) -> Option<ValueId> {
        let (_, op, ins) = prim_of(src, cont)?;
        (ins.len() == 2)
            .then(|| match op {
                PrimOp::Le if ins[0] == next_v => Some(ins[1]),
                PrimOp::Ge if ins[1] == next_v => Some(ins[0]),
                _ => None,
            })
            .flatten()
    }

    pub(in crate::rec_dp) fn strip_zero_off(
        src: &ZirModule,
        aliases: &FastHashMap<ValueId, ValueId>,
        mut v: ValueId,
    ) -> ValueId {
        for _ in 0..4 {
            v = resolve_alias(aliases, v);
            let Some((_, PrimOp::Sub | PrimOp::Add, ins)) = prim_of(src, v) else {
                break;
            };
            if ins.len() == 2 && const_int_of(src, resolve_alias(aliases, ins[1])) == Some(0) {
                v = ins[0];
            } else {
                break;
            }
        }
        resolve_alias(aliases, v)
    }

    pub(in crate::rec_dp) fn is_minus_one(
        src: &ZirModule,
        aliases: &FastHashMap<ValueId, ValueId>,
        vid: ValueId,
        target: ValueId,
    ) -> bool {
        let Some((_, op, ins)) = prim_of(src, strip_zero_off(src, aliases, vid)) else {
            return false;
        };
        if ins.len() != 2 {
            return false;
        }
        let (a, b) = (
            strip_zero_off(src, aliases, ins[0]),
            strip_zero_off(src, aliases, ins[1]),
        );
        (op == PrimOp::Sub && a == target && const_int_of(src, b) == Some(1))
            || (op == PrimOp::Add
                && ((a == target && const_int_of(src, b) == Some(-1))
                    || (b == target && const_int_of(src, a) == Some(-1))))
    }
}
