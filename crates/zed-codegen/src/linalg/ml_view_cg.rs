//! Read-only `O(V + E)` ZIR structural view for `zed-codegen::linalg` ML
//! compiler-pushdown recognition (`Wave O27`).
//!
//! Operates strictly on `zed_zir::ZirModule` without depending on `zed-opt` so
//! the workspace crate DAG remains acyclic.

#![forbid(unsafe_code)]

use std::collections::HashMap;

use zed_intern::SymId;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

/// Unpacked loop-carried slot inside a `Theta` body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ThetaSlot {
    /// Zero-based index into `body.params` (and `node_inputs(theta)`).
    pub(crate) index: usize,
    /// Parameter `ValueId` inside `body`.
    pub(crate) param: ValueId,
    /// Initial value passed into `Theta` from the enclosing region.
    pub(crate) init: ValueId,
    /// Next-iteration `ValueId` (`body.results[index + 1]`).
    pub(crate) next: ValueId,
}

#[derive(Clone, Copy, Debug)]
enum RegionParent {
    Gamma(NodeId),
    Theta(NodeId),
}

/// Compact read-only ZIR structural query helper.
pub(crate) struct ZirView<'m> {
    pub(crate) m: &'m ZirModule,
    region_parents: Option<HashMap<RegionId, RegionParent>>,
}

impl<'m> ZirView<'m> {
    #[cfg(test)]
    pub(crate) const fn new(m: &'m ZirModule) -> Self {
        Self {
            m,
            region_parents: None,
        }
    }

    /// Builds a view with an `O(|root|)` region-parent index so `resolve`
    /// executes in `O(1)` per hop instead of scanning the entire module.
    pub(crate) fn for_region(m: &'m ZirModule, root: RegionId) -> Self {
        let mut parents = HashMap::new();
        let mut stack = vec![root];
        while let Some(rid) = stack.pop() {
            let Some(reg) = m.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = m.nodes.get(nid) else {
                    continue;
                };
                match node.kind {
                    NodeKind::Theta { body } => {
                        parents.insert(body, RegionParent::Theta(nid));
                        stack.push(body);
                    }
                    NodeKind::Gamma { branches } => {
                        for &b in m.gamma_branches(branches).unwrap_or(&[]) {
                            parents.insert(b, RegionParent::Gamma(nid));
                            stack.push(b);
                        }
                    }
                    NodeKind::ElseHandle { body, .. } => stack.push(body),
                    _ => {}
                }
            }
        }
        Self {
            m,
            region_parents: Some(parents),
        }
    }

    pub(crate) fn producer(&self, v: ValueId) -> Option<NodeId> {
        self.m.values.get(v).and_then(|val| match val.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            ValueOrigin::RegionParam { .. } => None,
        })
    }

    /// Resolves a `ValueId` through enclosing `Gamma` forwards and loop-invariant
    /// `Theta` pass-through parameters (`next == param`).
    pub(crate) fn resolve(&self, mut v: ValueId) -> ValueId {
        for _ in 0..16 {
            let Some(outer) = self.m.values.get(v).and_then(|val| match val.origin {
                ValueOrigin::RegionParam { region, index } => {
                    self.resolve_region_param(region, index as usize, v)
                }
                ValueOrigin::NodeOutput { .. } => None,
            }) else {
                break;
            };
            v = outer;
        }
        v
    }

    fn resolve_theta_pass(
        &self,
        nid: NodeId,
        body: RegionId,
        idx: usize,
        param: ValueId,
    ) -> Option<ValueId> {
        let is_pass = self
            .m
            .regions
            .get(body)
            .and_then(|reg| reg.results.get(1 + idx))
            .is_some_and(|&next| next == param);
        is_pass
            .then(|| {
                self.m
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(idx).copied())
            })
            .flatten()
    }

    fn resolve_region_param(
        &self,
        target: RegionId,
        idx: usize,
        param: ValueId,
    ) -> Option<ValueId> {
        if let Some(parents) = &self.region_parents {
            return match parents.get(&target).copied()? {
                RegionParent::Gamma(nid) => self
                    .m
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(1 + idx).copied()),
                RegionParent::Theta(nid) => self.resolve_theta_pass(nid, target, idx, param),
            };
        }
        for (nid, node) in self.m.nodes.iter_enumerated() {
            match node.kind {
                NodeKind::Gamma { branches }
                    if self
                        .m
                        .gamma_branches(branches)
                        .is_some_and(|bs| bs.contains(&target)) =>
                {
                    return self
                        .m
                        .node_inputs(nid)
                        .and_then(|ins| ins.get(1 + idx).copied());
                }
                NodeKind::Theta { body } if body == target => {
                    return self.resolve_theta_pass(nid, body, idx, param);
                }
                _ => {}
            }
        }
        None
    }

    pub(crate) fn prim(&self, v: ValueId) -> Option<(PrimOp, &'m [ValueId])> {
        let nid = self.producer(self.resolve(v))?;
        self.m.nodes.get(nid).and_then(|node| match node.kind {
            NodeKind::Prim(op) => self.m.node_inputs(nid).map(|ins| (op, ins)),
            _ => None,
        })
    }

    pub(crate) fn unary(&self, v: ValueId, op: PrimOp) -> Option<ValueId> {
        self.prim(v).and_then(|p| match p {
            (got, [a]) if got == op => Some(*a),
            _ => None,
        })
    }

    pub(crate) fn binary(&self, v: ValueId, op: PrimOp) -> Option<(ValueId, ValueId)> {
        self.prim(v).and_then(|p| match p {
            (got, [a, b]) if got == op => Some((*a, *b)),
            _ => None,
        })
    }

    fn const_val(&self, v: ValueId) -> Option<&'m ConstVal> {
        let nid = self.producer(self.resolve(v))?;
        let NodeKind::Const(cid) = self.m.nodes.get(nid)?.kind else {
            return None;
        };
        self.m.const_val(cid)
    }

    pub(crate) fn const_int(&self, v: ValueId) -> Option<i64> {
        self.const_val(v).and_then(|c| match c {
            ConstVal::Int(i) => i.as_small(),
            _ => None,
        })
    }

    pub(crate) fn const_f64(&self, v: ValueId) -> Option<f64> {
        self.const_val(v).and_then(|c| match c {
            ConstVal::F64(f) => Some(f.get()),
            _ => None,
        })
    }

    pub(crate) fn const_atom(&self, v: ValueId) -> Option<SymId> {
        self.const_val(v).and_then(|c| match c {
            ConstVal::Atom(s) => Some(*s),
            _ => None,
        })
    }

    pub(crate) fn record_get(&self, v: ValueId) -> Option<(ValueId, SymId)> {
        self.prim(v).and_then(|p| match p {
            (PrimOp::RecordGet(sym), [rec]) => Some((*rec, sym)),
            _ => None,
        })
    }

    /// Returns `(callee, args)` for a direct `Apply` node.
    pub(crate) fn direct_apply(&self, v: ValueId) -> Option<(FuncId, &'m [ValueId])> {
        self.producer(self.resolve(v)).and_then(|nid| {
            let NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } = self.m.nodes.get(nid)?.kind
            else {
                return None;
            };
            self.m.node_inputs(nid).map(|ins| (fid, ins))
        })
    }

    pub(crate) fn is_intrinsic_call(&self, v: ValueId, id: IntrinsicId) -> Option<&'m [ValueId]> {
        self.direct_apply(v)
            .and_then(|(fid, args)| (self.m.intrinsic_of(fid) == Some(id)).then_some(args))
    }

    /// Matches an array read `arr[idx]`, through `ElseHandle` or a 1-hop helper
    /// function whose body is a guarded `ArrayGet(p0, p1)`.
    pub(crate) fn array_read(&self, v: ValueId) -> Option<(ValueId, ValueId)> {
        let rv = self.resolve(v);
        if let Some(pair) = self.raw_else_get(rv) {
            return Some(pair);
        }
        let (fid, args) = self.direct_apply(rv).filter(|(_, a)| a.len() == 2)?;
        let reg = self
            .m
            .funcs
            .get(fid)
            .and_then(|f| self.m.regions.get(f.body))?;
        let (a, i) = (reg.params.len() == 2 && reg.results.len() == 1)
            .then(|| self.raw_else_get(reg.results[0]))
            .flatten()?;
        (a == reg.params[0] && i == reg.params[1]).then_some((args[0], args[1]))
    }

    fn raw_else_get(&self, v: ValueId) -> Option<(ValueId, ValueId)> {
        if let Some((a, i)) = self.binary(v, PrimOp::ArrayGet) {
            return Some((a, i));
        }
        self.producer(v)
            .and_then(|nid| self.m.nodes.get(nid))
            .and_then(|n| match n.kind {
                NodeKind::ElseHandle { body, .. } => self.m.regions.get(body),
                _ => None,
            })
            .and_then(|reg| reg.results.first().copied())
            .and_then(|res| self.binary(res, PrimOp::ArrayGet))
    }

    /// Returns `(theta_node, body_region)` directly inside `v` (looking through
    /// guarding `Gamma`, `RecordMake`, `RecordGet`, `TupleGet`, `ArrayGet`).
    pub(crate) fn theta_of(&self, v: ValueId) -> Option<(NodeId, RegionId)> {
        let mut cur = self.resolve(v);
        for _ in 0..8 {
            let nid = self.producer(cur)?;
            match self.m.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body }) => return Some((nid, body)),
                Some(NodeKind::Gamma { branches }) => {
                    return self
                        .m
                        .gamma_branches(branches)
                        .and_then(|bs| bs.iter().find_map(|&r| self.first_theta_in(r)));
                }
                Some(NodeKind::Prim(
                    PrimOp::RecordGet(_) | PrimOp::TupleGet(_) | PrimOp::ArrayGet,
                )) => {
                    cur = self
                        .m
                        .node_inputs(nid)
                        .and_then(|ins| ins.first().copied())?;
                }
                Some(NodeKind::Prim(PrimOp::RecordMake)) => {
                    cur = self.m.node_inputs(nid).and_then(|ins| {
                        ins.iter().copied().find(|&x| self.const_atom(x).is_none())
                    })?;
                }
                _ => return None,
            }
        }
        None
    }

    pub(crate) fn first_theta_in(&self, region: RegionId) -> Option<(NodeId, RegionId)> {
        self.m.regions.get(region).and_then(|reg| {
            reg.nodes.iter().find_map(|&nid| {
                self.m.nodes.get(nid).and_then(|n| match n.kind {
                    NodeKind::Theta { body } => Some((nid, body)),
                    _ => None,
                })
            })
        })
    }

    /// Collects all loop-carried slots of `theta` (`(theta_nid, body_rid)`).
    pub(crate) fn theta_slots(&self, theta: NodeId, body: RegionId) -> Vec<ThetaSlot> {
        let ins = self.m.node_inputs(theta).unwrap_or(&[]);
        self.m
            .regions
            .get(body)
            .map(|reg| {
                let nexts = reg.results.get(1..).unwrap_or(&[]);
                reg.params
                    .iter()
                    .enumerate()
                    .filter_map(|(index, &param)| {
                        ins.get(index)
                            .zip(nexts.get(index))
                            .map(|(&init, &next)| ThetaSlot {
                                index,
                                param,
                                init,
                                next,
                            })
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Finds the single `0..bound` induction slot (`init == 0`, `next == p + 1`).
    pub(crate) fn induction_slot(&self, slots: &[ThetaSlot]) -> Option<ThetaSlot> {
        slots
            .iter()
            .copied()
            .find(|s| self.const_int(s.init) == Some(0) && self.is_step_one(s.next, s.param))
    }

    fn is_step_one(&self, expr: ValueId, idx: ValueId) -> bool {
        self.binary(expr, PrimOp::Add).is_some_and(|(a, b)| {
            (a == idx && self.const_int(b) == Some(1)) || (b == idx && self.const_int(a) == Some(1))
        })
    }

    /// Extracts the upper bound `N` from a `Theta` whose `continue_pred` checks
    /// `idx + 1 < N` or `idx < N`.
    pub(crate) fn theta_upper_bound(&self, body: RegionId, idx: ValueId) -> Option<ValueId> {
        let pred = self
            .m
            .regions
            .get(body)
            .and_then(|r| r.results.first().copied())?;
        let (lhs, rhs) = self.binary(pred, PrimOp::Lt)?;
        (lhs == idx || self.is_step_one(lhs, idx)).then_some(rhs)
    }

    /// Returns `true` when `slot` is an empty-init `out' = out.push(elem)` builder,
    /// yielding `elem`.
    pub(crate) fn push_builder_elem(&self, slot: ThetaSlot) -> Option<ValueId> {
        let (op, init_ins) = self.prim(slot.init)?;
        if op != PrimOp::ArrayMake || !init_ins.is_empty() {
            return None;
        }
        self.binary(slot.next, PrimOp::ArrayPush)
            .and_then(|(arr, elem)| (arr == slot.param).then_some(elem))
    }

    /// Returns `true` if `region` (transitively) contains any `PortCall` or
    /// indirect `Apply` node.
    pub(crate) fn has_effects_or_indirect(&self, root: RegionId) -> bool {
        let mut stack = vec![root];
        while let Some(rid) = stack.pop() {
            for node in self
                .m
                .regions
                .get(rid)
                .into_iter()
                .flat_map(|r| r.nodes.iter())
                .filter_map(|&nid| self.m.nodes.get(nid))
            {
                match node.kind {
                    NodeKind::PortCall { .. }
                    | NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => return true,
                    NodeKind::Theta { body } | NodeKind::ElseHandle { body, .. } => {
                        stack.push(body);
                    }
                    NodeKind::Gamma { branches } => {
                        stack.extend_from_slice(self.m.gamma_branches(branches).unwrap_or(&[]));
                    }
                    _ => {}
                }
            }
        }
        false
    }
}
