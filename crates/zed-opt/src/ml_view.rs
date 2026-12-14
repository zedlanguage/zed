//! Shared read-only `O(V + E)` ZIR analysis view for the compiler-pushdown
//! ML passes ([`crate::quant_gemm_fuse`], [`crate::online_reduce_fuse`],
//! [`crate::vmap_batch_lift`]).
//!
//! The view indexes value producers and region ownership once, then answers
//! structural queries (constants, guarded array reads, loop induction
//! variables, loop-carried accumulators, loop-result provenance) in `O(1)` or
//! `O(depth)` time.

#![forbid(unsafe_code)]

use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

/// One loop-carried accumulator recognized in a `Theta` body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AccSlot {
    /// Value reading the previous accumulator inside the body.
    pub(crate) acc: ValueId,
    /// Value computing the next accumulator inside the body.
    pub(crate) next: ValueId,
}

/// Indexed read-only view over one [`ZirModule`].
pub(crate) struct MlView<'m> {
    pub(crate) m: &'m ZirModule,
    owner: Vec<Option<NodeId>>,
}

impl<'m> MlView<'m> {
    /// Indexes region ownership in `O(V + E)`.
    pub(crate) fn new(m: &'m ZirModule) -> Self {
        let mut owner = vec![None; m.regions.len()];
        for (nid, node) in m.nodes.iter_enumerated() {
            for child in child_regions(m, node.kind) {
                if let Some(slot) = owner.get_mut(child.0 as usize) {
                    *slot = Some(nid);
                }
            }
        }
        Self { m, owner }
    }

    /// Producer node and output index of `v` (`None` for region params).
    pub(crate) fn producer(&self, v: ValueId) -> Option<NodeId> {
        match self.m.values.get(v)?.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            ValueOrigin::RegionParam { .. } => None,
        }
    }

    /// `(op, inputs)` when `v` is produced by a primitive.
    pub(crate) fn prim(&self, v: ValueId) -> Option<(PrimOp, &'m [ValueId])> {
        let nid = self.producer(v)?;
        match self.m.nodes.get(nid)?.kind {
            NodeKind::Prim(op) => Some((op, self.m.node_inputs(nid)?)),
            _ => None,
        }
    }

    /// Binary primitive operands when `v = op(a, b)`.
    pub(crate) fn binary(&self, v: ValueId, op: PrimOp) -> Option<(ValueId, ValueId)> {
        match self.prim(v)? {
            (got, [a, b]) if got == op => Some((*a, *b)),
            _ => None,
        }
    }

    /// Integer constant value of `v`.
    pub(crate) fn const_int(&self, v: ValueId) -> Option<i64> {
        let nid = self.producer(v)?;
        let NodeKind::Const(cid) = self.m.nodes.get(nid)?.kind else {
            return None;
        };
        match self.m.const_val(cid)? {
            ConstVal::Int(i) => i.as_small(),
            _ => None,
        }
    }

    /// `true` when `v` is produced by a `Const` node.
    pub(crate) fn is_const(&self, v: ValueId) -> bool {
        self.producer(v)
            .and_then(|nid| self.m.nodes.get(nid))
            .is_some_and(|n| matches!(n.kind, NodeKind::Const(_)))
    }

    /// Region defining `v`.
    pub(crate) fn region_of(&self, v: ValueId) -> Option<RegionId> {
        Some(self.m.values.get(v)?.region)
    }

    /// Structural node owning `region`.
    pub(crate) fn owner(&self, region: RegionId) -> Option<NodeId> {
        self.owner.get(region.0 as usize).copied().flatten()
    }

    /// `true` iff `region` is `ancestor` or nested (transitively) inside it.
    pub(crate) fn inside(&self, region: RegionId, ancestor: RegionId) -> bool {
        let mut cur = Some(region);
        let limit = self.m.regions.len();
        let mut steps = 0;
        while let Some(r) = cur {
            if r == ancestor {
                return true;
            }
            if steps >= limit {
                return false;
            }
            steps += 1;
            cur = self
                .owner(r)
                .and_then(|n| self.m.nodes.get(n))
                .map(|n| n.region);
        }
        false
    }

    /// `true` iff `v` is defined strictly outside `body` (loop invariant w.r.t. it).
    pub(crate) fn invariant(&self, v: ValueId, body: RegionId) -> bool {
        self.region_of(v).is_some_and(|r| !self.inside(r, body))
    }

    /// `true` iff `region` belongs to any `@cryptosafe` function body.
    pub(crate) fn in_cryptosafe(&self, region: RegionId) -> bool {
        self.m.cryptosafe_funcs.iter().any(|&fid| {
            self.m
                .funcs
                .get(fid)
                .is_some_and(|f| self.inside(region, f.body))
        })
    }

    /// Number of `Theta` nodes strictly enclosing `node`.
    pub(crate) fn theta_depth(&self, node: NodeId) -> u32 {
        let mut depth = 0u32;
        let mut cur = self.m.nodes.get(node).map(|n| n.region);
        let limit = self.m.regions.len();
        let mut steps = 0;
        while let Some(r) = cur {
            if steps >= limit {
                break;
            }
            steps += 1;
            let own = self.owner(r);
            if let Some(o) = own.and_then(|o| self.m.nodes.get(o)) {
                if matches!(o.kind, NodeKind::Theta { .. }) {
                    depth = depth.saturating_add(1);
                }
                cur = Some(o.region);
            } else {
                cur = None;
            }
        }
        depth
    }

    /// Every `(theta, body)` pair in ascending node order.
    pub(crate) fn thetas(&self) -> Vec<(NodeId, RegionId)> {
        self.m
            .nodes
            .iter_enumerated()
            .filter_map(|(nid, n)| match n.kind {
                NodeKind::Theta { body } => Some((nid, body)),
                _ => None,
            })
            .collect()
    }

    /// `(array, index)` when `v` is `array[index]`, either a bare `ArrayGet` or
    /// the guarded `array[index] else #outOfBounds -> d` `ElseHandle` form.
    pub(crate) fn read(&self, v: ValueId) -> Option<(ValueId, ValueId)> {
        if let Some((a, i)) = self.binary(v, PrimOp::ArrayGet) {
            return Some((a, i));
        }
        let nid = self.producer(v)?;
        let NodeKind::ElseHandle { body, .. } = self.m.nodes.get(nid)?.kind else {
            return None;
        };
        let res = *self.m.regions.get(body)?.results.first()?;
        self.binary(res, PrimOp::ArrayGet)
    }

    /// Body params whose next value is `param + 1` (loop counters).
    pub(crate) fn inductions(&self, body: RegionId) -> Vec<ValueId> {
        let Some(region) = self.m.regions.get(body) else {
            return Vec::new();
        };
        let nexts = region.results.get(1..).unwrap_or(&[]);
        region
            .params
            .iter()
            .zip(nexts)
            .filter(|&(&p, &next)| {
                self.binary(next, PrimOp::Add).is_some_and(|(a, b)| {
                    (a == p && self.const_int(b) == Some(1))
                        || (b == p && self.const_int(a) == Some(1))
                })
            })
            .map(|(&p, _)| p)
            .collect()
    }

    /// `true` iff `v` is a loop index of `body`: a counter param or a
    /// `RangeGet(range, counter)` element.
    pub(crate) fn is_index(&self, v: ValueId, body: RegionId) -> bool {
        let ind = self.inductions(body);
        ind.contains(&v)
            || self
                .binary(v, PrimOp::RangeGet)
                .is_some_and(|(_, k)| ind.contains(&k))
    }

    /// Loop-carried accumulators: direct unpacked `Theta` params and packed
    /// state-array / state-tuple elements (`state[k]` with `next = ArrayMake(.., e_k, ..)`).
    pub(crate) fn accumulators(&self, body: RegionId) -> Vec<AccSlot> {
        let Some(region) = self.m.regions.get(body) else {
            return Vec::new();
        };
        let nexts = region.results.get(1..).unwrap_or(&[]);
        let ind = self.inductions(body);
        let mut out = Vec::new();
        for (&p, &next) in region.params.iter().zip(nexts) {
            if next == p || ind.contains(&p) || self.is_const(next) {
                continue;
            }
            if matches!(
                self.prim(next),
                Some((PrimOp::ArrayMake | PrimOp::TupleMake, _))
            ) {
                continue;
            }
            out.push(AccSlot { acc: p, next });
        }
        for &nid in &region.nodes {
            let Some(&v) = self.m.node_outputs(nid).and_then(<[ValueId]>::first) else {
                continue;
            };
            let (state, k) = match self.prim(v) {
                Some((PrimOp::ArrayGet, [s, k])) => (*s, self.const_int(*k)),
                Some((PrimOp::TupleGet(k), [s])) => (*s, Some(i64::from(k))),
                _ => continue,
            };
            let Some(pos) = region.params.iter().position(|&p| p == state) else {
                continue;
            };
            let Some(&packed) = nexts.get(pos) else {
                continue;
            };
            let elems = match self.prim(packed) {
                Some((PrimOp::ArrayMake | PrimOp::TupleMake, elems)) => elems,
                _ => continue,
            };
            let idx = k.and_then(|k| usize::try_from(k).ok());
            if let Some(&next) = idx.and_then(|i| elems.get(i)) {
                out.push(AccSlot { acc: v, next });
            }
        }
        out
    }

    /// `true` when `acc` is an append-only builder slot (`acc' = acc.push(e)`),
    /// which carries no cross-iteration value dependency (a `fam` / map).
    pub(crate) fn is_push_builder(&self, acc: AccSlot) -> bool {
        self.binary(acc.next, PrimOp::ArrayPush)
            .is_some_and(|(arr, _)| arr == acc.acc)
    }

    /// The `Theta` whose result `v` carries, looking through state
    /// projections, the record packing a Form 2 loop result, and the
    /// guarding `Gamma`(s) that wrap every lowered loop.
    pub(crate) fn loop_of(&self, v: ValueId) -> Option<NodeId> {
        let mut cur = v;
        for _ in 0..8 {
            let ValueOrigin::NodeOutput { node: nid, index } = self.m.values.get(cur)?.origin
            else {
                return None;
            };
            match self.m.nodes.get(nid)?.kind {
                NodeKind::Theta { .. } => return Some(nid),
                NodeKind::Gamma { branches } => {
                    let regions = self.m.gamma_branches(branches)?;
                    if let Some(th) = regions.iter().find_map(|&r| {
                        self.m.regions.get(r)?.nodes.iter().copied().find(|&n| {
                            matches!(
                                self.m.nodes.get(n).map(|x| x.kind),
                                Some(NodeKind::Theta { .. })
                            )
                        })
                    }) {
                        return Some(th);
                    }
                    let fwd = self
                        .m
                        .node_inputs(nid)
                        .and_then(|i| i.get(1..))
                        .unwrap_or(&[]);
                    let out_idx = usize::try_from(index).ok()?;
                    cur = regions.iter().find_map(|&r| {
                        let res = *self.m.regions.get(r)?.results.get(out_idx)?;
                        let cand = match self.m.values.get(res).map(|d| d.origin) {
                            Some(ValueOrigin::RegionParam { region, index: pi }) if region == r => {
                                usize::try_from(pi)
                                    .ok()
                                    .and_then(|k| fwd.get(k))
                                    .copied()
                                    .unwrap_or(res)
                            }
                            _ => res,
                        };
                        (!self.is_const(cand) && self.producer(cand).is_some()).then_some(cand)
                    })?;
                }
                NodeKind::Prim(PrimOp::ArrayGet | PrimOp::TupleGet(_) | PrimOp::RecordGet(_)) => {
                    cur = *self.m.node_inputs(nid)?.first()?;
                }
                NodeKind::Prim(PrimOp::RecordMake) => {
                    let ins = self.m.node_inputs(nid)?;
                    cur = ins.iter().copied().find(|&x| !self.is_const(x))?;
                }
                _ => return None,
            }
        }
        None
    }

    /// Every `Theta` whose result transitively feeds `v` through pure
    /// primitives (bounded backward walk of at most `budget` values).
    pub(crate) fn loops_feeding(&self, v: ValueId, budget: usize) -> Vec<NodeId> {
        let mut out = Vec::new();
        let mut work = vec![v];
        let mut seen = 0usize;
        while let Some(cur) = work.pop() {
            seen += 1;
            if seen > budget {
                break;
            }
            if let Some(theta) = self.loop_of(cur) {
                out.push(theta);
            } else if let Some((_, ins)) = self.prim(cur) {
                work.extend_from_slice(ins);
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Every value used as a node input inside `body` (transitively) but
    /// defined outside it, in ascending value order without duplicates.
    pub(crate) fn free_uses(&self, body: RegionId) -> Vec<ValueId> {
        let mut out: Vec<ValueId> = self
            .subtree_nodes(body)
            .into_iter()
            .flat_map(|nid| self.m.node_inputs(nid).unwrap_or(&[]).iter().copied())
            .filter(|&v| self.invariant(v, body))
            .collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Every node owned by `root` or any region nested inside it (iterative BFS,
    /// `O(subtree)`).
    pub(crate) fn subtree_nodes(&self, root: RegionId) -> Vec<NodeId> {
        let mut out = Vec::new();
        let mut work = vec![root];
        while let Some(r) = work.pop() {
            for &nid in self
                .m
                .regions
                .get(r)
                .map_or(&[][..], |x| x.nodes.as_slice())
            {
                out.push(nid);
                if let Some(node) = self.m.nodes.get(nid) {
                    work.extend(child_regions(self.m, node.kind));
                }
            }
        }
        out
    }
}

/// Child regions directly owned by a node of kind `kind`.
pub(crate) fn child_regions(m: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => m.gamma_branches(branches).unwrap_or(&[]).to_vec(),
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => vec![body],
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let mut out = vec![body];
            out.extend(m.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
            out.extend(default_arm);
            out
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => Vec::new(),
    }
}
