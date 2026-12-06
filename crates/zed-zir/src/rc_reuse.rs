//! Perceus in-place reuse layout matching and drop-to-reuse pairing.
//!
//! Reference: A. Reinking, N. Xie, L. de Moura, and D. Leijen, "Perceus:
//! Garbage Free Reference Counting with Reuse", PLDI 2021,
//! DOI: `10.1145/3453483.3454032` (checked 2026-11-29): Section 2.3.
//!
//! Pairs last-use [`RcOp::Drop`] sites of non-shared heap values with
//! subsequent layout-compatible allocations (`Tuple`, `Array`, `AtomPayload`,
//! `Closure`) in the same region without crossing effect or control barriers,
//! mapping 1-to-1 onto `zed-rt`'s `try_reuse_or_alloc` layout classes.

use std::collections::BTreeMap;

use zed_ds::{DenseMap, Id};

use crate::facts::{AliasClass, ZirType};
use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::rc_liveness::ModuleLiveness;
pub use crate::rc_model::RcOp;
use crate::rc_model::RegionRcPlan;
use crate::rc_outcomes::CalleeRestituteMap;

/// Runtime byte-layout equivalence class matching `zed-rt`'s `object_layout`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReuseSizeClass {
    /// Contiguous `[RcHeader (24B) | Word; words]` (`Tuple`, `Array`, 1-word `AtomPayload`).
    WordSeq(u32),
    /// Contiguous `[RcHeader (24B) | fn_ptr (8B) | Word; captures]` (`Closure`).
    ClosureWords(u32),
    /// Fixed `[RcHeader (24B) | RangeBody (32B)]` (`ObjTag::Range`).
    Range,
}

/// Statically known heap allocation layout for Perceus reuse pairing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReuseLayout {
    /// Fixed-arity tuple of `arity` words (`ObjTag::Tuple`).
    Tuple(u32),
    /// Fixed-length array allocation of `len` words (`ObjTag::Array`).
    Array(u32),
    /// Single-payload failure/variant atom (`ObjTag::AtomPayload`, `cap = 1`).
    AtomPayload,
    /// Closure carrying `capture_count` environment words (`ObjTag::Closure`).
    Closure(u32),
    /// Fixed-size integer range allocation (`ObjTag::Range`).
    Range,
}

impl ReuseLayout {
    /// Returns the runtime allocation size class corresponding to `zed-rt::object_layout`.
    #[must_use]
    pub const fn size_class(self) -> ReuseSizeClass {
        match self {
            Self::Tuple(n) | Self::Array(n) => ReuseSizeClass::WordSeq(n),
            Self::AtomPayload => ReuseSizeClass::WordSeq(1),
            Self::Closure(n) => ReuseSizeClass::ClosureWords(n),
            Self::Range => ReuseSizeClass::Range,
        }
    }

    /// Returns `true` when `self` and `other` have identical runtime `std::alloc::Layout`.
    #[must_use]
    pub const fn is_compatible(self, other: Self) -> bool {
        matches!(
            (self.size_class(), other.size_class()),
            (ReuseSizeClass::WordSeq(a), ReuseSizeClass::WordSeq(b))
                | (ReuseSizeClass::ClosureWords(a), ReuseSizeClass::ClosureWords(b))
                if a == b
        ) || matches!(
            (self.size_class(), other.size_class()),
            (ReuseSizeClass::Range, ReuseSizeClass::Range)
        )
    }
}

/// Returns the static heap allocation layout produced by `nid`, if it is a
/// reuse-eligible allocation node (`TupleMake`, `ArrayMake`, 1-arg `AtomWrap`, `Lambda`, `Range`).
#[must_use]
pub fn alloc_layout(module: &ZirModule, nid: NodeId) -> Option<ReuseLayout> {
    let node = module.nodes.get(nid)?;
    let in_len =
        u32::try_from(module.node_inputs(nid).map_or(0, <[ValueId]>::len)).unwrap_or(u32::MAX);
    match node.kind {
        NodeKind::Prim(PrimOp::TupleMake) => Some(ReuseLayout::Tuple(in_len)),
        NodeKind::Prim(PrimOp::ArrayMake) => Some(ReuseLayout::Array(in_len)),
        NodeKind::Prim(PrimOp::AtomWrap(_)) if in_len == 1 => Some(ReuseLayout::AtomPayload),
        NodeKind::Prim(PrimOp::BoxAllocZeroed) => {
            crate::prim_meta::box_alloc_zeroed_layout(module, nid, in_len)
        }
        NodeKind::Prim(PrimOp::RangeMake { .. } | PrimOp::RangeMakeOpen | PrimOp::RangeSlice) => {
            (!crate::prim_meta::range_node_has_atom_edge(module, nid)).then_some(ReuseLayout::Range)
        }
        NodeKind::Lambda { .. } => Some(ReuseLayout::Closure(in_len)),
        _ => None,
    }
}

/// Infers static [`ReuseLayout`]s for all values in `module` in one `O(V + E)`
/// top-down pass over the region forest.
#[must_use]
pub fn infer_value_layouts(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> DenseMap<ValueId, Option<ReuseLayout>> {
    let mut layouts: DenseMap<ValueId, Option<ReuseLayout>> =
        DenseMap::with_capacity(module.values.len());
    for (vid, def) in module.values.iter_enumerated() {
        let base = direct_value_layout(module, vid, def.origin);
        layouts.insert(vid, base);
    }

    // Preorder (parents before children) propagates known container layouts
    // into forwarded Gamma, ElseHandle, and layout-invariant Theta params.
    for &rid in liveness.region_postorder.iter().rev() {
        for &nid in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice())
        {
            propagate_child_param_layouts(module, nid, &mut layouts);
        }
    }
    layouts
}

fn direct_value_layout(
    module: &ZirModule,
    vid: ValueId,
    origin: ValueOrigin,
) -> Option<ReuseLayout> {
    if let ValueOrigin::NodeOutput { node, index: 0 } = origin
        && let Some(layout) = alloc_layout(module, node)
    {
        return Some(layout);
    }
    if let Some(fact) = module.edge_fact(vid) {
        match &fact.ty {
            ZirType::Tuple(elems) => {
                return u32::try_from(elems.len()).ok().map(ReuseLayout::Tuple);
            }
            ZirType::Range(_) => return crate::prim_meta::range_fact_layout(module, origin),
            _ => {}
        }
    }
    None
}

fn propagate_child_param_layouts(
    module: &ZirModule,
    nid: NodeId,
    layouts: &mut DenseMap<ValueId, Option<ReuseLayout>>,
) {
    if let Some(node) = module.nodes.get(nid) {
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Gamma { branches } => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]);
                for (slot, &fwd) in inputs.iter().skip(1).enumerate() {
                    if let Some(layout) = layouts.get(fwd).copied().flatten() {
                        for &br in brs {
                            if let Some(&p) =
                                module.regions.get(br).and_then(|r| r.params.get(slot))
                            {
                                fill_if_unknown(module, layouts, p, layout);
                            }
                        }
                    }
                }
            }
            NodeKind::Theta { body } => {
                if let Some(body_reg) = module.regions.get(body) {
                    for (slot, &init) in inputs.iter().enumerate() {
                        if let Some(init_layout) = layouts.get(init).copied().flatten()
                            && let (Some(&param), Some(&next)) =
                                (body_reg.params.get(slot), body_reg.results.get(slot + 1))
                            && (next == param
                                || layouts.get(next).copied().flatten() == Some(init_layout))
                        {
                            fill_if_unknown(module, layouts, param, init_layout);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Fills a forwarded param's layout; a `Range` layout is withheld when the
/// param's own fact admits an atom, matching `rc_verify::indep_layout`.
fn fill_if_unknown(
    module: &ZirModule,
    layouts: &mut DenseMap<ValueId, Option<ReuseLayout>>,
    vid: ValueId,
    layout: ReuseLayout,
) {
    let atom_range =
        matches!(layout, ReuseLayout::Range) && crate::prim_meta::value_may_be_atom(module, vid);
    if layouts.get(vid).copied().flatten().is_none() && !atom_range {
        layouts.insert(vid, Some(layout));
    }
}

#[derive(Clone, Copy, Debug)]
enum DropSource {
    Entry(usize),
    Post(NodeId, usize),
}

#[derive(Clone, Copy, Debug)]
struct ReuseCandidate {
    from: ValueId,
    layout: ReuseLayout,
    source: DropSource,
}

#[inline]
const fn is_reuse_barrier(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Apply { .. }
            | NodeKind::Gamma { .. }
            | NodeKind::Theta { .. }
            | NodeKind::ElseHandle { .. }
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. }
            | NodeKind::PortCall { .. }
    )
}

/// Reusable `O(V + E)` Perceus candidate pool with exact-layout and size-class
/// LIFO stacks, lazy deletion, and `O(1)` input-overlap stamping.
pub(crate) struct ReusePool {
    candidates: Vec<Option<ReuseCandidate>>,
    by_exact: BTreeMap<ReuseLayout, Vec<u32>>,
    by_class: BTreeMap<ReuseSizeClass, Vec<u32>>,
    skipped: Vec<u32>,
    input_stamp: Vec<u32>,
    cur_stamp: u32,
}

impl ReusePool {
    pub(crate) fn new(value_count: usize) -> Self {
        Self {
            candidates: Vec::new(),
            by_exact: BTreeMap::new(),
            by_class: BTreeMap::new(),
            skipped: Vec::new(),
            input_stamp: vec![0u32; value_count],
            cur_stamp: 0,
        }
    }

    fn clear(&mut self) {
        self.candidates.clear();
        self.by_exact.clear();
        self.by_class.clear();
        self.skipped.clear();
    }

    fn push(&mut self, cand: ReuseCandidate) {
        let Ok(id) = u32::try_from(self.candidates.len()) else {
            return;
        };
        self.candidates.push(Some(cand));
        self.by_exact.entry(cand.layout).or_default().push(id);
        self.by_class
            .entry(cand.layout.size_class())
            .or_default()
            .push(id);
    }

    fn stamp_inputs(&mut self, inputs: &[ValueId]) -> u32 {
        if self.cur_stamp == u32::MAX {
            self.input_stamp.fill(0);
            self.cur_stamp = 1;
        } else {
            self.cur_stamp += 1;
        }
        let stamp = self.cur_stamp;
        for &inp in inputs {
            if let Some(slot) = self.input_stamp.get_mut(inp.index()) {
                *slot = stamp;
            }
        }
        stamp
    }

    fn take(&mut self, target_layout: ReuseLayout, inputs: &[ValueId]) -> Option<ReuseCandidate> {
        let stamp = self.stamp_inputs(inputs);
        if let Some(stack) = self.by_exact.get_mut(&target_layout)
            && let Some(cand) = pop_non_input(
                stack,
                &mut self.candidates,
                &self.input_stamp,
                stamp,
                &mut self.skipped,
            )
        {
            return Some(cand);
        }
        let stack = self.by_class.get_mut(&target_layout.size_class())?;
        pop_non_input(
            stack,
            &mut self.candidates,
            &self.input_stamp,
            stamp,
            &mut self.skipped,
        )
    }
}

fn pop_non_input(
    stack: &mut Vec<u32>,
    candidates: &mut [Option<ReuseCandidate>],
    input_stamp: &[u32],
    stamp: u32,
    skipped: &mut Vec<u32>,
) -> Option<ReuseCandidate> {
    skipped.clear();
    let mut chosen = None;
    while let Some(id) = stack.pop() {
        let Some(slot) = candidates.get_mut(id as usize) else {
            continue;
        };
        let Some(cand) = *slot else {
            continue;
        };
        if input_stamp.get(cand.from.index()).copied() == Some(stamp) {
            skipped.push(id);
            continue;
        }
        *slot = None;
        chosen = Some(cand);
        break;
    }
    while let Some(id) = skipped.pop() {
        stack.push(id);
    }
    chosen
}

/// Pairs eligible last-use [`RcOp::Drop`]s in `region` with subsequent
/// layout-compatible allocations into [`RcOp::TryReuse`], compacting consumed
/// drops from `entry_ops` and `post_ops` in `O(V + E)` amortized time.
#[expect(
    clippy::too_many_arguments,
    reason = "reuse pass updates entry_ops and per-node pre/post buffers using shared pool, layout, and alias tables"
)]
pub(crate) fn pair_region_reuse(
    module: &ZirModule,
    rid: RegionId,
    node_order: &[NodeId],
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    aliases: &DenseMap<ValueId, AliasClass>,
    callee_restitute: &CalleeRestituteMap,
    pool: &mut ReusePool,
    entry_ops: &mut Vec<RcOp>,
    pre_ops: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_ops: &mut DenseMap<NodeId, Vec<RcOp>>,
) {
    pool.clear();
    let mut removed_entry: Vec<usize> = Vec::new();
    let mut removed_post: BTreeMap<NodeId, Vec<usize>> = BTreeMap::new();

    for (idx, &op) in entry_ops.iter().enumerate() {
        if let RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. } = op
            && !callee_restitute.is_restitutable_value(rid, v)
        {
            push_candidate(v, DropSource::Entry(idx), layouts, aliases, pool);
        }
    }

    for &nid in node_order {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        if let Some(target_layout) = alloc_layout(module, nid)
            && module
                .node_outputs(nid)
                .and_then(|outs| outs.first())
                .is_some_and(|&out| value_needs_rc(module, out))
            && let Some(cand) = pool.take(target_layout, module.node_inputs(nid).unwrap_or(&[]))
        {
            if let Some(pre) = pre_ops.get_mut(nid) {
                pre.push(RcOp::TryReuse {
                    from: cand.from,
                    target_node: nid,
                });
            }
            match cand.source {
                DropSource::Entry(idx) => removed_entry.push(idx),
                DropSource::Post(src_nid, idx) => {
                    removed_post.entry(src_nid).or_default().push(idx);
                }
            }
        }

        if is_reuse_barrier(node.kind) {
            pool.clear();
        }

        for (idx, &op) in post_ops
            .get(nid)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .enumerate()
        {
            if let RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. } = op
                && !callee_restitute.is_restitutable_value(rid, v)
            {
                push_candidate(v, DropSource::Post(nid, idx), layouts, aliases, pool);
            }
        }
    }

    remove_indices(entry_ops, &mut removed_entry);
    for (src_nid, mut idxs) in removed_post {
        if let Some(posts) = post_ops.get_mut(src_nid) {
            remove_indices(posts, &mut idxs);
        }
    }
}

fn push_candidate(
    v: ValueId,
    source: DropSource,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    aliases: &DenseMap<ValueId, AliasClass>,
    pool: &mut ReusePool,
) {
    let alias = aliases.get(v).copied().unwrap_or(AliasClass::Unknown);
    if matches!(alias, AliasClass::Shared | AliasClass::Borrowed) {
        return;
    }
    let Some(layout) = layouts.get(v).copied().flatten() else {
        return;
    };
    pool.push(ReuseCandidate {
        from: v,
        layout,
        source,
    });
}

fn remove_indices(ops: &mut Vec<RcOp>, indices: &mut [usize]) {
    if indices.is_empty() {
        return;
    }
    indices.sort_unstable();
    let mut rem = 0usize;
    let mut cur = 0usize;
    ops.retain(|_| {
        while rem < indices.len() && indices[rem] < cur {
            rem += 1;
        }
        let drop_this = rem < indices.len() && indices[rem] == cur;
        cur += 1;
        !drop_this
    });
}
/// Runs Perceus in-place reuse pairing across all regions in postorder.
#[expect(
    clippy::too_many_arguments,
    reason = "module-wide reuse pairing coordinates layouts, aliases, callee restitution exclusions, and op maps"
)]
pub(crate) fn run_module_reuse_pairing(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    inferred_alias: &DenseMap<ValueId, AliasClass>,
    callee_restitute: &CalleeRestituteMap,
    regions: &mut DenseMap<RegionId, RegionRcPlan>,
    pre_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &mut DenseMap<NodeId, Vec<RcOp>>,
) {
    let mut reuse_pool = ReusePool::new(module.values.len());
    for &rid in &liveness.region_postorder {
        if let Some(reg_plan) = regions.get_mut(rid) {
            pair_region_reuse(
                module,
                rid,
                &reg_plan.node_order,
                layouts,
                inferred_alias,
                callee_restitute,
                &mut reuse_pool,
                &mut reg_plan.entry_ops,
                pre_map,
                post_map,
            );
        }
    }
}

#[cfg(test)]
#[path = "rc_reuse_tests.rs"]
mod tests;
