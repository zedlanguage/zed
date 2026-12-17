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

use zed_ds::DenseMap;

#[path = "rc_reuse_pool.rs"]
mod pool;
pub(crate) use pool::promote_reuse_owned_params;
use pool::{DropSource, ReuseCandidate, ReusePool, union_single_tuple_layout};

use crate::facts::{AliasClass, ZirType};
use crate::ir::{ApplyTarget, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};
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
    match module.edge_fact(vid).map(|f| &f.ty) {
        Some(ZirType::Tuple(elems)) => u32::try_from(elems.len()).ok().map(ReuseLayout::Tuple),
        Some(ZirType::Range(_)) => crate::prim_meta::range_fact_layout(module, origin),
        Some(ZirType::Union(arms)) => union_single_tuple_layout(arms),
        _ => None,
    }
}

fn propagate_child_param_layouts(
    module: &ZirModule,
    nid: NodeId,
    layouts: &mut DenseMap<ValueId, Option<ReuseLayout>>,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            for (slot, &fwd) in inputs.iter().skip(1).enumerate() {
                let Some(layout) = layouts.get(fwd).copied().flatten() else {
                    continue;
                };
                for &br in brs {
                    if let Some(&p) = module.regions.get(br).and_then(|r| r.params.get(slot)) {
                        fill_if_unknown(module, layouts, p, layout);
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

/// Read-only tables shared by every region during reuse pairing.
#[derive(Clone, Copy)]
struct ReuseTables<'a> {
    /// Static allocation layouts from [`infer_value_layouts`].
    layouts: &'a DenseMap<ValueId, Option<ReuseLayout>>,
    /// Inferred static aliasing of every value.
    aliases: &'a DenseMap<ValueId, AliasClass>,
    /// Values a callee may hand back on failure; their drops are never reused.
    callee_restitute: &'a CalleeRestituteMap,
}

/// Per-region pairing accumulator.
struct PairAcc<'a> {
    /// Candidate pool, shared across regions.
    pool: &'a mut ReusePool,
    /// Per-node pre ops receiving `TryReuse`.
    pre: &'a mut DenseMap<NodeId, Vec<RcOp>>,
    /// Entry-op positions consumed by a reuse.
    removed_entry: Vec<usize>,
    /// Post-op positions consumed by a reuse, keyed by owning node.
    removed_post: BTreeMap<NodeId, Vec<usize>>,
}

/// Returns the dropped value of a `Drop` / `DropResidual` op and whether its
/// pending drop may still retain live heap children.
///
/// A zero-mask residual is childless only when the dismantled aggregate is
/// statically [`AliasClass::Unique`]: the runtime take vacates a taken slot
/// only on a dynamically unique shell and otherwise leaves the slot holding
/// the child (`zed_jit_tuple_take_owned` / `zed_jit_record_take_owned`).
fn drop_candidate_info(
    op: RcOp,
    aliases: &DenseMap<ValueId, AliasClass>,
) -> Option<(ValueId, bool)> {
    match op {
        RcOp::Drop(v) => Some((v, true)),
        RcOp::DropResidual {
            agg,
            remaining_mask,
        } => {
            let unique = aliases.get(agg).copied() == Some(AliasClass::Unique);
            Some((agg, remaining_mask != 0 || !unique))
        }
        _ => None,
    }
}

/// Pushes every eligible drop in `ops` as a candidate; `src_node` is the
/// owning node for post ops and `None` for region entry ops.
fn push_drops(
    t: ReuseTables<'_>,
    rid: RegionId,
    ops: &[RcOp],
    src_node: Option<NodeId>,
    pool: &mut ReusePool,
) {
    for (idx, &op) in ops.iter().enumerate() {
        if let Some((v, holds_children)) = drop_candidate_info(op, t.aliases)
            && !t.callee_restitute.is_restitutable_value(rid, v)
        {
            let zero_residual = matches!(
                op,
                RcOp::DropResidual {
                    remaining_mask: 0,
                    ..
                }
            );
            let source = src_node.map_or(DropSource::Entry(idx), |nid| DropSource::Post(nid, idx));
            push_candidate(t, v, source, holds_children, zero_residual, pool);
        }
    }
}

/// Pairs one node: reuses a candidate for its allocation, clears or evicts
/// the pool at barriers and CoW mutators, then adds the node's post drops.
fn pair_node(
    module: &ZirModule,
    t: ReuseTables<'_>,
    rid: RegionId,
    post_ops: &DenseMap<NodeId, Vec<RcOp>>,
    nid: NodeId,
    acc: &mut PairAcc<'_>,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    if let Some(target_layout) = alloc_layout(module, nid)
        && module
            .node_outputs(nid)
            .and_then(|outs| outs.first())
            .is_some_and(|&out| value_needs_rc(module, out))
        && let Some(cand) = acc
            .pool
            .take(target_layout, module.node_inputs(nid).unwrap_or(&[]))
    {
        record_pick(acc, nid, cand);
    }

    if matches!(
        node.kind,
        NodeKind::Apply {
            target: ApplyTarget::Direct(_),
        }
    ) {
        acc.pool.evict_for_infallible_call();
    } else if is_reuse_barrier(node.kind) {
        acc.pool.clear();
    } else if matches!(node.kind, NodeKind::Prim(op) if crate::prim_meta::prim_is_cow_mutator(op)) {
        acc.pool.evict_child_holders();
    }

    let posts = post_ops.get(nid).map_or(&[][..], Vec::as_slice);
    push_drops(t, rid, posts, Some(nid), acc.pool);
}

/// Records a reuse of `cand` by allocation `nid`: appends `TryReuse` to the
/// node's pre ops when that list exists and marks the candidate's drop for removal.
fn record_pick(acc: &mut PairAcc<'_>, nid: NodeId, cand: ReuseCandidate) {
    if let Some(pre) = acc.pre.get_mut(nid) {
        pre.push(RcOp::TryReuse {
            from: cand.from,
            target_node: nid,
        });
    }
    match cand.source {
        DropSource::Entry(idx) => acc.removed_entry.push(idx),
        DropSource::Post(src_nid, idx) => acc.removed_post.entry(src_nid).or_default().push(idx),
    }
}

/// Pairs eligible last-use [`RcOp::Drop`]s in `region` with subsequent
/// layout-compatible allocations into [`RcOp::TryReuse`], compacting consumed
/// drops from `entry_ops` and `post_ops` in `O(V + E)` amortized time.
#[expect(
    clippy::too_many_arguments,
    reason = "reuse pass updates entry_ops and per-node pre/post buffers using a shared pool and tables"
)]
fn pair_region_reuse(
    module: &ZirModule,
    rid: RegionId,
    node_order: &[NodeId],
    t: ReuseTables<'_>,
    pool: &mut ReusePool,
    entry_ops: &mut Vec<RcOp>,
    pre_ops: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_ops: &mut DenseMap<NodeId, Vec<RcOp>>,
) {
    pool.clear();
    push_drops(t, rid, entry_ops, None, pool);
    let mut acc = PairAcc {
        pool,
        pre: pre_ops,
        removed_entry: Vec::new(),
        removed_post: BTreeMap::new(),
    };
    for &nid in node_order {
        pair_node(module, t, rid, post_ops, nid, &mut acc);
    }

    // Removal happens after the scan, so post-op positions recorded above stay valid.
    let PairAcc {
        mut removed_entry,
        removed_post,
        ..
    } = acc;
    remove_indices(entry_ops, &mut removed_entry);
    for (src_nid, mut idxs) in removed_post {
        if let Some(posts) = post_ops.get_mut(src_nid) {
            remove_indices(posts, &mut idxs);
        }
    }
}

/// Adds `v` to `pool` unless it may be shared or borrowed or has no known layout.
fn push_candidate(
    t: ReuseTables<'_>,
    v: ValueId,
    source: DropSource,
    holds_children: bool,
    zero_residual: bool,
    pool: &mut ReusePool,
) {
    let alias = t.aliases.get(v).copied().unwrap_or(AliasClass::Unknown);
    if matches!(alias, AliasClass::Shared | AliasClass::Borrowed) {
        return;
    }
    let Some(layout) = t.layouts.get(v).copied().flatten() else {
        return;
    };
    pool.push_with_shell(
        ReuseCandidate {
            from: v,
            layout,
            source,
        },
        holds_children,
        zero_residual,
    );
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
    let tables = ReuseTables {
        layouts,
        aliases: inferred_alias,
        callee_restitute,
    };
    let mut reuse_pool = ReusePool::new(module.values.len());
    for &rid in &liveness.region_postorder {
        if let Some(reg_plan) = regions.get_mut(rid) {
            pair_region_reuse(
                module,
                rid,
                &reg_plan.node_order,
                tables,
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
