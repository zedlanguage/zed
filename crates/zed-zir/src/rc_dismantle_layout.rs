//! Flattened ownership-slot bitmask layouts for heap aggregates (`Record` and `Tuple`)
//! (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.4.2).

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use zed_intern::SymId;

use crate::facts::ZirType;
use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_liveness::{ModuleLiveness, collect_child_regions};

/// Bitmask of refcounted ownership slots inside a heap aggregate (`Record` or `Tuple`).
///
/// Supports up to 64 flattened refcounted slots per aggregate; unboxed scalars
/// and bare union discriminants carry zero ownership bits (`0`).
pub type SlotMask = u64;

/// Contiguous flattened ownership-slot descriptor for one direct field of an aggregate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldSlotInfo {
    /// Canonical zero-based field index (`Tuple` position or `ZirType::Record` field index).
    pub field_index: u32,
    /// Field symbol name (`Some(sym)` for `Record`, `None` for `Tuple`).
    pub field_name: Option<SymId>,
    /// Starting bit offset in the aggregate's flattened `ownership_slots`.
    pub slot_offset: u32,
    /// Number of flattened ownership bits occupied by this field (`0` for unboxed scalars).
    pub slot_count: u32,
    /// Bitmask covering `[slot_offset .. slot_offset + slot_count)` (`0` for scalars).
    pub mask: SlotMask,
}

/// Flattened ownership-slot layout of a `ZirType::Record` or `ZirType::Tuple`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateOwnershipLayout {
    /// Total count of flattened refcounted ownership slots across all fields.
    pub ownership_slots: u32,
    /// Bitmask with the low `ownership_slots` bits set (`0` when `ownership_slots == 0`).
    pub full_mask: SlotMask,
    /// `true` for `ZirType::Record`, `false` for `ZirType::Tuple`.
    pub is_record: bool,
    /// Direct per-field ownership descriptors in canonical field order.
    pub fields: Vec<FieldSlotInfo>,
}

impl AggregateOwnershipLayout {
    /// Looks up the [`FieldSlotInfo`] matching a `RecordGet`/`RecordWith`/`TupleGet` op.
    #[must_use]
    pub fn field_for_op(&self, op: PrimOp) -> Option<FieldSlotInfo> {
        match op {
            PrimOp::RecordGet(sym) | PrimOp::RecordWith(sym) if self.is_record => self
                .fields
                .iter()
                .copied()
                .find(|f| f.field_name == Some(sym)),
            PrimOp::TupleGet(idx) if !self.is_record => self.fields.get(idx as usize).copied(),
            _ => None,
        }
    }

    /// Returns `true` when this aggregate has `1..=64` refcounted ownership slots
    /// eligible for `u64` bitmask residual-shell dismantling.
    #[must_use]
    pub const fn is_dismantle_eligible(&self) -> bool {
        self.ownership_slots >= 1 && self.ownership_slots <= 64
    }
}

/// Extracts the unique RC-tracked aggregate arm (`Record` or `Tuple`) from `ty`,
/// allowing unions whose other arms are all non-RC scalars/bare atoms (e.g. `#leaf | (int, T, T)`).
fn single_rc_aggregate_arm(ty: &ZirType) -> Option<&ZirType> {
    match ty {
        ZirType::Record(_) | ZirType::Tuple(_) => Some(ty),
        ZirType::Union(arms) => {
            let mut found: Option<&ZirType> = None;
            let mut stack: Vec<&ZirType> = arms.iter().collect();
            while let Some(cur) = stack.pop() {
                match cur {
                    ZirType::Union(inner) => stack.extend(inner.iter()),
                    _ if !cur.value_repr(None).needs_rc() => {}
                    ZirType::Record(_) | ZirType::Tuple(_) => {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(cur);
                    }
                    _ => return None,
                }
            }
            found
        }
        _ => None,
    }
}

/// Computes the flattened ownership-slot layout for `ZirType::Record` or `ZirType::Tuple`
/// (including single-aggregate unions whose other arms are non-RC scalars/bare atoms)
/// iteratively (zero native recursion). Returns `None` for non-aggregates or aggregates
/// whose flattened ownership slots exceed `64`.
#[must_use]
pub fn compute_ownership_layout(ty: &ZirType) -> Option<AggregateOwnershipLayout> {
    let agg = single_rc_aggregate_arm(ty)?;
    let (is_record, entries): (bool, Vec<(Option<SymId>, &ZirType)>) = match agg {
        ZirType::Record(fields) => (true, fields.iter().map(|(s, t)| (Some(*s), t)).collect()),
        ZirType::Tuple(elems) => (false, elems.iter().map(|t| (None, t)).collect()),
        _ => return None,
    };

    let mut fields = Vec::with_capacity(entries.len());
    let mut offset = 0u32;
    for (idx, (name, fty)) in entries.into_iter().enumerate() {
        let count = flattened_slot_count(fty)?;
        let next_off = offset + count;
        if next_off > 64 {
            return None;
        }
        let mask = bitmask_range(offset, count);
        fields.push(FieldSlotInfo {
            field_index: idx as u32,
            field_name: name,
            slot_offset: offset,
            slot_count: count,
            mask,
        });
        offset = next_off;
    }

    Some(AggregateOwnershipLayout {
        ownership_slots: offset,
        full_mask: bitmask_range(0, offset),
        is_record,
        fields,
    })
}

#[inline]
const fn bitmask_range(offset: u32, count: u32) -> SlotMask {
    if count == 0 || offset >= 64 {
        return 0;
    }
    let width_mask = if count >= 64 {
        u64::MAX
    } else {
        (1u64 << count) - 1
    };
    width_mask << offset
}

/// Counts flattened refcounted ownership slots of a single field type iteratively.
/// Unboxed scalars and bare discriminants occupy `0` bits; nested aggregates flatten
/// their RC children (minimum `1` bit for their own heap header allocation).
fn flattened_slot_count(root: &ZirType) -> Option<u32> {
    if !root.value_repr(None).needs_rc() {
        return Some(0);
    }
    match root {
        ZirType::Record(_) | ZirType::Tuple(_) => {
            let mut total = 0u32;
            let mut stack = vec![root];
            while let Some(cur) = stack.pop() {
                if !cur.value_repr(None).needs_rc() {
                    continue;
                }
                match cur {
                    ZirType::Record(fs) => {
                        for (_, ft) in fs {
                            stack.push(ft);
                        }
                    }
                    ZirType::Tuple(es) => {
                        for et in es {
                            stack.push(et);
                        }
                    }
                    _ => {
                        total += 1;
                        if total > 64 {
                            return None;
                        }
                    }
                }
            }
            Some(total.max(1))
        }
        _ => Some(1),
    }
}

/// Looks up the aggregate ownership layout for `vid`'s edge fact, if eligible (`1..=64` slots).
///
/// Follows `PrimOp::RecordWith(_)` base-record chains when an intermediate `RecordWith`
/// output carries an erased/unknown `EdgeFact` type.
#[must_use]
pub(crate) fn value_ownership_layout(
    module: &ZirModule,
    vid: ValueId,
) -> Option<AggregateOwnershipLayout> {
    let mut cur = vid;
    for _ in 0..=module.values.len() {
        if let Some(layout) = module
            .edge_fact(cur)
            .and_then(|fact| compute_ownership_layout(&fact.ty))
        {
            return layout.is_dismantle_eligible().then_some(layout);
        }
        cur = record_with_base(module, cur)?;
    }
    None
}

/// Resolves dismantle-eligible aggregate layouts for all `owned_set` values in a
/// region in `O(V log V)` total time by memoizing `RecordWith` base chains.
#[must_use]
pub(crate) fn resolve_region_ownership_layouts(
    module: &ZirModule,
    owned_set: &[ValueId],
) -> BTreeMap<ValueId, AggregateOwnershipLayout> {
    let mut cache: BTreeMap<ValueId, Option<AggregateOwnershipLayout>> = BTreeMap::new();
    let mut out = BTreeMap::new();
    let mut path = Vec::new();
    let max_steps = module.values.len();

    for &root in owned_set {
        path.clear();
        let mut cur = root;
        let resolved = loop {
            if let Some(cached) = cache.get(&cur) {
                break cached.clone();
            }
            if let Some(layout) = module
                .edge_fact(cur)
                .and_then(|fact| compute_ownership_layout(&fact.ty))
            {
                break layout.is_dismantle_eligible().then_some(layout);
            }
            path.push(cur);
            let Some(base) = (path.len() <= max_steps)
                .then(|| record_with_base(module, cur))
                .flatten()
            else {
                break None;
            };
            cur = base;
        };
        cache.insert(cur, resolved.clone());
        for vid in path.drain(..) {
            cache.insert(vid, resolved.clone());
        }
        if let Some(layout) = resolved {
            out.insert(root, layout);
        }
    }
    out
}

fn record_with_base(module: &ZirModule, vid: ValueId) -> Option<ValueId> {
    let def = module.values.get(vid)?;
    let ValueOrigin::NodeOutput { node, index: 0 } = def.origin else {
        return None;
    };
    let n = module.nodes.get(node)?;
    if !matches!(n.kind, NodeKind::Prim(PrimOp::RecordWith(_))) {
        return None;
    }
    let &base = module.node_inputs(node).and_then(|ins| ins.first())?;
    (base != vid).then_some(base)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NextWithUse {
    SingleWith(NodeId, SymId),
    Blocked,
}

type LayoutKey = Vec<(Option<SymId>, u32, SlotMask)>;

/// Per-region value-use index and suffix refill-mask memo for linear-time
/// `RecordWith` chain tracing (`O((V + E) log V)` per region).
pub(crate) struct RecordWithRefillIndex {
    uses: BTreeMap<ValueId, NextWithUse>,
    layout_ids: BTreeMap<LayoutKey, u32>,
    after_memo: BTreeMap<(u32, NodeId), Option<SlotMask>>,
}

impl RecordWithRefillIndex {
    /// Builds the single-use `RecordWith` successor index for `rid` in one pass.
    #[must_use]
    pub(crate) fn build(
        module: &ZirModule,
        liveness: &ModuleLiveness,
        rid: RegionId,
        node_order: &[NodeId],
    ) -> Self {
        let mut uses: BTreeMap<ValueId, NextWithUse> = BTreeMap::new();
        for &res in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.results.as_slice())
        {
            uses.insert(res, NextWithUse::Blocked);
        }
        let mut child_buf = Vec::new();
        for &nid in node_order {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            child_buf.clear();
            let _ = collect_child_regions(module, node.kind, &mut child_buf);
            for &child in &child_buf {
                for &ov in liveness.top_captures(child) {
                    uses.insert(ov, NextWithUse::Blocked);
                }
            }
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if let NodeKind::Prim(PrimOp::RecordWith(sym)) = node.kind {
                if let Some(&base) = ins.first() {
                    match uses.entry(base) {
                        Entry::Vacant(v) => {
                            v.insert(NextWithUse::SingleWith(nid, sym));
                        }
                        Entry::Occupied(mut o) => {
                            *o.get_mut() = NextWithUse::Blocked;
                        }
                    }
                }
                for &rhs in ins.iter().skip(1) {
                    uses.insert(rhs, NextWithUse::Blocked);
                }
            } else {
                for &inp in ins {
                    uses.insert(inp, NextWithUse::Blocked);
                }
            }
        }
        Self {
            uses,
            layout_ids: BTreeMap::new(),
            after_memo: BTreeMap::new(),
        }
    }

    /// Traces a linear chain `agg -> RecordWith(s1) -> ... -> RecordWith(sk)` in
    /// amortized `O(log V)` time per hop using memoized suffix refill masks.
    pub(crate) fn trace_refill_mask(
        &mut self,
        module: &ZirModule,
        layout: &AggregateOwnershipLayout,
        first_nid: NodeId,
        first_sym: SymId,
    ) -> Option<SlotMask> {
        if !layout.is_record {
            return None;
        }
        let first_mask = layout.field_for_op(PrimOp::RecordWith(first_sym))?.mask;
        let lid = self.intern_layout(layout);
        let after = self.trace_after_mask(module, layout, lid, first_nid)?;
        Some(first_mask | after)
    }

    fn intern_layout(&mut self, layout: &AggregateOwnershipLayout) -> u32 {
        let key: LayoutKey = layout
            .fields
            .iter()
            .map(|f| (f.field_name, f.field_index, f.mask))
            .collect();
        if let Some(&id) = self.layout_ids.get(&key) {
            return id;
        }
        let id = u32::try_from(self.layout_ids.len()).unwrap_or(u32::MAX);
        self.layout_ids.insert(key, id);
        id
    }

    fn trace_after_mask(
        &mut self,
        module: &ZirModule,
        layout: &AggregateOwnershipLayout,
        lid: u32,
        start_nid: NodeId,
    ) -> Option<SlotMask> {
        let mut path: Vec<(NodeId, SlotMask)> = Vec::new();
        let max_hops = self.uses.len();
        let mut cur_nid = start_nid;

        let tail = loop {
            if let Some(&cached) = self.after_memo.get(&(lid, cur_nid)) {
                break cached;
            }
            let next = module
                .node_outputs(cur_nid)
                .and_then(|o| o.first())
                .and_then(|out| self.uses.get(out))
                .copied();
            let Some(NextWithUse::SingleWith(nx_nid, nx_sym)) =
                next.filter(|_| path.len() < max_hops)
            else {
                self.after_memo.insert((lid, cur_nid), Some(0));
                break Some(0);
            };
            let Some(info) = layout.field_for_op(PrimOp::RecordWith(nx_sym)) else {
                self.after_memo.insert((lid, cur_nid), None);
                break None;
            };
            path.push((cur_nid, info.mask));
            cur_nid = nx_nid;
        };

        match tail {
            Some(mut acc) => {
                for (nid, hop_mask) in path.into_iter().rev() {
                    acc |= hop_mask;
                    self.after_memo.insert((lid, nid), Some(acc));
                }
                Some(acc)
            }
            None => {
                for (nid, _) in path {
                    self.after_memo.insert((lid, nid), None);
                }
                None
            }
        }
    }
}
