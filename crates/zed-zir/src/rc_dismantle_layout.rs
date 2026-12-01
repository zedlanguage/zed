//! Flattened ownership-slot bitmask layouts for heap aggregates (`Record` and `Tuple`)
//! (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.4.2).

use zed_intern::SymId;

use crate::facts::ZirType;
use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_restitute_plan::node_children_mention;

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

/// Computes the flattened ownership-slot layout for `ZirType::Record` or `ZirType::Tuple`
/// iteratively (zero native recursion). Returns `None` for non-aggregates or aggregates
/// whose flattened ownership slots exceed `64`.
#[must_use]
pub fn compute_ownership_layout(ty: &ZirType) -> Option<AggregateOwnershipLayout> {
    let (is_record, entries): (bool, Vec<(Option<SymId>, &ZirType)>) = match ty {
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
        let def = module.values.get(cur)?;
        let ValueOrigin::NodeOutput { node, index: 0 } = def.origin else {
            return None;
        };
        let n = module.nodes.get(node)?;
        if !matches!(n.kind, NodeKind::Prim(PrimOp::RecordWith(_))) {
            return None;
        }
        let &base = module.node_inputs(node).and_then(|ins| ins.first())?;
        if base == cur {
            return None;
        }
        cur = base;
    }
    None
}

/// Traces a linear chain `agg -> RecordWith(s1) -> ... -> RecordWith(sk)` in `rid`,
/// returning the union of ownership-slot masks refilled along the chain.
pub(crate) fn trace_record_with_refill_mask(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    rid: RegionId,
    layout: &AggregateOwnershipLayout,
    first_nid: NodeId,
    first_sym: SymId,
    node_order: &[NodeId],
) -> Option<SlotMask> {
    if !layout.is_record {
        return None;
    }
    let mut refilled = layout.field_for_op(PrimOp::RecordWith(first_sym))?.mask;
    let mut cur_nid = first_nid;
    let region_results = module
        .regions
        .get(rid)
        .map_or(&[][..], |r| r.results.as_slice());

    loop {
        let cur_out = *module.node_outputs(cur_nid)?.first()?;
        if region_results.contains(&cur_out) {
            return Some(refilled);
        }
        let mut next_with: Option<(NodeId, SymId)> = None;
        for &nid in node_order {
            if nid == cur_nid {
                continue;
            }
            if node_children_mention(module, liveness, nid, cur_out) {
                return Some(refilled);
            }
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if !ins.contains(&cur_out) {
                continue;
            }
            if let Some(node) = module.nodes.get(nid)
                && let NodeKind::Prim(PrimOp::RecordWith(sym)) = node.kind
                && ins.first() == Some(&cur_out)
                && ins.get(1) != Some(&cur_out)
                && next_with.is_none()
            {
                next_with = Some((nid, sym));
            } else {
                return Some(refilled);
            }
        }
        let Some((nx_nid, nx_sym)) = next_with else {
            return Some(refilled);
        };
        let info = layout.field_for_op(PrimOp::RecordWith(nx_sym))?;
        refilled |= info.mask;
        cur_nid = nx_nid;
    }
}
