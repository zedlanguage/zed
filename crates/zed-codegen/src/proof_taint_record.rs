//! Per-field atom-taint tracking for `RecordMake`, `RecordWith`, and `RecordGet`.
//!
//! Separates record container taint from per-field atom masks so clean fields stay
//! unboxed while tainted fields, nested records, dynamic keys, and escapes fail closed.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_zir::{
    ApplyTarget, ConstVal, ForkMode, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirModule,
};

use super::refine::{UNTRACKED_BIT, mark, mark_slice};
use super::{ConsumerGraph, RegionParent};

/// Precomputed seeding and propagation flags shared across the taint worklist.
pub(super) struct SeedCtx<'a> {
    pub(super) region_calls: &'a [bool],
    pub(super) func_guarded: &'a [bool],
    pub(super) par_bool_inline: &'a [bool],
    pub(super) native_intrinsic_calls: &'a [bool],
}

impl SeedCtx<'_> {
    pub(super) fn is_guarded(&self, f: FuncId) -> bool {
        self.func_guarded.get(f.index()).copied().unwrap_or(true)
    }

    pub(super) fn is_native_intrinsic(&self, nid: NodeId) -> bool {
        self.native_intrinsic_calls
            .get(nid.index())
            .copied()
            .unwrap_or(false)
    }

    pub(super) fn is_inline_par_bool(&self, nid: NodeId) -> bool {
        self.par_bool_inline
            .get(nid.index())
            .copied()
            .unwrap_or(false)
    }
}

/// Maximum distinct tainted field keys tracked per value before collapsing into `all_fields`.
const MAX_TRACKED_FIELDS: usize = 32;

/// Monotone per-field atom taint state attached to a `ValueId`.
#[derive(Clone, Default)]
pub(super) struct RecordFieldTaint {
    /// Atom bitmask stored in each named field `sym`.
    pub(super) fields: FastHashMap<SymId, u64>,
    /// Union of nested-record field taints stored in field `sym` (fail-closed on `RecordGet(sym)`).
    pub(super) nested: FastHashMap<SymId, u64>,
    /// Conservative fallback bitmask applied to every field when keys are dynamic or > 32.
    pub(super) all_fields: u64,
}

impl RecordFieldTaint {
    pub(super) fn union_all(&self) -> u64 {
        let mut acc = self.all_fields;
        for &b in self.fields.values() {
            acc |= b;
        }
        for &b in self.nested.values() {
            acc |= b;
        }
        acc
    }

    pub(super) fn field_bits(&self, sym: SymId) -> u64 {
        self.all_fields | self.fields.get(&sym).copied().unwrap_or(0)
    }

    pub(super) fn nested_bits(&self, sym: SymId) -> u64 {
        self.all_fields | self.nested.get(&sym).copied().unwrap_or(0)
    }

    pub(super) fn insert_field(&mut self, sym: SymId, bits: u64) -> bool {
        if bits == 0 || (self.all_fields & bits) == bits {
            return false;
        }
        if let Some(slot) = self.fields.get_mut(&sym) {
            let next = *slot | bits;
            let changed = next != *slot;
            *slot = next;
            return changed;
        }
        if self.fields.len() >= MAX_TRACKED_FIELDS {
            return self.mark_all(bits);
        }
        self.fields.insert(sym, bits);
        true
    }

    pub(super) fn insert_nested(&mut self, sym: SymId, bits: u64) -> bool {
        if bits == 0 || (self.all_fields & bits) == bits {
            return false;
        }
        if let Some(slot) = self.nested.get_mut(&sym) {
            let next = *slot | bits;
            let changed = next != *slot;
            *slot = next;
            return changed;
        }
        if self.nested.len() >= MAX_TRACKED_FIELDS {
            return self.mark_all(bits);
        }
        self.nested.insert(sym, bits);
        true
    }

    fn mark_all(&mut self, bits: u64) -> bool {
        let next = self.all_fields | bits;
        let changed = next != self.all_fields;
        self.all_fields = next;
        changed
    }

    pub(super) fn merge_from(&mut self, src: &Self, skip_field: Option<SymId>) -> bool {
        let mut changed = self.mark_all(src.all_fields);
        for (&sym, &bits) in &src.fields {
            if skip_field != Some(sym) {
                changed |= self.insert_field(sym, bits);
            }
        }
        for (&sym, &bits) in &src.nested {
            if skip_field != Some(sym) {
                changed |= self.insert_nested(sym, bits);
            }
        }
        changed
    }
}

/// Sparse per-`ValueId` table of [`RecordFieldTaint`] with monotone worklist queueing.
pub(super) struct FieldTaintTable {
    entries: Vec<Option<RecordFieldTaint>>,
}

impl FieldTaintTable {
    pub(super) fn new(num_values: usize) -> Self {
        Self {
            entries: vec![None; num_values],
        }
    }

    pub(super) fn get(&self, vid: ValueId) -> Option<&RecordFieldTaint> {
        self.entries.get(vid.index()).and_then(Option::as_ref)
    }

    fn entry_mut(&mut self, vid: ValueId) -> Option<&mut RecordFieldTaint> {
        self.entries
            .get_mut(vid.index())
            .map(|slot| slot.get_or_insert_with(RecordFieldTaint::default))
    }

    pub(super) fn mark_field(
        &mut self,
        vid: ValueId,
        sym: SymId,
        bits: u64,
        work: &mut Vec<ValueId>,
    ) {
        if bits != 0
            && self
                .entry_mut(vid)
                .is_some_and(|e| e.insert_field(sym, bits))
        {
            work.push(vid);
        }
    }

    pub(super) fn mark_nested(
        &mut self,
        vid: ValueId,
        sym: SymId,
        bits: u64,
        work: &mut Vec<ValueId>,
    ) {
        if bits != 0
            && self
                .entry_mut(vid)
                .is_some_and(|e| e.insert_nested(sym, bits))
        {
            work.push(vid);
        }
    }

    pub(super) fn mark_all(&mut self, vid: ValueId, bits: u64, work: &mut Vec<ValueId>) {
        if bits != 0 && self.entry_mut(vid).is_some_and(|e| e.mark_all(bits)) {
            work.push(vid);
        }
    }

    pub(super) fn merge_into(
        &mut self,
        dst: ValueId,
        src: &RecordFieldTaint,
        skip_field: Option<SymId>,
        work: &mut Vec<ValueId>,
    ) {
        if self
            .entry_mut(dst)
            .is_some_and(|e| e.merge_from(src, skip_field))
        {
            work.push(dst);
        }
    }

    pub(super) fn merge_slice(
        &mut self,
        dsts: &[ValueId],
        src: &RecordFieldTaint,
        work: &mut Vec<ValueId>,
    ) {
        for &d in dsts {
            self.merge_into(d, src, None, work);
        }
    }

    pub(super) fn merge_region_param(
        &mut self,
        m: &ZirModule,
        rid: RegionId,
        idx: usize,
        src: &RecordFieldTaint,
        work: &mut Vec<ValueId>,
    ) {
        if let Some(&pvid) = m.regions.get(rid).and_then(|r| r.params.get(idx)) {
            self.merge_into(pvid, src, None, work);
        }
    }
}

/// Resolves a statically known field-key [`SymId`] for a `RecordMake` key input.
pub(super) fn const_record_key_sym(m: &ZirModule, vid: ValueId) -> Option<SymId> {
    let ValueOrigin::NodeOutput { node, .. } = m.values.get(vid)?.origin else {
        return None;
    };
    match m.nodes.get(node)?.kind {
        NodeKind::Const(cid) => match m.const_val(cid)? {
            ConstVal::Atom(sym) => Some(*sym),
            _ => None,
        },
        NodeKind::Prim(PrimOp::AtomWrap(sym)) => Some(sym),
        _ => None,
    }
}

/// Seeds fail-closed taint on malformed `RecordMake` nodes (odd arity or non-static key).
pub(super) fn seed_record_make_safety(
    m: &ZirModule,
    nid: NodeId,
    outs: &[ValueId],
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    let ins = m.node_inputs(nid).unwrap_or(&[]);
    if ins.len() % 2 != 0 {
        mark_slice(outs, UNTRACKED_BIT, masks, work);
        return;
    }
    for pair in ins.as_chunks::<2>().0 {
        if const_record_key_sym(m, pair[0]).is_none() {
            mark_slice(outs, UNTRACKED_BIT, masks, work);
            return;
        }
    }
}

/// Propagates a tainted scalar/atom value into `RecordMake`, `RecordWith`, or `RecordGet`.
pub(super) fn propagate_value_to_record_prim(
    m: &ZirModule,
    nid: NodeId,
    op: PrimOp,
    slot: usize,
    bits: u64,
    (masks, ftable, work): (&mut [u64], &mut FieldTaintTable, &mut Vec<ValueId>),
) -> bool {
    let outputs = m.node_outputs(nid).unwrap_or(&[]);
    match op {
        PrimOp::RecordMake => {
            if slot % 2 == 1 {
                let ins = m.node_inputs(nid).unwrap_or(&[]);
                let key = ins.get(slot - 1).and_then(|&k| const_record_key_sym(m, k));
                for &out in outputs {
                    match key {
                        Some(sym) => ftable.mark_field(out, sym, bits, work),
                        None => ftable.mark_all(out, bits, work),
                    }
                }
            }
            true
        }
        PrimOp::RecordWith(sym) => {
            if slot == 0 {
                mark_slice(outputs, bits, masks, work);
            } else if slot == 1 {
                for &out in outputs {
                    ftable.mark_field(out, sym, bits, work);
                }
            }
            true
        }
        PrimOp::RecordGet(_) => {
            mark_slice(outputs, bits, masks, work);
            true
        }
        _ => false,
    }
}

/// Propagates `RecordFieldTaint` across region exits (`Func`, `Gamma`, `Else`, `Theta`).
pub(super) fn propagate_field_taint_region_result(
    m: &ZirModule,
    g: &ConsumerGraph,
    seeds: &SeedCtx<'_>,
    (rid, slot, src): (RegionId, usize, &RecordFieldTaint),
    ftable: &mut FieldTaintTable,
    work: &mut Vec<ValueId>,
) {
    match g.region_parent.get(rid.index()).copied().flatten() {
        Some(RegionParent::Func(fid)) => {
            for &cnid in &g.direct_calls[fid.index()] {
                if !seeds.is_native_intrinsic(cnid)
                    && let Some(&out) = m.node_outputs(cnid).and_then(|o| o.get(slot))
                {
                    ftable.merge_into(out, src, None, work);
                }
            }
        }
        Some(RegionParent::GammaBranch(gnid) | RegionParent::ElseHandler(gnid)) => {
            if let Some(&out) = m.node_outputs(gnid).and_then(|o| o.get(slot)) {
                ftable.merge_into(out, src, None, work);
            }
        }
        Some(RegionParent::ElseBody(enid, _, _, default_arm)) => {
            if slot > 0 {
                if let Some(&out) = m.node_outputs(enid).and_then(|o| o.get(slot)) {
                    ftable.merge_into(out, src, None, work);
                }
            } else if let Some(def) = default_arm {
                ftable.merge_region_param(m, def, 0, src, work);
            } else if let Some(&out) = m.node_outputs(enid).and_then(|o| o.first()) {
                ftable.merge_into(out, src, None, work);
            }
        }
        Some(RegionParent::ThetaBody(tnid)) if slot > 0 => {
            ftable.merge_region_param(m, rid, slot - 1, src, work);
            if let Some(&out) = m.node_outputs(tnid).and_then(|o| o.get(slot - 1)) {
                ftable.merge_into(out, src, None, work);
            }
        }
        _ => {}
    }
}

/// Propagates `RecordFieldTaint` through a consuming node (preserving per-field precision on
/// `RecordGet`/`RecordWith`/`RecordMake` and failing closed into `masks` on other containers).
fn propagate_field_taint_prim(
    m: &ZirModule,
    (nid, op, slot, src): (NodeId, PrimOp, usize, &RecordFieldTaint),
    (masks, ftable, work): (&mut [u64], &mut FieldTaintTable, &mut Vec<ValueId>),
) {
    let outputs = m.node_outputs(nid).unwrap_or(&[]);
    match op {
        PrimOp::RecordGet(sym) => {
            let (fbits, nbits) = (src.field_bits(sym), src.nested_bits(sym));
            for &out in outputs {
                mark(out, fbits, masks, work);
                ftable.mark_all(out, nbits, work);
            }
        }
        PrimOp::RecordWith(sym) if slot == 0 => {
            for &out in outputs {
                ftable.merge_into(out, src, Some(sym), work);
            }
        }
        PrimOp::RecordWith(sym) if slot == 1 => {
            let u = src.union_all();
            for &out in outputs {
                ftable.mark_nested(out, sym, u, work);
            }
        }
        PrimOp::RecordMake if slot % 2 == 1 => {
            let ins = m.node_inputs(nid).unwrap_or(&[]);
            let key = ins.get(slot - 1).and_then(|&k| const_record_key_sym(m, k));
            let u = src.union_all();
            for &out in outputs {
                match key {
                    Some(sym) => ftable.mark_nested(out, sym, u, work),
                    None => ftable.mark_all(out, u, work),
                }
            }
        }
        op if !matches!(
            op,
            PrimOp::RecordMake
                | PrimOp::RecordWith(_)
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::AtomIs(_)
                | PrimOp::IsAnyAtom
        ) =>
        {
            mark_slice(outputs, src.union_all(), masks, work)
        }
        _ => {}
    }
}

pub(super) fn propagate_field_taint_node_consumer(
    m: &ZirModule,
    (nid, input_slot, src): (NodeId, u32, &RecordFieldTaint),
    (masks, ftable, work): (&mut [u64], &mut FieldTaintTable, &mut Vec<ValueId>),
) {
    let Some(node) = m.nodes.get(nid) else { return };
    let slot = input_slot as usize;
    match node.kind {
        NodeKind::Prim(op) => {
            propagate_field_taint_prim(m, (nid, op, slot, src), (masks, ftable, work));
        }
        NodeKind::Gamma { branches } if slot > 0 => {
            for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                ftable.merge_region_param(m, br, slot - 1, src, work);
            }
        }
        NodeKind::ParBool { branches, .. } | NodeKind::ParFork { branches, .. } => {
            let gd = matches!(
                node.kind,
                NodeKind::ParFork {
                    fork_mode: ForkMode::Guarded,
                    ..
                }
            );
            if !gd || slot > 0 {
                for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                    ftable.merge_region_param(m, br, slot - usize::from(gd), src, work);
                }
            }
        }
        NodeKind::Theta { body } => ftable.merge_region_param(m, body, slot, src, work),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            ftable.merge_region_param(m, body, slot, src, work);
            for arm in m.else_arms(arms).unwrap_or(&[]) {
                ftable.merge_region_param(m, arm.handler, slot + 1, src, work);
            }
            if let Some(def) = default_arm {
                ftable.merge_region_param(m, def, slot + 1, src, work);
            }
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => ftable.merge_region_param(m, body, param_count as usize + slot, src, work),
        NodeKind::Apply {
            target: ApplyTarget::Direct(f),
        } => {
            if let Some(fdef) = m.funcs.get(f) {
                ftable.merge_region_param(m, fdef.body, slot, src, work);
            }
        }
        _ => {}
    }
}

/// Propagates any per-field taint recorded on `v` across parameter loads, region results,
/// and consumer nodes.
pub(super) fn propagate_field_taint_value(
    m: &ZirModule,
    graph: &ConsumerGraph,
    seeds: &SeedCtx<'_>,
    v: ValueId,
    state: (&mut [u64], &mut FieldTaintTable, &mut Vec<ValueId>),
) {
    let (masks, ftable, work) = state;
    let Some(ft) = ftable.get(v).cloned() else {
        return;
    };
    let vi = v.index();
    ftable.merge_slice(&graph.param_loads[vi], &ft, work);
    for &(rid, slot) in &graph.value_res_sites[vi] {
        propagate_field_taint_region_result(m, graph, seeds, (rid, slot, &ft), ftable, work);
    }
    for &(nid, slot) in &graph.input_uses[vi] {
        propagate_field_taint_node_consumer(m, (nid, slot, &ft), (masks, ftable, work));
    }
}

#[cfg(test)]
#[path = "proof_taint_record_tests.rs"]
mod tests;
