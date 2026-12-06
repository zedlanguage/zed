//! Iterative `O(|N_u| + |E_u| + |C_u|)` dead-callsite traversal with `O(1)`
//! per-child cursor advance across `Gamma`/`ElseHandle` regions and `O(c log c)`
//! canonical dead-cone/consumer sorting during finalization.
//!
//! Consumes peer-neutral, live-slot-tagged digests from
//! [`RegionHasher::hash_region_tree_peer_neutral`] with zero duplication.

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash::captures::topo_order_region;
use crate::hash::{is_order_sensitive, module_inputs, module_outputs, nth_child_region};
use crate::hash_region::RegionHasher;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::keypath_hash::{for_each_keypath_dep, for_each_outputs_keypath_dep};

const TAG_DEAD_ROOT: u8 = 0x70;
const TAG_DEAD_CHILD_REG: u8 = 0x71;
const TAG_DEAD_CALLSITE: u8 = 0x76;

const SLOT_KEYPATH_BIT: u32 = 0x8000_0000;
const SLOT_RESULT_BIT: u32 = 0x4000_0000;
const SLOT_PARAM_KP_BIT: u32 = 0x6000_0000;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PeerDep {
    None,
    DeadCall(u32),
    Mixed,
}

impl PeerDep {
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, x) | (x, Self::None) => x,
            (Self::DeadCall(a), Self::DeadCall(b)) if a == b => Self::DeadCall(a),
            _ => Self::Mixed,
        }
    }
}

/// Read-only context shared across a single function's dead-peer pass.
pub(crate) struct DeadCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) interner: &'a Interner,
    pub(crate) hasher: &'a RegionHasher<'a>,
    pub(crate) comp_index: &'a DenseMap<FuncId, usize>,
    pub(crate) visited_nodes: &'a [u64],
    pub(crate) live_slot: &'a [u32],
    pub(crate) self_idx: usize,
    pub(crate) stamp: u64,
}

impl DeadCtx<'_> {
    fn live_slot_of(&self, nid: NodeId) -> Option<u32> {
        (self.visited_nodes.get(nid.index()) == Some(&self.stamp))
            .then(|| self.live_slot.get(nid.index()).copied().unwrap_or(0))
    }

    fn dead_peer_callee(&self, kind: NodeKind, nid: NodeId) -> Option<usize> {
        if self.live_slot_of(nid).is_none()
            && let NodeKind::Apply {
                target: ApplyTarget::Direct(c),
            } = kind
            && let Some(&p) = self.comp_index.get(c)
            && p != self.self_idx
        {
            return Some(p);
        }
        None
    }
}

/// Reusable module-scoped scratch buffers for dead-peer fingerprinting.
///
/// Initialized lazily at most once per `alpha_hash_module` call and cleaned in
/// `O(|V_u|)` per function so modules with many small tied SCCs stay strictly
/// linear in total module size.
#[derive(Default)]
pub(crate) struct DeadScratch {
    used_outside: Vec<bool>,
    local_pos: Vec<u32>,
    val_deps: Vec<PeerDep>,
    touched_vals: Vec<ValueId>,
    dep_buf: Vec<ValueId>,
}

impl DeadScratch {
    fn ensure_init(&mut self, module: &ZirModule) {
        if self.used_outside.len() < module.values.len() {
            self.used_outside = collect_used_outside_region(module);
        }
        if self.local_pos.len() < module.nodes.len() {
            self.local_pos.resize(module.nodes.len(), u32::MAX);
        }
        if self.val_deps.len() < module.values.len() {
            self.val_deps.resize(module.values.len(), PeerDep::None);
        }
    }

    fn is_used_outside(&self, vid: ValueId) -> bool {
        self.used_outside.get(vid.index()).copied().unwrap_or(false)
    }

    fn val_dep(&self, vid: ValueId) -> PeerDep {
        self.val_deps
            .get(vid.index())
            .copied()
            .unwrap_or(PeerDep::None)
    }

    fn set_val_dep(&mut self, vid: ValueId, dep: PeerDep) {
        if let Some(slot) = self.val_deps.get_mut(vid.index()) {
            if *slot == PeerDep::None && dep != PeerDep::None {
                self.touched_vals.push(vid);
            }
            *slot = dep;
        }
    }

    fn clear_touched(&mut self) {
        for vid in self.touched_vals.drain(..) {
            if let Some(slot) = self.val_deps.get_mut(vid.index()) {
                *slot = PeerDep::None;
            }
        }
    }
}

#[derive(Clone, Copy)]
struct FrameMeta {
    rid: RegionId,
    esig: Digest,
    uniq: bool,
}

struct DeadFrame {
    meta: FrameMeta,
    order: Vec<NodeId>,
    cursor: usize,
    child_idx: usize,
}

#[derive(Clone, Copy)]
enum ChildRole<'a> {
    Gamma(u32),
    ParBool(u32),
    ParFork(u32),
    DagChunk(u32),
    Theta,
    Lambda,
    ElseBody,
    ElseDefault,
    ElseArm(&'a str),
}

struct DeadCallRecord {
    peer_idx: usize,
    def_region: RegionId,
    enclosing_sig: Digest,
    call_sig: Digest,
    cone_digests: Vec<Digest>,
    extra_consumers: Vec<(Digest, Digest, u32)>,
    complex: bool,
}

pub(super) fn collect_used_outside_region(module: &ZirModule) -> Vec<bool> {
    let mut escaped = vec![false; module.values.len()];
    let mark = |use_rid: RegionId, vid: ValueId, out: &mut [bool]| {
        if let Some(def) = module.values.get(vid)
            && def.region != use_rid
            && let Some(slot) = out.get_mut(vid.index())
        {
            *slot = true;
        }
    };
    for (rid, reg) in module.regions.iter_enumerated() {
        for &res in &reg.results {
            mark(rid, res, &mut escaped);
        }
        for &nid in &reg.nodes {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                mark(rid, inp, &mut escaped);
            }
        }
    }
    for kp in &module.keypaths {
        if let Some(owner) = module.values.get(kp.value) {
            for_each_keypath_dep(kp, |dep| mark(owner.region, dep, &mut escaped));
        }
    }
    escaped
}

fn child_enclosing_sig(parent: Digest, ctrl_slot: Option<u32>, role: ChildRole<'_>) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_DEAD_CHILD_REG);
    h.write_digest(parent);
    h.write_option(ctrl_slot.as_ref(), |h, &s| h.write_u32(s));
    match role {
        ChildRole::Gamma(i) => h.write_variant(0, |h| h.write_u32(i)),
        ChildRole::Theta => h.write_tag(1),
        ChildRole::Lambda => h.write_tag(2),
        ChildRole::ElseBody => h.write_tag(3),
        ChildRole::ElseDefault => h.write_tag(4),
        ChildRole::ElseArm(atom) => h.write_variant(5, |h| h.write_str(atom)),
        ChildRole::ParBool(i) => h.write_variant(6, |h| h.write_u32(i)),
        ChildRole::ParFork(i) => h.write_variant(7, |h| h.write_u32(i)),
        ChildRole::DagChunk(i) => h.write_variant(8, |h| h.write_u32(i)),
    }
    h.finish()
}

pub(crate) type DeadEdgeMap = FastHashMap<(usize, u64), u32>;

/// Extracts canonical α-invariant `(peer_idx, sig) -> count` dead edges and the
/// conservative `has_complex_dead` flag for `root_body` in a single iterative pass.
pub(crate) fn collect_dead_peers(
    ctx: &DeadCtx<'_>,
    root_body: RegionId,
    dead: &mut DeadScratch,
) -> Result<(DeadEdgeMap, bool), ZirError> {
    dead.ensure_init(ctx.module);
    let mut c = DeadCollector {
        ctx,
        dead,
        done_regions: FastHashSet::default(),
        calls: Vec::new(),
    };
    let walk_res = c.walk_tree(root_body);
    c.dead.clear_touched();
    walk_res?;
    Ok(finalize_dead_calls(c.calls))
}

fn finalize_dead_calls(calls: Vec<DeadCallRecord>) -> (DeadEdgeMap, bool) {
    let (mut dead_map, mut any_complex) = (FastHashMap::default(), false);
    for mut rec in calls {
        any_complex |= rec.complex;
        rec.cone_digests.sort_unstable();
        rec.extra_consumers.sort_unstable();
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_DEAD_CALLSITE);
        h.write_digest(rec.enclosing_sig);
        h.write_digest(rec.call_sig);
        h.write_slice(&rec.cone_digests, |h, &d| h.write_digest(d));
        h.write_slice(&rec.extra_consumers, |h, &(es, cs, slot)| {
            h.write_digest(es);
            h.write_digest(cs);
            h.write_u32(slot);
        });
        let b = h.finish().into_bytes();
        let sig = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        *dead_map.entry((rec.peer_idx, sig)).or_insert(0) += 1;
    }
    (dead_map, any_complex)
}

struct DeadCollector<'a, 'b> {
    ctx: &'a DeadCtx<'b>,
    dead: &'a mut DeadScratch,
    done_regions: FastHashSet<RegionId>,
    calls: Vec<DeadCallRecord>,
}

impl<'b> DeadCollector<'_, 'b> {
    fn walk_tree(&mut self, root_body: RegionId) -> Result<(), ZirError> {
        let mut rh = Hasher::new(Domain::Zir);
        rh.write_tag(TAG_DEAD_ROOT);
        let mut stack = Vec::new();
        let root_meta = FrameMeta {
            rid: root_body,
            esig: rh.finish(),
            uniq: true,
        };
        self.push_frame(root_meta, &mut stack)?;
        while let Some(frame) = stack.last_mut() {
            if frame.cursor < frame.order.len() {
                let (nid, meta) = (frame.order[frame.cursor], frame.meta);
                if let Some((child, role)) = self.next_unvisited_child(nid, &mut frame.child_idx)? {
                    let cslot = self.ctx.live_slot_of(nid);
                    let child_meta = FrameMeta {
                        rid: child,
                        esig: child_enclosing_sig(meta.esig, cslot, role),
                        uniq: meta.uniq && cslot.is_some(),
                    };
                    self.push_frame(child_meta, &mut stack)?;
                    continue;
                }
                self.process_node(nid, meta)?;
                frame.cursor += 1;
                frame.child_idx = 0;
            } else {
                let meta = frame.meta;
                stack.pop();
                self.done_regions.insert(meta.rid);
                self.record_region_results(meta.rid, meta.esig);
            }
        }
        Ok(())
    }

    fn mark_consumer(&mut self, vid: ValueId, esig: Digest, cdig: Digest, slot: u32) {
        if let PeerDep::DeadCall(c) = self.dead.val_dep(vid) {
            let rec = &mut self.calls[c as usize];
            rec.complex = true;
            rec.extra_consumers.push((esig, cdig, slot));
        }
    }

    fn push_frame(&mut self, meta: FrameMeta, stack: &mut Vec<DeadFrame>) -> Result<(), ZirError> {
        let m = self.ctx.module;
        let reg = m.regions.get(meta.rid).ok_or(ZirError::RegionOutOfBounds {
            region: meta.rid,
            count: m.regions.len(),
        })?;
        let kp_idx = self.ctx.hasher.keypath_index();
        if !kp_idx.is_empty() {
            for (idx, &pvid) in reg.params.iter().enumerate() {
                if let Some(&k) = kp_idx.get(pvid)
                    && let Some(kp) = m.keypaths.get(k)
                {
                    let pd = self.ctx.hasher.value_digest(pvid).unwrap_or(Digest::ZERO);
                    let slot = SLOT_PARAM_KP_BIT | u32::try_from(idx).unwrap_or(0);
                    self.dead.dep_buf.clear();
                    for_each_keypath_dep(kp, |d| self.dead.dep_buf.push(d));
                    for i in 0..self.dead.dep_buf.len() {
                        self.mark_consumer(self.dead.dep_buf[i], meta.esig, pd, slot);
                    }
                }
            }
        }
        let order = topo_order_region(
            m,
            meta.rid,
            reg,
            kp_idx,
            self.ctx.hasher.control_capture_deps(),
            &mut self.dead.local_pos,
        )?;
        stack.push(DeadFrame {
            meta,
            order,
            cursor: 0,
            child_idx: 0,
        });
        Ok(())
    }

    fn next_unvisited_child(
        &self,
        nid: NodeId,
        child_idx: &mut usize,
    ) -> Result<Option<(RegionId, ChildRole<'b>)>, ZirError> {
        let m = self.ctx.module;
        let node = m.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
            node: nid,
            count: m.nodes.len(),
        })?;
        while let Some((child, role)) = self.nth_child(node.kind, *child_idx) {
            *child_idx += 1;
            if !self.done_regions.contains(&child) {
                return Ok(Some((child, role)));
            }
        }
        Ok(None)
    }

    fn nth_child(&self, kind: NodeKind, idx: usize) -> Option<(RegionId, ChildRole<'b>)> {
        let m = self.ctx.module;
        let child = nth_child_region(m, kind, idx)?;
        let role = match kind {
            NodeKind::Lambda { .. } => ChildRole::Lambda,
            NodeKind::Theta { .. } => ChildRole::Theta,
            NodeKind::Gamma { .. } => ChildRole::Gamma(u32::try_from(idx).unwrap_or(u32::MAX)),
            NodeKind::ParBool { .. } => ChildRole::ParBool(u32::try_from(idx).unwrap_or(u32::MAX)),
            NodeKind::ParFork { .. } => ChildRole::ParFork(u32::try_from(idx).unwrap_or(u32::MAX)),
            NodeKind::DagSchedule { .. } => {
                ChildRole::DagChunk(u32::try_from(idx).unwrap_or(u32::MAX))
            }
            NodeKind::ElseHandle { arms, .. } => {
                if idx == 0 {
                    ChildRole::ElseBody
                } else if let Some(arm) = m.else_arms(arms).and_then(|s| s.get(idx - 1)) {
                    ChildRole::ElseArm(self.ctx.interner.resolve_or_empty(arm.atom))
                } else {
                    ChildRole::ElseDefault
                }
            }
            _ => return None,
        };
        Some((child, role))
    }

    fn process_node(&mut self, nid: NodeId, meta: FrameMeta) -> Result<(), ZirError> {
        let m = self.ctx.module;
        let node = *m.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
            node: nid,
            count: m.nodes.len(),
        })?;
        let (inputs, outputs) = (module_inputs(m, nid)?, module_outputs(m, nid)?);
        let nd = self.ctx.hasher.node_digest(nid).unwrap_or(Digest::ZERO);
        let mut combined = inputs
            .iter()
            .fold(PeerDep::None, |acc, &v| acc.merge(self.dead.val_dep(v)));
        self.dead.dep_buf.clear();
        for_each_outputs_keypath_dep(m, self.ctx.hasher.keypath_index(), outputs, |d| {
            self.dead.dep_buf.push(d);
        });
        for &dep in &self.dead.dep_buf {
            combined = combined.merge(self.dead.val_dep(dep));
        }

        if let Some(peer_idx) = self.ctx.dead_peer_callee(node.kind, nid) {
            self.record_dead_call(peer_idx, meta, (nd, combined), (inputs, outputs));
            return Ok(());
        }
        if combined == PeerDep::None {
            return Ok(());
        }
        let is_ctrl = nth_child_region(m, node.kind, 0).is_some();
        let pure_dead =
            self.ctx.live_slot_of(nid).is_none() && !is_ctrl && !is_order_sensitive(m, nid);
        if let PeerDep::DeadCall(c) = combined
            && pure_dead
            && self.calls[c as usize].def_region == meta.rid
        {
            self.calls[c as usize].cone_digests.push(nd);
            if outputs.iter().any(|&v| self.dead.is_used_outside(v)) {
                self.calls[c as usize].complex = true;
            }
            for &ov in outputs {
                self.dead.set_val_dep(ov, PeerDep::DeadCall(c));
            }
            return Ok(());
        }
        self.attach_consumers(meta.esig, nd, inputs);
        let out_dep = match combined {
            PeerDep::DeadCall(c) if !is_ctrl => PeerDep::DeadCall(c),
            _ => PeerDep::Mixed,
        };
        for &ov in outputs {
            self.dead.set_val_dep(ov, out_dep);
        }
        Ok(())
    }

    fn record_dead_call(
        &mut self,
        peer_idx: usize,
        meta: FrameMeta,
        (nd, combined): (Digest, PeerDep),
        (inputs, outputs): (&[ValueId], &[ValueId]),
    ) {
        let escapes = outputs.iter().any(|&v| self.dead.is_used_outside(v));
        let complex = !meta.uniq || combined != PeerDep::None || escapes;
        if combined != PeerDep::None {
            self.attach_consumers(meta.esig, nd, inputs);
        }
        let call_idx = u32::try_from(self.calls.len()).unwrap_or(u32::MAX);
        self.calls.push(DeadCallRecord {
            peer_idx,
            def_region: meta.rid,
            enclosing_sig: meta.esig,
            call_sig: nd,
            cone_digests: Vec::new(),
            extra_consumers: Vec::new(),
            complex,
        });
        for &ov in outputs {
            self.dead.set_val_dep(ov, PeerDep::DeadCall(call_idx));
        }
    }

    fn attach_consumers(&mut self, esig: Digest, nd: Digest, inputs: &[ValueId]) {
        for (slot, &inp) in inputs.iter().enumerate() {
            self.mark_consumer(inp, esig, nd, u32::try_from(slot).unwrap_or(u32::MAX));
        }
        for i in 0..self.dead.dep_buf.len() {
            let slot = SLOT_KEYPATH_BIT | u32::try_from(i).unwrap_or(0);
            self.mark_consumer(self.dead.dep_buf[i], esig, nd, slot);
        }
    }

    fn record_region_results(&mut self, rid: RegionId, esig: Digest) {
        if let Some(reg) = self.ctx.module.regions.get(rid) {
            let rd = self.ctx.hasher.region_digest(rid).unwrap_or(Digest::ZERO);
            for (idx, &rv) in reg.results.iter().enumerate() {
                let slot = SLOT_RESULT_BIT | u32::try_from(idx).unwrap_or(0);
                self.mark_consumer(rv, esig, rd, slot);
            }
        }
    }
}
