//! Indirect `LiveCodeTable` and W^X epoch-reclaimed code pages (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::Digest;
use zed_rt::PortCaps;

use crate::live_patch::diff::ReactiveDiffPlan;
use crate::live_patch::txn::{PatchUndo, verify_patch_authority};
use crate::live_patch::types::{
    CodeTier, Epoch, FnSlotId, HandleId, LivePatchCap, LivePatchError, compute_code_page_digest,
};

/// Immutable sealed RX code page descriptor (`WxCodePage`; never mutated in place).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WxCodePage {
    /// Owning logical function slot.
    pub slot: FnSlotId,
    /// Strictly monotonic per-slot version number.
    pub version: u64,
    /// Epoch at which this code page was published.
    pub published_epoch: Epoch,
    /// BLAKE3 integrity digest of this compiled page.
    pub code_digest: Digest,
    /// Compiled code footprint in bytes (for telemetry).
    pub code_bytes: usize,
    /// True once W^X sealing transitioned private RW memory to immutable RX.
    pub sealed_rx: bool,
}

impl WxCodePage {
    /// Compiles and seals a fresh immutable RX code page from verified ZIR metadata.
    #[must_use]
    pub fn compile_and_seal(
        slot: FnSlotId,
        version: u64,
        epoch: Epoch,
        alpha_hash: Digest,
        code_bytes: usize,
    ) -> Self {
        Self {
            slot,
            version,
            published_epoch: epoch,
            code_digest: compute_code_page_digest(slot, version, alpha_hash),
            code_bytes: code_bytes.max(16),
            sealed_rx: true,
        }
    }
}

/// Input specification describing one candidate function definition or edit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnPatchSpec {
    /// Logical function name.
    pub name: String,
    /// Canonical type + layout + effects + capability signature digest.
    pub sig_hash: Digest,
    /// α-invariant BLAKE3 ZIR body digest.
    pub alpha_hash: Digest,
    /// Verified ZIR artifact digest (must be non-zero unless tampered).
    pub verified_zir_digest: Digest,
    /// Requested execution tier (`InterpretedZir` or `NativeCodePage`).
    pub tier: CodeTier,
    /// Required port capabilities for this function.
    pub required_caps: PortCaps,
    /// Whether this function performs external port reads.
    pub reads_external: bool,
    /// Whether this function commits irreversible external writes.
    pub writes_external: bool,
    /// Estimated compiled code size in bytes.
    pub code_bytes: usize,
    /// Direct callees referenced by this function (by slot ID).
    pub callees: Vec<FnSlotId>,
}

/// Atomic versioned entry backing a stable logical [`FnSlotId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveFnSlot {
    /// Logical slot identifier.
    pub slot: FnSlotId,
    /// Function name.
    pub name: String,
    /// Strictly monotonic per-slot version.
    pub version: u64,
    /// Canonical signature + layout + effect + capability hash.
    pub sig_hash: Digest,
    /// α-invariant ZIR body hash.
    pub alpha_hash: Digest,
    /// Current execution tier.
    pub tier: CodeTier,
    /// Verified ZIR digest.
    pub zir_digest: Digest,
    /// Sealed immutable RX code page when promoted to native.
    pub code_page: Option<WxCodePage>,
    /// Publication epoch for QSBR reclamation.
    pub epoch: Epoch,
    /// True after `live_remove_fn` tombstones this slot.
    pub tombstoned: bool,
    /// Required port capabilities enforced on splice and interface-cone recompile.
    pub required_caps: PortCaps,
    /// Whether this function reads external ports.
    pub reads_external: bool,
    /// Whether this function writes irreversible external ports.
    pub writes_external: bool,
    /// Direct callees of this function.
    pub callees: Vec<FnSlotId>,
    /// Reverse-dependency set of direct callers (for `O(|dirty_cone|)` propagation).
    pub callers: BTreeSet<FnSlotId>,
    /// Dependent `PeSpecialize` / `MixResidual` instance IDs.
    pub dependent_specializations: BTreeSet<u64>,
    /// Dependent `RetainedPort` handle IDs.
    pub dependent_retained_ports: BTreeSet<HandleId>,
}

/// Retired code page waiting for all epochs `<= retired_at` to drain.
#[derive(Clone, Debug)]
pub(crate) struct RetiredPage {
    retired_at: Epoch,
    _page: WxCodePage,
}

/// Indirect slot table managing versioned functions, reverse dependencies, and
/// zero-leak QSBR W^X code page reclamation.
#[derive(Debug, Default)]
pub struct LiveCodeTable {
    next_slot_id: u32,
    pub(crate) current_epoch: u64,
    pub(crate) slots: BTreeMap<FnSlotId, LiveFnSlot>,
    pub(crate) by_name: BTreeMap<String, FnSlotId>,
    pinned_epochs: BTreeMap<Epoch, usize>,
    pub(crate) retired_pages: Vec<RetiredPage>,
}

impl LiveCodeTable {
    /// Creates an empty [`LiveCodeTable`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Current monotonic reclamation epoch.
    #[must_use]
    pub const fn current_epoch(&self) -> Epoch {
        Epoch(self.current_epoch)
    }

    /// Total registered slots (including tombstoned slots awaiting removal).
    #[must_use]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` if no functions are registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Looks up a slot ID by function name in `O(log N)`.
    #[must_use]
    pub fn slot_by_name(&self, name: &str) -> Option<FnSlotId> {
        self.by_name.get(name).copied()
    }

    /// Reads an immutable slot record by ID.
    #[must_use]
    pub fn get(&self, slot: FnSlotId) -> Option<&LiveFnSlot> {
        self.slots.get(&slot)
    }

    /// Resolves a dynamic call target, failing closed on removed slots (`#fnRemoved`).
    pub fn resolve_callable(&self, slot: FnSlotId) -> Result<&LiveFnSlot, LivePatchError> {
        let entry = self
            .slots
            .get(&slot)
            .ok_or(LivePatchError::UnknownSlot(slot))?;
        if entry.tombstoned {
            return Err(LivePatchError::FunctionRemoved(slot));
        }
        Ok(entry)
    }

    /// Number of superseded code pages still waiting for epoch drain.
    #[must_use]
    pub fn retired_page_count(&self) -> usize {
        self.retired_pages.len()
    }

    /// Pins `epoch` for an in-flight call frame or deferred Tier-3 activation.
    pub fn pin_epoch(&mut self, epoch: Epoch) {
        *self.pinned_epochs.entry(epoch).or_insert(0) += 1;
    }

    /// Unpins `epoch` and immediately reclaims any newly drainable retired code pages.
    pub fn unpin_epoch(&mut self, epoch: Epoch) -> usize {
        if let Some(cnt) = self.pinned_epochs.get_mut(&epoch) {
            if *cnt <= 1 {
                self.pinned_epochs.remove(&epoch);
            } else {
                *cnt -= 1;
            }
        }
        self.drain_retired_pages()
    }

    /// Reclaims every retired `WxCodePage` strictly older than the minimum pinned epoch
    /// (or all retired pages when no epochs are pinned).
    pub fn drain_retired_pages(&mut self) -> usize {
        let min_pinned = self.pinned_epochs.keys().next().copied();
        let before = self.retired_pages.len();
        self.retired_pages.retain(|r| match min_pinned {
            None => false,
            Some(min_ep) => r.retired_at >= min_ep,
        });
        before - self.retired_pages.len()
    }

    /// Registers a `PeSpecialize` / `MixResidual` provenance dependency on `slot`.
    pub fn add_specialization_dep(
        &mut self,
        slot: FnSlotId,
        spec_id: u64,
    ) -> Result<(), LivePatchError> {
        let entry = self
            .slots
            .get_mut(&slot)
            .ok_or(LivePatchError::UnknownSlot(slot))?;
        entry.dependent_specializations.insert(spec_id);
        Ok(())
    }

    /// Registers a `RetainedPort` handle provenance dependency on `slot`.
    pub fn add_retained_port_dep(
        &mut self,
        slot: FnSlotId,
        handle: HandleId,
    ) -> Result<(), LivePatchError> {
        let entry = self
            .slots
            .get_mut(&slot)
            .ok_or(LivePatchError::UnknownSlot(slot))?;
        entry.dependent_retained_ports.insert(handle);
        Ok(())
    }

    /// Adds a new live function slot after capability & pre-splice verification.
    pub fn live_add_fn(
        &mut self,
        cap: &LivePatchCap,
        spec: FnPatchSpec,
    ) -> Result<FnSlotId, LivePatchError> {
        verify_patch_authority(cap, &spec)?;
        if self.by_name.contains_key(&spec.name) {
            return Err(LivePatchError::DuplicateSlot { name: spec.name });
        }
        let slot = FnSlotId(self.next_slot_id);
        self.next_slot_id += 1;
        self.current_epoch += 1;
        let epoch = Epoch(self.current_epoch);
        let code_page = make_tier_page(slot, 1, epoch, &spec);
        for &callee in &spec.callees {
            if let Some(target) = self.slots.get_mut(&callee) {
                target.callers.insert(slot);
            }
        }
        let entry = LiveFnSlot {
            slot,
            name: spec.name.clone(),
            version: 1,
            sig_hash: spec.sig_hash,
            alpha_hash: spec.alpha_hash,
            tier: spec.tier,
            zir_digest: spec.verified_zir_digest,
            code_page,
            epoch,
            tombstoned: false,
            required_caps: spec.required_caps,
            reads_external: spec.reads_external,
            writes_external: spec.writes_external,
            callees: spec.callees,
            callers: BTreeSet::new(),
            dependent_specializations: BTreeSet::new(),
            dependent_retained_ports: BTreeSet::new(),
        };
        self.by_name.insert(spec.name, slot);
        self.slots.insert(slot, entry);
        Ok(slot)
    }

    /// Tombstones a removed function slot (`#fnRemoved` on new dynamic calls) and
    /// schedules its code page for epoch reclamation, immediately draining unpinned pages.
    pub fn live_remove_fn(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
    ) -> Result<usize, LivePatchError> {
        self.tombstone_slot_deferred(cap, slot)?;
        Ok(self.drain_retired_pages())
    }

    pub(crate) fn tombstone_slot_deferred(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
    ) -> Result<(), LivePatchError> {
        self.tombstone_slot_deferred_with_undo(cap, slot, None)
    }

    pub(crate) fn tombstone_slot_deferred_with_undo(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
        mut undo: Option<&mut PatchUndo>,
    ) -> Result<(), LivePatchError> {
        if !cap.allow_splice {
            return Err(LivePatchError::CapabilityDenied {
                reason: "splice authority required for live_remove_fn".to_owned(),
            });
        }
        let (name, callees) = {
            let entry = self
                .slots
                .get(&slot)
                .ok_or(LivePatchError::UnknownSlot(slot))?;
            (entry.name.clone(), entry.callees.clone())
        };
        if let Some(u) = undo.as_deref_mut() {
            u.record_slot(self, slot);
            for &callee in &callees {
                u.record_slot(self, callee);
            }
        }
        for callee in callees {
            if let Some(target) = self.slots.get_mut(&callee) {
                target.callers.remove(&slot);
            }
        }
        if self.by_name.remove(&name) == Some(slot)
            && let Some(u) = undo
        {
            u.record_removed_name(name, slot);
        }
        let retired_at = Epoch(self.current_epoch);
        self.current_epoch += 1;
        if let Some(entry) = self.slots.get_mut(&slot) {
            entry.tombstoned = true;
            if let Some(old_page) = entry.code_page.take() {
                self.retired_pages.push(RetiredPage {
                    retired_at,
                    _page: old_page,
                });
            }
        }
        Ok(())
    }

    pub(crate) fn set_slot_callees(&mut self, slot: FnSlotId, callees: Vec<FnSlotId>) {
        self.set_slot_callees_with_undo(slot, callees, None);
    }

    pub(crate) fn set_slot_callees_with_undo(
        &mut self,
        slot: FnSlotId,
        callees: Vec<FnSlotId>,
        undo: Option<&mut PatchUndo>,
    ) {
        let old = self
            .slots
            .get(&slot)
            .map(|e| e.callees.clone())
            .unwrap_or_default();
        if old == callees {
            return;
        }
        if let Some(u) = undo {
            u.record_slot(self, slot);
            for &old_c in &old {
                u.record_slot(self, old_c);
            }
            for &new_c in &callees {
                u.record_slot(self, new_c);
            }
        }
        for old_c in old {
            if let Some(t) = self.slots.get_mut(&old_c) {
                t.callers.remove(&slot);
            }
        }
        for &new_c in &callees {
            if let Some(t) = self.slots.get_mut(&new_c) {
                t.callers.insert(slot);
            }
        }
        if let Some(entry) = self.slots.get_mut(&slot) {
            entry.callees = callees;
        }
    }

    /// Fast `O(1)` zero-allocation Checkpoint-1 check: returns `true` iff `alpha_hash`
    /// and `sig_hash` are unchanged (`0` compiles, `0` swaps, `0` pause).
    #[must_use]
    pub fn is_alpha_cutoff_o1(&self, slot: FnSlotId, sig_hash: Digest, alpha_hash: Digest) -> bool {
        self.slots.get(&slot).is_some_and(|cur| {
            !cur.tombstoned && cur.sig_hash == sig_hash && cur.alpha_hash == alpha_hash
        })
    }

    pub(crate) fn swap_slot_code_with_undo(
        &mut self,
        slot: FnSlotId,
        spec: &FnPatchSpec,
        plan: &mut ReactiveDiffPlan,
        mut undo: Option<&mut PatchUndo>,
    ) -> Vec<FnSlotId> {
        if let Some(u) = undo.as_deref_mut() {
            u.record_slot(self, slot);
        }
        self.set_slot_callees_with_undo(slot, spec.callees.clone(), undo);
        let retired_at = Epoch(self.current_epoch);
        self.current_epoch += 1;
        let epoch = Epoch(self.current_epoch);
        let Some(entry) = self.slots.get_mut(&slot) else {
            return Vec::new();
        };
        let next_ver = entry.version + 1;
        let next_page = make_tier_page(slot, next_ver, epoch, spec);
        if let Some(old_page) = std::mem::replace(&mut entry.code_page, next_page) {
            self.retired_pages.push(RetiredPage {
                retired_at,
                _page: old_page,
            });
        }
        entry.version = next_ver;
        entry.sig_hash = spec.sig_hash;
        entry.alpha_hash = spec.alpha_hash;
        entry.tier = spec.tier;
        entry.zir_digest = spec.verified_zir_digest;
        entry.epoch = epoch;
        entry.required_caps = spec.required_caps.clone();
        entry.reads_external = spec.reads_external;
        entry.writes_external = spec.writes_external;
        plan.changed_slots.insert(slot);
        plan.invalidated_specializations
            .extend(entry.dependent_specializations.iter().copied());
        plan.invalidated_retained_ports
            .extend(entry.dependent_retained_ports.iter().copied());
        entry.callers.iter().copied().collect()
    }
}

fn make_tier_page(
    slot: FnSlotId,
    version: u64,
    epoch: Epoch,
    spec: &FnPatchSpec,
) -> Option<WxCodePage> {
    match spec.tier {
        CodeTier::InterpretedZir => None,
        CodeTier::NativeCodePage => Some(WxCodePage::compile_and_seal(
            slot,
            version,
            epoch,
            spec.alpha_hash,
            spec.code_bytes,
        )),
    }
}
