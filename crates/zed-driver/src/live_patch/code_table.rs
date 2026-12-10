//! Indirect `LiveCodeTable` and W^X epoch-reclaimed code pages (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use zed_hash::Digest;
use zed_stage::rt_compile::InputTaint;

use crate::live_eval::{EpochPin, LiveCodeTable as EvalLiveCodeTable, LiveTableConfig};
use crate::live_patch::diff::ReactiveDiffPlan;
use crate::live_patch::txn::{PatchUndo, verify_patch_authority};
use crate::live_patch::types::{CodeTier, Epoch, FnSlotId, HandleId, LivePatchCap, LivePatchError};

pub(crate) use crate::live_patch::wx_page::RetiredPage;
pub use crate::live_patch::wx_page::{FnPatchSpec, LiveFnSlot, WxCodePage, WxPageBacking};

/// Indirect slot table managing versioned functions, reverse dependencies, real
/// executable `live_eval::LiveCodeTable` W^X code pages, and zero-leak QSBR reclamation.
pub struct LiveCodeTable {
    pub(crate) next_slot_id: u32,
    pub(crate) current_epoch: u64,
    pub(crate) slots: BTreeMap<FnSlotId, LiveFnSlot>,
    pub(crate) by_name: BTreeMap<String, FnSlotId>,
    pub(crate) pinned_epochs: BTreeMap<Epoch, usize>,
    pub(crate) retired_pages: Vec<RetiredPage>,
    pub(crate) eval_table: EvalLiveCodeTable,
    pub(crate) patch_epoch_to_eval_epoch: BTreeMap<Epoch, u64>,
    pub(crate) eval_pins: BTreeMap<Epoch, Vec<EpochPin>>,
}

impl Default for LiveCodeTable {
    fn default() -> Self {
        Self::new_with_config(LiveTableConfig::default())
    }
}

impl fmt::Debug for LiveCodeTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LiveCodeTable")
            .field("current_epoch", &self.current_epoch)
            .field("slots", &self.slots.len())
            .field("retired_pages", &self.retired_pages.len())
            .field("eval_stats", &self.eval_table.stats())
            .finish()
    }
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

    /// Pins `epoch` for an in-flight call frame or deferred Tier-3 activation,
    /// synchronizing the underlying `live_eval::LiveCodeTable` QSBR pin in lockstep.
    pub fn pin_epoch(&mut self, epoch: Epoch) {
        *self.pinned_epochs.entry(epoch).or_insert(0) += 1;
        if let Some((_, &eval_ep)) = self.patch_epoch_to_eval_epoch.range(..=epoch).next_back() {
            let pin = self.eval_table.pin_epoch_at(eval_ep);
            self.eval_pins.entry(epoch).or_default().push(pin);
        }
    }

    /// Unpins `epoch` and immediately reclaims any newly drainable retired W^X code pages.
    pub fn unpin_epoch(&mut self, epoch: Epoch) -> usize {
        if let Some(cnt) = self.pinned_epochs.get_mut(&epoch) {
            if *cnt <= 1 {
                self.pinned_epochs.remove(&epoch);
            } else {
                *cnt -= 1;
            }
        }
        if let Some(pins) = self.eval_pins.get_mut(&epoch) {
            if let Some(pin) = pins.pop() {
                let _ = self.eval_table.unpin_epoch(pin);
            }
            if pins.is_empty() {
                self.eval_pins.remove(&epoch);
            }
        }
        self.drain_retired_pages()
    }

    /// Reclaims every retired `WxCodePage` strictly older than the minimum pinned epoch
    /// (or all retired pages when no epochs are pinned) across both metadata and `eval_table`.
    pub fn drain_retired_pages(&mut self) -> usize {
        let min_pinned = self.pinned_epochs.keys().next().copied();
        let before = self.retired_pages.len();
        self.retired_pages.retain(|r| match min_pinned {
            None => false,
            Some(min_ep) => r.retired_at >= min_ep,
        });
        let _ = self.eval_table.drain_epochs();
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
            eval_slot: None,
            uses_secret_or_cryptosafe: false,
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
        let (name, callees, was_tombstoned, eval_slot, uses_secret) = {
            let entry = self
                .slots
                .get(&slot)
                .ok_or(LivePatchError::UnknownSlot(slot))?;
            (
                entry.name.clone(),
                entry.callees.clone(),
                entry.tombstoned,
                entry.eval_slot,
                entry.uses_secret_or_cryptosafe,
            )
        };
        if uses_secret && (cap.source_taint == InputTaint::Untrusted || !cap.allow_secret_access) {
            return Err(LivePatchError::CapabilityDenied {
                reason: format!(
                    "cannot remove #secret/@cryptosafe slot `{name}` without secret cap"
                ),
            });
        }
        if !was_tombstoned && let Some(es) = eval_slot {
            self.live_remove_eval_slot_with_undo(cap, es, undo.as_deref_mut())?;
        }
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
        CodeTier::NativeCodePage => Some(WxCodePage::from_abstract_spec(
            slot,
            version,
            epoch,
            spec.alpha_hash,
            spec.code_bytes,
        )),
    }
}
