//! Break-even tier selection, slot-limit clamping, and fail-safe native W^X
//! promotion helpers for [`super::LiveCodeTable`].

#![forbid(unsafe_code)]

use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_stage::StageLimits;

use crate::live_eval::cap::{EpochPin, ExecutionTier, FnSlotId, LivePatchCap, WxPageId};
use crate::live_eval::interp_topo::{compute_module_topo_orders, interp_supports_module};
use crate::live_eval::types::{LiveEvalError, LiveTableStats, VerifiedZirArtifact, runtime_err};
use crate::live_eval::wx_page::{LiveFnHandle, WxCodePage};

use super::LiveCodeTable;

/// Returns the element-wise minimum of table and capability [`StageLimits`].
pub(super) const fn min_stage_limits(a: StageLimits, b: StageLimits) -> StageLimits {
    StageLimits {
        work_limit: if a.work_limit < b.work_limit {
            a.work_limit
        } else {
            b.work_limit
        },
        mem_limit_bytes: if a.mem_limit_bytes < b.mem_limit_bytes {
            a.mem_limit_bytes
        } else {
            b.mem_limit_bytes
        },
    }
}

/// Resolves the effective execution tier for `artifact` under `cap`:
/// - `#secret`/`@cryptosafe` artifacts MUST execute natively (constant-time).
/// - Modules unsupported by M3 auto-promote to native when `cap` grants native codegen.
pub(super) fn resolve_effective_tier(
    artifact: &VerifiedZirArtifact,
    requested: ExecutionTier,
    cap: &LivePatchCap,
) -> Result<ExecutionTier, LiveEvalError> {
    if artifact.uses_secret_or_cryptosafe {
        cap.validate_native()?;
        return Ok(ExecutionTier::NativeCodePage);
    }
    if requested == ExecutionTier::NativeCodePage {
        cap.validate_native()?;
        return Ok(ExecutionTier::NativeCodePage);
    }
    if let Err(err) = interp_supports_module(&artifact.module) {
        if cap.allow_native_codegen {
            cap.validate_native()?;
            return Ok(ExecutionTier::NativeCodePage);
        }
        return Err(err);
    }
    Ok(ExecutionTier::InterpretedZir)
}

impl LiveCodeTable {
    /// Attempts to promote slot `idx` from `InterpretedZir` to `NativeCodePage`.
    /// On failure, disables future promotion on the slot, increments `promotion_failures`,
    /// and returns `false` so the caller falls through cleanly to M3.
    pub(super) fn try_promote_slot(&mut self, idx: usize) -> bool {
        #[cfg(test)]
        if self.force_promote_fail {
            self.slots[idx].allow_native_promotion = false;
            self.promotion_failures = self.promotion_failures.saturating_add(1);
            return false;
        }
        let pid = self.alloc_page_id();
        let epoch = self.current_epoch;
        let opt = self.config.opt_level;
        let proof = self.config.enable_proof_opts;
        let stack_lim = self.config.stack_limit;
        match WxCodePage::compile_from_artifact(
            pid,
            &self.slots[idx].zir_handle,
            opt,
            proof,
            stack_lim,
            epoch,
        ) {
            Ok(page) => {
                self.slots[idx].code_page = Some(Box::new(page));
                self.slots[idx].tier = ExecutionTier::NativeCodePage;
                self.resident_pages.insert(pid);
                self.promotions = self.promotions.saturating_add(1);
                true
            }
            Err(_) => {
                self.slots[idx].allow_native_promotion = false;
                self.promotion_failures = self.promotion_failures.saturating_add(1);
                false
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn set_force_promotion_failure(&mut self, fail: bool) {
        self.force_promote_fail = fail;
    }

    /// Pins the current table epoch so in-flight readers keep older W^X pages alive.
    pub fn pin_epoch(&mut self) -> EpochPin {
        self.pin_epoch_at(self.current_epoch)
    }

    /// Pins a specific table `epoch` (used by `live_patch` Tier-3 Policy-A deferred
    /// frames that entered before a hot-swap advanced `current_epoch`).
    pub(crate) fn pin_epoch_at(&mut self, epoch: u64) -> EpochPin {
        let count = self.pinned_epochs.entry(epoch).or_insert(0);
        *count = count.saturating_add(1);
        EpochPin(epoch)
    }

    /// Borrows the verified ZIR artifact of a live (non-removed) slot.
    pub(crate) fn slot_artifact(&self, slot: FnSlotId) -> Option<&VerifiedZirArtifact> {
        self.slots
            .get(slot.0 as usize)
            .filter(|s| !s.removed)
            .map(|s| s.zir_handle.as_ref())
    }

    /// Returns a fresh [`LiveFnHandle`] for a live `NativeCodePage` slot.
    pub(crate) fn live_handle_for_slot(&self, slot: FnSlotId) -> Option<LiveFnHandle> {
        let entry = self.slots.get(slot.0 as usize).filter(|s| !s.removed)?;
        let page = entry.code_page.as_ref()?;
        Some(LiveFnHandle {
            slot,
            version: entry.version,
            page_id: page.page_id(),
            sig_hash: entry.sig_hash,
            alpha_hash: entry.alpha_hash,
            tier: entry.tier,
            epoch: entry.epoch,
        })
    }

    /// Executes a resident `NativeCodePage` slot immutably via `&self`.
    pub(crate) fn invoke_native_ref(
        &self,
        slot: FnSlotId,
        args: &[Value],
    ) -> Result<Value, LiveEvalError> {
        self.require_native_page(slot)?.invoke_values(args)
    }

    /// Executes a resident `NativeCodePage` slot directly on live Perceus [`OwnedWord`]s.
    pub(crate) fn invoke_native_owned_ref(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LiveEvalError> {
        self.require_native_page(slot)?.invoke_owned_words(rt, args)
    }

    fn resolve_pinned_page(&self, page_id: WxPageId) -> Result<&WxCodePage, LiveEvalError> {
        if !self.resident_pages.contains(&page_id) {
            return Err(runtime_err(format!(
                "{page_id} is no longer resident (already unmapped)"
            )));
        }
        for slot in &self.slots {
            if let Some(page) = slot.code_page.as_deref()
                && page.page_id() == page_id
            {
                return Ok(page);
            }
        }
        let min_pinned = self.pinned_epochs.keys().next().copied();
        for retired in self.retired_pages.iter().rev() {
            if let Some(page) = retired.page.as_deref()
                && page.page_id() == page_id
            {
                if min_pinned.is_some_and(|min_ep| retired.retire_epoch > min_ep) {
                    return Ok(page);
                }
                return Err(runtime_err(format!(
                    "{page_id} is retired without a protective epoch pin"
                )));
            }
        }
        Err(runtime_err(format!("{page_id} not found in table")))
    }

    /// Executes a still-pinned retired W^X page to its return boundary (`design/05-08 §4.3`).
    pub(crate) fn invoke_pinned_page(
        &self,
        page_id: WxPageId,
        args: &[Value],
    ) -> Result<Value, LiveEvalError> {
        self.resolve_pinned_page(page_id)?.invoke_values(args)
    }

    /// Executes a still-pinned retired W^X page directly on live Perceus [`OwnedWord`]s.
    pub(crate) fn invoke_pinned_page_owned(
        &self,
        page_id: WxPageId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LiveEvalError> {
        self.resolve_pinned_page(page_id)?
            .invoke_owned_words(rt, args)
    }

    /// Transactional LIFO rollback for a newly added slot (drops page cleanly, zero leak).
    pub(crate) fn rollback_last_add(&mut self, slot: FnSlotId) {
        if self.slots.len() == slot.0 as usize + 1
            && let Some(entry) = self.slots.pop()
            && let Some(page) = entry.code_page
        {
            self.resident_pages.remove(&page.page_id());
            drop(page);
        }
    }

    /// Transactional LIFO rollback for a replaced slot (restores previous page without recompile).
    pub(crate) fn rollback_last_replace(
        &mut self,
        slot: FnSlotId,
        prev_table_epoch: u64,
        prev_slot_epoch: u64,
    ) {
        let idx = slot.0 as usize;
        let Some(retired) = self.retired_pages.pop_back() else {
            return;
        };
        if retired.page.is_some() {
            self.retired_page_count = self.retired_page_count.saturating_sub(1);
        }
        if let Some(entry) = self.slots.get_mut(idx) {
            if let Some(aborted) = entry.code_page.take() {
                self.resident_pages.remove(&aborted.page_id());
                drop(aborted);
            }
            entry.code_page = retired.page;
            if let Some(old_zir) = retired._zir {
                entry.sig_hash = old_zir.sig_hash;
                entry.alpha_hash = old_zir.alpha_hash;
                entry.topo = compute_module_topo_orders(&old_zir.module);
                entry.zir_handle = old_zir;
            }
            entry.tier = if entry.code_page.is_some() {
                ExecutionTier::NativeCodePage
            } else {
                ExecutionTier::InterpretedZir
            };
            entry.version = entry.version.saturating_sub(1);
            entry.epoch = prev_slot_epoch;
        }
        self.current_epoch = prev_table_epoch;
    }

    /// Transactional LIFO rollback for a tombstoned slot (restores live slot & W^X page).
    pub(crate) fn rollback_last_remove(
        &mut self,
        slot: FnSlotId,
        prev_table_epoch: u64,
        prev_slot_epoch: u64,
        had_page: bool,
    ) {
        let idx = slot.0 as usize;
        let restored_page = if had_page {
            self.retired_page_count = self.retired_page_count.saturating_sub(1);
            self.retired_pages.pop_back().and_then(|r| r.page)
        } else {
            None
        };
        if let Some(entry) = self.slots.get_mut(idx) {
            entry.removed = false;
            entry.code_page = restored_page;
            entry.epoch = prev_slot_epoch;
        }
        self.current_epoch = prev_table_epoch;
    }

    /// Releases a previously acquired [`EpochPin`]. Returns `true` if a matching pin existed.
    pub fn unpin_epoch(&mut self, pin: EpochPin) -> bool {
        let Some(count) = self.pinned_epochs.get_mut(&pin.0) else {
            return false;
        };
        if *count <= 1 {
            self.pinned_epochs.remove(&pin.0);
        } else {
            *count -= 1;
        }
        true
    }

    /// Drains and drops all retired W^X code pages and old ZIR artifacts whose
    /// retirement epoch is strictly safe with respect to all active [`EpochPin`]s.
    /// Returns the number of W^X code pages unmapped and dropped.
    pub fn drain_epochs(&mut self) -> usize {
        let min_pinned = self.pinned_epochs.keys().next().copied();
        let mut drained_pages = 0usize;
        while let Some(front) = self.retired_pages.front() {
            let safe = min_pinned.is_none_or(|min_ep| front.retire_epoch <= min_ep);
            if !safe {
                break;
            }
            if let Some(retired) = self.retired_pages.pop_front() {
                if let Some(page) = retired.page {
                    self.resident_pages.remove(&page.page_id());
                    drop(page);
                    self.retired_page_count = self.retired_page_count.saturating_sub(1);
                    drained_pages += 1;
                    self.reclaimed_pages = self.reclaimed_pages.saturating_add(1);
                }
                drop(retired._zir);
            }
        }
        drained_pages
    }

    /// Returns the number of superseded W^X code pages currently awaiting epoch drain.
    #[inline]
    #[must_use]
    pub const fn retired_code_pages(&self) -> usize {
        self.retired_page_count
    }

    /// Returns the cumulative count of retired code pages reclaimed and dropped.
    #[inline]
    #[must_use]
    pub const fn reclaimed_code_pages(&self) -> u64 {
        self.reclaimed_pages
    }

    /// Returns aggregate [`LiveTableStats`] telemetry across all slots and epochs.
    #[must_use]
    pub fn stats(&self) -> LiveTableStats {
        let mut active_slots = 0usize;
        let mut removed_slots = 0usize;
        let mut live_code_pages = 0usize;
        for slot in &self.slots {
            if slot.removed {
                removed_slots += 1;
            } else {
                active_slots += 1;
            }
            if slot.code_page.is_some() {
                live_code_pages += 1;
            }
        }
        let active_epoch_pins: usize = self.pinned_epochs.values().map(|&c| c as usize).sum();
        LiveTableStats {
            active_slots,
            removed_slots,
            live_code_pages,
            retired_code_pages: self.retired_page_count,
            reclaimed_code_pages: self.reclaimed_pages,
            promotions: self.promotions,
            promotion_failures: self.promotion_failures,
            current_epoch: self.current_epoch,
            active_epoch_pins,
        }
    }
}
