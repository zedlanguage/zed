//! Break-even tier selection, slot-limit clamping, and fail-safe native W^X
//! promotion helpers for [`super::LiveCodeTable`].

#![forbid(unsafe_code)]

use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_stage::StageLimits;

use crate::live_eval::cap::{EpochPin, ExecutionTier, FnSlotId, LivePatchCap, WxPageId};
use crate::live_eval::interp_topo::{compute_module_topo_orders, interp_supports_module};
use crate::live_eval::types::{
    LiveEvalError, LiveSlotSnapshot, LiveTableStats, VerifiedZirArtifact, runtime_err,
};
use crate::live_eval::wx_page::{LiveFnHandle, WxCodePage};

use super::{LiveCodeTable, RetiredCodePage};

pub(super) fn revoked_grant_err(grant_id: u64) -> LiveEvalError {
    LiveEvalError::CapDenied {
        reason: format!("capability grant #{grant_id} was revoked in table"),
    }
}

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
    /// Marks `grant_id` revoked and immediately invalidates/retires all live and
    /// retired W^X slots authorized by `grant_id`.
    pub(super) fn revoke_slots_for_grant(&mut self, grant_id: u64) {
        self.revoked_grants.insert(grant_id);
        let mut next_ep = None;
        for slot in &mut self.slots {
            if slot.removed {
                continue;
            }
            if slot.patch_grant_id == grant_id || slot.eval_grant_id == grant_id {
                if slot.revoked_by_grant.is_none() {
                    slot.revoked_by_grant = Some(grant_id);
                }
                slot.allow_native_promotion = false;
                slot.tier = ExecutionTier::InterpretedZir;
                if let Some(old_page) = slot.code_page.take() {
                    let ep = *next_ep.get_or_insert_with(|| {
                        self.current_epoch = self.current_epoch.saturating_add(1);
                        self.current_epoch
                    });
                    slot.epoch = ep;
                    self.retired_page_count = self.retired_page_count.saturating_add(1);
                    self.retired_pages.push_back(RetiredCodePage {
                        retire_epoch: ep,
                        page: Some(old_page),
                        _zir: None,
                        patch_grant_id: slot.patch_grant_id,
                        eval_grant_id: slot.eval_grant_id,
                        prev_allow_native: false,
                        prev_limits: slot.limits,
                        revoked_by_grant: slot.revoked_by_grant,
                    });
                }
            }
        }
        for retired in &mut self.retired_pages {
            if (retired.patch_grant_id == grant_id || retired.eval_grant_id == grant_id)
                && retired.revoked_by_grant.is_none()
            {
                retired.revoked_by_grant = Some(grant_id);
            }
        }
    }

    /// Attempts to promote slot `idx` from `InterpretedZir` to `NativeCodePage`.
    /// On failure, disables future promotion on the slot, increments `promotion_failures`,
    /// and returns `false` so the caller falls through cleanly to M3.
    pub(crate) fn try_promote_slot(&mut self, idx: usize) -> bool {
        if self.slots[idx].revoked_by_grant.is_some()
            || self
                .revoked_grants
                .contains(&self.slots[idx].patch_grant_id)
            || self.revoked_grants.contains(&self.slots[idx].eval_grant_id)
        {
            self.slots[idx].allow_native_promotion = false;
            return false;
        }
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
        let Some(zir) = self.slot_artifact_ref(&self.slots[idx]) else {
            return false;
        };
        match WxCodePage::compile_from_artifact(pid, zir, opt, proof, stack_lim, epoch) {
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

    /// Borrows the verified ZIR artifact of a live (non-removed, unrevoked) slot.
    pub(crate) fn slot_artifact(&self, slot: FnSlotId) -> Option<&VerifiedZirArtifact> {
        let entry = self
            .slots
            .get(slot.0 as usize)
            .filter(|s| !s.removed && s.revoked_by_grant.is_none())?;
        self.slot_artifact_ref(entry)
    }

    /// Returns a fresh [`LiveFnHandle`] for a live `NativeCodePage` slot.
    pub(crate) fn live_handle_for_slot(&self, slot: FnSlotId) -> Option<LiveFnHandle> {
        let entry = self
            .slots
            .get(slot.0 as usize)
            .filter(|s| !s.removed && s.revoked_by_grant.is_none())?;
        let page_id = Self::slot_page_id_of(entry)?;
        Some(LiveFnHandle {
            slot,
            version: entry.version,
            page_id,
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
        self.invoke_slot_native_values(slot, args)
    }

    /// Executes a resident `NativeCodePage` slot directly on live Perceus [`OwnedWord`]s.
    pub(crate) fn invoke_native_owned_ref(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LiveEvalError> {
        self.invoke_slot_native_owned(slot, rt, args)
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
                if let Some(gid) = slot.revoked_by_grant {
                    return Err(revoked_grant_err(gid));
                }
                return Ok(page);
            }
        }
        let min_pinned = self.pinned_epochs.keys().next().copied();
        for retired in self.retired_pages.iter().rev() {
            if let Some(page) = retired.page.as_deref()
                && page.page_id() == page_id
            {
                if let Some(gid) = retired.revoked_by_grant {
                    return Err(revoked_grant_err(gid));
                }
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
        {
            if let Some(page) = entry.code_page {
                self.resident_pages.remove(&page.page_id());
                drop(page);
            }
            if let Some(b) = entry.shared {
                if let Some(pid) = b.page_id {
                    self.resident_pages.remove(&pid);
                }
                self.release_shared_ref(b.unit_idx);
            }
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
                entry.zir_handle = Some(old_zir);
            }
            entry.tier = if entry.code_page.is_some() {
                ExecutionTier::NativeCodePage
            } else {
                ExecutionTier::InterpretedZir
            };
            entry.version = entry.version.saturating_sub(1);
            entry.epoch = prev_slot_epoch;
            entry.patch_grant_id = retired.patch_grant_id;
            entry.eval_grant_id = retired.eval_grant_id;
            entry.allow_native_promotion = retired.prev_allow_native;
            entry.limits = retired.prev_limits;
            entry.revoked_by_grant = retired.revoked_by_grant;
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
        let (restored_page, retired_rev) = if had_page {
            self.retired_page_count = self.retired_page_count.saturating_sub(1);
            match self.retired_pages.pop_back() {
                Some(r) => (r.page, r.revoked_by_grant),
                None => (None, None),
            }
        } else {
            (None, None)
        };
        if let Some(entry) = self.slots.get_mut(idx) {
            entry.removed = false;
            entry.code_page = restored_page;
            entry.epoch = prev_slot_epoch;
            if let Some(gid) = retired_rev {
                entry.revoked_by_grant = Some(gid);
                entry.allow_native_promotion = false;
            }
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

    /// Returns an `O(1)` immutable snapshot of `slot`'s metadata.
    pub fn slot_snapshot(&self, slot: FnSlotId) -> Result<LiveSlotSnapshot, LiveEvalError> {
        let entry = self
            .slots
            .get(slot.0 as usize)
            .ok_or(LiveEvalError::SlotNotFound { slot })?;
        Ok(LiveSlotSnapshot {
            slot,
            version: entry.version,
            sig_hash: entry.sig_hash,
            alpha_hash: entry.alpha_hash,
            tier: entry.tier,
            epoch: entry.epoch,
            invocations: entry.invocations,
            jit_threshold: entry.jit_threshold,
            removed: entry.removed,
        })
    }

    /// Returns the active [`WxPageId`] of `slot` when compiled to `NativeCodePage`.
    #[must_use]
    pub fn slot_page_id(&self, slot: FnSlotId) -> Option<WxPageId> {
        self.slots
            .get(slot.0 as usize)
            .and_then(|s| s.code_page.as_ref())
            .map(|p| p.page_id())
    }

    /// Returns `true` iff `page_id` is still resident (either active in a slot or
    /// queued awaiting QSBR epoch drain); returns `false` once unmapped and dropped.
    #[inline]
    #[must_use]
    pub fn is_page_resident(&self, page_id: WxPageId) -> bool {
        self.resident_pages.contains(&page_id)
    }
}
