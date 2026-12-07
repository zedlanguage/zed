//! Break-even tier selection, slot-limit clamping, and fail-safe native W^X
//! promotion helpers for [`super::LiveCodeTable`].

#![forbid(unsafe_code)]

use zed_stage::StageLimits;

use crate::live_eval::cap::{EpochPin, ExecutionTier, LivePatchCap};
use crate::live_eval::interp_topo::interp_supports_module;
use crate::live_eval::types::{LiveEvalError, LiveTableStats, VerifiedZirArtifact};
use crate::live_eval::wx_page::WxCodePage;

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
        let ep = self.current_epoch;
        let count = self.pinned_epochs.entry(ep).or_insert(0);
        *count = count.saturating_add(1);
        EpochPin(ep)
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
