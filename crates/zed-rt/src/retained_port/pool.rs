//! Deterministic linear `mustConsume` retained handle pool with `O(1)`
//! flat content-addressed lookup, narrow-waist `patch` early cutoff, `O(1)`
//! intrusive LRU budget & untrusted eviction, and unconditional `Drop` teardown.

#![forbid(unsafe_code)]

use super::pool_lru::PoolCore;
use super::types::{
    HandleId, PortRetentionAction, PortRetentionProfile, PortSafety, RetainedKey,
    RetainedPortAdapter, RetainedPortError, RetainedPortStats,
};

/// How a single wave submission was lowered and executed by [`RetainedHandlePool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WaveDispatchKind {
    /// Executed directly via `submit_immediate` (unretained, spilled, or `@cryptosafe`).
    Immediate,
    /// Missed pool cache, retained a new handle, patched, and invoked.
    RetainedMiss,
    /// Hit existing retained handle, patched changed dynamic state, and invoked.
    RetainedHitPatched,
    /// Hit existing retained handle and skipped `patch` via narrow-waist early cutoff.
    RetainedHitEarlyCutoff,
}

/// Observable result and dispatch telemetry of a single wave execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaveDispatchOutcome<Out> {
    /// Observable port output (guaranteed bit-identical to `submit_immediate`).
    pub output: Out,
    /// Lowering and cache/cutoff path taken for this wave.
    pub kind: WaveDispatchKind,
    /// Retained handle used, or `None` when lowered to `SubmitImmediate`.
    pub handle: Option<HandleId>,
}

/// Deterministic resource-bounded pool owning a [`RetainedPortAdapter`] and
/// enforcing `mustConsume` lifecycle, content-addressed reuse, early cutoff,
/// and zero handle leaks on teardown.
pub struct RetainedHandlePool<A: RetainedPortAdapter> {
    adapter: A,
    core: PoolCore,
    stats: RetainedPortStats,
    pending_release: Vec<HandleId>,
}

impl<A: RetainedPortAdapter> RetainedHandlePool<A> {
    /// Creates a new retained handle pool governed by `profile`.
    #[must_use]
    pub fn new(adapter: A, profile: PortRetentionProfile) -> Self {
        Self::with_capacity(adapter, profile, 16)
    }

    /// Creates a new pool with pre-allocated index capacity to avoid resizing on warm paths.
    #[must_use]
    pub fn with_capacity(adapter: A, profile: PortRetentionProfile, initial_slots: usize) -> Self {
        Self {
            adapter,
            core: PoolCore::with_capacity(profile, initial_slots),
            stats: RetainedPortStats::default(),
            pending_release: Vec::new(),
        }
    }

    /// Borrows the underlying adapter for inspection.
    #[must_use]
    pub const fn adapter(&self) -> &A {
        &self.adapter
    }

    /// Returns the active [`PortRetentionProfile`].
    #[must_use]
    pub const fn profile(&self) -> PortRetentionProfile {
        self.core.profile()
    }

    /// Returns cumulative pool telemetry counters.
    #[must_use]
    pub const fn stats(&self) -> RetainedPortStats {
        self.stats
    }

    /// Returns total external resource units currently retained.
    #[must_use]
    pub const fn used_resources(&self) -> u64 {
        self.core.used_resources()
    }

    /// Returns the number of currently retained `#untrusted` handles.
    #[must_use]
    pub const fn untrusted_handles(&self) -> usize {
        self.core.untrusted_handles()
    }

    /// Returns the current count of live handles tracked by the adapter (`0` after teardown).
    #[must_use]
    pub fn live_handles(&self) -> usize {
        self.adapter.live_handles()
    }

    /// Dynamically updates the active [`PortRetentionProfile`], deterministically
    /// evicting excess LRU handles to satisfy tighter budgets or untrusted caps.
    pub fn set_profile(&mut self, profile: PortRetentionProfile) -> Result<(), RetainedPortError> {
        self.core.set_profile_raw(profile);
        while let Some(victim) = self.core.next_eviction_for_profile() {
            self.evict_slot(victim, true)?;
        }
        Ok(())
    }

    /// Executes the immediate-mode oracle directly without mutating retained cache entries.
    pub fn submit_immediate_oracle(
        &mut self,
        s: &A::StaticPayload,
        d: &A::DynamicPayload,
        hot: &A::HotPayload,
    ) -> Result<A::Output, RetainedPortError> {
        self.adapter.submit_immediate(s, d, hot)
    }

    /// Pre-retains a lower-stratum `Static` / `InitOnce` payload once and returns its
    /// [`RetainedKey`] for `O(1)` zero-allocation warm wave dispatches.
    ///
    /// Returns `Ok(None)` if `s` exceeds the active budget or untrusted cap (meaning
    /// callers should route to immediate mode), and fails closed on `@cryptosafe`/`#secret`.
    pub fn retain_init_once(
        &mut self,
        s: &A::StaticPayload,
        safety: PortSafety,
    ) -> Result<Option<RetainedKey>, RetainedPortError> {
        if safety == PortSafety::SecretOrCryptosafe {
            return Err(RetainedPortError::SecretRetentionForbidden);
        }
        if !self.adapter.is_verified() {
            return Ok(None);
        }
        let key = RetainedKey::new(self.adapter.port_id(), self.adapter.static_digest(s));
        if let Some(slot_idx) = self.core.lookup_slot(key) {
            self.core.promote_to_mru(slot_idx);
            self.stats.cache_hit_count += 1;
            return Ok(Some(key));
        }
        let cost = self.adapter.resource_cost(s).max(1);
        if !self.core.can_admit(cost, safety) {
            return Ok(None);
        }
        self.make_room(cost, safety)?;
        let handle = self.adapter.retain(s)?;
        self.stats.retain_count += 1;
        self.core.insert_entry(key, handle, cost, safety);
        Ok(Some(key))
    }

    /// Dispatches a warm retained wave directly by pre-retained [`RetainedKey`] in
    /// `O(1)` time with zero heap allocations (`ExpectZero`), skipping `patch`
    /// completely when narrow-waist early cutoff confirms `d` is unchanged.
    pub fn dispatch_retained_key(
        &mut self,
        key: RetainedKey,
        d: &A::DynamicPayload,
        hot: &A::HotPayload,
    ) -> Result<Option<WaveDispatchOutcome<A::Output>>, RetainedPortError> {
        let Some(slot_idx) = self.core.lookup_slot(key) else {
            return Ok(None);
        };
        let d_digest = self.adapter.dynamic_digest(d);
        self.core.promote_to_mru(slot_idx);
        let outcome = self.patch_and_invoke_slot(slot_idx, d, d_digest, hot, true)?;
        Ok(Some(outcome))
    }

    /// Dispatches one wave according to `action` and `safety`, enforcing safety
    /// ceilings, content-addressed reuse, narrow-waist early cutoff, bounded LRU
    /// eviction, and transparent immediate execution on budget spill.
    pub fn dispatch_wave(
        &mut self,
        s: &A::StaticPayload,
        d: &A::DynamicPayload,
        hot: &A::HotPayload,
        safety: PortSafety,
        action: PortRetentionAction,
    ) -> Result<WaveDispatchOutcome<A::Output>, RetainedPortError> {
        if safety == PortSafety::SecretOrCryptosafe
            || !action.is_retained()
            || !self.adapter.is_verified()
        {
            return self.run_immediate(s, d, hot);
        }

        let key = RetainedKey::new(self.adapter.port_id(), self.adapter.static_digest(s));
        let d_digest = self.adapter.dynamic_digest(d);

        if let Some(slot_idx) = self.core.lookup_slot(key) {
            self.core.promote_to_mru(slot_idx);
            return self.patch_and_invoke_slot(slot_idx, d, d_digest, hot, true);
        }

        let cost = self.adapter.resource_cost(s).max(1);
        if !self.core.can_admit(cost, safety) {
            return self.run_immediate(s, d, hot);
        }

        self.make_room(cost, safety)?;
        let handle = self.adapter.retain(s)?;
        self.stats.retain_count += 1;
        let slot_idx = self.core.insert_entry(key, handle, cost, safety);
        self.patch_and_invoke_slot(slot_idx, d, d_digest, hot, false)
    }

    /// Deterministically invalidates and releases a retained handle by key.
    pub fn invalidate_key(&mut self, key: RetainedKey) -> Result<bool, RetainedPortError> {
        let Some(slot_idx) = self.core.lookup_slot(key) else {
            return Ok(false);
        };
        self.evict_slot(slot_idx, false)?;
        Ok(true)
    }

    /// Deterministically releases every live handle held by the pool (`live_handles() == 0`).
    ///
    /// Drains all remaining handles even when an adapter `release` returns an error,
    /// returning the first encountered error after full teardown.
    pub fn release_all(&mut self) -> Result<usize, RetainedPortError> {
        let mut released = 0usize;
        let mut first_err: Option<RetainedPortError> = None;
        let pending = std::mem::take(&mut self.pending_release);
        for handle in pending {
            match self.adapter.release(handle) {
                Ok(()) => released += 1,
                Err(err) => {
                    self.pending_release.push(handle);
                    let _ = first_err.get_or_insert(err);
                }
            }
        }
        while let Some(tail) = self.core.lru_tail() {
            match self.evict_slot(tail, false) {
                Ok(()) => released += 1,
                Err(err) => {
                    let _ = first_err.get_or_insert(err);
                }
            }
        }
        self.core.clear_index();
        match first_err {
            Some(err) => Err(err),
            None => Ok(released),
        }
    }

    fn run_immediate(
        &mut self,
        s: &A::StaticPayload,
        d: &A::DynamicPayload,
        hot: &A::HotPayload,
    ) -> Result<WaveDispatchOutcome<A::Output>, RetainedPortError> {
        let output = self.adapter.submit_immediate(s, d, hot)?;
        self.stats.immediate_count += 1;
        Ok(WaveDispatchOutcome {
            output,
            kind: WaveDispatchKind::Immediate,
            handle: None,
        })
    }

    fn make_room(&mut self, cost: u64, safety: PortSafety) -> Result<(), RetainedPortError> {
        while let Some(victim) = self.core.next_eviction_for_admit(cost, safety) {
            self.evict_slot(victim, true)?;
        }
        Ok(())
    }

    fn evict_slot(
        &mut self,
        slot_idx: usize,
        count_eviction: bool,
    ) -> Result<(), RetainedPortError> {
        let handle = self.core.remove_slot(slot_idx);
        if count_eviction {
            self.stats.eviction_count += 1;
        }
        self.stats.release_count += 1;
        if let Err(err) = self.adapter.release(handle) {
            self.pending_release.push(handle);
            return Err(err);
        }
        Ok(())
    }

    fn patch_and_invoke_slot(
        &mut self,
        slot_idx: usize,
        d: &A::DynamicPayload,
        d_digest: [u8; 32],
        hot: &A::HotPayload,
        is_hit: bool,
    ) -> Result<WaveDispatchOutcome<A::Output>, RetainedPortError> {
        let (handle, needs_patch) = self.core.slot_patch_plan(slot_idx, d_digest);
        if is_hit {
            self.stats.cache_hit_count += 1;
        }
        let kind = if needs_patch {
            self.adapter.patch(handle, d)?;
            self.stats.patch_count += 1;
            self.core.mark_patched(slot_idx, d_digest);
            if is_hit {
                WaveDispatchKind::RetainedHitPatched
            } else {
                WaveDispatchKind::RetainedMiss
            }
        } else {
            self.stats.early_cutoff_skips += 1;
            WaveDispatchKind::RetainedHitEarlyCutoff
        };
        let output = self.adapter.invoke(handle, hot)?;
        self.stats.invoke_count += 1;
        Ok(WaveDispatchOutcome {
            output,
            kind,
            handle: Some(handle),
        })
    }
}

impl<A: RetainedPortAdapter> Drop for RetainedHandlePool<A> {
    fn drop(&mut self) {
        let _ = self.release_all();
    }
}
