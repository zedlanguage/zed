//! Per-heap lazy table and slot state backing Perceus-counted resource boxes
//! (`R9-02c/perceus-resources-idemp`, `design/05-09 §1`).

#![forbid(unsafe_code)]

use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError};

use crate::heap::RtError;
use crate::resource::{ErasedManagedHandle, FailureAtom, ResourceTracker};

/// Conservation counters for Perceus resources owned by one [`crate::RtHeap`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RtResourceStats {
    /// Total resources acquired in this heap.
    pub init_count: u64,
    /// Resources currently open (acquired and not yet physically closed).
    pub open_resources: u64,
    /// Physical `close` executions performed (guaranteed `<= init_count`).
    pub physical_close_count: u64,
    /// Duplicate `close` calls suppressed idempotently by the `closed` latch.
    pub idempotent_noop_close_count: u64,
    /// Total `on_error` notifications delivered to live resources.
    pub on_error_count: u64,
}

impl RtResourceStats {
    /// Returns `true` iff every initialized resource has been physically closed
    /// strictly once (`open_resources == 0 && physical_close_count == init_count`).
    #[must_use]
    pub const fn is_conserved(self) -> bool {
        self.open_resources == 0 && self.physical_close_count == self.init_count
    }
}

const IDX_BITS: u32 = 20;
const IDX_MASK: u32 = (1 << IDX_BITS) - 1;
const STALE_SLOT_REASON: &str = "stale or reclaimed resource slot token";
const GEN_MASK: u32 = 0x0FFF;
const RECLAIMED_BIT: u32 = 1 << 31;

#[inline]
const fn pack_slot_token(generation: u32, idx: u32) -> u32 {
    ((generation & GEN_MASK) << IDX_BITS) | (idx & IDX_MASK)
}

#[inline]
const fn unpack_slot_token(token: u32) -> (u32, usize) {
    ((token >> IDX_BITS) & GEN_MASK, (token & IDX_MASK) as usize)
}

pub(crate) type CloseCallback = Box<dyn FnOnce(u64) + Send>;

pub(crate) struct RtResourceSlot {
    kind_tag: u64,
    user_payload: u64,
    on_error_closes: bool,
    has_finalizer: bool,
    has_managed: bool,
    closed: AtomicBool,
    /// Low 12 bits hold generation (`0..=GEN_MASK`); bit 31 (`RECLAIMED_BIT`) marks reclaimed.
    generation: AtomicU32,
    on_error_count: AtomicU64,
    last_error_code: AtomicU32,
    finalizer: Mutex<Option<CloseCallback>>,
    managed: Mutex<Option<ErasedManagedHandle>>,
}

impl fmt::Debug for RtResourceSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RtResourceSlot")
            .field("kind_tag", &self.kind_tag)
            .field("user_payload", &self.user_payload)
            .field("on_error_closes", &self.on_error_closes)
            .field("closed", &self.closed.load(Ordering::Acquire))
            .finish()
    }
}

impl RtResourceSlot {
    pub(crate) fn new(
        kind_tag: u64,
        user_payload: u64,
        on_error_closes: bool,
        finalizer: Option<CloseCallback>,
        managed: Option<ErasedManagedHandle>,
    ) -> Self {
        let has_finalizer = finalizer.is_some();
        let has_managed = managed.is_some();
        Self {
            kind_tag,
            user_payload,
            on_error_closes,
            has_finalizer,
            has_managed,
            closed: AtomicBool::new(false),
            generation: AtomicU32::new(0),
            on_error_count: AtomicU64::new(0),
            last_error_code: AtomicU32::new(0),
            finalizer: Mutex::new(finalizer),
            managed: Mutex::new(managed),
        }
    }

    #[inline]
    pub(crate) fn is_closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }

    pub(crate) fn close_once(&self, table: &RtResourceTable) -> bool {
        if self.closed.swap(true, Ordering::AcqRel) {
            table.noop_close_count.fetch_add(1, Ordering::AcqRel);
            return false;
        }
        if self.has_finalizer
            && let Some(f) = self
                .finalizer
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take()
        {
            f(self.user_payload);
        }
        if self.has_managed
            && let Some(h) = self
                .managed
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take()
        {
            let _ = h.close();
            drop(h);
        }
        table.physical_close_count.fetch_add(1, Ordering::AcqRel);
        table.open_resources.fetch_sub(1, Ordering::AcqRel);
        true
    }

    pub(crate) fn notify_error(&self, err_code: u32, table: &RtResourceTable) -> bool {
        if self.is_closed() {
            return false;
        }
        self.on_error_count.fetch_add(1, Ordering::AcqRel);
        self.last_error_code.store(err_code, Ordering::Release);
        table.on_error_count.fetch_add(1, Ordering::AcqRel);
        if self.has_managed {
            let guard = self.managed.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(h) = guard.as_ref() {
                let _ = h.notify_error(FailureAtom::custom("error", err_code));
            }
        }
        if self.on_error_closes {
            return self.close_once(table);
        }
        false
    }
}

/// Per-heap lazy table backing Perceus-counted resource boxes (`design/05-09 §1`).
#[derive(Debug, Default)]
pub struct RtResourceTable {
    slots: Vec<RtResourceSlot>,
    free_list: Mutex<Vec<u32>>,
    init_count: AtomicU64,
    open_resources: AtomicU64,
    physical_close_count: AtomicU64,
    noop_close_count: AtomicU64,
    on_error_count: AtomicU64,
    pub(crate) tracker: Option<ResourceTracker>,
}

impl RtResourceTable {
    pub(crate) fn push_slot(&mut self, mut slot: RtResourceSlot) -> Result<u32, RtError> {
        let reused = self
            .free_list
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .pop();
        let token = if let Some(idx_u32) = reused {
            let slot_gen = *self.slots[idx_u32 as usize].generation.get_mut() & GEN_MASK;
            *slot.generation.get_mut() = slot_gen;
            self.slots[idx_u32 as usize] = slot;
            pack_slot_token(slot_gen, idx_u32)
        } else {
            let bytes = self.slots.len();
            if bytes > IDX_MASK as usize {
                return Err(RtError::OutOfMemory { bytes });
            }
            let idx_u32 = self.slots.len() as u32;
            self.slots.push(slot);
            pack_slot_token(0, idx_u32)
        };
        *self.init_count.get_mut() += 1;
        *self.open_resources.get_mut() += 1;
        Ok(token)
    }

    /// Returns the high-water slot capacity allocated inside this table.
    #[inline]
    #[must_use]
    pub fn allocated_slots(&self) -> usize {
        self.slots.len()
    }

    /// Snapshots lock-free conservation counters in `O(1)`.
    #[must_use]
    pub fn stats(&self) -> RtResourceStats {
        RtResourceStats {
            init_count: self.init_count.load(Ordering::Acquire),
            open_resources: self.open_resources.load(Ordering::Acquire),
            physical_close_count: self.physical_close_count.load(Ordering::Acquire),
            idempotent_noop_close_count: self.noop_close_count.load(Ordering::Acquire),
            on_error_count: self.on_error_count.load(Ordering::Acquire),
        }
    }

    pub(crate) fn slot(&self, slot_token: u32) -> Result<&RtResourceSlot, RtError> {
        let (tok_gen, idx) = unpack_slot_token(slot_token);
        let slot = self.slots.get(idx).ok_or(RtError::OutOfBounds {
            index: idx,
            len: self.slots.len(),
        })?;
        // Single Acquire load checks both live (!RECLAIMED_BIT) and exact generation match.
        let reason = STALE_SLOT_REASON;
        if slot.generation.load(Ordering::Acquire) != tok_gen {
            return Err(RtError::RefCount { reason });
        }
        Ok(slot)
    }

    pub(crate) fn close_slot_on_drop(&self, slot_token: u32) {
        let (tok_gen, idx) = unpack_slot_token(slot_token);
        let Some(slot) = self.slots.get(idx) else {
            return;
        };
        if slot.generation.load(Ordering::Acquire) != tok_gen {
            return;
        }
        let _ = slot.close_once(self);
        let next_state = RECLAIMED_BIT | ((tok_gen + 1) & GEN_MASK);
        if slot
            .generation
            .compare_exchange(tok_gen, next_state, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            self.free_list
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(idx as u32);
        }
    }
}

impl Drop for RtResourceTable {
    fn drop(&mut self) {
        for slot in &self.slots {
            if (slot.generation.load(Ordering::Acquire) & RECLAIMED_BIT) == 0 {
                let _ = slot.close_once(self);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_generation_rejects_stale_and_oob_tokens_on_lookup_and_drop() -> Result<(), RtError> {
        let mut tbl = RtResourceTable::default();
        let slot = RtResourceSlot::new(1, 42, false, None, None);
        let tok = tbl.push_slot(slot)?;
        assert!(tbl.slot(tok).is_ok());

        // First drop reclaims slot and bumps generation with RECLAIMED_BIT set.
        tbl.close_slot_on_drop(tok);
        assert!(matches!(tbl.slot(tok), Err(RtError::RefCount { .. })));

        // Second drop on stale token and drop on out-of-bounds token are safe no-ops.
        tbl.close_slot_on_drop(tok);
        tbl.close_slot_on_drop(pack_slot_token(0, 999));
        assert!(matches!(
            tbl.slot(pack_slot_token(0, 999)),
            Err(RtError::OutOfBounds { .. })
        ));
        Ok(())
    }
}
