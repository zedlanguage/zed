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

pub(crate) type CloseCallback = Box<dyn FnOnce(u64) + Send>;

pub(crate) struct RtResourceSlot {
    kind_tag: u64,
    user_payload: u64,
    on_error_closes: bool,
    closed: AtomicBool,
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
        Self {
            kind_tag,
            user_payload,
            on_error_closes,
            closed: AtomicBool::new(false),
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
        let cb = self
            .finalizer
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        if let Some(f) = cb {
            f(self.user_payload);
        }
        let handle = self
            .managed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        if let Some(h) = handle {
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
        let guard = self.managed.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(h) = guard.as_ref() {
            let _ = h.notify_error(FailureAtom::custom("error", err_code));
        }
        drop(guard);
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
    init_count: AtomicU64,
    open_resources: AtomicU64,
    physical_close_count: AtomicU64,
    noop_close_count: AtomicU64,
    on_error_count: AtomicU64,
    pub(crate) tracker: Option<ResourceTracker>,
}

impl RtResourceTable {
    pub(crate) fn push_slot(&mut self, slot: RtResourceSlot) -> Result<u32, RtError> {
        let Ok(idx) = u32::try_from(self.slots.len()) else {
            return Err(RtError::OutOfMemory {
                bytes: self.slots.len(),
            });
        };
        self.slots.push(slot);
        self.init_count.fetch_add(1, Ordering::AcqRel);
        self.open_resources.fetch_add(1, Ordering::AcqRel);
        Ok(idx)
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

    pub(crate) fn slot(&self, slot_idx: u32) -> Result<&RtResourceSlot, RtError> {
        self.slots
            .get(slot_idx as usize)
            .ok_or(RtError::OutOfBounds {
                index: slot_idx as usize,
                len: self.slots.len(),
            })
    }

    pub(crate) fn close_slot_on_drop(&self, slot_idx: u32) {
        if let Some(slot) = self.slots.get(slot_idx as usize) {
            let _ = slot.close_once(self);
        }
    }
}

impl Drop for RtResourceTable {
    fn drop(&mut self) {
        for slot in &self.slots {
            let _ = slot.close_once(self);
        }
    }
}
