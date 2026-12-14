//! C-ABI and `RtHeap` `IntrusiveDropQueue` lifecycle runtime for universal
//! Perceus-managed resources (`R9-02c/perceus-resources-idemp`, `design/05-09 §1`).
//!
//! Every acquired resource allocates a regular Perceus RC `ObjTag::AtomPayload`
//! heap box tagged with [`INTERNAL_RESOURCE_TAG`] and [`RESOURCE_HEADER_FLAG`]
//! whose single payload slot holds the parent dependency `Word` (or `Word::unit()`).
//! When `rc == 0`, [`crate::iter_drop::IntrusiveDropQueue`] deterministically
//! executes `close_once` strictly before releasing the parent dependency in `O(1)`
//! stack space with zero heap allocation during teardown.

use std::ptr::NonNull;
use std::sync::atomic::AtomicU64;

use crate::abi::{ctx_mut, ctx_ref, error_atom};
use crate::abi_resource_table::{CloseCallback, RtResourceSlot};
use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::resource::{ErasedManagedHandle, ManagedResource, ResourceTracker};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub use crate::abi_resource_table::{RtResourceStats, RtResourceTable};

/// Reserved internal [`ObjTag::AtomPayload`] atom ID identifying a Perceus
/// resource handle box (excluded from user failure-atom predicates).
pub const INTERNAL_RESOURCE_TAG: u32 = u32::MAX - 5;

/// [`RcHeader::flags`] bit marking an [`ObjTag::AtomPayload`] as a Perceus
/// resource box managed by [`RtResourceTable`].
pub const RESOURCE_HEADER_FLAG: u16 = 1;

#[inline]
fn header_reserved_raw(ptr: NonNull<RcHeader>) -> u32 {
    #[expect(
        unsafe_code,
        reason = "reading immutable reserved slot index from RcHeader via raw pointer"
    )]
    // SAFETY: `ptr` points to a live/dead non-deallocated `RcHeader`; `reserved` is immutable.
    unsafe {
        std::ptr::addr_of!((*ptr.as_ptr()).reserved).read()
    }
}

impl RtHeap {
    fn ensure_resource_table(&mut self) -> &mut RtResourceTable {
        self.resources
            .get_or_insert_with(|| Box::new(RtResourceTable::default()))
    }

    /// Attaches an optional [`ResourceTracker`] to this heap's resource table.
    pub fn attach_resource_tracker(&mut self, tracker: ResourceTracker) {
        self.ensure_resource_table().tracker = Some(tracker);
    }

    /// Returns conservation statistics for all Perceus resources in this heap (`O(1)`).
    #[must_use]
    pub fn resource_stats(&self) -> RtResourceStats {
        self.resources
            .as_deref()
            .map_or_else(RtResourceStats::default, RtResourceTable::stats)
    }

    /// Returns the number of physical resource table slots currently allocated on this heap.
    #[must_use]
    pub fn allocated_resource_slots(&self) -> usize {
        self.resources
            .as_deref()
            .map_or(0, RtResourceTable::allocated_slots)
    }

    /// Allocates a Perceus-counted resource `Word` with optional parent dependency.
    pub(crate) fn alloc_perceus_resource_inner(
        &mut self,
        kind_tag: u64,
        user_payload: u64,
        parent_dep: Word,
        on_error_closes: bool,
        finalizer: Option<CloseCallback>,
        managed: Option<ErasedManagedHandle>,
    ) -> Result<Word, RtError> {
        if !parent_dep.is_scalar() {
            self.header_inner(parent_dep)?;
        }
        let slot = RtResourceSlot::new(kind_tag, user_payload, on_error_closes, finalizer, managed);
        let slot_idx = self.ensure_resource_table().push_slot(slot)?;
        let ptr = match self.alloc_raw(RcHeader {
            refcount: AtomicU64::new(1),
            tag: ObjTag::AtomPayload,
            aux: 0,
            flags: RESOURCE_HEADER_FLAG,
            len: INTERNAL_RESOURCE_TAG,
            cap: 1,
            reserved: slot_idx,
        }) {
            Ok(p) => p,
            Err(err) => {
                if let Some(tbl) = self.resources.as_deref() {
                    tbl.close_slot_on_drop(slot_idx);
                }
                return Err(err);
            }
        };
        self.retain_live(parent_dep);
        Self::write_words_at(ptr, &[parent_dep]);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Wraps a [`ManagedResource<R>`] inside a Perceus-counted heap [`OwnedWord`].
    pub fn alloc_managed_resource_owned<R: Send + Sync + 'static>(
        &mut self,
        kind_tag: u64,
        managed: &ManagedResource<R>,
        parent_dep: Option<&OwnedWord>,
    ) -> Result<OwnedWord, RtError> {
        let parent = match parent_dep {
            Some(p) => self.check_owned(p)?,
            None => Word::unit(),
        };
        let raw = self.alloc_perceus_resource_inner(
            kind_tag,
            managed.id().0,
            parent,
            managed.meta().on_error_closes,
            None,
            Some(managed.erase()),
        )?;
        #[expect(
            unsafe_code,
            reason = "adopting freshly allocated Perceus resource Word into OwnedWord"
        )]
        // SAFETY: `raw` was just allocated on `self` with refcount 1.
        unsafe {
            OwnedWord::from_raw_word(self, raw)
        }
    }

    /// Invokes explicit idempotent `close_once` on a live [`OwnedWord`] resource.
    pub fn resource_close_owned(&self, res: &OwnedWord) -> Result<bool, RtError> {
        self.resource_close_inner(self.check_owned(res)?)
    }

    /// Delivers `on_error(err_code)` to a live [`OwnedWord`] resource.
    pub fn resource_on_error_owned(&self, res: &OwnedWord, err_code: u32) -> Result<bool, RtError> {
        self.resource_on_error_inner(self.check_owned(res)?, err_code)
    }

    /// Returns `true` in `O(1)` iff `res` is closed, released, or foreign to this heap.
    #[must_use]
    pub fn resource_is_closed_owned(&self, res: &OwnedWord) -> bool {
        self.check_owned(res)
            .map_or(true, |w| self.resource_is_closed_inner(w))
    }

    fn resource_slot_ref(
        &self,
        word: Word,
    ) -> Result<(&RtResourceTable, &RtResourceSlot), RtError> {
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::AtomPayload
            || hdr.len != INTERNAL_RESOURCE_TAG
            || hdr.flags != RESOURCE_HEADER_FLAG
        {
            return Err(RtError::TagMismatch {
                expected: ObjTag::AtomPayload,
                actual: hdr.tag,
            });
        }
        let slot_idx = hdr.reserved;
        let tbl = self.resources.as_deref().ok_or(RtError::OutOfBounds {
            index: slot_idx as usize,
            len: 0,
        })?;
        Ok((tbl, tbl.slot(slot_idx)?))
    }

    /// Invokes explicit idempotent `close_once` on a live Perceus resource `Word`.
    pub(crate) fn resource_close_inner(&self, word: Word) -> Result<bool, RtError> {
        let (tbl, slot) = self.resource_slot_ref(word)?;
        Ok(slot.close_once(tbl))
    }

    /// Delivers `on_error(err_code)` to a live Perceus resource `Word`.
    pub(crate) fn resource_on_error_inner(
        &self,
        word: Word,
        err_code: u32,
    ) -> Result<bool, RtError> {
        let (tbl, slot) = self.resource_slot_ref(word)?;
        Ok(slot.notify_error(err_code, tbl))
    }

    /// Returns `true` in `O(1)` iff `word` is closed or released.
    #[must_use]
    pub(crate) fn resource_is_closed_inner(&self, word: Word) -> bool {
        match self.resource_slot_ref(word) {
            Ok((_, slot)) => slot.is_closed(),
            Err(_) => true,
        }
    }

    /// Called by [`crate::iter_drop`] when a dead (`rc == 0`) `AtomPayload` node
    /// is popped from `IntrusiveDropQueue`.
    #[inline]
    pub(crate) fn finalize_dead_resource_ptr(&self, ptr: NonNull<RcHeader>) {
        if Self::header_flags_raw(ptr) != RESOURCE_HEADER_FLAG {
            return;
        }
        if let Some(tbl) = self.resources.as_deref() {
            tbl.close_slot_on_drop(header_reserved_raw(ptr));
        }
    }
}

impl RtContext {
    /// Returns Perceus resource conservation counters for this execution context.
    #[must_use]
    pub fn resource_stats(&self) -> RtResourceStats {
        self.heap.resource_stats()
    }

    /// Acquires a Perceus-counted resource [`OwnedWord`] with an explicit close callback.
    pub fn acquire_resource_with_finalizer<F>(
        &mut self,
        kind_tag: u64,
        user_payload: u64,
        parent_dep: Option<&OwnedWord>,
        on_error_closes: bool,
        finalizer: F,
    ) -> Result<OwnedWord, RtError>
    where
        F: FnOnce(u64) + Send + 'static,
    {
        let parent = match parent_dep {
            Some(p) => self.heap.check_owned(p)?,
            None => Word::unit(),
        };
        let raw = self.heap.alloc_perceus_resource_inner(
            kind_tag,
            user_payload,
            parent,
            on_error_closes,
            Some(Box::new(finalizer)),
            None,
        )?;
        #[expect(
            unsafe_code,
            reason = "adopting freshly allocated Perceus resource Word into OwnedWord"
        )]
        // SAFETY: `raw` was just allocated on `self.heap` with refcount 1.
        unsafe {
            OwnedWord::from_raw_word(&self.heap, raw)
        }
    }
}

/// Acquires a Perceus-counted resource `Word` (`rc == 1`, retaining `parent`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer;
/// `(parent_tag, parent_payload)` must form a scalar or live heap word in `ctx`.
#[expect(unsafe_code, reason = "C-ABI Perceus resource acquisition entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_resource_acquire(
    ctx: *mut RtContext,
    kind_tag: u64,
    user_payload: u64,
    parent_tag: u64,
    parent_payload: u64,
    on_error_closes: u8,
) -> Word {
    // SAFETY: Caller provides exclusively borrowed RtContext or null and valid parent Word.
    let (Some(c), parent) = (unsafe { ctx_mut(ctx) }, unsafe {
        Word::from_raw_parts(parent_tag, parent_payload)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_perceus_resource_inner(
        kind_tag,
        user_payload,
        parent,
        on_error_closes != 0,
        None,
        None,
    ) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Explicitly invokes idempotent `close_once` on `res` (`idempotentWrite == true`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer;
/// `(res_tag, res_payload)` must form a live word in `ctx`.
#[expect(unsafe_code, reason = "C-ABI Perceus resource close entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_resource_close(
    ctx: *mut RtContext,
    res_tag: u64,
    res_payload: u64,
) -> Word {
    // SAFETY: Caller provides exclusively borrowed RtContext or null and valid Word.
    let (Some(c), res) = (unsafe { ctx_mut(ctx) }, unsafe {
        Word::from_raw_parts(res_tag, res_payload)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.resource_close_inner(res) {
        Ok(closed_now) => Word::bool(closed_now),
        Err(ref err) => error_atom(err),
    }
}

/// Delivers failure-atom `on_error` notification to `res`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer;
/// `(res_tag, res_payload)` must form a live word in `ctx`.
#[expect(unsafe_code, reason = "C-ABI Perceus resource on_error entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_resource_on_error(
    ctx: *mut RtContext,
    res_tag: u64,
    res_payload: u64,
    err_code: u32,
) -> Word {
    // SAFETY: Caller provides exclusively borrowed RtContext or null and valid Word.
    let (Some(c), res) = (unsafe { ctx_mut(ctx) }, unsafe {
        Word::from_raw_parts(res_tag, res_payload)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.resource_on_error_inner(res, err_code) {
        Ok(closed_now) => Word::bool(closed_now),
        Err(ref err) => error_atom(err),
    }
}

/// Returns `1` iff `res` is closed (or null/invalid), `0` if still open (`O(1)`).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer; `(res_tag, res_payload)`
/// must form a scalar or live word in `ctx`.
#[expect(unsafe_code, reason = "C-ABI Perceus resource is_closed query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_resource_is_closed(
    ctx: *const RtContext,
    res_tag: u64,
    res_payload: u64,
) -> u8 {
    // SAFETY: Caller provides valid live RtContext pointer or null and valid Word.
    let (Some(c), res) = (unsafe { ctx_ref(ctx) }, unsafe {
        Word::from_raw_parts(res_tag, res_payload)
    }) else {
        return 1;
    };
    u8::from(c.heap.resource_is_closed_inner(res))
}

/// Returns one conservation counter from `ctx` (`0` = `init_count`, `1` = `open_resources`,
/// `2` = `physical_close_count`, `3` = `idempotent_noop_close_count`, `4` = `on_error_count`).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(
    unsafe_code,
    reason = "C-ABI Perceus resource conservation stats query"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_resource_stats(ctx: *const RtContext, which: u32) -> u64 {
    // SAFETY: Caller supplies a valid live RtContext pointer or null.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return 0;
    };
    let s = c.heap.resource_stats();
    match which {
        0 => s.init_count,
        1 => s.open_resources,
        2 => s.physical_close_count,
        3 => s.idempotent_noop_close_count,
        4 => s.on_error_count,
        _ => 0,
    }
}
