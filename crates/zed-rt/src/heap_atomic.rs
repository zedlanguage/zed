//! Atomic reference-count promotion and thread-safe shared RC operations.
//!
//! Uses bit 63 (`RC_ATOMIC_BIT`) of [`RcHeader::refcount`] while preserving the
//! exact 24-byte `#[repr(C)]` header layout and the `u64::MAX` immortal sentinel:
//! - Thread-local objects have bit 63 clear and use plain non-atomic `inc`/`dec`.
//! - Once promoted via [`RtHeap::promote_rc_atomic`], bit 63 is set transitively
//!   across the reachable heap subgraph (idempotent in `O(1)` on re-promotion),
//!   Perceus uniqueness (`refcount == 1`) is automatically disabled, and all RC
//!   updates use `Relaxed` atomic `fetch_add` / `AcqRel` atomic `fetch_sub` with
//!   an `Acquire` fence before deallocation.

use std::alloc::dealloc;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicU64, Ordering, fence};

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::object_layout;
use crate::pvec::{PVEC_BITS, PVEC_MASK, pvec_tail_offset};
use crate::word::Word;

/// High bit of [`RcHeader::refcount`] marking a heap object as atomically reference-counted.
pub const RC_ATOMIC_BIT: u64 = 1u64 << 63;

/// Mask extracting the 63-bit live reference count from [`RcHeader::refcount`].
pub const RC_COUNT_MASK: u64 = !RC_ATOMIC_BIT;

/// Returns `true` iff `raw` denotes an atomically reference-counted (non-immortal) object.
#[inline]
#[must_use]
pub const fn rc_is_atomic(raw: u64) -> bool {
    (raw & RC_ATOMIC_BIT) != 0 && raw != u64::MAX
}

/// Extracts the logical reference count from raw [`RcHeader::refcount`] bits,
/// preserving the `u64::MAX` immortal sentinel.
#[inline]
#[must_use]
pub const fn rc_count_of(raw: u64) -> u64 {
    if raw == u64::MAX {
        u64::MAX
    } else {
        raw & RC_COUNT_MASK
    }
}

#[inline]
pub(crate) fn check_rc_live(raw: u64, reason: &'static str) -> Result<(), RtError> {
    if rc_count_of(raw) == 0 {
        return Err(RtError::RefCount { reason });
    }
    Ok(())
}

impl RtHeap {
    #[inline]
    pub(crate) fn header_tag_raw(ptr: NonNull<RcHeader>) -> ObjTag {
        #[expect(
            unsafe_code,
            reason = "reading immutable ObjTag field at offset 8 without aliasing refcount"
        )]
        // SAFETY: `ptr` points to a live `RcHeader`; `tag` is immutable after allocation.
        unsafe {
            (*ptr.as_ptr()).tag
        }
    }

    #[inline]
    pub(crate) fn header_len_raw(ptr: NonNull<RcHeader>) -> u32 {
        #[expect(
            unsafe_code,
            reason = "reading immutable len field at offset 12 without aliasing refcount"
        )]
        // SAFETY: `ptr` points to a live `RcHeader`; `len` is immutable once shared.
        unsafe {
            (*ptr.as_ptr()).len
        }
    }

    #[inline]
    pub(crate) fn header_cap_raw(ptr: NonNull<RcHeader>) -> u32 {
        #[expect(
            unsafe_code,
            reason = "reading immutable cap field at offset 16 without aliasing refcount"
        )]
        // SAFETY: `ptr` points to a live `RcHeader`; `cap` is immutable after allocation.
        unsafe {
            (*ptr.as_ptr()).cap
        }
    }

    #[inline]
    pub(crate) fn rc_load_raw(ptr: NonNull<RcHeader>) -> u64 {
        #[expect(
            unsafe_code,
            reason = "atomic Relaxed load of aligned 8-byte RcHeader::refcount field"
        )]
        // SAFETY: `ptr` is 8-byte aligned and points to a live `RcHeader` whose first field is `u64`.
        unsafe {
            AtomicU64::from_ptr(&raw mut (*ptr.as_ptr()).refcount).load(Ordering::Relaxed)
        }
    }

    /// Returns `true` iff `word` is a live heap object currently in atomic-RC mode.
    pub(crate) fn is_atomic_rc_inner(&self, word: Word) -> Result<bool, RtError> {
        if word.is_scalar() {
            return Ok(false);
        }
        let ptr = Self::ptr_of(word)?;
        let raw = Self::rc_load_raw(ptr);
        check_rc_live(raw, "header accessed after refcount reached zero")?;
        Ok(rc_is_atomic(raw))
    }

    /// Transitively marks `word` and all reachable heap descendants with
    /// [`RC_ATOMIC_BIT`] so subsequent RC ops can safely execute across worker
    /// threads. Re-promoting an already-promoted object returns in `O(1)` with
    /// zero allocations.
    pub(crate) fn promote_rc_atomic_inner(&mut self, word: Word) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let root = Self::ptr_of(word)?;
        let root_raw = Self::rc_load_raw(root);
        if root_raw == u64::MAX || rc_is_atomic(root_raw) {
            return Ok(());
        }
        check_rc_live(root_raw, "promoted object with zero refcount")?;
        let mut work = Vec::with_capacity(16);
        work.push(root);
        while let Some(ptr) = work.pop() {
            let raw = Self::rc_load_raw(ptr);
            if raw == u64::MAX || rc_is_atomic(raw) {
                continue;
            }
            check_rc_live(raw, "promoted object with zero refcount")?;
            #[expect(
                unsafe_code,
                reason = "setting RC_ATOMIC_BIT on live RcHeader::refcount via AtomicU64 Release store"
            )]
            // SAFETY: `ptr` is a live 8-byte-aligned `RcHeader` owned exclusively under `&mut self`.
            unsafe {
                AtomicU64::from_ptr(&raw mut (*ptr.as_ptr()).refcount)
                    .fetch_or(RC_ATOMIC_BIT, Ordering::Release);
            }
            let tag = Self::header_tag_raw(ptr);
            self.push_children_into(ptr, tag, &mut work);
        }
        Ok(())
    }

    /// Atomically increments the refcount of a validated live heap header pointer.
    pub(crate) fn inc_rc_atomic_ptr(&self, ptr: NonNull<RcHeader>) -> Result<(), RtError> {
        let cur = Self::rc_load_raw(ptr);
        let count = rc_count_of(cur);
        check_rc_live(count, "incremented object with zero refcount")?;
        if cur == u64::MAX || count >= RC_COUNT_MASK - 1 {
            return Err(RtError::RefCount {
                reason: "atomic reference count overflowed limit",
            });
        }
        #[expect(
            unsafe_code,
            reason = "lock-free Relaxed atomic increment on live RcHeader::refcount"
        )]
        // SAFETY: Caller holds a live reference so `ptr` remains live for this `fetch_add`.
        unsafe {
            AtomicU64::from_ptr(&raw mut (*ptr.as_ptr()).refcount).fetch_add(1, Ordering::Relaxed);
        }
        Ok(())
    }

    /// Atomically increments the refcount of `word` (no-op for scalars).
    pub(crate) fn inc_rc_atomic_inner(&self, word: Word) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let ptr = Self::ptr_of(word)?;
        self.inc_rc_atomic_ptr(ptr)
    }

    /// Atomically decrements the refcount of `root`, iteratively reclaiming any
    /// subtrees whose reference count reaches zero with an `Acquire` fence.
    ///
    /// Takes zero heap allocations on the common fast path (`prev_count > 1`).
    pub(crate) fn dec_rc_atomic_ptr(&self, root: NonNull<RcHeader>) -> Result<(), RtError> {
        let mut work: Vec<NonNull<RcHeader>> = Vec::new();
        let mut cur = Some(root);
        while let Some(ptr) = cur {
            let raw = Self::rc_load_raw(ptr);
            if raw != u64::MAX {
                check_rc_live(raw, "double free detected (refcount already zero)")?;
                #[expect(
                    unsafe_code,
                    reason = "AcqRel atomic decrement on live RcHeader::refcount"
                )]
                // SAFETY: Caller transferred one live reference to `ptr`.
                let prev = unsafe {
                    AtomicU64::from_ptr(&raw mut (*ptr.as_ptr()).refcount)
                        .fetch_sub(1, Ordering::AcqRel)
                };
                if rc_count_of(prev) == 1 {
                    fence(Ordering::Acquire);
                    let tag = Self::header_tag_raw(ptr);
                    let cap = Self::header_cap_raw(ptr);
                    let layout = object_layout(tag, cap)?;
                    #[expect(
                        unsafe_code,
                        reason = "clearing refcount to zero after exclusive atomic Acquire fence"
                    )]
                    // SAFETY: `prev` count was 1 and `Acquire` fence synchronized all prior readers.
                    unsafe {
                        AtomicU64::from_ptr(&raw mut (*ptr.as_ptr()).refcount)
                            .store(0, Ordering::Relaxed);
                    }
                    self.push_children_into(ptr, tag, &mut work);
                    #[expect(
                        unsafe_code,
                        reason = "deallocating atomically refcounted block whose refcount hit zero"
                    )]
                    // SAFETY: `ptr` was allocated with `layout` and now has zero remaining references.
                    unsafe {
                        dealloc(ptr.as_ptr().cast::<u8>(), layout);
                    }
                    self.record_atomic_free(layout.size() as u64);
                }
            }
            cur = work.pop();
        }
        Ok(())
    }

    /// Atomically decrements the refcount of `word` (no-op for scalars).
    pub(crate) fn dec_rc_atomic_inner(&self, word: Word) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let ptr = Self::ptr_of(word)?;
        self.dec_rc_atomic_ptr(ptr)
    }

    /// Creates a thread-safe shared view over `self` for concurrent worker reads
    /// and atomic RC retain/release of already-promoted immutable collections.
    #[must_use]
    pub const fn shared_view(&self) -> SharedHeapView<'_> {
        SharedHeapView(self)
    }
}

/// Thread-safe read-only & atomic-RC view over an [`RtHeap`] for worker threads.
///
/// Only exposes immutable payload reads (never forming `&RcHeader` over the
/// concurrently mutated `refcount` word) and atomic RC retain/release.
#[derive(Clone, Copy, Debug)]
pub struct SharedHeapView<'a>(&'a RtHeap);

#[expect(
    unsafe_code,
    reason = "SharedHeapView only accesses immutable payloads after promotion and atomic RC fields"
)]
// SAFETY: All operations on `SharedHeapView` either perform atomic operations on
// `RcHeader::refcount` / `RtHeap::atomic_freed_*` or read immutable fields/payloads
// published before promotion.
unsafe impl Sync for SharedHeapView<'_> {}

#[expect(
    unsafe_code,
    reason = "SharedHeapView borrows an RtHeap strictly for atomic RC and immutable payload reads"
)]
// SAFETY: Identical to `Sync` — sending a shared view across worker threads only
// performs atomic RC ops and immutable reads.
unsafe impl Send for SharedHeapView<'_> {}

#[expect(
    unsafe_code,
    reason = "public unsafe-contract shared raw-Word operations matching RtHeap's Word contract"
)]
impl SharedHeapView<'_> {
    /// Atomically increments the refcount of a promoted `Word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live promoted object in this heap.
    pub unsafe fn inc_rc_atomic(&self, word: Word) -> Result<(), RtError> {
        self.0.inc_rc_atomic_inner(word)
    }

    /// Atomically decrements the refcount of a promoted `Word`, freeing when zero.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live promoted object in this heap
    /// with one owned reference transferred to this call.
    pub unsafe fn dec_rc_atomic(&self, word: Word) -> Result<(), RtError> {
        self.0.dec_rc_atomic_inner(word)
    }

    /// Returns `true` iff `word` is a live heap object with [`RC_ATOMIC_BIT`] set.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object in this heap.
    pub unsafe fn is_atomic_rc(&self, word: Word) -> Result<bool, RtError> {
        self.0.is_atomic_rc_inner(word)
    }

    /// Atomically reads the current logical reference count of `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object in this heap.
    pub unsafe fn refcount(&self, word: Word) -> Result<u64, RtError> {
        if word.is_scalar() {
            return Ok(0);
        }
        let ptr = RtHeap::ptr_of(word)?;
        let raw = RtHeap::rc_load_raw(ptr);
        check_rc_live(raw, "header accessed after refcount reached zero")?;
        Ok(rc_count_of(raw))
    }

    /// Returns the element count of a promoted `PVec`.
    ///
    /// # Safety
    /// `vec` must be a live promoted `ObjTag::PVecRoot` in this heap.
    pub unsafe fn pvec_len(&self, vec: Word) -> Result<u64, RtError> {
        let ptr = self.expect_live_tag(vec, ObjTag::PVecRoot)?;
        Ok(self.0.pvec_root_ref(ptr).len)
    }

    /// Reads element `idx` of a promoted `PVec` concurrently without taking `&mut RtHeap`.
    ///
    /// # Safety
    /// `vec` must be a live promoted `ObjTag::PVecRoot` in this heap.
    pub unsafe fn pvec_get(&self, vec: Word, idx: u64) -> Result<Word, RtError> {
        let ptr = self.expect_live_tag(vec, ObjTag::PVecRoot)?;
        let body = *self.0.pvec_root_ref(ptr);
        if idx >= body.len {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(idx).unwrap_or(usize::MAX),
                len: usize::try_from(body.len).unwrap_or(usize::MAX),
            });
        }
        let tail_off = pvec_tail_offset(body.len);
        if idx >= tail_off {
            let tptr = RtHeap::ptr_of(body.tail)?;
            let len = RtHeap::header_len_raw(tptr) as usize;
            return Ok(self.0.words_slice_raw(tptr, len)[(idx - tail_off) as usize]);
        }
        let mut node = body.root;
        let mut level = body.shift;
        loop {
            let nptr = RtHeap::ptr_of(node)?;
            let nlen = RtHeap::header_len_raw(nptr) as usize;
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            let item = self.0.words_slice_raw(nptr, nlen)[slot];
            if level == 0 {
                return Ok(item);
            }
            node = item;
            level -= PVEC_BITS;
        }
    }

    /// Returns the entry count of a promoted `PMap`.
    ///
    /// # Safety
    /// `map` must be a live promoted `ObjTag::PMap` in this heap.
    pub unsafe fn pmap_len(&self, map: Word) -> Result<u64, RtError> {
        let ptr = self.expect_live_tag(map, ObjTag::PMap)?;
        let root = self.0.words_slice_raw(ptr, 1)[0];
        if root.is_unit() {
            return Ok(0);
        }
        let rptr = RtHeap::ptr_of(root)?;
        Ok(self.0.pmap_node_ref(rptr).size)
    }

    /// Looks up integer key `key` in a promoted `PMap` concurrently in `O(log n)`.
    ///
    /// # Safety
    /// `map` must be a live promoted `ObjTag::PMap` with integer keys in this heap.
    pub unsafe fn pmap_get_int(&self, map: Word, key: i64) -> Result<Option<Word>, RtError> {
        let ptr = self.expect_live_tag(map, ObjTag::PMap)?;
        let mut cur = self.0.words_slice_raw(ptr, 1)[0];
        while !cur.is_unit() {
            let nptr = RtHeap::ptr_of(cur)?;
            let body = *self.0.pmap_node_ref(nptr);
            let Some(nk) = body.key.as_int() else {
                return Err(RtError::NotHeapPtr { tag: body.key.tag });
            };
            match key.cmp(&nk) {
                std::cmp::Ordering::Equal => return Ok(Some(body.val)),
                std::cmp::Ordering::Less => cur = body.left,
                std::cmp::Ordering::Greater => cur = body.right,
            }
        }
        Ok(None)
    }

    /// Returns the element count of a promoted `PamSeq`.
    ///
    /// # Safety
    /// `seq` must be a live promoted `ObjTag::PamSeq` in this heap.
    pub unsafe fn pam_seq_len(&self, seq: Word) -> Result<u64, RtError> {
        let ptr = self.expect_live_tag(seq, ObjTag::PamSeq)?;
        let root = self.0.words_slice_raw(ptr, 1)[0];
        if root.is_unit() {
            return Ok(0);
        }
        let rptr = RtHeap::ptr_of(root)?;
        Ok(self.0.pam_seq_node_ref(rptr).size)
    }

    /// Reads element `idx` of a promoted `PamSeq` concurrently in `O(log n)`.
    ///
    /// # Safety
    /// `seq` must be a live promoted `ObjTag::PamSeq` in this heap.
    pub unsafe fn pam_seq_get(&self, seq: Word, mut idx: u64) -> Result<Word, RtError> {
        let ptr = self.expect_live_tag(seq, ObjTag::PamSeq)?;
        let mut cur = self.0.words_slice_raw(ptr, 1)[0];
        while !cur.is_unit() {
            let nptr = RtHeap::ptr_of(cur)?;
            let body = *self.0.pam_seq_node_ref(nptr);
            let left_len = if body.left.is_unit() {
                0
            } else {
                self.0.pam_seq_node_ref(RtHeap::ptr_of(body.left)?).size
            };
            if idx < left_len {
                cur = body.left;
            } else if idx == left_len {
                return Ok(body.val);
            } else {
                idx -= left_len + 1;
                cur = body.right;
            }
        }
        Err(RtError::OutOfBounds {
            index: usize::try_from(idx).unwrap_or(usize::MAX),
            len: 0,
        })
    }

    fn expect_live_tag(&self, word: Word, expected: ObjTag) -> Result<NonNull<RcHeader>, RtError> {
        let ptr = RtHeap::ptr_of(word)?;
        let raw = RtHeap::rc_load_raw(ptr);
        check_rc_live(raw, "header accessed after refcount reached zero")?;
        let actual = RtHeap::header_tag_raw(ptr);
        if actual != expected {
            return Err(RtError::TagMismatch { expected, actual });
        }
        Ok(ptr)
    }
}
