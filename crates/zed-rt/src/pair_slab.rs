//! Compact 24-byte pointer-niche pair nodes (`#atom | (Self, Self)`) and fixed-size
//! 56-byte 2-tuple slab freelist pools for [`RtHeap`] (`Wave O3-A` / `P0-5` / `Wave O21`).
//!
//! # Layout & Invariants
//! - [`NichedPairNode`] is exact `#[repr(C)]` 24 bytes (`refcount: AtomicU64`, `left: u64`,
//!   `right: u64`), 8-byte aligned. Child value `0` (or any low-bit tagged sentinel
//!   `(raw & 7) != 0`) denotes a bare atom sentinel (e.g. `#leaf`) and skips all RC traffic.
//! - Fresh `NichedPairNode` chunks use an `O(1)` sequential bump cursor (`niched_bump_cur..end`)
//!   avoiding `O(N)` eager freelist linking, while freed slots recycle LIFO through
//!   `niched_free_head` for L1-resident reuse.
//! - 2-element [`ObjTag::Tuple`] objects allocated via [`RtHeap::alloc_tuple_pair_owned`]
//!   carry [`TUPLE2_SLAB_FLAG`] in `RcHeader::flags` and recycle in `O(1)` onto the slab
//!   freelist (including lock-free atomic worker returns via `atomic_tuple2_free`).
//! - Dropping `PairSlab` deterministically frees every chunk (`live_objects() == 0` on
//!   full teardown, zero OS memory leaks).

use std::alloc::{Layout, alloc, dealloc};
use std::ptr::{NonNull, null_mut};
use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::{HEADER_ALIGN, HEADER_SIZE};
use crate::iter_drop_raw::dealloc_dead_node;
use crate::word::Word;

/// Exact byte size of a [`NichedPairNode`] (`8 B` RC header + `2 * 8 B` niched children).
pub const NICHED_PAIR_NODE_BYTES: usize = std::mem::size_of::<NichedPairNode>();

/// Exact byte size of a slab-backed 2-element [`ObjTag::Tuple`] (`24 B` header + `32 B` payload).
pub const TUPLE2_SLOT_BYTES: usize = HEADER_SIZE + 2 * std::mem::size_of::<Word>();

/// Flag stored in [`RcHeader::flags`] marking a 2-element [`ObjTag::Tuple`] owned by `PairSlab`.
pub const TUPLE2_SLAB_FLAG: u16 = 0x8000;

/// Number of 24-byte [`NichedPairNode`] slots allocated per slab chunk (`8192 * 24 = 192 KiB`).
pub const NICHED_CHUNK_CAP: usize = 8192;
const TUPLE2_CHUNK_CAP: usize = 2048;

/// Compact 24-byte Perceus-managed node for `NichedPtr` binary pairs (`#atom | (Self, Self)`).
#[repr(C)]
#[derive(Debug)]
pub struct NichedPairNode {
    /// Reference count (`>= 1` while live; repurposed as intrusive `next` pointer when free/dead).
    pub refcount: AtomicU64,
    /// Left child niched pointer (`0` / low-bit sentinel = bare atom, aligned non-null = node).
    pub left: u64,
    /// Right child niched pointer (`0` / low-bit sentinel = bare atom, aligned non-null = node).
    pub right: u64,
}

const _: () = {
    assert!(NICHED_PAIR_NODE_BYTES == 24);
    assert!(std::mem::align_of::<NichedPairNode>() == 8);
    assert!(std::mem::offset_of!(NichedPairNode, refcount) == 0);
    assert!(std::mem::offset_of!(NichedPairNode, left) == 8);
    assert!(std::mem::offset_of!(NichedPairNode, right) == 16);
    assert!(TUPLE2_SLOT_BYTES == 56);
    assert!(
        std::mem::size_of::<[NichedPairNode; NICHED_CHUNK_CAP]>()
            == NICHED_CHUNK_CAP * NICHED_PAIR_NODE_BYTES
    );
    assert!(std::mem::align_of::<[NichedPairNode; NICHED_CHUNK_CAP]>() == HEADER_ALIGN);
    assert!(
        std::mem::size_of::<[[u64; 7]; TUPLE2_CHUNK_CAP]>() == TUPLE2_CHUNK_CAP * TUPLE2_SLOT_BYTES
    );
    assert!(std::mem::align_of::<[[u64; 7]; TUPLE2_CHUNK_CAP]>() == HEADER_ALIGN);
};

/// Returns `true` iff `raw` is a `NichedPtr` sentinel (`0` or non-8-byte-aligned) that skips RC.
#[inline(always)]
#[must_use]
pub const fn niched_raw_is_sentinel(raw: u64) -> bool {
    raw == 0 || (raw & 0b111) != 0
}

#[inline(always)]
pub(crate) fn niched_ptr_of(raw: u64) -> Option<NonNull<NichedPairNode>> {
    if niched_raw_is_sentinel(raw) {
        return None;
    }
    let addr = usize::try_from(raw).ok()?;
    NonNull::new(std::ptr::with_exposed_provenance_mut::<NichedPairNode>(
        addr,
    ))
}

#[inline(always)]
pub(crate) fn niched_raw_from_ptr(ptr: NonNull<NichedPairNode>) -> u64 {
    ptr.as_ptr().expose_provenance() as u64
}

/// Slab-backed `O(1)` bump + LIFO freelist pool for 24-byte [`NichedPairNode`]s and 56-byte 2-tuples.
#[derive(Debug)]
pub(crate) struct PairSlab {
    niched_chunks: Vec<NonNull<u8>>,
    pub(crate) niched_free_head: Option<NonNull<NichedPairNode>>,
    niched_bump_cur: *mut NichedPairNode,
    niched_bump_end: *mut NichedPairNode,
    tuple2_chunks: Vec<NonNull<u8>>,
    tuple2_free_head: Option<NonNull<RcHeader>>,
    tuple2_bump_cur: *mut u8,
    tuple2_bump_end: *mut u8,
    atomic_tuple2_free: AtomicPtr<RcHeader>,
}

impl PairSlab {
    pub(crate) fn new() -> Self {
        Self {
            niched_chunks: Vec::new(),
            niched_free_head: None,
            niched_bump_cur: null_mut(),
            niched_bump_end: null_mut(),
            tuple2_chunks: Vec::new(),
            tuple2_free_head: None,
            tuple2_bump_cur: null_mut(),
            tuple2_bump_end: null_mut(),
            atomic_tuple2_free: AtomicPtr::new(null_mut()),
        }
    }

    const fn niched_chunk_layout() -> Layout {
        Layout::new::<[NichedPairNode; NICHED_CHUNK_CAP]>()
    }

    const fn tuple2_chunk_layout() -> Layout {
        Layout::new::<[[u64; 7]; TUPLE2_CHUNK_CAP]>()
    }

    #[cold]
    #[inline(never)]
    fn grow_niched_chunk_and_pop(&mut self) -> Result<NonNull<NichedPairNode>, RtError> {
        let layout = Self::niched_chunk_layout();
        #[expect(
            unsafe_code,
            reason = "allocating fixed-size 24-byte NichedPairNode slab chunk"
        )]
        // SAFETY: `layout` has non-zero size `8192 * 24` and power-of-two alignment `8`.
        let raw = unsafe { alloc(layout) };
        let Some(base) = NonNull::new(raw) else {
            return Err(RtError::OutOfMemory {
                bytes: layout.size(),
            });
        };
        self.niched_chunks.push(base);
        let first = base.as_ptr().cast::<NichedPairNode>();
        #[expect(
            unsafe_code,
            reason = "initializing sequential bump cursor across fresh NichedPairNode chunk"
        )]
        // SAFETY: `first` points to `NICHED_CHUNK_CAP >= 1` contiguous `NichedPairNode` slots.
        unsafe {
            self.niched_bump_cur = first.add(1);
            self.niched_bump_end = first.add(NICHED_CHUNK_CAP);
            Ok(NonNull::new_unchecked(first))
        }
    }

    #[inline(always)]
    pub(crate) fn pop_niched(&mut self) -> Result<NonNull<NichedPairNode>, RtError> {
        if let Some(slot) = pop_niched_free(&mut self.niched_free_head) {
            return Ok(slot);
        }
        let cur = self.niched_bump_cur;
        if cur < self.niched_bump_end {
            #[expect(
                unsafe_code,
                reason = "bumping sequential NichedPairNode slab cursor within allocated chunk"
            )]
            // SAFETY: `cur < niched_bump_end` ensures `cur` is valid and non-null in the chunk.
            unsafe {
                self.niched_bump_cur = cur.add(1);
                return Ok(NonNull::new_unchecked(cur));
            }
        }
        self.grow_niched_chunk_and_pop()
    }

    #[inline(always)]
    pub(crate) fn push_niched(&mut self, slot: NonNull<NichedPairNode>) {
        push_niched_free(&mut self.niched_free_head, slot);
    }

    #[cold]
    #[inline(never)]
    fn grow_tuple2_chunk_and_pop(&mut self) -> Result<NonNull<RcHeader>, RtError> {
        let layout = Self::tuple2_chunk_layout();
        #[expect(
            unsafe_code,
            reason = "allocating fixed-size 56-byte Tuple2 slab chunk"
        )]
        // SAFETY: `layout` has non-zero size `2048 * 56` and power-of-two alignment `8`.
        let raw = unsafe { alloc(layout) };
        let Some(base) = NonNull::new(raw) else {
            return Err(RtError::OutOfMemory {
                bytes: layout.size(),
            });
        };
        self.tuple2_chunks.push(base);
        let first = base.as_ptr();
        #[expect(
            unsafe_code,
            reason = "initializing O(1) sequential bump cursor across fresh Tuple2 chunk"
        )]
        // SAFETY: `first` points to `TUPLE2_CHUNK_CAP >= 1` contiguous 56-byte 8-aligned slots.
        unsafe {
            self.tuple2_bump_cur = first.add(TUPLE2_SLOT_BYTES);
            self.tuple2_bump_end = first.add(TUPLE2_CHUNK_CAP * TUPLE2_SLOT_BYTES);
            Ok(NonNull::new_unchecked(first.cast::<RcHeader>()))
        }
    }

    fn drain_atomic_tuple2(&mut self) {
        let mut cur = self.atomic_tuple2_free.swap(null_mut(), Ordering::Acquire);
        while let Some(slot) = NonNull::new(cur) {
            #[expect(
                unsafe_code,
                reason = "reading intrusive next ptr from atomically freed Tuple2 slot"
            )]
            // SAFETY: `slot` was pushed by `recycle_tuple2_atomic` with `Release` ordering.
            let next = unsafe { slot.as_ptr().cast::<*mut RcHeader>().read() };
            push_hdr_free(&mut self.tuple2_free_head, slot);
            cur = next;
        }
    }

    #[cold]
    #[inline(never)]
    fn pop_tuple2_slow(&mut self) -> Result<NonNull<RcHeader>, RtError> {
        self.drain_atomic_tuple2();
        if let Some(slot) = pop_hdr_free(&mut self.tuple2_free_head) {
            return Ok(slot);
        }
        self.grow_tuple2_chunk_and_pop()
    }

    #[inline(always)]
    fn pop_tuple2(&mut self) -> Result<NonNull<RcHeader>, RtError> {
        if let Some(slot) = pop_hdr_free(&mut self.tuple2_free_head) {
            return Ok(slot);
        }
        let cur = self.tuple2_bump_cur;
        if cur < self.tuple2_bump_end {
            #[expect(
                unsafe_code,
                reason = "bumping sequential 56-byte Tuple2 slab cursor within allocated chunk"
            )]
            // SAFETY: `cur < tuple2_bump_end` ensures `cur` is valid, 8-aligned, and non-null.
            unsafe {
                self.tuple2_bump_cur = cur.add(TUPLE2_SLOT_BYTES);
                return Ok(NonNull::new_unchecked(cur.cast::<RcHeader>()));
            }
        }
        self.pop_tuple2_slow()
    }

    #[inline(always)]
    pub(crate) fn recycle_tuple2_mut(&mut self, slot: NonNull<RcHeader>) {
        push_hdr_free(&mut self.tuple2_free_head, slot);
    }

    #[inline]
    pub(crate) fn recycle_tuple2_atomic(&self, slot: NonNull<RcHeader>) {
        let mut head = self.atomic_tuple2_free.load(Ordering::Relaxed);
        loop {
            #[expect(
                unsafe_code,
                reason = "storing intrusive next ptr in dead Tuple2 slab slot"
            )]
            // SAFETY: `slot` has exclusive ownership after atomic RC 1 -> 0 + Acquire fence.
            unsafe {
                slot.as_ptr().cast::<*mut RcHeader>().write(head);
            }
            match self.atomic_tuple2_free.compare_exchange_weak(
                head,
                slot.as_ptr(),
                Ordering::Release,
                Ordering::Relaxed,
            ) {
                Ok(_) => return,
                Err(actual) => head = actual,
            }
        }
    }
}

impl Drop for PairSlab {
    fn drop(&mut self) {
        let niched_layout = Self::niched_chunk_layout();
        for chunk in self.niched_chunks.drain(..) {
            #[expect(
                unsafe_code,
                reason = "freeing owned NichedPairNode slab chunk on RtHeap drop"
            )]
            // SAFETY: `chunk` was allocated with `Self::niched_chunk_layout()`.
            unsafe {
                dealloc(chunk.as_ptr(), niched_layout);
            }
        }
        let tuple2_layout = Self::tuple2_chunk_layout();
        for chunk in self.tuple2_chunks.drain(..) {
            #[expect(unsafe_code, reason = "freeing owned Tuple2 slab chunk on RtHeap drop")]
            // SAFETY: `chunk` was allocated with `Self::tuple2_chunk_layout()`.
            unsafe {
                dealloc(chunk.as_ptr(), tuple2_layout);
            }
        }
    }
}

#[inline(always)]
pub(crate) fn push_niched_free(
    head: &mut Option<NonNull<NichedPairNode>>,
    slot: NonNull<NichedPairNode>,
) {
    #[expect(
        unsafe_code,
        reason = "writing intrusive freelist next pointer in dead NichedPairNode"
    )]
    // SAFETY: `slot` is 8-byte aligned and exclusively owned while free/dead.
    unsafe {
        slot.as_ptr()
            .cast::<Option<NonNull<NichedPairNode>>>()
            .write(*head);
    }
    *head = Some(slot);
}

#[inline(always)]
pub(crate) fn pop_niched_free(
    head: &mut Option<NonNull<NichedPairNode>>,
) -> Option<NonNull<NichedPairNode>> {
    let slot = (*head)?;
    #[expect(
        unsafe_code,
        reason = "reading intrusive freelist next pointer from NichedPairNode"
    )]
    // SAFETY: `slot` was initialized by `push_niched_free` and is exclusively owned.
    let next = unsafe {
        slot.as_ptr()
            .cast::<Option<NonNull<NichedPairNode>>>()
            .read()
    };
    *head = next;
    Some(slot)
}

#[inline(always)]
fn push_hdr_free(head: &mut Option<NonNull<RcHeader>>, slot: NonNull<RcHeader>) {
    #[expect(
        unsafe_code,
        reason = "writing intrusive freelist next pointer in dead Tuple2 slot"
    )]
    // SAFETY: `slot` is 8-byte aligned and exclusively owned while free/dead.
    unsafe {
        slot.as_ptr()
            .cast::<Option<NonNull<RcHeader>>>()
            .write(*head);
    }
    *head = Some(slot);
}

#[inline(always)]
fn pop_hdr_free(head: &mut Option<NonNull<RcHeader>>) -> Option<NonNull<RcHeader>> {
    let slot = (*head)?;
    #[expect(
        unsafe_code,
        reason = "reading intrusive freelist next pointer from Tuple2 slot"
    )]
    // SAFETY: `slot` was initialized by `push_hdr_free` and is exclusively owned.
    let next = unsafe { slot.as_ptr().cast::<Option<NonNull<RcHeader>>>().read() };
    *head = next;
    Some(slot)
}

impl RtHeap {
    #[cold]
    #[inline(never)]
    fn init_pair_slab(&mut self) -> &mut PairSlab {
        self.ensure_heap_id();
        self.pair_slab.insert(Box::new(PairSlab::new()))
    }

    #[inline(always)]
    pub(crate) fn ensure_pair_slab(&mut self) -> &mut PairSlab {
        if self.pair_slab.is_some() {
            // SAFETY: checked `is_some()` on the line above.
            #[expect(unsafe_code, reason = "fast-path deref of initialized PairSlab")]
            return unsafe { self.pair_slab.as_deref_mut().unwrap_unchecked() };
        }
        self.init_pair_slab()
    }

    #[inline]
    pub(crate) fn try_recycle_tuple2_slab_mut(&mut self, ptr: NonNull<RcHeader>) -> bool {
        if Self::header_flags_raw(ptr) == TUPLE2_SLAB_FLAG
            && let Some(slab) = self.pair_slab.as_deref_mut()
        {
            slab.recycle_tuple2_mut(ptr);
            return true;
        }
        false
    }

    #[inline]
    pub(crate) fn free_dead_node_mut(&mut self, ptr: NonNull<RcHeader>, layout: Layout) {
        if self.try_recycle_tuple2_slab_mut(ptr) {
            return;
        }
        dealloc_dead_node(ptr, layout);
    }

    #[inline]
    pub(crate) fn free_dead_node_atomic(&self, ptr: NonNull<RcHeader>, layout: Layout) {
        if Self::header_flags_raw(ptr) == TUPLE2_SLAB_FLAG
            && let Some(slab) = self.pair_slab.as_deref()
        {
            slab.recycle_tuple2_atomic(ptr);
            return;
        }
        dealloc_dead_node(ptr, layout);
    }

    /// Allocates a slab-backed 2-element [`ObjTag::Tuple`] taking ownership of `w0` and `w1`
    /// directly (zero redundant retain/release roundtrip, zero `malloc`).
    #[inline]
    pub(crate) fn alloc_tuple_pair_owned_inner(
        &mut self,
        w0: Word,
        w1: Word,
    ) -> Result<Word, RtError> {
        let size_u64 = TUPLE2_SLOT_BYTES as u64;
        let cur_live = if self.max_live_bytes.is_none() && self.shared_budget.is_none() {
            self.stats.live_bytes
        } else {
            self.budget_check_with_retire_relief(TUPLE2_SLOT_BYTES)?
        };
        let ptr = match self.ensure_pair_slab().pop_tuple2() {
            Ok(p) => p,
            Err(err) => {
                if let Some(sb) = &self.shared_budget {
                    sb.credit(size_u64);
                }
                return Err(err);
            }
        };
        let hdr = RcHeader {
            refcount: AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: TUPLE2_SLAB_FLAG,
            len: 2,
            cap: 2,
            reserved: 0,
        };
        #[expect(
            unsafe_code,
            reason = "initializing freshly popped 56-byte Tuple2 slab slot"
        )]
        // SAFETY: `ptr` is 8-byte aligned with 56 bytes capacity and exclusively owned.
        unsafe {
            ptr.as_ptr().write(hdr);
            let words = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<Word>();
            words.write(w0);
            words.add(1).write(w1);
        }
        self.record_slab_alloc(size_u64, cur_live);
        Ok(Self::word_from_ptr(ptr))
    }

    #[inline(always)]
    pub(crate) fn record_slab_alloc(&mut self, size_u64: u64, cur_live: u64) {
        self.stats.live_objects = self.stats.live_objects.saturating_add(1);
        self.stats.live_bytes = self.stats.live_bytes.saturating_add(size_u64);
        self.stats.total_allocs = self.stats.total_allocs.saturating_add(1);
        self.stats.total_alloc_bytes = self.stats.total_alloc_bytes.saturating_add(size_u64);
        let new_live = cur_live.saturating_add(size_u64);
        if new_live > self.stats.peak_live_bytes {
            self.stats.peak_live_bytes = new_live;
        }
    }

    #[inline(always)]
    pub(crate) fn record_slab_free_batch(&mut self, count: u64, bytes: u64) {
        self.stats.live_objects = self.stats.live_objects.saturating_sub(count);
        self.stats.live_bytes = self.stats.live_bytes.saturating_sub(bytes);
        self.stats.total_frees = self.stats.total_frees.saturating_add(count);
        if let Some(sb) = &self.shared_budget {
            sb.credit(bytes);
        }
    }
}
