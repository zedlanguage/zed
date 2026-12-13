//! Precise acyclic reference-counted heap with Perceus in-place reuse and
//! iterative `O(1)`-stack deallocation.

use std::alloc::alloc;
use std::marker::PhantomData;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicU64, Ordering};

pub use crate::heap_atomic::RC_FRAME_IMMORTAL;
use crate::heap_atomic::{RC_COUNT_MASK, check_rc_live, rc_count_of, rc_is_atomic};
pub use crate::heap_raw::RtError;
use crate::heap_raw::object_layout;
use crate::iter_drop::{DropTelemetry, IntrusiveDropQueue, RetireQueue};
use crate::word::Word;

static NEXT_HEAP_ID: AtomicU64 = AtomicU64::new(1);

/// Discriminant identifying the payload layout following an [`RcHeader`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ObjTag {
    /// Boxed arbitrary-precision integer (`aux`: 0=zero, 1=positive, 2=negative; payload `[u64; cap]`).
    BigInt = 1,
    /// Immutable UTF-8 rope leaf chunk (`len`: byte len, `reserved`: char len, payload `[u8; cap]`).
    RopeLeaf = 2,
    /// AVL-balanced rope concatenation node (`aux`: tree height, payload [`RopeConcatBody`]).
    RopeConcat = 3,
    /// Fixed-length immutable tuple (`payload`: `[Word; cap]`).
    Tuple = 4,
    /// Fixed-length flat array (`payload`: `[Word; cap]`).
    Array = 5,
    /// Failure/tagged atom carrying one payload [`Word`] (`len`: atom ID, `cap`: 1).
    AtomPayload = 6,
    /// Closure carrying function pointer, arity (`flags`), and captured [`Word`]s.
    Closure = 7,
    /// Sorted-field immutable structural record (`payload`: `[RecordField; cap]`).
    Record = 8,
    /// Persistent radix-32 vector root (`payload`: [`crate::heap_coll::PVecRootBody`]).
    PVecRoot = 9,
    /// Persistent radix-32 vector internal or tail node (`payload`: `[Word; cap]`, `len <= cap`).
    PVecNode = 10,
    /// Persistent AVL ordered map/set node (`payload`: [`crate::heap_coll::PMapNodeBody`]).
    PMapNode = 11,
    /// Canonical persistent ordered `Map(K, V)` wrapper (`payload`: `[Word; 1]` root).
    PMap = 12,
    /// Canonical persistent ordered `Set(T)` wrapper (`payload`: `[Word; 1]` root).
    PSet = 13,
    /// Immutable raw byte buffer (`payload`: `[u8; cap]`).
    BytesBuf = 14,
    /// Zero-copy refcounted byte slice view (`payload`: [`crate::heap_coll::BytesSliceBody`]).
    BytesSlice = 15,
    /// Exact integer range descriptor (`payload`: [`crate::heap_coll::RangeBody`]).
    Range = 16,
    /// Persistent `WB(3, 2)` augmented sequence wrapper (`payload`: `[Word; 1]` root).
    PamSeq = 17,
    /// Persistent `WB(3, 2)` sequence tree node (`payload`: [`crate::heap_coll::PamSeqNodeBody`]).
    PamSeqNode = 18,
    /// Canonical sorted disjoint `i64` interval set (`payload`: `[RtInterval; cap]`).
    IntervalSet = 19,
    /// Flat unboxed `i64` array (`payload`: inline `[i64; cap]` at `+24`, `len <= cap`).
    FlatI64 = 20,
    /// Flat unboxed `f64` array (`payload`: inline canonical-NaN `[f64; cap]` at `+24`, `len <= cap`).
    FlatF64 = 21,
    /// Perceus-unique open-addressed Robin-Hood map (`payload`: `[FlatMapSlot; cap]`, tag `22`
    /// reserved past `FlatI64 = 20` and `FlatF64 = 21`).
    FlatMap = 22,
}

/// Fixed 24-byte C-ABI header prefixed to every heap-allocated Zed runtime object.
#[repr(C)]
#[derive(Debug)]
pub struct RcHeader {
    /// Exact reference count (`>= 1` while live, `0` when deallocated), stored
    /// in an [`AtomicU64`] (`UnsafeCell<u64>`) so concurrent atomic RC updates
    /// never alias a plain non-atomic `u64` behind `&RcHeader`.
    pub refcount: AtomicU64,
    /// Object payload discriminant.
    pub tag: ObjTag,
    /// Auxiliary tag-specific metadata (rope AVL height or `BigInt` sign).
    pub aux: u8,
    /// Auxiliary 16-bit metadata (closure arity).
    pub flags: u16,
    /// Logical element/byte count (or atom ID for [`ObjTag::AtomPayload`]).
    pub len: u32,
    /// Allocated element/byte capacity used to reconstruct the exact [`std::alloc::Layout`].
    pub cap: u32,
    /// Auxiliary 32-bit field (char count for [`ObjTag::RopeLeaf`]).
    pub reserved: u32,
}

/// Fixed 64-byte payload stored immediately after [`RcHeader`] for [`ObjTag::RopeConcat`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RopeConcatBody {
    /// Left child rope word.
    pub left: Word,
    /// Right child rope word.
    pub right: Word,
    /// Total UTF-8 byte length of `left`.
    pub left_bytes: u64,
    /// Combined UTF-8 byte length of `left` and `right`.
    pub total_bytes: u64,
    /// Total Unicode scalar count of `left`.
    pub left_chars: u64,
    /// Combined Unicode scalar count of `left` and `right`.
    pub total_chars: u64,
}

/// Live accounting statistics tracked by [`RtHeap`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RtStats {
    /// Currently live RC objects.
    pub live_objects: u64,
    /// Currently live heap bytes owned by this heap.
    pub live_bytes: u64,
    /// Total fresh OS allocations performed.
    pub total_allocs: u64,
    /// Total OS deallocations performed.
    pub total_frees: u64,
    /// Total Perceus in-place reuses performed (zero OS allocation).
    pub total_reuses: u64,
    /// Peak `live_bytes` observed during this heap's lifetime.
    pub peak_live_bytes: u64,
    /// Cumulative bytes allocated over this heap's lifetime (monotonic).
    pub total_alloc_bytes: u64,
}

/// Precise reference-counted heap with zero-allocation intrusive drop and Perceus reuse.
#[derive(Debug, Default)]
pub struct RtHeap {
    heap_id: u64,
    pub(crate) stats: RtStats,
    pub(crate) max_live_bytes: Option<u64>,
    atomic_freed_objects: AtomicU64,
    pub(crate) atomic_freed_bytes: AtomicU64,
    pub(crate) retire: RetireQueue,
    pub(crate) tuple2_free: IntrusiveDropQueue,
    pub(crate) retire_quantum: usize,
    pub(crate) resources: Option<Box<crate::abi_resource::RtResourceTable>>,
    pub(crate) pair_slab: Option<Box<crate::pair_slab::PairSlab>>,
    _not_send_sync: PhantomData<*mut RcHeader>,
}

impl RtHeap {
    /// Creates an unbounded empty RC heap.
    #[must_use]
    pub const fn new() -> Self {
        let stats = RtStats {
            live_objects: 0,
            live_bytes: 0,
            total_allocs: 0,
            total_frees: 0,
            total_reuses: 0,
            peak_live_bytes: 0,
            total_alloc_bytes: 0,
        };
        Self {
            heap_id: 0,
            stats,
            max_live_bytes: None,
            atomic_freed_objects: AtomicU64::new(0),
            atomic_freed_bytes: AtomicU64::new(0),
            retire: RetireQueue::new(),
            tuple2_free: IntrusiveDropQueue::new(),
            retire_quantum: 0,
            resources: None,
            pair_slab: None,
            _not_send_sync: PhantomData,
        }
    }

    pub(crate) const fn heap_id(&self) -> u64 {
        self.heap_id
    }

    pub(crate) fn ensure_heap_id(&mut self) -> u64 {
        if self.heap_id == 0 {
            self.heap_id = NEXT_HEAP_ID.fetch_add(1, Ordering::Relaxed);
        }
        self.heap_id
    }

    /// Creates an RC heap enforcing a deterministic ceiling on live heap bytes.
    #[must_use]
    pub const fn with_memory_limit(max_live_bytes: u64) -> Self {
        let mut h = Self::new();
        h.max_live_bytes = Some(max_live_bytes);
        h
    }

    /// Returns current heap statistics (accounting for atomic worker frees).
    #[must_use]
    pub fn stats(&self) -> RtStats {
        let af_obj = self.atomic_freed_objects.load(Ordering::Acquire);
        let af_bytes = self.atomic_freed_bytes.load(Ordering::Acquire);
        let mut s = self.stats;
        s.live_objects = s.live_objects.saturating_sub(af_obj);
        s.live_bytes = s.live_bytes.saturating_sub(af_bytes);
        s.total_frees = s.total_frees.saturating_add(af_obj);
        s
    }

    /// Returns the number of currently live heap objects.
    #[must_use]
    pub fn live_objects(&self) -> u64 {
        self.stats
            .live_objects
            .saturating_sub(self.atomic_freed_objects.load(Ordering::Acquire))
    }

    /// Returns cumulative heap bytes allocated on this heap since creation.
    #[must_use]
    pub const fn total_alloc_bytes(&self) -> u64 {
        self.stats.total_alloc_bytes
    }

    pub(crate) fn record_atomic_free(&self, bytes: u64) {
        self.atomic_freed_objects.fetch_add(1, Ordering::Release);
        self.atomic_freed_bytes.fetch_add(bytes, Ordering::Release);
    }

    #[inline]
    pub(crate) fn record_direct_free(&mut self, bytes: u64) {
        self.stats.live_objects = self.stats.live_objects.saturating_sub(1);
        self.stats.live_bytes = self.stats.live_bytes.saturating_sub(bytes);
        self.stats.total_frees = self.stats.total_frees.saturating_add(1);
    }

    /// Returns the configured memory limit, if any.
    #[must_use]
    pub const fn memory_limit(&self) -> Option<u64> {
        self.max_live_bytes
    }

    /// Resolves a [`Word`] into a validated non-null header pointer.
    pub(crate) fn ptr_of(word: Word) -> Result<NonNull<RcHeader>, RtError> {
        let Some(addr) = word.heap_addr() else {
            return Err(RtError::NotHeapPtr { tag: word.tag });
        };
        let raw = std::ptr::with_exposed_provenance_mut::<RcHeader>(addr);
        NonNull::new(raw).ok_or(RtError::NotHeapPtr { tag: word.tag })
    }

    /// Converts a live header pointer into a tagged [`Word`].
    #[must_use]
    pub(crate) fn word_from_ptr(ptr: NonNull<RcHeader>) -> Word {
        Word::from_addr(ptr.as_ptr().expose_provenance())
    }

    /// Returns remaining byte headroom under `max_live_bytes`, or `None` when unbounded.
    #[must_use]
    pub fn remaining_budget(&self) -> Option<usize> {
        let live = self
            .stats
            .live_bytes
            .saturating_sub(self.atomic_freed_bytes.load(Ordering::Acquire));
        self.max_live_bytes
            .map(|limit| usize::try_from(limit.saturating_sub(live)).unwrap_or(usize::MAX))
    }

    /// Checks whether a host-side temporary allocation of `bytes` fits within `max_live_bytes`.
    pub fn check_budget(&self, bytes: usize) -> Result<(), RtError> {
        if let Some(rem) = self.remaining_budget()
            && bytes > rem
        {
            return Err(RtError::OutOfMemory { bytes });
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn current_live_bytes(&self) -> u64 {
        self.stats
            .live_bytes
            .saturating_sub(self.atomic_freed_bytes.load(Ordering::Acquire))
    }

    /// Reserves `bytes` of host-side memory (such as `FrameRing` `FullHistory` or sentinel
    /// buffers) against `max_live_bytes`, debiting `live_bytes` and updating `peak_live_bytes`
    /// so independent host buffers and heap allocations share one unified budget pool.
    pub(crate) fn reserve_host_bytes(&mut self, bytes: usize) -> Result<(), RtError> {
        if bytes == 0 {
            return Ok(());
        }
        self.ensure_heap_id();
        let size_u64 = bytes as u64;
        let cur_live = self.budget_check_with_retire_relief(bytes)?;
        self.stats.live_bytes = self.stats.live_bytes.saturating_add(size_u64);
        self.stats.total_alloc_bytes = self.stats.total_alloc_bytes.saturating_add(size_u64);
        let new_live = cur_live.saturating_add(size_u64);
        if new_live > self.stats.peak_live_bytes {
            self.stats.peak_live_bytes = new_live;
        }
        Ok(())
    }

    /// Releases `bytes` previously reserved via [`Self::reserve_host_bytes`] back to `live_bytes`.
    pub(crate) fn release_host_bytes(&mut self, bytes: usize) {
        self.stats.live_bytes = self.stats.live_bytes.saturating_sub(bytes as u64);
    }

    /// Callers establish allocation liveness through an owner, a borrow, or the raw ABI contract.
    /// The refcount check below inspects the state of that live allocation.
    pub(crate) fn live_ptr_and_header(
        &self,
        word: Word,
    ) -> Result<(NonNull<RcHeader>, &RcHeader), RtError> {
        let ptr = Self::ptr_of(word)?;
        let raw = Self::rc_load_raw(ptr);
        check_rc_live(raw, "header accessed after refcount reached zero")?;
        #[expect(
            unsafe_code,
            reason = "reading header metadata under exclusive single-owner &RtHeap outside any SharedHeapView borrow"
        )]
        // SAFETY: `ptr` was produced by `RtHeap::alloc_raw`, its refcount was verified
        // non-zero via `rc_load_raw`, and `RtHeap::shared_view(&mut self)` statically
        // prevents any concurrent worker atomic RC mutation while `&self` is held.
        let hdr = unsafe { ptr.as_ref() };
        Ok((ptr, hdr))
    }

    pub(crate) fn header_inner(&self, word: Word) -> Result<&RcHeader, RtError> {
        Ok(self.live_ptr_and_header(word)?.1)
    }

    #[must_use]
    pub(crate) fn is_unique_inner(&self, word: Word) -> bool {
        if word.is_scalar() {
            return false;
        }
        Self::ptr_of(word).is_ok_and(|ptr| Self::rc_load_raw(ptr) == 1)
    }

    pub(crate) fn refcount_inner(&self, word: Word) -> Result<u64, RtError> {
        if word.is_scalar() {
            return Ok(0);
        }
        let ptr = Self::ptr_of(word)?;
        let raw = Self::rc_load_raw(ptr);
        check_rc_live(raw, "header accessed after refcount reached zero")?;
        Ok(rc_count_of(raw))
    }

    /// Increments the reference count of an already-validated live heap word or scalar.
    ///
    /// If `refcount` is already saturated at `u64::MAX`, it remains `u64::MAX` (immortal
    /// sentinel) so matching `release_live` calls never prematurely free the object.
    pub(crate) fn retain_live(&mut self, word: Word) {
        let _ = self.inc_rc_inner(word);
    }

    /// Decrements the reference count of an already-validated live heap word or scalar.
    pub(crate) fn release_live(&mut self, word: Word) {
        let _ = self.dec_rc_inner(word);
    }

    /// Records one Perceus in-place reuse event in heap statistics.
    pub(crate) fn bump_reuse_count(&mut self) {
        self.stats.total_reuses = self.stats.total_reuses.saturating_add(1);
    }

    pub(crate) fn inc_rc_inner(&mut self, word: Word) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let ptr = Self::ptr_of(word)?;
        let raw = Self::rc_load_raw(ptr);
        if raw == RC_FRAME_IMMORTAL {
            return Ok(());
        }
        if rc_is_atomic(raw) {
            return self.inc_rc_atomic_ptr(ptr);
        }
        #[expect(
            unsafe_code,
            reason = "updating non-atomic refcount field of a live RtHeap object under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access and `raw` is not in atomic mode.
        let hdr = unsafe { ptr.as_ref() };
        let rc = hdr.refcount.load(Ordering::Relaxed);
        check_rc_live(rc, "incremented object with zero refcount")?;
        if rc >= RC_COUNT_MASK {
            return Err(RtError::RefCount {
                reason: "reference count overflowed u64::MAX",
            });
        }
        hdr.refcount.store(rc + 1, Ordering::Relaxed);
        Ok(())
    }

    pub(crate) fn dec_rc_inner(&mut self, word: Word) -> Result<(), RtError> {
        let mut telemetry = DropTelemetry::default();
        self.iter_drop_word_mut(word, &mut telemetry)
    }

    /// Allocates a raw header + trailing payload buffer with `refcount = 1`.
    pub(crate) fn alloc_raw(&mut self, hdr: RcHeader) -> Result<NonNull<RcHeader>, RtError> {
        self.ensure_heap_id();
        let layout = object_layout(hdr.tag, hdr.cap)?;
        let size_u64 = layout.size() as u64;
        let cur_live = self.budget_check_with_retire_relief(layout.size())?;
        let ptr = if hdr.tag == ObjTag::Tuple
            && hdr.cap == 2
            && let Some(recycled) = self.tuple2_free.pop_dead()
        {
            recycled
        } else {
            #[expect(
                unsafe_code,
                reason = "allocating a single contiguous [RcHeader | payload] block from global allocator"
            )]
            // SAFETY: `layout` has non-zero size (`>= 24`) and valid power-of-two alignment `8`.
            let raw = unsafe { alloc(layout) };
            let Some(nn_u8) = NonNull::new(raw) else {
                return Err(RtError::OutOfMemory {
                    bytes: layout.size(),
                });
            };
            nn_u8.cast::<RcHeader>()
        };
        #[expect(
            unsafe_code,
            reason = "initializing newly allocated RcHeader at start of freshly allocated block"
        )]
        // SAFETY: `ptr` is properly aligned (8) and exclusively owned right after `alloc`.
        unsafe {
            ptr.as_ptr().write(hdr);
        }
        self.stats.live_objects = self.stats.live_objects.saturating_add(1);
        self.stats.live_bytes = self.stats.live_bytes.saturating_add(size_u64);
        self.stats.total_allocs = self.stats.total_allocs.saturating_add(1);
        self.stats.total_alloc_bytes = self.stats.total_alloc_bytes.saturating_add(size_u64);
        let new_live = cur_live.saturating_add(size_u64);
        if new_live > self.stats.peak_live_bytes {
            self.stats.peak_live_bytes = new_live;
        }
        Ok(ptr)
    }

    /// Perceus in-place reuse primitive: reuses `old` with zero OS allocation when
    /// `refcount == 1` and its [`std::alloc::Layout`] matches `(new_hdr.tag, new_hdr.cap)`.
    pub(crate) fn try_reuse_or_alloc(
        &mut self,
        old: Word,
        new_hdr: RcHeader,
        write_payload: impl FnOnce(NonNull<RcHeader>),
    ) -> Result<Word, RtError> {
        let target_layout = object_layout(new_hdr.tag, new_hdr.cap)?;
        if let Ok(old_ptr) = Self::ptr_of(old) {
            #[expect(
                unsafe_code,
                reason = "inspecting old object header for Perceus unique layout-compatible reuse"
            )]
            // SAFETY: `old_ptr` is a live allocation owned by `&mut self`.
            let (can_reuse, old_tag, old_flags) = unsafe {
                let r = old_ptr.as_ref();
                let ok_flags = r.flags == 0 || r.flags == crate::pair_slab::TUPLE2_SLAB_FLAG;
                let same = r.refcount.load(Ordering::Relaxed) == 1
                    && ok_flags
                    && object_layout(r.tag, r.cap).ok() == Some(target_layout);
                (same, r.tag, r.flags)
            };
            if can_reuse {
                let mut queue = IntrusiveDropQueue::new();
                self.release_children_for_reuse(old_ptr, old_tag, &mut queue)?;
                let mut hdr = new_hdr;
                hdr.flags = old_flags;
                hdr.refcount.store(1, Ordering::Relaxed);
                #[expect(
                    unsafe_code,
                    reason = "re-initializing uniquely owned RcHeader in place during Perceus reuse"
                )]
                // SAFETY: `old_ptr` has refcount 1 and identical Layout to `hdr`.
                unsafe {
                    old_ptr.as_ptr().write(hdr);
                }
                write_payload(old_ptr);
                self.stats.total_reuses = self.stats.total_reuses.saturating_add(1);
                let mut telemetry = DropTelemetry::default();
                self.drain_intrusive_queue_mut(&mut queue, &mut telemetry)?;
                return Ok(Self::word_from_ptr(old_ptr));
            }
        }
        if !old.is_scalar() {
            self.header_inner(old)?;
        }
        let fresh = self.alloc_raw(new_hdr)?;
        write_payload(fresh);
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }
}

impl Drop for RtHeap {
    fn drop(&mut self) {
        if let Ok(layout) = object_layout(ObjTag::Tuple, 2) {
            while let Some(ptr) = self.tuple2_free.pop_dead() {
                crate::iter_drop_raw::dealloc_dead_node(ptr, layout);
            }
        }
    }
}
