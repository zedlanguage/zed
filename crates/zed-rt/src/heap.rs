//! Precise acyclic reference-counted heap with Perceus in-place reuse and
//! iterative `O(1)`-stack deallocation.

use std::alloc::{alloc, dealloc};
use std::ptr::NonNull;

pub use crate::heap_raw::RtError;
use crate::heap_raw::object_layout;
use crate::word::Word;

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
}

/// Fixed 24-byte C-ABI header prefixed to every heap-allocated Zed runtime object.
#[repr(C)]
#[derive(Debug)]
pub struct RcHeader {
    /// Exact reference count (`>= 1` while live, `0` when deallocated).
    pub refcount: u64,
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
}

/// Precise reference-counted heap with iterative drop worklist and Perceus reuse.
#[derive(Debug, Default)]
pub struct RtHeap {
    stats: RtStats,
    max_live_bytes: Option<u64>,
    drop_work: Vec<NonNull<RcHeader>>,
}

impl RtHeap {
    /// Creates an unbounded empty RC heap.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            stats: RtStats {
                live_objects: 0,
                live_bytes: 0,
                total_allocs: 0,
                total_frees: 0,
                total_reuses: 0,
                peak_live_bytes: 0,
            },
            max_live_bytes: None,
            drop_work: Vec::new(),
        }
    }

    /// Creates an RC heap enforcing a deterministic ceiling on live heap bytes.
    #[must_use]
    pub const fn with_memory_limit(max_live_bytes: u64) -> Self {
        let mut h = Self::new();
        h.max_live_bytes = Some(max_live_bytes);
        h
    }

    /// Returns current heap statistics.
    #[must_use]
    pub const fn stats(&self) -> RtStats {
        self.stats
    }

    /// Returns the number of currently live heap objects.
    #[must_use]
    pub const fn live_objects(&self) -> u64 {
        self.stats.live_objects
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
        self.max_live_bytes.map(|limit| {
            usize::try_from(limit.saturating_sub(self.stats.live_bytes)).unwrap_or(usize::MAX)
        })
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

    fn live_ptr_and_header(&self, word: Word) -> Result<(NonNull<RcHeader>, &RcHeader), RtError> {
        let ptr = Self::ptr_of(word)?;
        #[expect(
            unsafe_code,
            reason = "reading immutable header metadata from a live RtHeap allocation"
        )]
        // SAFETY: `ptr` was produced by `RtHeap::alloc_raw` and remains live while
        // the caller holds a valid `Word` reference against `&self`.
        let hdr = unsafe { ptr.as_ref() };
        check_rc_live(hdr.refcount, "header accessed after refcount reached zero")?;
        Ok((ptr, hdr))
    }

    /// Reads the [`RcHeader`] of a live heap object.
    ///
    /// Compatibility wrapper pending downstream FFI migration to [`Self::header_raw`].
    pub fn header(&self, word: Word) -> Result<&RcHeader, RtError> {
        Ok(self.live_ptr_and_header(word)?.1)
    }

    /// Returns `true` iff `word` is a heap object whose exact reference count is 1.
    #[must_use]
    pub fn is_unique(&self, word: Word) -> bool {
        self.header(word).is_ok_and(|hdr| hdr.refcount == 1)
    }

    /// Returns the exact reference count of `word`, or `0` for immediate scalars.
    pub fn refcount(&self, word: Word) -> Result<u64, RtError> {
        if word.is_scalar() {
            return Ok(0);
        }
        Ok(self.header(word)?.refcount)
    }

    /// Increments the reference count of an already-validated live heap word or scalar.
    ///
    /// If `refcount` is already saturated at `u64::MAX`, it remains `u64::MAX` (immortal
    /// sentinel) so matching `release_live` calls never prematurely free the object.
    pub(crate) fn retain_live(&mut self, word: Word) {
        let _ = self.inc_rc(word);
    }

    /// Decrements the reference count of an already-validated live heap word or scalar.
    pub(crate) fn release_live(&mut self, word: Word) {
        let _ = self.dec_rc(word);
    }

    /// Records one Perceus in-place reuse event in heap statistics.
    pub(crate) fn bump_reuse_count(&mut self) {
        self.stats.total_reuses = self.stats.total_reuses.saturating_add(1);
    }

    /// Increments the reference count of `word` (no-op for immediate scalars).
    pub fn inc_rc(&mut self, word: Word) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let mut ptr = Self::ptr_of(word)?;
        #[expect(
            unsafe_code,
            reason = "updating refcount field of a live RtHeap object under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access to heap metadata for this context.
        let hdr = unsafe { ptr.as_mut() };
        check_rc_live(hdr.refcount, "incremented object with zero refcount")?;
        hdr.refcount = hdr.refcount.checked_add(1).ok_or(RtError::RefCount {
            reason: "reference count overflowed u64::MAX",
        })?;
        Ok(())
    }

    /// Decrements the reference count of `word`, iteratively freeing any
    /// sub-structures whose refcount reaches zero using `O(1)` native stack space.
    pub fn dec_rc(&mut self, word: Word) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let ptr = Self::ptr_of(word)?;
        self.drop_work.push(ptr);
        self.drain_drop_work()
    }

    /// Allocates a raw header + trailing payload buffer with `refcount = 1`.
    pub(crate) fn alloc_raw(&mut self, hdr: RcHeader) -> Result<NonNull<RcHeader>, RtError> {
        let layout = object_layout(hdr.tag, hdr.cap)?;
        let size_u64 = layout.size() as u64;
        if let Some(limit) = self.max_live_bytes
            && self.stats.live_bytes.saturating_add(size_u64) > limit
        {
            return Err(RtError::OutOfMemory {
                bytes: layout.size(),
            });
        }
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
        let ptr = nn_u8.cast::<RcHeader>();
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
        if self.stats.live_bytes > self.stats.peak_live_bytes {
            self.stats.peak_live_bytes = self.stats.live_bytes;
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
            let (can_reuse, old_tag) = unsafe {
                let r = old_ptr.as_ref();
                let same =
                    r.refcount == 1 && object_layout(r.tag, r.cap).ok() == Some(target_layout);
                (same, r.tag)
            };
            if can_reuse {
                self.push_children(old_ptr, old_tag);
                let mut hdr = new_hdr;
                hdr.refcount = 1;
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
                self.drain_drop_work()?;
                return Ok(Self::word_from_ptr(old_ptr));
            }
        }
        if !old.is_scalar() {
            self.header(old)?;
        }
        let fresh = self.alloc_raw(new_hdr)?;
        write_payload(fresh);
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }

    /// Updates one [`Word`] slot of a `Tuple` or `Array` in place when unique (`O(1)`),
    /// or allocates a shallow copy when shared (`refcount > 1`).
    pub(crate) fn set_word_slot_or_reuse(
        &mut self,
        old: Word,
        expected: ObjTag,
        idx: usize,
        new_val: Word,
    ) -> Result<Word, RtError> {
        let (ptr, len_u32) = {
            let (ptr, hdr) = self.live_ptr_and_header(old)?;
            if hdr.tag != expected {
                return Err(RtError::TagMismatch {
                    expected,
                    actual: hdr.tag,
                });
            }
            (ptr, hdr.len)
        };
        let len = len_u32 as usize;
        if idx >= len {
            return Err(RtError::OutOfBounds { index: idx, len });
        }
        // Increment `new_val` BEFORE inspecting uniqueness so self-set (`new_val == old`)
        // sees `refcount == 2` and clones instead of building an uncollectable RC cycle.
        self.inc_rc(new_val)?;
        if self.is_unique(old) {
            let prev = {
                let slice = self.words_slice_mut_raw(ptr, len);
                let prev = slice[idx];
                slice[idx] = new_val;
                prev
            };
            self.stats.total_reuses = self.stats.total_reuses.saturating_add(1);
            self.release_live(prev);
            return Ok(old);
        }
        let fresh = match self.alloc_raw(RcHeader {
            refcount: 1,
            tag: expected,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        }) {
            Ok(f) => f,
            Err(err) => {
                self.release_live(new_val);
                return Err(err);
            }
        };
        for i in 0..len {
            let item = if i == idx {
                new_val
            } else {
                let existing = self.words_slice_raw(ptr, len)[i];
                self.retain_live(existing);
                existing
            };
            Self::write_word_at(fresh, i, item);
        }
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }

    /// Enqueues `word`'s header pointer on the iterative drop worklist when it is a heap pointer.
    #[inline]
    pub(crate) fn push_if_heap_ptr(&mut self, word: Word) {
        if let Ok(child) = Self::ptr_of(word) {
            self.drop_work.push(child);
        }
    }

    fn drain_drop_work(&mut self) -> Result<(), RtError> {
        while let Some(mut ptr) = self.drop_work.pop() {
            #[expect(
                unsafe_code,
                reason = "decrementing refcount and reading header before iterative deallocation"
            )]
            // SAFETY: `ptr` was extracted from a live heap `Word` owned by `&mut self`.
            let (tag, cap, should_free) = unsafe {
                let hdr = ptr.as_mut();
                if let Err(err) =
                    check_rc_live(hdr.refcount, "double free detected (refcount already zero)")
                {
                    self.drop_work.clear();
                    return Err(err);
                }
                if hdr.refcount == u64::MAX {
                    // Saturated RC is immortal: never decrement to prevent premature free.
                    (hdr.tag, hdr.cap, false)
                } else if hdr.refcount > 1 {
                    hdr.refcount -= 1;
                    (hdr.tag, hdr.cap, false)
                } else {
                    hdr.refcount = 0;
                    (hdr.tag, hdr.cap, true)
                }
            };
            if !should_free {
                continue;
            }
            self.push_children(ptr, tag);
            let layout = match object_layout(tag, cap) {
                Ok(l) => l,
                Err(err) => {
                    self.drop_work.clear();
                    return Err(err);
                }
            };
            #[expect(
                unsafe_code,
                reason = "deallocating RC block whose refcount reached zero after queueing children"
            )]
            // SAFETY: `ptr` was allocated via `alloc_raw` with the exact same `layout`
            // and now has zero remaining references.
            unsafe {
                dealloc(ptr.as_ptr().cast::<u8>(), layout);
            }
            self.stats.live_objects = self.stats.live_objects.saturating_sub(1);
            self.stats.live_bytes = self.stats.live_bytes.saturating_sub(layout.size() as u64);
            self.stats.total_frees = self.stats.total_frees.saturating_add(1);
        }
        Ok(())
    }
}

#[inline]
fn check_rc_live(refcount: u64, reason: &'static str) -> Result<(), RtError> {
    if refcount == 0 {
        return Err(RtError::RefCount { reason });
    }
    Ok(())
}
