//! Scoped bump `RegionArena` runtime allocator with `O(1)` bulk region teardown
//! and poisoned-heap RC isolation (`design/05-10` §3.3, UMP-3B).

use std::alloc::{Layout, alloc, dealloc};
use std::ptr::NonNull;
use std::sync::atomic::AtomicU64;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::{HEADER_ALIGN, HEADER_SIZE, len_to_u32, object_layout};
use crate::word::Word;

/// Non-RC refcount sentinel stored in [`RcHeader::refcount`] for [`RegionArena`] objects.
pub const RC_REGION_ARENA: u64 = (1u64 << 62) | 0xA2E4_A2E4_u64;
/// Flag bit stored in [`RcHeader::flags`] marking an object owned by [`RegionArena`].
pub const REGION_ARENA_FLAG: u16 = 0x4000;
/// Default byte capacity of each aligned bump-allocator chunk (`64 KiB`).
pub const DEFAULT_ARENA_CHUNK_BYTES: usize = 64 * 1024;

/// Saved position of a [`RegionArena`] at region entry for `O(1)` nested bulk teardown.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ArenaMark {
    /// Active chunk index at region entry.
    pub chunk_idx: usize,
    /// Byte cursor inside `chunk_idx` at region entry.
    pub chunk_offset: usize,
    /// Arena live-object count at region entry.
    pub live_objects: u64,
    /// Arena live-byte count at region entry.
    pub live_bytes: u64,
    /// Region nesting depth at region entry.
    pub depth: u32,
}

#[derive(Debug)]
struct ArenaChunk {
    ptr: NonNull<u8>,
    layout: Layout,
    cap: usize,
    used: usize,
}

impl ArenaChunk {
    fn alloc_new(cap: usize) -> Result<Self, RtError> {
        let aligned = align_up(cap.max(HEADER_SIZE), HEADER_ALIGN)?;
        let layout = Layout::from_size_align(aligned, HEADER_ALIGN)
            .map_err(|_| RtError::OutOfMemory { bytes: aligned })?;
        #[expect(
            unsafe_code,
            reason = "allocating 8-byte-aligned RegionArena bump chunk"
        )]
        // SAFETY: `layout` has non-zero size (`>= HEADER_SIZE`) and valid align `8`.
        let raw = unsafe { alloc(layout) };
        let ptr = NonNull::new(raw).ok_or(RtError::OutOfMemory { bytes: aligned })?;
        Ok(Self {
            ptr,
            layout,
            cap: aligned,
            used: 0,
        })
    }

    #[inline]
    fn try_bump(&mut self, bytes: usize) -> Option<NonNull<u8>> {
        let next = self.used.checked_add(bytes)?;
        if next > self.cap {
            return None;
        }
        let off = self.used;
        self.used = next;
        #[expect(
            unsafe_code,
            reason = "advancing bump cursor inside owned RegionArena chunk"
        )]
        // SAFETY: `off <= self.cap` and `off + bytes <= self.cap` within one allocation.
        NonNull::new(unsafe { self.ptr.as_ptr().add(off) })
    }
}

impl Drop for ArenaChunk {
    fn drop(&mut self) {
        #[expect(
            unsafe_code,
            reason = "deallocating owned RegionArena bump chunk on drop"
        )]
        // SAFETY: `self.ptr` was allocated with `self.layout` in `ArenaChunk::alloc_new`.
        unsafe {
            dealloc(self.ptr.as_ptr(), self.layout)
        };
    }
}

/// Scoped bump allocator supporting nested frames and `O(1)` bulk region release.
#[derive(Debug)]
pub struct RegionArena {
    chunks: Vec<ArenaChunk>,
    active_chunk: usize,
    chunk_bytes: usize,
    live_objects: u64,
    live_bytes: u64,
    depth: u32,
    reset_count: u64,
    marks: Vec<ArenaMark>,
}

impl Default for RegionArena {
    fn default() -> Self {
        Self::new()
    }
}

impl RegionArena {
    /// Creates an empty [`RegionArena`] with [`DEFAULT_ARENA_CHUNK_BYTES`] chunk size.
    #[must_use]
    pub const fn new() -> Self {
        Self::with_chunk_bytes(DEFAULT_ARENA_CHUNK_BYTES)
    }

    /// Creates an empty [`RegionArena`] with a custom minimum chunk size in bytes.
    #[must_use]
    pub const fn with_chunk_bytes(chunk_bytes: usize) -> Self {
        Self {
            chunks: Vec::new(),
            active_chunk: 0,
            chunk_bytes,
            live_objects: 0,
            live_bytes: 0,
            depth: 0,
            reset_count: 0,
            marks: Vec::new(),
        }
    }

    /// Currently live bytes allocated in this arena.
    #[inline]
    #[must_use]
    pub const fn live_bytes(&self) -> u64 {
        self.live_bytes
    }
    /// Currently live objects allocated in this arena.
    #[inline]
    #[must_use]
    pub const fn live_objects(&self) -> u64 {
        self.live_objects
    }
    /// Total `O(1)` region resets performed on this arena.
    #[inline]
    #[must_use]
    pub const fn reset_count(&self) -> u64 {
        self.reset_count
    }
    /// Current nested region frame depth.
    #[inline]
    #[must_use]
    pub const fn depth(&self) -> u32 {
        self.depth
    }
    /// Number of backing chunks currently retained by the arena.
    #[inline]
    #[must_use]
    pub const fn chunk_count(&self) -> usize {
        self.chunks.len()
    }

    /// Enters a nested region frame and returns its [`ArenaMark`] snapshot.
    #[inline]
    pub fn enter_region(&mut self) -> ArenaMark {
        let chunk_offset = self.chunks.get(self.active_chunk).map_or(0, |c| c.used);
        let mark = ArenaMark {
            chunk_idx: self.active_chunk,
            chunk_offset,
            live_objects: self.live_objects,
            live_bytes: self.live_bytes,
            depth: self.depth,
        };
        self.depth = self.depth.saturating_add(1);
        mark
    }

    /// Enters a nested region frame and pushes a 1-based mark token for C-ABI callers.
    pub fn enter_region_token(&mut self) -> u64 {
        let mark = self.enter_region();
        self.marks.push(mark);
        self.marks.len() as u64
    }

    /// Releases all allocations since `mark` in `O(1)`, returning `(freed_objects, freed_bytes)`.
    #[inline]
    pub fn leave_region(&mut self, mark: ArenaMark) -> (u64, u64) {
        let freed_objs = self.live_objects.saturating_sub(mark.live_objects);
        let freed_bytes = self.live_bytes.saturating_sub(mark.live_bytes);
        if mark.chunk_idx < self.chunks.len() {
            self.active_chunk = mark.chunk_idx;
            let cap = self.chunks[mark.chunk_idx].cap;
            self.chunks[mark.chunk_idx].used = mark.chunk_offset.min(cap);
        } else {
            self.active_chunk = 0;
        }
        self.live_objects = mark.live_objects;
        self.live_bytes = mark.live_bytes;
        self.depth = mark.depth;
        self.reset_count = self.reset_count.saturating_add(1);
        (freed_objs, freed_bytes)
    }

    /// Pops down to 1-based C-ABI `token` and releases in `O(1)`.
    pub fn leave_region_token(&mut self, token: u64) -> Option<(u64, u64)> {
        let idx = usize::try_from(token.checked_sub(1)?).ok()?;
        let mark = *self.marks.get(idx)?;
        self.marks.truncate(idx);
        Some(self.leave_region(mark))
    }

    /// Bump-allocates `aligned_bytes` and writes an arena-tagged [`RcHeader`].
    pub fn alloc_raw_header(
        &mut self,
        tag: ObjTag,
        len: u32,
        cap: u32,
        aligned_bytes: usize,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let ptr = self.bump_bytes(aligned_bytes)?.cast::<RcHeader>();
        let hdr = RcHeader {
            refcount: AtomicU64::new(RC_REGION_ARENA),
            tag,
            aux: 0,
            flags: REGION_ARENA_FLAG,
            len,
            cap,
            reserved: 0,
        };
        #[expect(
            unsafe_code,
            reason = "initializing freshly bump-allocated RcHeader in RegionArena"
        )]
        // SAFETY: `ptr` is 8-byte aligned, has `aligned_bytes >= HEADER_SIZE`, and is exclusively owned.
        unsafe {
            ptr.as_ptr().write(hdr)
        };
        self.live_objects = self.live_objects.saturating_add(1);
        self.live_bytes = self.live_bytes.saturating_add(aligned_bytes as u64);
        Ok(ptr)
    }

    fn bump_bytes(&mut self, aligned_bytes: usize) -> Result<NonNull<u8>, RtError> {
        if let Some(chunk) = self.chunks.get_mut(self.active_chunk)
            && let Some(p) = chunk.try_bump(aligned_bytes)
        {
            return Ok(p);
        }
        let mut next_idx = if self.chunks.is_empty() {
            0
        } else {
            self.active_chunk + 1
        };
        while next_idx < self.chunks.len() {
            self.chunks[next_idx].used = 0;
            if let Some(p) = self.chunks[next_idx].try_bump(aligned_bytes) {
                self.active_chunk = next_idx;
                return Ok(p);
            }
            next_idx += 1;
        }
        let mut fresh = ArenaChunk::alloc_new(self.chunk_bytes.max(aligned_bytes))?;
        let p = fresh.try_bump(aligned_bytes).ok_or(RtError::OutOfMemory {
            bytes: aligned_bytes,
        })?;
        self.active_chunk = self.chunks.len();
        self.chunks.push(fresh);
        Ok(p)
    }
}

/// Returns `true` iff `ptr` points to an object allocated inside a [`RegionArena`].
#[inline]
#[must_use]
pub fn is_region_arena_ptr(ptr: NonNull<RcHeader>) -> bool {
    RtHeap::rc_load_raw(ptr) == RC_REGION_ARENA
        || (RtHeap::header_flags_raw(ptr) & REGION_ARENA_FLAG) != 0
}

#[inline]
fn align_up(bytes: usize, align: usize) -> Result<usize, RtError> {
    let mask = align.saturating_sub(1);
    bytes
        .checked_add(mask)
        .map(|n| n & !mask)
        .ok_or(RtError::OutOfMemory { bytes })
}

impl RtHeap {
    #[inline]
    pub(crate) fn arena_mut(&mut self) -> &mut RegionArena {
        self.region_arena
            .get_or_insert_with(|| Box::new(RegionArena::new()))
    }

    /// Configures a custom backing chunk size for this heap's [`RegionArena`].
    pub fn set_arena_chunk_bytes(&mut self, chunk_bytes: usize) {
        self.region_arena = Some(Box::new(RegionArena::with_chunk_bytes(chunk_bytes)));
    }

    /// Returns currently live bytes inside this heap's [`RegionArena`].
    #[inline]
    #[must_use]
    pub fn arena_live_bytes(&self) -> u64 {
        self.region_arena
            .as_deref()
            .map_or(0, RegionArena::live_bytes)
    }

    /// Returns currently live objects inside this heap's [`RegionArena`].
    #[inline]
    #[must_use]
    pub fn arena_live_objects(&self) -> u64 {
        self.region_arena
            .as_deref()
            .map_or(0, RegionArena::live_objects)
    }

    /// Returns total `O(1)` region resets performed on this heap's [`RegionArena`].
    #[inline]
    #[must_use]
    pub fn arena_reset_count(&self) -> u64 {
        self.region_arena
            .as_deref()
            .map_or(0, RegionArena::reset_count)
    }

    /// Enters a scoped [`RegionArena`] frame and returns its [`ArenaMark`].
    #[inline]
    pub fn enter_region(&mut self) -> ArenaMark {
        self.arena_mut().enter_region()
    }

    /// Releases all [`RegionArena`] objects allocated since `mark` in `O(1)` time.
    #[inline]
    pub fn leave_region(&mut self, mark: ArenaMark) {
        if let Some(arena) = self.region_arena.as_deref_mut() {
            let (freed_objs, freed_bytes) = arena.leave_region(mark);
            self.credit_arena_release(freed_objs, freed_bytes);
        }
    }

    pub(crate) fn credit_arena_release(&mut self, freed_objs: u64, freed_bytes: u64) {
        self.stats.live_objects = self.stats.live_objects.saturating_sub(freed_objs);
        self.stats.live_bytes = self.stats.live_bytes.saturating_sub(freed_bytes);
        self.stats.total_frees = self.stats.total_frees.saturating_add(freed_objs);
        if let Some(sb) = &self.shared_budget {
            sb.credit(freed_bytes);
        }
    }

    /// Bump-allocates a [`RegionArena`] object enforcing `max_live_bytes` / `SharedMemBudget`.
    ///
    /// # Errors
    /// Returns [`RtError::OutOfMemory`] if `layout` overflows or the heap budget is exceeded.
    pub fn alloc_bump_obj(
        &mut self,
        tag: ObjTag,
        len: u32,
        cap: u32,
        bytes: usize,
    ) -> Result<NonNull<RcHeader>, RtError> {
        self.ensure_heap_id();
        let aligned = align_up(bytes.max(object_layout(tag, cap)?.size()), HEADER_ALIGN)?;
        let size_u64 = aligned as u64;
        let cur_live = self.budget_check_with_retire_relief(aligned)?;
        let ptr = match self.arena_mut().alloc_raw_header(tag, len, cap, aligned) {
            Ok(p) => p,
            Err(err) => {
                if let Some(sb) = &self.shared_budget {
                    sb.credit(size_u64);
                }
                return Err(err);
            }
        };
        self.stats.live_objects = self.stats.live_objects.saturating_add(1);
        self.stats.live_bytes = self.stats.live_bytes.saturating_add(size_u64);
        self.stats.total_allocs = self.stats.total_allocs.saturating_add(1);
        self.stats.total_alloc_bytes = self.stats.total_alloc_bytes.saturating_add(size_u64);
        self.stats.peak_live_bytes = self
            .stats
            .peak_live_bytes
            .max(cur_live.saturating_add(size_u64));
        Ok(ptr)
    }

    /// Allocates a zero-initialized [`ObjTag::FlatI64`] array of `len` elements in [`RegionArena`].
    ///
    /// # Errors
    /// Returns [`RtError::OutOfMemory`] if `len` overflows or exceeds the heap memory limit.
    pub fn alloc_arena_flat_i64(&mut self, len: usize) -> Result<Word, RtError> {
        let len_u32 = len_to_u32(len)?;
        let layout = object_layout(ObjTag::FlatI64, len_u32)?;
        let ptr = self.alloc_bump_obj(ObjTag::FlatI64, len_u32, len_u32, layout.size())?;
        if len > 0 {
            #[expect(
                unsafe_code,
                reason = "zero-initializing bump-allocated FlatI64 payload"
            )]
            // SAFETY: `ptr` has `HEADER_SIZE + len * 8` exclusively owned bytes at offset 24.
            unsafe {
                std::ptr::write_bytes(
                    ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<i64>(),
                    0,
                    len,
                );
            }
        }
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates an [`ObjTag::Tuple`] copying `elems` inside [`RegionArena`] with zero RC traffic.
    ///
    /// # Errors
    /// Returns [`RtError::OutOfMemory`] if `elems.len()` overflows or exceeds the heap memory limit.
    pub fn alloc_arena_tuple(&mut self, elems: &[Word]) -> Result<Word, RtError> {
        let len_u32 = len_to_u32(elems.len())?;
        let layout = object_layout(ObjTag::Tuple, len_u32)?;
        let ptr = self.alloc_bump_obj(ObjTag::Tuple, len_u32, len_u32, layout.size())?;
        if !elems.is_empty() {
            Self::write_words_at(ptr, elems);
        }
        Ok(Self::word_from_ptr(ptr))
    }

    #[inline]
    pub(crate) fn reject_arena_rc_ptr(&mut self, ptr: NonNull<RcHeader>) -> Result<(), RtError> {
        if is_region_arena_ptr(ptr) {
            self.unique_poison_trips = self.unique_poison_trips.saturating_add(1);
            return Err(RtError::RefCount {
                reason: "poisoned-heap guard: RC release called on RegionArena object",
            });
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn reject_arena_rc_word(&mut self, word: Word) -> Result<(), RtError> {
        if !word.is_scalar()
            && let Ok(ptr) = Self::ptr_of(word)
        {
            self.reject_arena_rc_ptr(ptr)?;
        }
        Ok(())
    }
}

#[path = "region_arena_abi.rs"]
mod region_arena_abi;
pub use region_arena_abi::*;

#[cfg(test)]
mod unit_tests {
    use super::*;
    use crate::heap::budget::SharedMemBudget;
    use std::sync::Arc;

    #[test]
    fn shared_budget_credit_and_align_overflow() {
        let mut a = RegionArena::with_chunk_bytes(64);
        assert!(a.alloc_raw_header(ObjTag::Tuple, 0, 0, usize::MAX).is_err());
        assert!(
            a.alloc_raw_header(ObjTag::Tuple, 0, 0, isize::MAX as usize - 6)
                .is_err()
        );
        let sb = SharedMemBudget::new(256);
        let mut heap = RtHeap::new();
        heap.set_shared_budget(Arc::clone(&sb));
        let m = heap.enter_region();
        let _ = heap.alloc_arena_flat_i64(8).unwrap();
        assert!(sb.remaining() < 256);
        heap.leave_region(m);
        assert_eq!(sb.remaining(), 256);
        let huge_sb = SharedMemBudget::new(u64::MAX);
        let mut h2 = RtHeap::new();
        h2.set_shared_budget(huge_sb);
        assert!(
            h2.alloc_bump_obj(ObjTag::Tuple, 0, 0, isize::MAX as usize - 6)
                .is_err()
        );
    }
}
