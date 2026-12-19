//! Per-[`RtHeap`] zero-leak freelist pool for small flat arrays (`1 <= cap <= 64`,
//! [`ObjTag::FlatI64`] / [`ObjTag::FlatF64`], `#![forbid(unsafe_code)]`).
//!
//! # Exact-Capacity Buckets
//! Small non-empty flat arrays (`1 <= cap <= 64`) are pooled by exact element
//! capacity (`64` buckets, zero rounding, zero change to `header.cap`,
//! `live_bytes()`, or `max_live_bytes` OOM behavior).
//!
//! Because [`ObjTag::FlatI64`] and [`ObjTag::FlatF64`] share the exact same
//! `[RcHeader (24 B) | [u64; cap]]` layout, freed blocks of either tag recycle
//! in `O(1)` through [`IntrusiveDropQueue`] with zero extra allocator metadata:
//! - Pooled blocks are NOT counted in `live_objects()` or `live_bytes()`.
//! - Popping from the pool happens only AFTER `max_live_bytes` budget checks
//!   succeed (so OOM never leaks a pooled block), and the caller overwrites the
//!   entire 24-byte [`RcHeader`] (`refcount = 1`, `tag`, `len`, `cap`,
//!   `flags = 0`) so zero stale header bytes survive reuse.
//! - Dropping [`RtHeap`] drains every bucket and frees every pooled block.

#![forbid(unsafe_code)]

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader};
use crate::heap_raw::{HEADER_SIZE, object_layout};
use crate::iter_drop::IntrusiveDropQueue;
use crate::iter_drop_raw::dealloc_dead_node;

/// Maximum flat-array element capacity eligible for freelist pooling.
pub const FLAT_SLAB_MAX_CAP: u32 = 64;

/// Number of exact-capacity buckets (`cap = 1..=64`).
const BUCKET_COUNT: usize = FLAT_SLAB_MAX_CAP as usize;

/// Maximum number of dead blocks retained per exact capacity bucket.
const BUCKET_POOL_LIMIT: usize = 64;

/// Returns the bucket index for an exact flat-array capacity (`1 <= cap <= 64`).
#[cfg(test)]
#[inline]
pub(crate) const fn bucket_for_cap(cap: u32) -> Option<usize> {
    if cap == 0 || cap > FLAT_SLAB_MAX_CAP {
        None
    } else {
        Some((cap - 1) as usize)
    }
}

/// Returns the bucket index for an exact freed flat-array byte size.
#[inline(always)]
pub(crate) const fn bucket_for_size(bytes: usize) -> Option<usize> {
    let delta = bytes.wrapping_sub(HEADER_SIZE + 8);
    if (delta & 7) != 0 {
        return None;
    }
    let bucket = delta >> 3;
    if bucket < BUCKET_COUNT {
        Some(bucket)
    } else {
        None
    }
}

/// Single exact-size `FlatSlab` bucket storing dead nodes with bit-62 tagged intrusive links.
#[derive(Debug, Default)]
struct SlabBucket {
    head: Option<NonNull<RcHeader>>,
    len: usize,
}

impl SlabBucket {
    const fn new() -> Self {
        Self { head: None, len: 0 }
    }
    const fn is_empty(&self) -> bool {
        self.head.is_none()
    }
    const fn len(&self) -> usize {
        self.len
    }
    #[inline(always)]
    fn push_dead(&mut self, ptr: NonNull<RcHeader>) {
        crate::rc_fast::slab_push_dead(&mut self.head, &mut self.len, ptr);
    }
    #[inline(always)]
    fn pop_dead(&mut self) -> Option<NonNull<RcHeader>> {
        crate::rc_fast::slab_pop_dead(&mut self.head, &mut self.len)
    }
}

/// Per-[`RtHeap`] intrusive freelist pool for small `FlatI64` / `FlatF64` blocks.
#[derive(Debug)]
pub(crate) struct FlatSlab {
    buckets: [SlabBucket; BUCKET_COUNT],
}

impl Default for FlatSlab {
    fn default() -> Self {
        Self::new()
    }
}

impl FlatSlab {
    /// Creates an empty pool with zero allocations (`const`-constructible for `RtHeap::new`).
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            buckets: [const { SlabBucket::new() }; BUCKET_COUNT],
        }
    }

    /// Pops a recycled block matching `(tag, cap, layout_size)` after budget checks pass.
    /// Every `object_layout` shares `HEADER_ALIGN == 8`, so any 8-byte-multiple block
    /// up to `HEADER_SIZE + FLAT_SLAB_MAX_CAP * 8` bytes recycles safely across tags.
    #[inline(always)]
    pub(crate) fn pop_recycled(
        &mut self,
        tag: ObjTag,
        cap: u32,
        layout_size: usize,
        tuple2_free: &mut IntrusiveDropQueue,
    ) -> Option<NonNull<RcHeader>> {
        if tag == ObjTag::Tuple
            && cap == 2
            && let Some(p) = tuple2_free.pop_dead()
        {
            return Some(p);
        }
        let bucket = bucket_for_size(layout_size)?;
        self.buckets[bucket].pop_dead()
    }

    /// Attempts to recycle any dead 8-byte-aligned block into its exact-size pool.
    /// Returns `true` if retained in the pool, `false` if the caller must `dealloc`.
    /// Fast-path recycle for `FlatI64`/`FlatF64` blocks given exact `cap` (`1 <= cap <= 64`).
    #[inline(always)]
    pub(crate) fn try_recycle_flat_cap(&mut self, ptr: NonNull<RcHeader>, cap: u32) -> bool {
        let bucket = cap.wrapping_sub(1) as usize;
        if bucket < BUCKET_COUNT && self.buckets[bucket].len() < BUCKET_POOL_LIMIT {
            self.buckets[bucket].push_dead(ptr);
            return true;
        }
        false
    }

    #[inline(always)]
    pub(crate) fn try_recycle(
        &mut self,
        ptr: NonNull<RcHeader>,
        tag: ObjTag,
        layout_size: usize,
    ) -> bool {
        if matches!(tag, ObjTag::PMap | ObjTag::PSet)
            || (tag == ObjTag::Tuple
                && layout_size == HEADER_SIZE + 2 * std::mem::size_of::<crate::Word>())
        {
            return false;
        }
        let Some(bucket) = bucket_for_size(layout_size) else {
            return false;
        };
        if self.buckets[bucket].len() >= BUCKET_POOL_LIMIT {
            return false;
        }
        self.buckets[bucket].push_dead(ptr);
        true
    }

    /// Deterministically deallocates every pooled block (called from `RtHeap::drop`).
    pub(crate) fn drain_dealloc(&mut self) {
        for (bucket, pool) in self.buckets.iter_mut().enumerate() {
            if pool.is_empty() {
                continue;
            }
            let cap = (bucket as u32) + 1;
            if let Ok(layout) = object_layout(ObjTag::FlatI64, cap) {
                while let Some(ptr) = pool.pop_dead() {
                    dealloc_dead_node(ptr, layout);
                }
            }
        }
    }

    /// Drains `tuple2_free` on `RtHeap::drop`.
    pub(crate) fn drain_tuple2(&self, tuple2_free: &mut IntrusiveDropQueue) {
        if let Ok(layout) = object_layout(ObjTag::Tuple, 2) {
            while let Some(ptr) = tuple2_free.pop_dead() {
                dealloc_dead_node(ptr, layout);
            }
        }
    }

    /// Total number of blocks currently cached across all buckets (for tests/diagnostics).
    #[cfg(test)]
    pub(crate) fn pooled_len(&self) -> usize {
        self.buckets.iter().map(SlabBucket::len).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::{RtError, RtHeap};

    #[test]
    fn bucket_mapping_covers_all_classes_and_boundaries() {
        assert_eq!(bucket_for_cap(0), None);
        assert_eq!(bucket_for_cap(1), Some(0));
        assert_eq!(bucket_for_cap(21), Some(20));
        assert_eq!(bucket_for_cap(64), Some(63));
        assert_eq!(bucket_for_cap(65), None);

        assert_eq!(bucket_for_size(HEADER_SIZE), None);
        assert_eq!(bucket_for_size(HEADER_SIZE + 4), None);
        assert_eq!(bucket_for_size(HEADER_SIZE + 8), Some(0));
        assert_eq!(bucket_for_size(HEADER_SIZE + 21 * 8), Some(20));
        assert_eq!(bucket_for_size(HEADER_SIZE + 64 * 8), Some(63));
        assert_eq!(bucket_for_size(HEADER_SIZE + 65 * 8), None);
        assert_eq!(FlatSlab::default().pooled_len(), 0);
    }

    #[test]
    fn flat_slab_recycles_cross_tag_preserves_live_objects_and_drains_on_drop() {
        let mut heap = RtHeap::new();
        for cap in [1usize, 6, 21, 64] {
            let a = heap
                .alloc_array_with_capacity(crate::ARRAY_PREALLOC_FLAT_I64, cap)
                .expect("alloc i64");
            let a_ptr = a.payload();
            assert_eq!(heap.stats().live_bytes, (HEADER_SIZE + cap * 8) as u64);
            assert_eq!(heap.live_objects(), 1);
            heap.release_live(a);
            assert_eq!(heap.live_objects(), 0);
            assert!(heap.flat_slab.pooled_len() >= 1);

            // Cross-tag reuse: FlatF64 of same exact cap pops the recycled block!
            let b = heap
                .alloc_array_with_capacity(crate::ARRAY_PREALLOC_FLAT_F64, cap)
                .expect("alloc f64");
            assert_eq!(b.payload(), a_ptr);
            assert_eq!(heap.stats().live_bytes, (HEADER_SIZE + cap * 8) as u64);
            assert_eq!(heap.live_objects(), 1);
            assert_eq!(heap.refcount_inner(b).expect("rc"), 1);
            heap.release_live(b);
            assert_eq!(heap.live_objects(), 0);
        }
        // Oversized (> 64) bypasses slab cleanly.
        let big = heap
            .alloc_array_with_capacity(crate::ARRAY_PREALLOC_FLAT_I64, 100)
            .expect("alloc big");
        let before = heap.flat_slab.pooled_len();
        heap.release_live(big);
        assert_eq!(heap.flat_slab.pooled_len(), before);
        assert_eq!(heap.live_objects(), 0);
        drop(heap);
    }

    #[test]
    fn flat_slab_respects_pool_limit_and_memory_budget_oom() {
        let mut heap = RtHeap::new();
        let mut live = Vec::with_capacity(BUCKET_POOL_LIMIT + 4);
        for _ in 0..(BUCKET_POOL_LIMIT + 4) {
            live.push(
                heap.alloc_array_with_capacity(crate::ARRAY_PREALLOC_FLAT_I64, 4)
                    .expect("alloc"),
            );
        }
        for w in live {
            heap.release_live(w);
        }
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.flat_slab.pooled_len(), BUCKET_POOL_LIMIT);

        // Exact budget (48 B for cap=3) succeeds, and OOM never leaks a pooled block.
        let mut tight = RtHeap::with_memory_limit(48);
        let ok = tight
            .alloc_array_with_capacity(crate::ARRAY_PREALLOC_FLAT_I64, 3)
            .expect("exact 48B fits");
        tight.release_live(ok);
        assert_eq!(tight.flat_slab.pooled_len(), 1);
        let ok2 = tight
            .alloc_array_with_capacity(crate::ARRAY_PREALLOC_FLAT_I64, 3)
            .expect("reused 48B fits");
        assert_eq!(tight.live_objects(), 1);
        let err = tight.alloc_array_with_capacity(crate::ARRAY_PREALLOC_FLAT_I64, 3);
        assert!(matches!(err, Err(RtError::OutOfMemory { .. })));
        tight.release_live(ok2);
        assert_eq!(tight.live_objects(), 0);
    }

    #[test]
    fn alloc_flat_from_words_covers_large_vec_and_mixed_bailout() {
        let mut heap = RtHeap::new();
        let n = (FLAT_SLAB_MAX_CAP as usize) + 6;
        let ints: Vec<crate::Word> = (0..n).map(|i| crate::Word::int(i as i64)).collect();
        let flat = heap
            .alloc_flat_from_words_inner(&ints)
            .expect("large flat ok")
            .expect("homogeneous ints");
        heap.release_live(flat);
        assert_eq!(heap.live_objects(), 0);

        let mut mixed = ints;
        mixed[n - 1] = crate::Word::bool(true);
        assert_eq!(
            heap.alloc_flat_from_words_inner(&mixed)
                .expect("mixed returns None"),
            None
        );
        let small_mixed = [crate::Word::int(1), crate::Word::bool(false)];
        assert_eq!(
            heap.alloc_flat_from_words_inner(&small_mixed)
                .expect("small mixed returns None"),
            None
        );
        assert_eq!(heap.live_objects(), 0);
    }

    #[test]
    fn flat_slab_recycles_records_arrays_and_tuples() {
        let mut heap = RtHeap::new();
        let r1 = heap
            .alloc_record_inner(&[(1, crate::Word::int(10)), (2, crate::Word::int(20))])
            .expect("rec1");
        let r1_ptr = r1.payload();
        heap.release_live(r1);
        assert_eq!(heap.live_objects(), 0);
        assert!(heap.flat_slab.pooled_len() >= 1);
        let r2 = heap
            .alloc_record_inner(&[(3, crate::Word::int(30)), (4, crate::Word::int(40))])
            .expect("rec2");
        assert_eq!(
            r2.payload(),
            r1_ptr,
            "2-field record must recycle from FlatSlab"
        );
        heap.release_live(r2);

        let t2 = heap
            .alloc_tuple_inner(&[crate::Word::int(1), crate::Word::int(2)])
            .expect("t2");
        heap.release_live(t2);
        let t2b = heap
            .alloc_tuple_inner(&[crate::Word::int(3), crate::Word::int(4)])
            .expect("t2b");
        heap.release_live(t2b);

        let t3 = heap
            .alloc_tuple_inner(&[
                crate::Word::int(1),
                crate::Word::int(2),
                crate::Word::int(3),
            ])
            .expect("t3");
        let t3_ptr = t3.payload();
        heap.release_live(t3);
        let t3b = heap
            .alloc_tuple_inner(&[
                crate::Word::int(4),
                crate::Word::int(5),
                crate::Word::int(6),
            ])
            .expect("t3b");
        assert_eq!(t3b.payload(), t3_ptr, "3-tuple must recycle from FlatSlab");
        heap.release_live(t3b);
        assert_eq!(heap.live_objects(), 0);
        // Also exercise RtHeap::is_unique and shared_budget credit on heap release.
        let mut sb_heap = RtHeap::new();
        sb_heap.shared_budget = Some(crate::heap::budget::SharedMemBudget::new(1 << 20));
        let t3 = sb_heap
            .alloc_tuple_inner(&[
                crate::Word::int(1),
                crate::Word::int(2),
                crate::Word::int(3),
            ])
            .expect("t3");
        sb_heap.release_live(t3);
        assert_eq!(sb_heap.live_objects(), 0);
    }
}
