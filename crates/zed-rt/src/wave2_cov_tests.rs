//! Targeted in-crate tests for `pub(crate)` items in `zed-rt` unreachable from `tests/`.

use crate::abi_gen_patch::{NoopUpdate, patch_err_atom};
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::keypath_shard::compute_keypath_shard;
use crate::owned::OwnedWord;
use crate::patch::{HeapUpdateFn, PatchError};
use crate::word::{Word, builtin_atom};

#[test]
fn pub_crate_abi_gen_patch_and_keypath_shard_helpers() {
    let mut heap = RtHeap::new();
    let upd = NoopUpdate;
    let res = upd.apply_heap_update(&mut heap, &OwnedWord::int(0));
    assert!(matches!(
        res,
        Err(RtError::TagMismatch {
            expected: ObjTag::Closure,
            actual: ObjTag::Tuple
        })
    ));
    assert_eq!(
        patch_err_atom(&PatchError::RankLevelInsertDelete, 0x7777).as_atom(),
        Some(0x7777)
    );
    assert_eq!(
        patch_err_atom(&PatchError::SeqPatchInsertRejected, 0x7778).as_atom(),
        Some(0x7778)
    );
    assert_eq!(
        patch_err_atom(&PatchError::DuplicateEditRank, 0x7779).as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(compute_keypath_shard(&heap, Word::int(1), 1, 0), Ok(0));
}

#[test]
fn reuse_blocks_tuple2_slab_for_non_tuple_and_preserves_new_flags() {
    let mut heap = RtHeap::new();
    let slab_pair = heap
        .alloc_raw(crate::RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: crate::pair_slab::TUPLE2_SLAB_FLAG,
            len: 0,
            cap: 2,
            reserved: 0,
        })
        .expect("alloc slab pair");
    let pair = RtHeap::word_from_ptr(slab_pair);
    let reused = heap
        .try_reuse_or_alloc(
            pair,
            crate::RcHeader {
                refcount: std::sync::atomic::AtomicU64::new(1),
                tag: ObjTag::Array,
                aux: 0,
                flags: 0,
                len: 0,
                cap: 2,
                reserved: 0,
            },
            |_ptr| {},
        )
        .expect("alloc fallback");
    assert_eq!(
        heap.stats().total_reuses,
        0,
        "must not reuse tuple2 slab for Array"
    );
    #[expect(unsafe_code, reason = "unit test releasing local RtHeap allocation")]
    // SAFETY: `reused` is a live allocation owned by `heap`.
    let _ = unsafe { heap.dec_rc(reused) };

    // Positive path: reusing a TUPLE2_SLAB_FLAG pair as a Tuple(cap=2, flags=0) reuses in place
    // and preserves TUPLE2_SLAB_FLAG.
    let slab_pair2 = heap
        .alloc_raw(crate::RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: crate::pair_slab::TUPLE2_SLAB_FLAG,
            len: 0,
            cap: 2,
            reserved: 0,
        })
        .expect("alloc slab pair 2");
    let pair2 = RtHeap::word_from_ptr(slab_pair2);
    let reused2 = heap
        .try_reuse_or_alloc(
            pair2,
            crate::RcHeader {
                refcount: std::sync::atomic::AtomicU64::new(1),
                tag: ObjTag::Tuple,
                aux: 0,
                flags: 0,
                len: 0,
                cap: 2,
                reserved: 0,
            },
            |_ptr| {},
        )
        .expect("in-place tuple2 slab reuse");
    assert_eq!(heap.stats().total_reuses, 1);
    #[expect(unsafe_code, reason = "unit test releasing local RtHeap allocation")]
    // SAFETY: `reused2` is a live allocation owned by `heap`.
    let _ = unsafe { heap.dec_rc(reused2) };
    assert!(heap.total_alloc_bytes() > 0);
    assert!(heap.memory_limit().is_none());
    assert!(heap.reserve_host_bytes(0).is_ok());
    assert!(heap.reserve_host_bytes(64).is_ok());
    heap.release_host_bytes(64);
    // Scalar `old` path in try_reuse_or_alloc.
    let from_scalar = heap
        .try_reuse_or_alloc(
            Word::int(42),
            crate::RcHeader {
                refcount: std::sync::atomic::AtomicU64::new(1),
                tag: ObjTag::Tuple,
                aux: 0,
                flags: 0,
                len: 0,
                cap: 2,
                reserved: 0,
            },
            |_ptr| {},
        )
        .expect("alloc from scalar");
    #[expect(unsafe_code, reason = "unit test releasing local RtHeap allocation")]
    // SAFETY: `from_scalar` is a live allocation owned by `heap`.
    let _ = unsafe { heap.dec_rc(from_scalar) };
    assert_eq!(heap.live_objects(), 0);
}
