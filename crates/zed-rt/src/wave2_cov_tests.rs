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

#[test]
fn heap_edge_reuse_budget_and_refcount_guards() {
    let mut lim = RtHeap::with_memory_limit(16);
    assert_eq!(lim.memory_limit(), Some(16));
    assert!(lim.check_budget(8).is_ok());
    assert!(matches!(
        lim.check_budget(32),
        Err(RtError::OutOfMemory { bytes: 32 })
    ));
    assert!(matches!(
        lim.reserve_host_bytes(32),
        Err(RtError::OutOfMemory { bytes: 32 })
    ));

    let mut heap = RtHeap::new();
    assert!(!heap.is_unique_inner(Word::int(7)));
    assert_eq!(heap.refcount_inner(Word::int(7)), Ok(0));
    assert!(heap.inc_rc_inner(Word::int(7)).is_ok());

    // Normal flags == 0 reuse hits old_flags == 0 path; non-slab flags == 99 rejects reuse.
    let plain = heap
        .alloc_raw(crate::RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 2,
            reserved: 0,
        })
        .expect("alloc plain");
    let plain_w = RtHeap::word_from_ptr(plain);
    let reused_plain = heap
        .try_reuse_or_alloc(
            plain_w,
            crate::RcHeader {
                refcount: std::sync::atomic::AtomicU64::new(1),
                tag: ObjTag::Tuple,
                aux: 0,
                flags: 0,
                len: 0,
                cap: 2,
                reserved: 0,
            },
            |_| {},
        )
        .expect("reuse plain");
    assert_eq!(heap.stats().total_reuses, 1);

    // Immortal RC and RC_COUNT_MASK overflow fail-closed guards.
    let imm = heap
        .alloc_raw(crate::RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(crate::heap::RC_FRAME_IMMORTAL),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 2,
            reserved: 0,
        })
        .expect("alloc immortal");
    let imm_w = RtHeap::word_from_ptr(imm);
    assert!(heap.inc_rc_inner(imm_w).is_ok());
    heap.retain_live(imm_w);

    #[expect(
        unsafe_code,
        reason = "unit test mutating local RcHeader refcount to test overflow guard and cleanup"
    )]
    // SAFETY: `imm` and `reused_plain` are live local allocations uniquely owned by `heap`.
    unsafe {
        imm.as_ref().refcount.store(
            crate::heap_atomic::RC_COUNT_MASK,
            std::sync::atomic::Ordering::Relaxed,
        );
        assert!(matches!(
            heap.inc_rc_inner(imm_w),
            Err(RtError::RefCount { .. })
        ));
        imm.as_ref()
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        let _ = heap.dec_rc(imm_w);
        let _ = heap.dec_rc(reused_plain);
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test exercising raw-Word record allocation, lookup, and C-ABI cleanup"
)]
fn wave3_record_inline_and_heap_canonicalize_cov() {
    let mut ctx = crate::RtContext::new(256);
    // SAFETY: All record inputs are scalar Words and all allocated records belong to `ctx.heap`.
    unsafe {
        let small_unsorted = [
            (5u32, Word::int(50)),
            (1, Word::int(10)),
            (5, Word::int(55)),
            (3, Word::int(30)),
        ];
        let r_small = ctx
            .heap
            .alloc_record(&small_unsorted)
            .expect("small unsorted");
        assert_eq!(
            ctx.heap.record_get(r_small, 5).expect("get 5"),
            Word::int(55)
        );
        assert_eq!(
            ctx.heap.record_get(r_small, 1).expect("get 1"),
            Word::int(10)
        );

        let large_sorted: Vec<(u32, Word)> =
            (0..20u32).map(|k| (k, Word::int(i64::from(k)))).collect();
        let r_ls = ctx.heap.alloc_record(&large_sorted).expect("large sorted");
        assert_eq!(
            ctx.heap.record_get(r_ls, 19).expect("get 19"),
            Word::int(19)
        );

        let mut large_unsorted: Vec<(u32, Word)> = (0..20u32)
            .rev()
            .map(|k| (k, Word::int(i64::from(k))))
            .collect();
        large_unsorted.push((7, Word::int(777)));
        let r_lu = ctx
            .heap
            .alloc_record(&large_unsorted)
            .expect("large unsorted");
        assert_eq!(ctx.heap.record_get(r_lu, 7).expect("get 7"), Word::int(777));

        let owned_u = [Word::atom(3), Word::int(30), Word::atom(1), Word::int(10)];
        let r_ou = ctx
            .heap
            .alloc_record_sorted_owned(&owned_u)
            .expect("owned ok")
            .expect("owned unique");
        assert_eq!(ctx.heap.record_get(r_ou, 1).expect("get 1"), Word::int(10));
        let owned_dup = [Word::atom(2), Word::int(20), Word::atom(2), Word::int(22)];
        assert_eq!(
            ctx.heap
                .alloc_record_sorted_owned(&owned_dup)
                .expect("dup ok"),
            None
        );
        let owned_big: Vec<Word> = (0..18u32)
            .rev()
            .flat_map(|k| [Word::atom(k), Word::int(i64::from(k))])
            .collect();
        assert_eq!(
            ctx.heap
                .alloc_record_sorted_owned(&owned_big)
                .expect("big ok"),
            None
        );

        let small_fields = [
            crate::RecordField::new(2, Word::int(20)),
            crate::RecordField::new(0, Word::int(10)),
        ];
        let r_abi_s = crate::abi_objects::zed_rt_record_new(
            &mut ctx,
            small_fields.as_ptr(),
            small_fields.len(),
        );
        let large_fields: Vec<crate::RecordField> = (0..18u32)
            .rev()
            .map(|k| crate::RecordField::new(k, Word::int(i64::from(k))))
            .collect();
        let r_abi_l = crate::abi_objects::zed_rt_record_new(
            &mut ctx,
            large_fields.as_ptr(),
            large_fields.len(),
        );
        for w in [r_small, r_ls, r_lu, r_ou, r_abi_s, r_abi_l] {
            ctx.heap.dec_rc(w).expect("dec");
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
