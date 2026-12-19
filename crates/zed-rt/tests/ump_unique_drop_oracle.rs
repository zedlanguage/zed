//! Soundness, poisoned-heap `rc == 1` oracle, and C-ABI tests for UMP-1B-RT
//! (`crates/zed-rt/src/heap_unique_drop.rs`).

use std::error::Error;

use zed_rt::abi::{
    zed_rt_array_new, zed_rt_assert_unique, zed_rt_ctx_free_checked, zed_rt_ctx_new, zed_rt_dec_rc,
    zed_rt_drop_unique, zed_rt_drop_unique_checked, zed_rt_inc_rc, zed_rt_set_assert_unique,
    zed_rt_str_new, zed_rt_tuple_new, zed_rt_unique_poison_trips,
};
use zed_rt::{RtError, RtHeap, Word, builtin_atom};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn drop_unique_frees_scalars_leaves_tuple2_cyclic_and_retire_queue_cleanly() -> TestRes {
    let mut heap = RtHeap::new();
    assert!(!heap.assert_unique_poison());
    assert_eq!(heap.unique_poison_trips(), 0);
    heap.set_assert_unique_poison(true);
    assert!(heap.assert_unique_poison());

    // 1. Scalar no-op for both assert_unique and drop_unique.
    assert!(heap.assert_unique_inner(Word::int(42))?);
    heap.drop_unique_inner(Word::int(42))?;

    // 2. Acyclic leaf (RopeLeaf string) + flat slab recycle (FlatI64).
    let s1 = heap.alloc_rope_str("unique_leaf_payload_longer_than_inline_cap")?;
    assert!(heap.assert_unique_inner(s1)?);
    heap.drop_unique_inner(s1)?;
    assert_eq!(heap.live_objects(), 0);

    let flat = heap.alloc_flat_i64(&[1, 2, 3, 4], 4)?;
    assert!(heap.assert_unique_inner(flat)?);
    heap.drop_unique_inner(flat)?;
    assert_eq!(heap.live_objects(), 0);

    // 3. Shallow Tuple(2) fast path.
    #[expect(unsafe_code, reason = "allocating raw-Word tuple on test heap")]
    // SAFETY: Scalar elements require no heap ownership preconditions.
    let t2 = unsafe { heap.alloc_tuple(&[Word::int(10), Word::int(20)]) }?;
    heap.drop_unique_inner(t2)?;
    assert_eq!(heap.live_objects(), 0);

    // 4. Cyclic container (nested Array of Tuples of Strings) drained via IntrusiveDropQueue.
    //    `alloc_tuple`/`alloc_array` retain child words, so release local handles to leave rc == 1.
    let inner_s = heap.alloc_rope_str("nested_unique_child_string_for_queue")?;
    #[expect(
        unsafe_code,
        reason = "allocating nested raw-Word tuple and array and releasing local child handles"
    )]
    // SAFETY: `inner_s` and `inner_t` are retained by their enclosing containers before local dec_rc.
    let outer_a = unsafe {
        let inner_t = heap.alloc_tuple(&[inner_s, Word::int(7), Word::int(8)])?;
        heap.dec_rc(inner_s)?;
        let arr = heap.alloc_array(&[inner_t, Word::int(9)])?;
        heap.dec_rc(inner_t)?;
        arr
    };
    assert!(heap.live_objects() >= 3);
    heap.drop_unique_inner(outer_a)?;
    assert_eq!(heap.live_objects(), 0);

    // 5. Bounded retire_quantum > 0 fallback preserves teardown cleanly.
    heap.set_retire_quantum(4);
    let q_s = heap.alloc_rope_str("retired_unique_string_payload_for_quantum")?;
    heap.drop_unique_inner(q_s)?;
    let _ = heap.retire_heartbeat_step(None, true, 64)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn poisoned_heap_oracle_catches_shared_and_atomic_without_corrupting() -> TestRes {
    let mut heap = RtHeap::new();
    heap.set_assert_unique_poison(true);

    // Shared object (rc == 2) MUST trip both assert_unique_inner and drop_unique_inner without freeing!
    let s = heap.alloc_rope_str("shared_payload_must_not_be_freed_by_drop_unique")?;
    #[expect(unsafe_code, reason = "retaining live Word on test heap")]
    // SAFETY: `s` is a live handle allocated by `heap`.
    unsafe {
        heap.inc_rc(s)?;
    }
    assert!(matches!(
        heap.assert_unique_inner(s),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), 1);
    assert!(matches!(
        heap.drop_unique_inner(s),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), 2);
    // Object is still safely live with rc == 2! Release cleanly via normal dec_rc twice.
    assert_eq!(heap.live_objects(), 1);
    #[expect(unsafe_code, reason = "releasing live Word owned by test heap")]
    // SAFETY: `s` holds refcount 2 on `heap`; dropping twice reaches 0 cleanly.
    unsafe {
        heap.dec_rc(s)?;
        heap.dec_rc(s)?;
    }
    assert_eq!(heap.live_objects(), 0);

    // Atomically promoted object (RC_ATOMIC_BIT set) MUST also trip the unique oracle!
    let a = heap.alloc_rope_str("atomic_promoted_payload_cannot_be_unique")?;
    #[expect(unsafe_code, reason = "promoting live Word to atomic RC on test heap")]
    // SAFETY: `a` is a live handle allocated by `heap`.
    unsafe {
        heap.promote_rc_atomic(a)?;
    }
    assert!(matches!(
        heap.assert_unique_inner(a),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), 3);
    #[expect(unsafe_code, reason = "releasing live atomic Word owned by test heap")]
    // SAFETY: `a` holds atomic refcount 1 on `heap`.
    unsafe {
        heap.dec_rc(a)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn c_abi_unique_drop_and_poison_oracle_entrypoints_work_and_guard_null() {
    #[expect(
        unsafe_code,
        reason = "testing C-ABI zed_rt_drop_unique and poisoned-heap oracle entrypoints"
    )]
    // SAFETY: Every pointer passed below is either null (explicitly tested) or owned by `ctx`.
    unsafe {
        // Null ctx guards must fail safely without UB.
        zed_rt_drop_unique(std::ptr::null_mut(), Word::unit());
        zed_rt_set_assert_unique(std::ptr::null_mut(), 1);
        assert_eq!(zed_rt_assert_unique(std::ptr::null_mut(), Word::unit()), 0);
        assert_eq!(zed_rt_unique_poison_trips(std::ptr::null()), 0);
        assert_eq!(
            zed_rt_drop_unique_checked(std::ptr::null_mut(), Word::unit()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        let ctx = zed_rt_ctx_new(0);
        zed_rt_set_assert_unique(ctx, 1);

        let bytes = b"c_abi_unique_drop_test_string_payload";
        let s = zed_rt_str_new(ctx, bytes.as_ptr(), bytes.len());
        assert_eq!(zed_rt_assert_unique(ctx, s), 1);
        assert_eq!(zed_rt_drop_unique_checked(ctx, s), Word::unit());

        let elems = [Word::int(1), Word::int(2), Word::int(3)];
        let arr = zed_rt_array_new(ctx, elems.as_ptr(), elems.len());
        zed_rt_inc_rc(ctx, arr);
        // Shared rc == 2 trips checked drop and increments poison trips without freeing.
        assert_eq!(zed_rt_assert_unique(ctx, arr), 0);
        assert_eq!(
            zed_rt_drop_unique_checked(ctx, arr),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_unique_poison_trips(ctx), 2);
        zed_rt_dec_rc(ctx, arr);
        // Now rc == 1 again: unchecked fast-path zed_rt_drop_unique succeeds cleanly!
        zed_rt_drop_unique(ctx, arr);
        // FlatSlab dead-node UAF guard on zed_rt_drop_unique_checked must fail closed!
        let f_arr = (*ctx)
            .heap
            .alloc_flat_i64(&[1, 2, 3, 4], 4)
            .expect("alloc flat");
        zed_rt_dec_rc(ctx, f_arr);
        assert_eq!(
            zed_rt_drop_unique_checked(ctx, f_arr),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_unique_poison_trips(ctx), 3);

        let tup_elems = [Word::int(9), Word::int(10)];
        let tup = zed_rt_tuple_new(ctx, tup_elems.as_ptr(), tup_elems.len());
        zed_rt_drop_unique(ctx, tup);

        assert_eq!(zed_rt_ctx_free_checked(ctx), 0);
    }
}

#[test]
fn drain_freelists_releases_slab_and_tuple2_caches_cleanly() -> TestRes {
    let mut heap = RtHeap::new();
    let flat = heap.alloc_flat_i64(&[10, 20, 30, 40], 4)?;
    heap.drop_unique_inner(flat)?;
    #[expect(unsafe_code, reason = "allocating raw-Word tuple on test heap")]
    // SAFETY: Scalar elements require no heap ownership preconditions.
    let t2 = unsafe { heap.alloc_tuple(&[Word::int(1), Word::int(2)]) }?;
    heap.drop_unique_inner(t2)?;
    assert_eq!(heap.live_objects(), 0);

    heap.drain_freelists();
    assert_eq!(heap.live_objects(), 0);

    let flat2 = heap.alloc_flat_i64(&[50, 60, 70, 80], 4)?;
    heap.drop_unique_inner(flat2)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
