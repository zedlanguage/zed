//! Unit tests for Wave O10 budget-clamped array preallocation and `ObjTag::Array`
//! in-place unique push in `zed-rt`.

use std::error::Error;

use zed_rt::abi_objects::{zed_rt_array_push, zed_rt_array_with_capacity};
use zed_rt::{
    ARRAY_PREALLOC_BOXED, ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, MAX_PREALLOC_CAP,
    ObjTag, RtContext, RtError, RtHeap, Word,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(
    unsafe_code,
    reason = "exercises C-ABI and raw heap preallocation APIs"
)]
fn prealloc_all_kinds_and_inplace_push_reuse() -> TestRes {
    let mut ctx = RtContext::new(256);
    let ctx_ptr = &raw mut ctx;

    // FlatI64 prealloc + in-place pushes up to cap without reallocation.
    // SAFETY: `ctx_ptr` is exclusively owned by this test.
    let fi = unsafe { zed_rt_array_with_capacity(ctx_ptr, ARRAY_PREALLOC_FLAT_I64, 4) };
    // SAFETY: `fi` is live in `ctx.heap`.
    unsafe {
        assert_eq!(ctx.heap.header(fi)?.tag, ObjTag::FlatI64);
        assert_eq!(ctx.heap.header(fi)?.len, 0);
        assert_eq!(ctx.heap.header(fi)?.cap, 4);
    }
    let mut cur = fi;
    for k in 0..4 {
        // SAFETY: `cur` transfers ownership into `zed_rt_array_push`.
        cur = unsafe { zed_rt_array_push(ctx_ptr, cur, Word::int(k * 10)) };
    }
    // SAFETY: `cur` is live in `ctx.heap`.
    unsafe {
        assert_eq!(ctx.heap.flat_len(cur)?, 4);
        assert_eq!(ctx.heap.flat_get(cur, 3)?, Word::int(30));
        ctx.heap.dec_rc(cur)?;
    }

    // FlatF64 prealloc + NaN/-0.0/Inf in-place pushes.
    // SAFETY: `ctx_ptr` is exclusively owned by this test.
    let ff = unsafe { zed_rt_array_with_capacity(ctx_ptr, ARRAY_PREALLOC_FLAT_F64, 4) };
    let mut cur_f = ff;
    for v in [1.5_f64, -0.0, f64::INFINITY, f64::NAN] {
        // SAFETY: `cur_f` transfers ownership into `zed_rt_array_push`.
        cur_f = unsafe { zed_rt_array_push(ctx_ptr, cur_f, Word::f64(v)) };
    }
    // SAFETY: `cur_f` is live in `ctx.heap`.
    unsafe {
        assert_eq!(ctx.heap.header(cur_f)?.tag, ObjTag::FlatF64);
        assert_eq!(ctx.heap.flat_len(cur_f)?, 4);
        assert_eq!(ctx.heap.flat_get(cur_f, 0)?, Word::f64(1.5));
        assert_eq!(
            ctx.heap.flat_get(cur_f, 1)?.as_f64().map(f64::to_bits),
            Some((-0.0_f64).to_bits())
        );
        assert!(
            ctx.heap
                .flat_get(cur_f, 3)?
                .as_f64()
                .is_some_and(f64::is_nan)
        );
        ctx.heap.dec_rc(cur_f)?;
    }

    // Boxed Array prealloc + in-place unique push + COW when shared + overflow to PVec.
    // SAFETY: `ctx_ptr` is exclusively owned by this test.
    let ba = unsafe { zed_rt_array_with_capacity(ctx_ptr, ARRAY_PREALLOC_BOXED, 3) };
    let reuses_before = ctx.heap.stats().total_reuses;
    // SAFETY: `ba` is live and unique.
    unsafe {
        assert_eq!(ctx.heap.header(ba)?.tag, ObjTag::Array);
        assert_eq!(ctx.heap.header(ba)?.len, 0);
        assert_eq!(ctx.heap.header(ba)?.cap, 3);
        let ba1 = zed_rt_array_push(ctx_ptr, ba, Word::atom(1));
        assert_eq!(ba1, ba, "unique preallocated Array must append in place");
        assert_eq!(ctx.heap.header(ba1)?.len, 1);
        let ba2 = zed_rt_array_push(ctx_ptr, ba1, Word::atom(2));
        assert_eq!(ba2, ba);
        assert!(ctx.heap.stats().total_reuses >= reuses_before + 2);

        // Shared (RC == 2) must COW instead of mutating in place.
        ctx.heap.inc_rc(ba2)?;
        let ba_cow = zed_rt_array_push(ctx_ptr, ba2, Word::atom(99));
        assert_ne!(ba_cow, ba2);
        assert_eq!(ctx.heap.header(ba2)?.len, 2);
        assert_eq!(ctx.heap.pvec_len(ba_cow)?, 3);
        assert_eq!(ctx.heap.pvec_get(ba_cow, 2)?, Word::atom(99));
        ctx.heap.dec_rc(ba_cow)?;

        // Now ba2 is unique again: fill slot 2 in place, then overflow slot 3 into PVec.
        let ba3 = zed_rt_array_push(ctx_ptr, ba2, Word::atom(3));
        assert_eq!(ba3, ba2);
        assert_eq!(ctx.heap.header(ba3)?.len, 3);
        let ba4 = zed_rt_array_push(ctx_ptr, ba3, Word::atom(4));
        assert_eq!(ctx.heap.header(ba4)?.tag, ObjTag::PVecRoot);
        assert_eq!(ctx.heap.pvec_len(ba4)?, 4);
        assert_eq!(ctx.heap.pvec_get(ba4, 3)?, Word::atom(4));
        ctx.heap.dec_rc(ba4)?;
    }

    assert_eq!(ctx.heap.stats().live_objects, 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises C-ABI and raw heap preallocation APIs"
)]
fn prealloc_budget_clamping_and_c_abi_edge_cases() -> TestRes {
    // Tight budget: 256 bytes max live. Requesting 1_000_000_000 must clamp cleanly and NOT OOM.
    let mut heap = RtHeap::with_memory_limit(256);
    let w = heap.alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_F64, 1_000_000_000)?;
    // SAFETY: `w` is live in `heap`.
    unsafe {
        assert_eq!(heap.header(w)?.tag, ObjTag::FlatF64);
        assert_eq!(heap.header(w)?.len, 0);
        assert!(
            heap.header(w)?.cap <= 16,
            "cap must clamp to <= half remaining budget"
        );
        heap.dec_rc(w)?;
    }

    // Zero capacity and unknown kind fall back to empty ObjTag::Array(cap=0).
    let z = heap.alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, 0)?;
    let unk = heap.alloc_array_with_capacity(99, 2)?;
    // SAFETY: `z` and `unk` are live in `heap`.
    unsafe {
        assert_eq!(heap.header(z)?.tag, ObjTag::FlatI64);
        assert_eq!(heap.header(z)?.cap, 0);
        assert_eq!(heap.header(unk)?.tag, ObjTag::Array);
        heap.dec_rc(z)?;
        heap.dec_rc(unk)?;
    }

    // Remaining budget < HEADER_SIZE clamps cap to 0 (and then header alloc hits OOM cleanly).
    let mut tiny = RtHeap::with_memory_limit(8);
    let err = tiny.alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, 100);
    assert!(matches!(err, Err(RtError::OutOfMemory { .. })));

    // Unbounded heap still caps at MAX_PREALLOC_CAP.
    let mut big = RtHeap::new();
    let huge = big.alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, MAX_PREALLOC_CAP + 999)?;
    // SAFETY: `huge` is live in `big`.
    unsafe {
        assert_eq!(big.header(huge)?.cap as usize, MAX_PREALLOC_CAP);
        big.dec_rc(huge)?;
    }
    assert_eq!(big.stats().live_objects, 0);

    // C-ABI null context and negative capacity safety.
    // SAFETY: Null context is explicitly handled by `zed_rt_array_with_capacity`.
    let null_res =
        unsafe { zed_rt_array_with_capacity(std::ptr::null_mut(), ARRAY_PREALLOC_FLAT_F64, 8) };
    assert_eq!(null_res, Word::atom(zed_rt::builtin_atom::TYPE_MISMATCH));

    let mut ctx = RtContext::new(256);
    // SAFETY: `&raw mut ctx` is valid and exclusively owned.
    let neg_res = unsafe { zed_rt_array_with_capacity(&raw mut ctx, ARRAY_PREALLOC_FLAT_F64, -5) };
    // SAFETY: `neg_res` is live in `ctx.heap`.
    unsafe {
        assert_eq!(ctx.heap.header(neg_res)?.tag, ObjTag::FlatF64);
        assert_eq!(ctx.heap.header(neg_res)?.cap, 0);
        ctx.heap.dec_rc(neg_res)?;
    }
    assert_eq!(ctx.heap.stats().live_objects, 0);
    Ok(())
}
