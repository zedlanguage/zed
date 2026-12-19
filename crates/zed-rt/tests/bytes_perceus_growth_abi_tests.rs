//! Exhaustive soundness, COW, OOM, and C-ABI coverage tests for Perceus `rc == 1`
//! amortized `2x` `bytes_concat` growth and multi-byte LE `Bytes` primitives (§6.0 UMP-8).

use std::ptr;

use zed_rt::abi::{
    zed_rt_bytes_concat, zed_rt_bytes_len, zed_rt_dec_rc, zed_rt_inc_rc, zed_rt_range_new,
    zed_rt_range_open,
};
use zed_rt::abi_collections::{
    zed_rt_bytes_get_u32_le, zed_rt_bytes_get_u64_le, zed_rt_bytes_push_byte,
    zed_rt_bytes_push_u32_le, zed_rt_bytes_push_u64_le, zed_rt_bytes_with_cap,
    zed_rt_range_len_word,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtError, Word, builtin_atom};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn bytes_concat_perceus_unique_2x_growth_and_cow_snapshot() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let chunk = ctx.heap.alloc_bytes_owned(&[0x5A, 0xA5, 0x3C, 0xC3])?;
    let mut acc = ctx.heap.alloc_bytes_owned(&[])?;
    let initial_reuses = ctx.heap.stats().total_reuses;

    // Grow from SmallBytes (<= 14 B) through heap promotion and multiple 2x doublings.
    for _ in 0..64 {
        let next = ctx.heap.bytes_concat_owned(&acc, &chunk)?;
        ctx.heap.release(acc)?;
        acc = next;
    }
    assert!(
        ctx.heap.stats().total_reuses > initial_reuses + 40,
        "expected >= 40 in-place unique appends, got {}",
        ctx.heap.stats().total_reuses - initial_reuses
    );

    // Take a persistent snapshot (rc == 2 on backing BytesBuf) and verify COW preserves snapshot.
    let snap = ctx.heap.retain_owned(&acc)?;
    let mutated = ctx.heap.bytes_concat_owned(&acc, &chunk)?;
    assert_eq!(ctx.heap.bytes_get_u32_le_owned(&snap, 0)?, 0xC33CA55A);
    assert_eq!(ctx.heap.bytes_get_u32_le_owned(&mutated, 256)?, 0xC33CA55A);
    assert!(matches!(
        ctx.heap.bytes_get_u32_le_owned(&snap, 256),
        Err(RtError::OutOfBounds { .. })
    ));

    // Also test non-tail slice concat (offset + len < buf.len) triggers safe COW allocation.
    #[expect(
        unsafe_code,
        reason = "testing unsafe RtHeap bytes_slice/bytes_concat API"
    )]
    // SAFETY: `raw` and `raw_chunk` are live words allocated on `ctx.heap`.
    unsafe {
        let raw = ctx.heap.alloc_bytes(&[7u8; 32])?;
        let raw_chunk = ctx.heap.alloc_bytes(&[1, 2, 3, 4])?;
        let w = ctx.heap.bytes_slice(raw, 0, 20)?;
        let sub = ctx.heap.bytes_concat(w, raw_chunk)?;
        assert_eq!(ctx.heap.bytes_len(sub)?, 24);
        ctx.heap.dec_rc(sub)?;
        ctx.heap.dec_rc(w)?;
        ctx.heap.dec_rc(raw_chunk)?;
        ctx.heap.dec_rc(raw)?;
    }

    for w in [acc, snap, mutated, chunk] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn bytes_with_cap_and_le_push_get_owned_all_paths() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // Inline SmallBytes (cap <= 14) -> 0 heap allocations until > 14 bytes.
    let mut small = ctx.heap.bytes_with_cap_owned(8)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    small = ctx.heap.bytes_push_byte_owned(small, 0x11)?;
    small = ctx.heap.bytes_push_u32_le_owned(small, 0x2233_4455)?;
    small = ctx
        .heap
        .bytes_push_u64_le_owned(small, 0x6677_8899_AABB_CCDD)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.bytes_get_u32_le_owned(&small, 1)?, 0x2233_4455);
    assert_eq!(
        ctx.heap.bytes_get_u64_le_owned(&small, 5)?,
        0x6677_8899_AABB_CCDD
    );

    // Promote from SmallBytes (13 B) to heap (21 B) via push_u64_le.
    small = ctx
        .heap
        .bytes_push_u64_le_owned(small, 0x0102_0304_0506_0708)?;
    assert!(ctx.heap.live_objects() > 0);
    assert_eq!(
        ctx.heap.bytes_get_u64_le_owned(&small, 13)?,
        0x0102_0304_0506_0708
    );

    // Push past unique BytesSlice capacity -> reallocates buf in place, reusing BytesSlice.
    let reuses_before = ctx.heap.stats().total_reuses;
    for i in 0u64..8 {
        small = ctx
            .heap
            .bytes_push_u64_le_owned(small, i.wrapping_mul(17))?;
    }
    assert!(ctx.heap.stats().total_reuses >= reuses_before + 8);
    assert_eq!(ctx.heap.bytes_get_u64_le_owned(&small, 21 + 56)?, 7 * 17);

    // Shared BytesSlice COW path for push_byte / push_u32_le / push_u64_le.
    let shared = ctx.heap.retain_owned(&small)?;
    let cow = ctx.heap.bytes_push_u32_le_owned(small, 0xDEAD_BEEF)?;
    assert_eq!(ctx.heap.bytes_get_u32_le_owned(&cow, 85)?, 0xDEAD_BEEF);
    assert!(matches!(
        ctx.heap.bytes_get_u32_le_owned(&shared, 85),
        Err(RtError::OutOfBounds { .. })
    ));

    // Pre-reserved capacity >= 15 B does zero reallocations during pushes.
    let mut pre = ctx.heap.bytes_with_cap_owned(64)?;
    let live_pre = ctx.heap.live_objects();
    for i in 0u32..16 {
        pre = ctx.heap.bytes_push_u32_le_owned(pre, i * 100)?;
    }
    assert_eq!(ctx.heap.live_objects(), live_pre);
    assert_eq!(ctx.heap.bytes_get_u32_le_owned(&pre, 60)?, 1500);

    // Exercise bytes_backing_word on SmallBytes (returns unit) and BytesSlice (returns BytesBuf).
    #[expect(
        unsafe_code,
        reason = "testing bytes_backing_word and empty slice bounds"
    )]
    // SAFETY: `raw_s` and `raw_h` are live words on `ctx.heap`.
    unsafe {
        let raw_s = ctx.heap.alloc_bytes(b"hi")?;
        assert_eq!(ctx.heap.bytes_backing_word(raw_s)?, Word::unit());
        assert!(matches!(
            ctx.heap.bytes_slice(raw_s, 2, 1),
            Err(RtError::OutOfBounds { .. })
        ));
        let raw_h = ctx.heap.bytes_with_cap(32)?;
        assert!(ctx.heap.bytes_as_slice(raw_h)?.is_empty());
        let buf_w = ctx.heap.bytes_backing_word(raw_h)?;
        assert!(matches!(
            ctx.heap.bytes_as_slice(buf_w),
            Err(RtError::TagMismatch { .. })
        ));
        ctx.heap.dec_rc(raw_h)?;
    }

    // Empty push on heap Bytes returns unchanged; wrong tag & OOB return errors.
    let wrong = OwnedWord::int(42);
    assert!(matches!(
        ctx.heap.bytes_get_u32_le_owned(&wrong, 0),
        Err(RtError::NotHeapPtr { .. })
    ));
    let rng = ctx.heap.alloc_range_owned(0, 5, 1, false)?;
    assert!(matches!(
        ctx.heap.bytes_get_u32_le_owned(&rng, 0),
        Err(RtError::TagMismatch { .. })
    ));
    ctx.heap.release(rng)?;
    assert!(matches!(
        ctx.heap.bytes_get_u64_le_owned(&pre, 60),
        Err(RtError::OutOfBounds { .. })
    ));
    let other = RtContext::new(DEFAULT_STACK_LIMIT);
    assert!(matches!(
        other.heap.bytes_get_u32_le_owned(&pre, 0),
        Err(RtError::RefCount { .. })
    ));

    for w in [shared, cow, pre] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn bytes_c_abi_shims_and_bigint_u64_edges() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let cptr: *mut RtContext = &mut ctx;

    #[expect(unsafe_code, reason = "testing C-ABI null-context fail-closed shims")]
    // SAFETY: Null context checks must fail closed without dereferencing.
    unsafe {
        assert_eq!(
            zed_rt_bytes_with_cap(ptr::null_mut(), 32),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_bytes_push_byte(ptr::null_mut(), Word::unit(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_bytes_push_u32_le(ptr::null_mut(), Word::unit(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_bytes_push_u64_le(ptr::null_mut(), Word::unit(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_bytes_get_u32_le(ptr::null(), Word::unit(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_bytes_get_u64_le(ptr::null_mut(), Word::unit(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
    }

    #[expect(
        unsafe_code,
        reason = "testing C-ABI bytes shims and unsafe heap_api wrappers"
    )]
    // SAFETY: `cptr` is a valid live exclusive RtContext pointer.
    unsafe {
        let mut b = zed_rt_bytes_with_cap(cptr, 32);
        b = zed_rt_bytes_push_byte(cptr, b, 0x7F);
        b = zed_rt_bytes_push_u32_le(cptr, b, 0xCAFE_BABE);
        // Value <= i64::MAX returns immediate Word::int; > i64::MAX returns boxed BigInt.
        let lo = 0x1234_5678_9ABC_DEF0u64;
        let hi = u64::MAX - 7;
        b = zed_rt_bytes_push_u64_le(cptr, b, lo);
        b = zed_rt_bytes_push_u64_le(cptr, b, hi);
        assert_eq!(zed_rt_bytes_len(cptr, b), 21);

        let w32 = zed_rt_bytes_get_u32_le(cptr, b, 1);
        assert_eq!(w32.as_int(), Some(0xCAFE_BABE_i64));
        let w64_lo = zed_rt_bytes_get_u64_le(cptr, b, 5);
        assert_eq!(w64_lo.as_int(), Some(lo as i64));
        let w64_hi = zed_rt_bytes_get_u64_le(cptr, b, 13);
        assert!(w64_hi.is_heap_ptr());
        assert_eq!(ctx.heap.bigint_parts(w64_hi)?, (1, &[hi][..]));
        zed_rt_dec_rc(cptr, w64_hi);

        // OOB & wrong-tag C-ABI paths.
        assert_eq!(
            zed_rt_bytes_get_u32_le(cptr, b, 20),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            zed_rt_bytes_get_u64_le(cptr, b, 20),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            zed_rt_bytes_with_cap(cptr, usize::MAX),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );

        // Direct heap_api unsafe wrappers coverage.
        let mut h = ctx.heap.bytes_with_cap(20)?;
        h = ctx.heap.bytes_push_byte(h, 9)?;
        h = ctx.heap.bytes_push_u32_le(h, 0x1122_3344)?;
        h = ctx.heap.bytes_push_u64_le(h, 0x5566_7788_99AA_BBCC)?;
        assert_eq!(ctx.heap.bytes_get_u32_le(h, 1)?, 0x1122_3344);
        assert_eq!(ctx.heap.bytes_get_u64_le(h, 5)?, 0x5566_7788_99AA_BBCC);
        zed_rt_inc_rc(cptr, b);
        let cat = zed_rt_bytes_concat(cptr, b, h);
        assert_eq!(zed_rt_bytes_len(cptr, cat), 34);
        zed_rt_dec_rc(cptr, cat);
        zed_rt_dec_rc(cptr, b);
        zed_rt_dec_rc(cptr, b);
        zed_rt_dec_rc(cptr, h);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn bytes_concat_and_push_oom_rollback_preserves_state() -> TestRes {
    // Verify BytesSlice OOM inside unique bytes_concat rolls back BytesBuf len cleanly.
    let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 2048);
    let mut acc = ctx.heap.bytes_with_cap_owned(64)?;
    let chunk = ctx
        .heap
        .alloc_bytes_owned(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])?;
    let mut grown = ctx.heap.bytes_concat_owned(&acc, &chunk)?;
    ctx.heap.release(acc)?;
    acc = grown;
    // Exhaust remaining heap so BytesSlice allocation fails while BytesBuf has slack!
    let mut pins = Vec::new();
    while let Ok(w) = ctx.heap.alloc_bytes_owned(&[0u8; 32]) {
        pins.push(w);
    }
    let res = ctx.heap.bytes_concat_owned(&acc, &chunk);
    assert!(matches!(res, Err(RtError::OutOfMemory { .. })));
    // Verify acc is completely intact after rollback.
    assert_eq!(ctx.heap.bytes_get_u32_le_owned(&acc, 0)?, 0x0403_0201);
    for w in pins {
        ctx.heap.release(w)?;
    }
    // Retry succeeds after freeing pins.
    grown = ctx.heap.bytes_concat_owned(&acc, &chunk)?;
    assert_eq!(ctx.heap.bytes_get_u32_le_owned(&grown, 16)?, 0x0403_0201);
    for w in [acc, grown, chunk] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn bytes_error_and_oom_branch_closure() -> TestRes {
    // 1. bytes_with_cap OOM on tiny heap limit (covers alloc_bytes_buf_with_cap & wrap_bytes_buf OOM).
    for limit in [0u64, 48, 80] {
        let mut tiny = RtContext::with_limits(DEFAULT_STACK_LIMIT, limit);
        assert!(matches!(
            tiny.heap.bytes_with_cap_owned(64),
            Err(RtError::OutOfMemory { .. })
        ));
        assert_eq!(tiny.heap.live_objects(), 0);
    }

    // 2. bytes_push_* OOM on SmallBytes promotion, unique full BytesSlice, and shared COW BytesSlice.
    let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 400);
    let b = ctx.heap.alloc_bytes_owned(&[1u8; 16])?;
    let mut pins = Vec::new();
    while let Ok(w) = ctx.heap.alloc_bytes_owned(&[2u8; 16]) {
        pins.push(w);
    }
    let small = ctx.heap.alloc_bytes_owned(&[3u8; 10])?;
    assert!(matches!(
        ctx.heap.bytes_push_u64_le_owned(small, 99),
        Err(RtError::OutOfMemory { .. })
    ));
    let sh = ctx.heap.retain_owned(&b)?;
    let cow_res = ctx.heap.bytes_push_byte_owned(b, 7);
    assert!(matches!(cow_res, Err(RtError::OutOfMemory { .. })));
    ctx.heap.release(sh)?;
    for w in pins {
        ctx.heap.release(w)?;
    }

    // 3. Wrong-tag & cross-heap checks on bytes_concat_owned / bytes_push_* / bytes_get_u64_le_owned.
    let mut c2 = RtContext::new(DEFAULT_STACK_LIMIT);
    let a = c2.heap.alloc_bytes_owned(&[1u8; 20])?;
    let bad = OwnedWord::int(7);
    assert!(c2.heap.bytes_concat_owned(&bad, &a).is_err());
    assert!(c2.heap.bytes_concat_owned(&a, &bad).is_err());
    assert!(c2.heap.bytes_push_byte_owned(bad, 1).is_err());
    assert!(ctx.heap.bytes_concat_owned(&a, &a).is_err());
    assert!(ctx.heap.bytes_get_u64_le_owned(&a, 0).is_err());
    // Unique full BytesSlice reallocation OOM + usize::MAX overflow.
    assert!(c2.heap.bytes_with_cap_owned(usize::MAX).is_err());
    // Cover check_slice_bounds OOB on heap BytesSlice + bytes_concat OOM on alloc_bytes_buf_with_cap.
    let mut c_cat = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128);
    let h1 = c_cat.heap.alloc_bytes_owned(&[6u8; 16])?;
    assert!(matches!(
        c_cat.heap.bytes_concat_owned(&h1, &h1),
        Err(RtError::OutOfMemory { .. })
    ));
    c_cat.heap.release(h1)?;
    assert_eq!(c_cat.heap.live_objects(), 0);
    // Sweep OOM limits on SmallBytes->heap promotion and shared COW push (hits wrap_bytes_buf OOM).
    for limit in [56u64, 80, 96, 112, 160, 192, 224, 240] {
        let mut tc = RtContext::with_limits(DEFAULT_STACK_LIMIT, limit);
        if let Ok(sm) = tc.heap.alloc_bytes_owned(&[9u8; 10])
            && let Ok(promoted) = tc.heap.bytes_push_u64_le_owned(sm, 42)
        {
            let _ = tc.heap.release(promoted);
        }
        assert_eq!(tc.heap.live_objects(), 0);
        let mut sc = RtContext::with_limits(DEFAULT_STACK_LIMIT, limit);
        if let Ok(base) = sc.heap.alloc_bytes_owned(&[8u8; 16])
            && let Ok(sh) = sc.heap.retain_owned(&base)
        {
            if let Ok(out) = sc.heap.bytes_push_byte_owned(base, 1) {
                let _ = sc.heap.release(out);
            }
            let _ = sc.heap.release(sh);
        }
    }
    let mut c3 = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128);
    let u = c3.heap.alloc_bytes_owned(&[4u8; 16])?;
    assert!(matches!(
        c3.heap.bytes_push_u64_le_owned(u, 1),
        Err(RtError::OutOfMemory { .. })
    ));
    let mut c4 = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128);
    let u2 = c4.heap.alloc_bytes_owned(&[5u8; 16])?;
    assert!(matches!(
        c4.heap.bytes_push_u32_le_owned(u2, 1),
        Err(RtError::OutOfMemory { .. })
    ));

    // Cover zed_rt_range_len_word (finite int, BigInt > i64::MAX, open range, null ctx).
    #[expect(unsafe_code, reason = "testing zed_rt_range_len_word C-ABI shim")]
    // SAFETY: `c2_ptr` is a valid live exclusive RtContext pointer.
    unsafe {
        let c2_ptr: *mut RtContext = &mut c2;
        assert_eq!(
            zed_rt_range_len_word(ptr::null_mut(), Word::unit()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let rf = zed_rt_range_new(c2_ptr, 0, 10, 1, 0);
        assert_eq!(zed_rt_range_len_word(c2_ptr, rf).as_int(), Some(10));
        let rb = zed_rt_range_new(c2_ptr, i64::MIN, i64::MAX, 1, 1);
        let big = zed_rt_range_len_word(c2_ptr, rb);
        assert!(big.is_heap_ptr());
        let ro = zed_rt_range_open(c2_ptr, 0, 1);
        assert_eq!(
            zed_rt_range_len_word(c2_ptr, ro),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        for w in [rf, rb, big, ro] {
            zed_rt_dec_rc(c2_ptr, w);
        }
    }
    c2.heap.release(a)?;
    assert_eq!(c2.heap.live_objects(), 0);
    Ok(())
}
