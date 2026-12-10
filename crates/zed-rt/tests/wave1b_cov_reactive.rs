//! Coverage integration tests for `abi_reactive.rs` and `abi_reactive_port.rs`
//! covering LUT indexing, bounded memo eviction, untrusted isolation, `#secret`
//! refusal, early cutoff, retained-port commutation, and zero-leak cleanup.

use zed_rt::abi_reactive::{
    REACTIVE_FLAG_SECRET, REACTIVE_FLAG_UNTRUSTED, zed_rt_reactive_lut_index,
    zed_rt_reactive_memo_free, zed_rt_reactive_memo_lookup, zed_rt_reactive_memo_new,
    zed_rt_reactive_memo_store, zed_rt_retained_port_free, zed_rt_retained_port_live_handles,
    zed_rt_retained_port_new, zed_rt_retained_port_release, zed_rt_retained_port_retain,
    zed_rt_retained_port_submit_imm, zed_rt_retained_port_wave,
};
use zed_rt::{RtContext, Word, builtin_atom, tag};

#[test]
#[expect(
    unsafe_code,
    reason = "exercising C-ABI reactive LUT, memo, and retained port entrypoints"
)]
fn reactive_lut_memo_eviction_and_retained_port_full_matrix() {
    let oob = builtin_atom::OUT_OF_BOUNDS;
    let table: Vec<u8> = [10i64, -20, 300]
        .into_iter()
        .flat_map(i64::to_le_bytes)
        .collect();
    // SAFETY: Valid slice bounds and explicitly handled null/overflow controls.
    unsafe {
        assert_eq!(
            zed_rt_reactive_lut_index(table.as_ptr(), usize::MAX, 0, oob),
            Word::atom(oob)
        );
        assert_eq!(
            zed_rt_reactive_lut_index(std::ptr::null(), 1, 0, oob),
            Word::atom(oob)
        );
        assert_eq!(
            zed_rt_reactive_lut_index(table.as_ptr(), 3, -1, oob),
            Word::atom(oob)
        );
        assert_eq!(
            zed_rt_reactive_lut_index(table.as_ptr(), 3, 3, oob),
            Word::atom(oob)
        );
        assert_eq!(
            zed_rt_reactive_lut_index(table.as_ptr(), 3, 2, oob),
            Word::int(300)
        );
    }

    let mut ctx = RtContext::new(64);
    let cp = &raw mut ctx;
    let null_c: *mut RtContext = std::ptr::null_mut();

    // SAFETY: All non-null pointers and words belong to `ctx` / `memo` and are freed once.
    unsafe {
        assert_eq!(zed_rt_reactive_memo_free(cp, std::ptr::null_mut()), 0);
        let empty_m = zed_rt_reactive_memo_new(160, 1);
        assert_eq!(zed_rt_reactive_memo_free(null_c, empty_m), 0);

        let tiny_m = zed_rt_reactive_memo_new(40, 1);
        assert_eq!(
            zed_rt_reactive_memo_store(cp, tiny_m, 1, Word::int(1), Word::int(10), 0),
            2
        );
        assert_eq!(zed_rt_reactive_memo_free(cp, tiny_m), 0);

        let no_untrusted = zed_rt_reactive_memo_new(160, 0);
        assert_eq!(
            zed_rt_reactive_memo_store(
                cp,
                no_untrusted,
                1,
                Word::int(1),
                Word::int(10),
                REACTIVE_FLAG_UNTRUSTED
            ),
            2
        );
        assert_eq!(zed_rt_reactive_memo_free(cp, no_untrusted), 0);

        let memo = zed_rt_reactive_memo_new(160, 1);
        let k_rope = ctx.heap.alloc_rope_str("key-heap").expect("k");
        let v1 = ctx.heap.alloc_rope_str("val-1").expect("v1");
        let v2 = ctx.heap.alloc_rope_str("val-2").expect("v2");
        let clo = ctx.heap.alloc_closure(0x1000, 1, &[]).expect("clo");
        let null_heap = Word::from_raw_parts(tag::HEAP_PTR, 0);
        let mut hit = 99u8;

        assert_eq!(
            zed_rt_reactive_memo_lookup(null_c, memo, 1, k_rope, &raw mut hit),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(hit, 0);
        assert_eq!(
            zed_rt_reactive_memo_lookup(cp, memo, 1, k_rope, std::ptr::null_mut()),
            Word::unit()
        );
        assert_eq!(
            zed_rt_reactive_memo_lookup(cp, memo, 1, clo, &raw mut hit),
            Word::unit()
        );
        assert_eq!(
            zed_rt_reactive_memo_store(cp, memo, 1, k_rope, v1, REACTIVE_FLAG_SECRET),
            2
        );
        assert_eq!(
            zed_rt_reactive_memo_store(null_c, memo, 1, k_rope, v1, 0),
            2
        );
        assert_eq!(zed_rt_reactive_memo_store(cp, memo, 1, clo, v1, 0), 2);

        assert_eq!(zed_rt_reactive_memo_store(cp, memo, 1, k_rope, v1, 0), 0);
        assert_eq!(zed_rt_reactive_memo_store(cp, memo, 1, k_rope, v1, 0), 1);
        assert_eq!(
            zed_rt_reactive_memo_store(cp, memo, 1, k_rope, null_heap, 0),
            2
        );
        assert_eq!(zed_rt_reactive_memo_store(cp, memo, 1, k_rope, v2, 0), 0);
        let got = zed_rt_reactive_memo_lookup(cp, memo, 1, k_rope, &raw mut hit);
        assert_eq!(hit, 1);
        ctx.heap.dec_rc(got).expect("dec got");

        assert_eq!(
            zed_rt_reactive_memo_store(cp, memo, 2, Word::int(1), v1, REACTIVE_FLAG_UNTRUSTED),
            0
        );
        assert_eq!(
            zed_rt_reactive_memo_store(cp, memo, 2, Word::int(2), v2, REACTIVE_FLAG_UNTRUSTED),
            0
        );
        assert_eq!(
            zed_rt_reactive_memo_store(cp, memo, 3, Word::int(3), v1, 0),
            0
        );
        assert_eq!(
            zed_rt_reactive_memo_store(cp, memo, 4, Word::int(4), v1, REACTIVE_FLAG_UNTRUSTED),
            2
        );
        assert_eq!(
            zed_rt_reactive_memo_store(cp, memo, 5, Word::int(5), v2, 0),
            0
        );

        assert_eq!(zed_rt_reactive_memo_free(cp, memo), 2);
        for w in [k_rope, v1, v2, clo] {
            ctx.heap.dec_rc(w).expect("dec");
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // SAFETY: Pool pointer is created and freed once; null controls are handled safely.
    unsafe {
        let null_p: *mut zed_rt::abi_reactive::RtRetainedPortPool = std::ptr::null_mut();
        assert_eq!(zed_rt_retained_port_retain(null_p, 1, 2, 1, 0), 0);
        assert_eq!(
            zed_rt_retained_port_wave(null_p, 1, 1, 1, 1, 1, std::ptr::null_mut()),
            0
        );
        assert_eq!(zed_rt_retained_port_submit_imm(null_p, 1, 2, 3, 4, 5, 6), 0);
        assert_eq!(zed_rt_retained_port_release(null_p, 1), 0);
        assert_eq!(zed_rt_retained_port_live_handles(null_p), 0);
        assert_eq!(zed_rt_retained_port_free(null_p), 0);

        let pool = zed_rt_retained_port_new(7, 2, 1, 1);
        assert_eq!(zed_rt_retained_port_live_handles(pool), 0);
        assert_eq!(zed_rt_retained_port_retain(pool, 1, 2, 1, 2), 0);
        let t1 = zed_rt_retained_port_retain(pool, 10, 20, 1, 0);
        let t2 = zed_rt_retained_port_retain(pool, 30, 40, 1, 1);
        assert!(t1 > 0 && t2 > 0);
        assert_eq!(zed_rt_retained_port_live_handles(pool), 2);

        let mut kind = 99u8;
        let out1 = zed_rt_retained_port_wave(pool, t1, 1, 2, 5, 7, &raw mut kind);
        assert_eq!(
            out1,
            zed_rt_retained_port_submit_imm(pool, 10, 20, 1, 2, 5, 7)
        );
        assert_eq!(kind, 1);
        let out2 = zed_rt_retained_port_wave(pool, t1, 1, 2, 5, 9, &raw mut kind);
        assert_eq!(
            out2,
            zed_rt_retained_port_submit_imm(pool, 10, 20, 1, 2, 5, 9)
        );
        assert_eq!(kind, 2);
        assert_eq!(
            zed_rt_retained_port_wave(pool, 999, 1, 2, 5, 9, std::ptr::null_mut()),
            0
        );
        assert_eq!(zed_rt_retained_port_release(pool, 999), 0);

        let t3 = zed_rt_retained_port_retain(pool, 50, 60, 1, 0);
        assert!(t3 > 0);
        assert_eq!(
            zed_rt_retained_port_wave(pool, t2, 1, 2, 5, 7, &raw mut kind),
            0
        );
        assert_eq!(kind, 0);
        assert_eq!(zed_rt_retained_port_release(pool, t1), 1);
        assert_eq!(zed_rt_retained_port_release(pool, t1), 0);
        assert_eq!(zed_rt_retained_port_free(pool), 1);
    }
}
