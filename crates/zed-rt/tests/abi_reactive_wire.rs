//! Integration tests for `zed_rt::abi_reactive` and `zed_rt::abi_reactive_port`
//! covering static LUT lookup, bounded BLAKE3 memoization with early cutoff,
//! `#secret` refusal, `#untrusted` isolation, Perceus zero-leak balance, and
//! cross-port `RetainedPort` C-ABI commutation law.

use std::ptr;

use zed_rt::abi::{
    REACTIVE_FLAG_SECRET, REACTIVE_FLAG_UNTRUSTED, zed_rt_ctx_free_checked, zed_rt_ctx_new,
    zed_rt_dec_rc, zed_rt_live_objects, zed_rt_reactive_lut_index, zed_rt_reactive_memo_free,
    zed_rt_reactive_memo_lookup, zed_rt_reactive_memo_new, zed_rt_reactive_memo_store,
    zed_rt_retained_port_free, zed_rt_retained_port_live_handles, zed_rt_retained_port_new,
    zed_rt_retained_port_release, zed_rt_retained_port_retain, zed_rt_retained_port_submit_imm,
    zed_rt_retained_port_wave, zed_rt_str_new,
};
use zed_rt::{Word, builtin_atom};

#[test]
#[expect(unsafe_code, reason = "exercising C-ABI static LUT lookup entrypoints")]
fn abi_reactive_lut_index_bounds_and_null_guards() {
    let entries = [10_i64, 25, -42, 999];
    let mut bytes = Vec::with_capacity(entries.len() * 8);
    for v in entries {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    // SAFETY: `bytes` contains `entries.len() * 8` valid little-endian bytes.
    unsafe {
        for (i, &want) in entries.iter().enumerate() {
            let got = zed_rt_reactive_lut_index(
                bytes.as_ptr(),
                entries.len(),
                i as i64,
                builtin_atom::OUT_OF_BOUNDS,
            );
            assert_eq!(got, Word::int(want));
        }
        // Negative, OOB, null, and overflow table_len fail closed with OOB atom.
        assert_eq!(
            zed_rt_reactive_lut_index(bytes.as_ptr(), entries.len(), -1, 77),
            Word::atom(77)
        );
        assert_eq!(
            zed_rt_reactive_lut_index(bytes.as_ptr(), entries.len(), 4, 77),
            Word::atom(77)
        );
        assert_eq!(
            zed_rt_reactive_lut_index(ptr::null(), 4, 0, 77),
            Word::atom(77)
        );
        assert_eq!(
            zed_rt_reactive_lut_index(bytes.as_ptr(), usize::MAX, 0, 77),
            Word::atom(77)
        );
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising C-ABI reactive memo lifecycle and RC balance"
)]
fn abi_reactive_memo_hit_cutoff_eviction_secret_and_zero_leaks() {
    // SAFETY: Valid pointers allocated and freed cleanly via C-ABI lifecycle pairs.
    unsafe {
        let ctx = zed_rt_ctx_new(64);
        let memo = zed_rt_reactive_memo_new(240, 1);

        // Null guards fail closed cleanly.
        let mut hit = 9u8;
        assert_eq!(
            zed_rt_reactive_memo_lookup(ptr::null_mut(), memo, 0, Word::int(1), &raw mut hit),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(hit, 0);
        assert_eq!(
            zed_rt_reactive_memo_store(ptr::null_mut(), memo, 0, Word::int(1), Word::int(2), 0),
            2
        );
        assert_eq!(zed_rt_reactive_memo_free(ctx, ptr::null_mut()), 0);

        // Secret node refused fail-closed (`2`).
        assert_eq!(
            zed_rt_reactive_memo_store(
                ctx,
                memo,
                1,
                Word::int(7),
                Word::int(42),
                REACTIVE_FLAG_SECRET
            ),
            2
        );

        // Store heap-allocated UTF-8 rope value, verify hit + early cutoff + update + RC balance.
        let s1 = b"alpha";
        let s2 = b"beta";
        let w1 = zed_rt_str_new(ctx, s1.as_ptr(), s1.len());
        let w1_dup = zed_rt_str_new(ctx, s1.as_ptr(), s1.len());
        let w2 = zed_rt_str_new(ctx, s2.as_ptr(), s2.len());

        // Miss before store.
        let miss = zed_rt_reactive_memo_lookup(ctx, memo, 2, Word::int(10), &raw mut hit);
        assert_eq!(hit, 0);
        assert_eq!(miss, Word::unit());

        // Fresh store returns `0`, identical value returns `1` (early cutoff!).
        assert_eq!(
            zed_rt_reactive_memo_store(ctx, memo, 2, Word::int(10), w1, 0),
            0
        );
        assert_eq!(
            zed_rt_reactive_memo_store(ctx, memo, 2, Word::int(10), w1_dup, 0),
            1
        );

        // Lookup retains value (`hit == 1`); caller releases its copy cleanly.
        let got = zed_rt_reactive_memo_lookup(ctx, memo, 2, Word::int(10), &raw mut hit);
        assert_eq!(hit, 1);
        zed_rt_dec_rc(ctx, got);

        // Update same key with different value releases old cached word (`0`).
        assert_eq!(
            zed_rt_reactive_memo_store(ctx, memo, 2, Word::int(10), w2, 0),
            0
        );

        // Untrusted entries respect `max_untrusted_entries = 1` without evicting trusted entry.
        assert_eq!(
            zed_rt_reactive_memo_store(
                ctx,
                memo,
                3,
                Word::int(100),
                Word::int(1),
                REACTIVE_FLAG_UNTRUSTED
            ),
            0
        );
        assert_eq!(
            zed_rt_reactive_memo_store(
                ctx,
                memo,
                3,
                Word::int(101),
                Word::int(2),
                REACTIVE_FLAG_UNTRUSTED
            ),
            0
        );
        let got2 = zed_rt_reactive_memo_lookup(ctx, memo, 2, Word::int(10), &raw mut hit);
        assert_eq!(hit, 1, "trusted entry must survive untrusted churn");
        zed_rt_dec_rc(ctx, got2);
        // Drop local test refs before freeing memo.
        zed_rt_dec_rc(ctx, w1);
        zed_rt_dec_rc(ctx, w1_dup);
        zed_rt_dec_rc(ctx, w2);

        let released = zed_rt_reactive_memo_free(ctx, memo);
        assert!(released >= 1);
        assert_eq!(
            zed_rt_live_objects(ctx),
            0,
            "memo teardown leaked heap objects"
        );
        assert_eq!(zed_rt_ctx_free_checked(ctx), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising C-ABI retained-port pool and commutation law"
)]
fn abi_retained_port_commutation_early_cutoff_secret_and_zero_leaks() {
    // SAFETY: Pool handle allocated via `zed_rt_retained_port_new` and freed once.
    unsafe {
        let pool = zed_rt_retained_port_new(7, 256, 2, 1);

        // Null guards.
        let mut kind = 9u8;
        assert_eq!(zed_rt_retained_port_retain(ptr::null_mut(), 1, 2, 16, 0), 0);
        assert_eq!(
            zed_rt_retained_port_wave(ptr::null_mut(), 1, 0, 0, 0, 0, &raw mut kind),
            0
        );
        assert_eq!(kind, 0);
        assert_eq!(zed_rt_retained_port_live_handles(ptr::null()), 0);
        assert_eq!(zed_rt_retained_port_free(ptr::null_mut()), 0);

        // Secret refusal (`safety = 2`) returns `0` and allocates 0 handles.
        assert_eq!(zed_rt_retained_port_retain(pool, 99, 100, 16, 2), 0);
        assert_eq!(zed_rt_retained_port_live_handles(pool), 0);

        // Budget overflow (`cost = 1024 > 256`) spills cleanly (`0`).
        assert_eq!(zed_rt_retained_port_retain(pool, 99, 100, 1024, 0), 0);
        assert_eq!(zed_rt_retained_port_live_handles(pool), 0);

        // Clean retain -> wave 1 patches (`kind = 1`), wave 2 with same dyn cuts off (`kind = 2`)!
        let tok = zed_rt_retained_port_retain(pool, 111, 222, 64, 0);
        assert!(tok > 0);
        assert_eq!(zed_rt_retained_port_live_handles(pool), 1);

        let w1 = zed_rt_retained_port_wave(pool, tok, 10, 20, 5, 3, &raw mut kind);
        assert_eq!(kind, 1);
        let imm1 = zed_rt_retained_port_submit_imm(pool, 111, 222, 10, 20, 5, 3);
        assert_eq!(w1, imm1, "RetainedPort commutation law violated on wave 1");

        let w2 = zed_rt_retained_port_wave(pool, tok, 10, 20, 5, 9, &raw mut kind);
        assert_eq!(kind, 2, "unchanged dynamic state must trigger early cutoff");
        let imm2 = zed_rt_retained_port_submit_imm(pool, 111, 222, 10, 20, 5, 9);
        assert_eq!(w2, imm2, "RetainedPort commutation law violated on wave 2");

        // Untrusted retain + explicit release + double-release guard.
        let tok_u = zed_rt_retained_port_retain(pool, 333, 444, 64, 1);
        assert!(tok_u > 0);
        assert_eq!(zed_rt_retained_port_live_handles(pool), 2);
        assert_eq!(zed_rt_retained_port_release(pool, tok_u), 1);
        assert_eq!(zed_rt_retained_port_release(pool, tok_u), 0);
        assert_eq!(zed_rt_retained_port_live_handles(pool), 1);

        // Teardown drains remaining handles cleanly.
        let drained = zed_rt_retained_port_free(pool);
        assert_eq!(drained, 1);
    }
}
