//! Direct C-ABI (`extern "C"`) integration tests for `zed_rt_fuel_enter` and
//! `zed_rt_fuel_exit` (`R4-R6-U2`).

use std::ptr;

use zed_rt::INLINE_FUEL_DEPTH;
use zed_rt::abi::{zed_rt_ctx_free, zed_rt_ctx_new, zed_rt_fuel_enter, zed_rt_fuel_exit};

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_fuel_{enter,exit} runtime ABI contracts"
)]
fn c_abi_fuel_enter_exit_null_reentry_nesting_and_overflow() {
    // SAFETY: Null context pointer is explicitly handled as a fallback/no-op.
    unsafe {
        assert_eq!(zed_rt_fuel_enter(ptr::null_mut(), 7, 0x1234), 0x1234);
        zed_rt_fuel_exit(ptr::null_mut(), 7);
    }

    // SAFETY: `ctx` is created by `zed_rt_ctx_new` and freed once at the end.
    unsafe {
        let ctx = zed_rt_ctx_new(64);
        assert!(!ctx.is_null());

        // Same-SCC re-entry returns the active outer counter pointer without pushing.
        assert_eq!(zed_rt_fuel_enter(ctx, 1, 0x1000), 0x1000);
        assert_eq!(zed_rt_fuel_enter(ctx, 1, 0x2000), 0x1000);

        // Distinct nested SCCs push beyond `INLINE_FUEL_DEPTH` into overflow cleanly,
        // and interleaved re-entry into any deeper active SCC reuses its counter slot.
        let total = INLINE_FUEL_DEPTH + 4;
        for depth in 2..=total {
            let scc = depth as u32;
            let slot = depth * 0x100;
            assert_eq!(zed_rt_fuel_enter(ctx, scc, slot), slot);
            assert_eq!(zed_rt_fuel_enter(ctx, scc, slot + 0x10), slot);
            // Interleaved A -> B -> A: SCC 1 remains active beneath every nested SCC.
            assert_eq!(zed_rt_fuel_enter(ctx, 1, slot + 0x20), 0x1000);
        }
        // Interleaved re-entry into an active overflow SCC while deeper SCCs sit above it.
        let mid_ovf = INLINE_FUEL_DEPTH + 1;
        assert_eq!(
            zed_rt_fuel_enter(ctx, mid_ovf as u32, 0x99_0000),
            mid_ovf * 0x100
        );
        for depth in (2..=total).rev() {
            zed_rt_fuel_exit(ctx, depth as u32);
        }

        // Top scope is back to SCC 1; mismatching exit is a safe no-op.
        zed_rt_fuel_exit(ctx, 999);
        assert_eq!(zed_rt_fuel_enter(ctx, 1, 0x3000), 0x1000);
        zed_rt_fuel_exit(ctx, 1);

        // Empty stack exit is a safe no-op; re-entering pushes a fresh slot.
        zed_rt_fuel_exit(ctx, 1);
        assert_eq!(zed_rt_fuel_enter(ctx, 1, 0x4000), 0x4000);
        zed_rt_fuel_exit(ctx, 1);

        zed_rt_ctx_free(ctx);
    }
}

/// `R4-R8-U6`: Deterministic pure-LIFO `FuelScopeStack` overflow pop-then-re-enter
/// regression proving `OverflowIndex::remove` backward-shift deletion keeps deeper
/// colliding SCCs reachable across a `256 -> 512` wrap-around rehash.
#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_fuel_{enter,exit} overflow collision behavior"
)]
fn c_abi_fuel_overflow_colliding_pop_preserves_reentry() {
    let hash_slot = |key: u32, mask: usize| -> usize {
        (((key as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize) & mask
    };

    // Pick two SCC IDs (`k_deep`, `k_top`) that both hash to slot 255 in both 256- and
    // 512-slot tables, plus 126 filler SCC IDs that never touch slots 255 or 0.
    let pair: Vec<u32> = (1u32..500_000)
        .filter(|&k| hash_slot(k, 511) == 255)
        .take(2)
        .collect();
    assert_eq!(pair.len(), 2);
    let (k_deep, k_top) = (pair[0], pair[1]);

    // Need 126 fillers so: `k_deep` (1) + fillers (126) + `k_top` (1) = 128 entries in
    // cap=256 (`k_deep` at slot 255, `k_top` wraps to slot 0), then `k_grow` triggers
    // `grow(512)` visiting slot 0 (`k_top`) BEFORE slot 255 (`k_deep`).
    let fillers: Vec<u32> = (1u32..500_000)
        .filter(|&k| {
            let h256 = hash_slot(k, 255);
            k != k_deep && k != k_top && (16..240).contains(&h256)
        })
        .take(127)
        .collect();
    assert_eq!(fillers.len(), 127);
    let k_grow = fillers[126];

    // SAFETY: `ctx` is created by `zed_rt_ctx_new` and freed once at the end.
    unsafe {
        let ctx = zed_rt_ctx_new(64);
        assert!(!ctx.is_null());

        // Push `k_deep` first (deepest active scope), then 126 fillers, then `k_top`,
        // then `k_grow` to force the `256 -> 512` rehash placing `k_top` ahead of `k_deep`.
        let deep_slot = 0x10_0000usize;
        assert_eq!(zed_rt_fuel_enter(ctx, k_deep, deep_slot), deep_slot);
        for (i, &f) in fillers[..126].iter().enumerate() {
            let slot = 0x20_0000 + i * 16;
            assert_eq!(zed_rt_fuel_enter(ctx, f, slot), slot);
        }
        assert_eq!(zed_rt_fuel_enter(ctx, k_top, 0x30_0000), 0x30_0000);
        assert_eq!(zed_rt_fuel_enter(ctx, k_grow, 0x40_0000), 0x40_0000);

        // Pure LIFO unwind of `k_grow` and `k_top` removes `k_top` ahead of `k_deep` in
        // the 512-slot probe chain; backward-shift deletion MUST keep `k_deep` reachable!
        zed_rt_fuel_exit(ctx, k_grow);
        zed_rt_fuel_exit(ctx, k_top);
        assert_eq!(
            zed_rt_fuel_enter(ctx, k_deep, 0x99_0000),
            deep_slot,
            "k_deep must still resolve to its active outer counter after popping colliding k_top"
        );

        // Clean LIFO unwind of all remaining active scopes.
        for &f in fillers[..126].iter().rev() {
            zed_rt_fuel_exit(ctx, f);
        }
        zed_rt_fuel_exit(ctx, k_deep);
        assert_eq!(zed_rt_fuel_enter(ctx, k_deep, 0x55_0000), 0x55_0000);
        zed_rt_fuel_exit(ctx, k_deep);

        zed_rt_ctx_free(ctx);
    }
}
