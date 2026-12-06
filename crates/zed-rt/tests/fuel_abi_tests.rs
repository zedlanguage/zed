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
