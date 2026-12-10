//! Coverage integration tests for `abi_dbsp.rs` (`zed_rt_zset_*` handles) and
//! `abi_dbsp_fix.rs` (`zed_rt_dbsp_wave_*` and `zed_rt_dbsp_fix_*`).

use zed_rt::RtContext;
use zed_rt::abi_dbsp::{
    zed_rt_dbsp_fix_new, zed_rt_dbsp_fix_step_reach, zed_rt_dbsp_handle_free,
    zed_rt_dbsp_live_handles, zed_rt_dbsp_wave_advance, zed_rt_dbsp_wave_depth,
    zed_rt_dbsp_wave_enter_scope, zed_rt_dbsp_wave_leave_scope, zed_rt_dbsp_wave_new,
    zed_rt_dbsp_wave_validate_graph, zed_rt_zset_add, zed_rt_zset_count, zed_rt_zset_distinct,
    zed_rt_zset_filter, zed_rt_zset_insert, zed_rt_zset_insert_batch, zed_rt_zset_join,
    zed_rt_zset_len, zed_rt_zset_map, zed_rt_zset_negate, zed_rt_zset_new, zed_rt_zset_weight_of,
};

#[test]
#[expect(
    unsafe_code,
    reason = "exercising ZSet, WaveScope, and NestedFix C-ABI"
)]
fn dbsp_cabi_zset_wave_and_fix_exhaustive_paths() {
    let mut ctx = RtContext::new(64);
    let cp = &raw mut ctx;
    let null_m: *mut RtContext = std::ptr::null_mut();
    let null_c: *const RtContext = std::ptr::null();

    // SAFETY: Null pointers are explicitly handled; live pointers belong to `ctx`.
    unsafe {
        assert_eq!(zed_rt_dbsp_live_handles(null_c), 0);
        assert_eq!(zed_rt_dbsp_live_handles(cp), 0);
        assert_eq!(zed_rt_dbsp_handle_free(null_m, 1), 0);
        assert_eq!(zed_rt_zset_new(null_m), 0);
        assert_eq!(zed_rt_zset_insert(null_m, 1, 1, 1, 1), -1);
        assert_eq!(
            zed_rt_zset_insert_batch(
                null_m,
                1,
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                1
            ),
            -1
        );
        assert_eq!(zed_rt_zset_add(null_m, 1, 2), 0);
        assert_eq!(zed_rt_zset_negate(null_m, 1), 0);
        assert_eq!(zed_rt_zset_filter(null_m, 1, 0, 0), 0);
        assert_eq!(zed_rt_zset_map(null_m, 1, 0, 0), 0);
        assert_eq!(zed_rt_zset_join(null_m, 1, 2), 0);
        assert_eq!(zed_rt_zset_distinct(null_m, 1), 0);
        let mut w_out = 0i64;
        assert_eq!(zed_rt_zset_count(null_c, 1, &raw mut w_out), -1);
        assert_eq!(zed_rt_zset_count(cp, 1, std::ptr::null_mut()), -1);
        assert_eq!(zed_rt_zset_len(null_c, 1), -1);
        assert_eq!(zed_rt_zset_weight_of(null_c, 1, 1, 1), 0);

        let z1 = zed_rt_zset_new(cp);
        let z2 = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, 999, 1, 1, 1), -1);
        assert_eq!(zed_rt_zset_insert(cp, z1, 1, 10, 0), 0);
        assert_eq!(zed_rt_zset_insert(cp, z1, 1, 10, i64::MAX), 0);
        assert_eq!(zed_rt_zset_insert(cp, z1, 1, 10, 1), -2);
        assert_eq!(
            zed_rt_zset_insert_batch(
                cp,
                999,
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                0
            ),
            -1
        );
        assert_eq!(
            zed_rt_zset_insert_batch(
                cp,
                z1,
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                0
            ),
            0
        );
        let ks = [1i64, 1];
        let vs = [20i64, 20];
        let ws_cancel = [5i64, -5];
        assert_eq!(
            zed_rt_zset_insert_batch(cp, z2, ks.as_ptr(), vs.as_ptr(), ws_cancel.as_ptr(), 2),
            0
        );
        let ws_ovf = [i64::MAX, 1];
        assert_eq!(
            zed_rt_zset_insert_batch(cp, z2, ks.as_ptr(), vs.as_ptr(), ws_ovf.as_ptr(), 2),
            -2
        );
        let (k1, v1, w1) = ([1i64], [10i64], [1i64]);
        assert_eq!(
            zed_rt_zset_insert_batch(cp, z1, k1.as_ptr(), v1.as_ptr(), w1.as_ptr(), 1),
            -2
        );
        assert_eq!(zed_rt_zset_insert(cp, z2, 1, 10, 1), 0);
        assert_eq!(zed_rt_zset_add(cp, z1, 999), 0);
        assert_eq!(zed_rt_zset_add(cp, z1, z2), 0);
        assert_eq!(zed_rt_zset_negate(cp, 999), 0);
        let zmin = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, zmin, 1, 1, i64::MIN), 0);
        assert_eq!(zed_rt_zset_negate(cp, zmin), 0);
        assert_eq!(zed_rt_zset_filter(cp, 999, 0, 0), 0);
        assert_eq!(zed_rt_zset_filter(cp, z1, 99, 0), 0);
        assert_eq!(zed_rt_zset_map(cp, 999, 0, 0), 0);
        assert_eq!(zed_rt_zset_map(cp, z1, 99, 0), 0);
        assert_eq!(zed_rt_zset_distinct(cp, 999), 0);
        assert_eq!(zed_rt_zset_count(cp, 999, &raw mut w_out), -1);
        assert_eq!(zed_rt_zset_insert(cp, z1, 2, 20, 1), 0);
        assert_eq!(zed_rt_zset_count(cp, z1, &raw mut w_out), -2);
        assert_eq!(zed_rt_zset_len(cp, z1), 2);
        assert_eq!(zed_rt_zset_weight_of(cp, z1, 1, 10), i64::MAX);

        // Join value-addition overflow, weight overflow, and consolidation weight overflow.
        let j1 = zed_rt_zset_new(cp);
        let j2 = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_join(cp, j1, 999), 0);
        assert_eq!(zed_rt_zset_insert(cp, j1, 1, i64::MAX, 1), 0);
        assert_eq!(zed_rt_zset_insert(cp, j2, 1, 1, 1), 0);
        assert_eq!(zed_rt_zset_join(cp, j1, j2), 0);
        let j3 = zed_rt_zset_new(cp);
        let j4 = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, j3, 1, 1, i64::MAX), 0);
        assert_eq!(zed_rt_zset_insert(cp, j3, 1, 2, 1), 0);
        assert_eq!(zed_rt_zset_insert(cp, j4, 1, 2, 1), 0);
        assert_eq!(zed_rt_zset_insert(cp, j4, 1, 1, 1), 0);
        assert_eq!(zed_rt_zset_join(cp, j3, j4), 0);
        let j5 = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, j5, 1, 1, 2), 0);
        assert_eq!(zed_rt_zset_join(cp, j3, j5), 0);

        // Happy paths across all ZSet ops.
        let va = zed_rt_zset_new(cp);
        let vb = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, va, 1, 5, 2), 0);
        assert_eq!(zed_rt_zset_insert(cp, vb, 1, 6, 3), 0);
        let h_add = zed_rt_zset_add(cp, va, vb);
        let h_neg = zed_rt_zset_negate(cp, va);
        let h_flt = zed_rt_zset_filter(cp, va, 0, 0);
        let h_map = zed_rt_zset_map(cp, va, 1, 1);
        let h_jn = zed_rt_zset_join(cp, va, vb);
        let h_dst = zed_rt_zset_distinct(cp, va);
        assert_eq!(zed_rt_zset_count(cp, h_jn, &raw mut w_out), 0);
        assert_eq!(w_out, 6);

        // WaveScope & NestedFix C-ABI including null ctx, wrong-slot-kind, fuel exhaustion, and null out_iters.
        assert_eq!(zed_rt_dbsp_wave_new(null_m, 0), 0);
        assert_eq!(zed_rt_dbsp_wave_enter_scope(null_m, 1, 1), -1);
        assert_eq!(zed_rt_dbsp_wave_leave_scope(null_m, 1), -1);
        assert_eq!(zed_rt_dbsp_wave_advance(null_m, 1, 1), -1);
        assert_eq!(zed_rt_dbsp_wave_depth(null_c, 1), -1);
        let wv = zed_rt_dbsp_wave_new(cp, 0);
        for bad_h in [0u64, z1] {
            assert_eq!(zed_rt_dbsp_wave_enter_scope(cp, bad_h, 1), -1);
            assert_eq!(zed_rt_dbsp_wave_leave_scope(cp, bad_h), -1);
            assert_eq!(zed_rt_dbsp_wave_advance(cp, bad_h, 1), -1);
            assert_eq!(zed_rt_dbsp_wave_depth(cp, bad_h), -1);
        }
        assert_eq!(zed_rt_dbsp_wave_leave_scope(cp, wv), -1);
        assert_eq!(zed_rt_dbsp_wave_enter_scope(cp, wv, 1), 0);
        assert_eq!(zed_rt_dbsp_wave_depth(cp, wv), 2);
        assert_eq!(zed_rt_dbsp_wave_advance(cp, wv, 1), 0);
        assert_eq!(zed_rt_dbsp_wave_advance(cp, wv, u64::MAX), -1);
        assert_eq!(zed_rt_dbsp_wave_leave_scope(cp, wv), 0);

        assert_eq!(
            zed_rt_dbsp_wave_validate_graph(
                std::ptr::null(),
                1,
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                0
            ),
            -1
        );
        assert_eq!(
            zed_rt_dbsp_wave_validate_graph(
                std::ptr::null(),
                0,
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                std::ptr::null(),
                0
            ),
            0
        );
        let bad_depths = [0usize];
        let bad_f = [0usize];
        let bad_t = [0usize];
        let bad_k = [0u8];
        let bad_l = [0usize];
        let bad_d = [0u64];
        assert_eq!(
            zed_rt_dbsp_wave_validate_graph(
                bad_depths.as_ptr(),
                1,
                bad_f.as_ptr(),
                bad_t.as_ptr(),
                bad_k.as_ptr(),
                bad_l.as_ptr(),
                bad_d.as_ptr(),
                1
            ),
            -1
        );

        let edges = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, edges, 1, 2, 1), 0);
        assert_eq!(zed_rt_zset_insert(cp, edges, 2, 3, 1), 0);
        let seed = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, seed, 1, 0, 1), 0);
        assert_eq!(zed_rt_dbsp_fix_new(null_m, edges, 4), 0);
        assert_eq!(zed_rt_dbsp_fix_new(cp, wv, 4), 0);
        assert_eq!(zed_rt_dbsp_fix_new(cp, edges, 0), 0);
        let fx_low = zed_rt_dbsp_fix_new(cp, edges, 1);
        let fx_ok = zed_rt_dbsp_fix_new(cp, edges, 8);
        assert_eq!(
            zed_rt_dbsp_fix_step_reach(null_m, fx_ok, 0, seed, std::ptr::null_mut()),
            0
        );
        assert_eq!(
            zed_rt_dbsp_fix_step_reach(cp, wv, 0, seed, std::ptr::null_mut()),
            0
        );
        assert_eq!(
            zed_rt_dbsp_fix_step_reach(cp, fx_low, 0, seed, std::ptr::null_mut()),
            0
        );
        let mut iters = 0usize;
        let out_fix = zed_rt_dbsp_fix_step_reach(cp, fx_ok, 0, seed, &raw mut iters);
        assert!(out_fix != 0 && iters >= 1);
        let out_fix2 = zed_rt_dbsp_fix_step_reach(cp, fx_ok, 1, seed, std::ptr::null_mut());
        assert_ne!(out_fix2, 0);

        for h in [
            z1, z2, zmin, j1, j2, j3, j4, j5, va, vb, h_add, h_neg, h_flt, h_map, h_jn, h_dst, wv,
            edges, seed, fx_low, fx_ok, out_fix, out_fix2,
        ] {
            assert_eq!(zed_rt_dbsp_handle_free(cp, h), 1);
        }
        assert_eq!(zed_rt_dbsp_live_handles(cp), 0);
    }
}
