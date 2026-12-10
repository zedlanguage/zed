//! Direct C-ABI boundary, corner-case, error-branch, and leak-free teardown tests
//! for `zed_rt::abi_dbsp`, `abi_dbsp_wave`, `abi_dbsp_fix`, `abi_dbsp_ops`,
//! `abi_dbsp_state`, and `abi_dbsp_word` (`R5-02a`, `R5-03`).

use std::ptr;

use zed_rt::abi::{
    zed_rt_ctx_new, zed_rt_ctx_try_free, zed_rt_dec_rc, zed_rt_live_objects, zed_rt_zset_add,
    zed_rt_zset_count, zed_rt_zset_distinct, zed_rt_zset_filter, zed_rt_zset_insert,
    zed_rt_zset_insert_batch, zed_rt_zset_join, zed_rt_zset_len, zed_rt_zset_map,
    zed_rt_zset_negate, zed_rt_zset_new, zed_rt_zset_weight_of,
};
use zed_rt::abi_dbsp::{
    zed_rt_dbsp_apply, zed_rt_dbsp_delay_new, zed_rt_dbsp_delay_step,
    zed_rt_dbsp_differentiator_new, zed_rt_dbsp_differentiator_step, zed_rt_dbsp_fix_new,
    zed_rt_dbsp_fix_step_reach, zed_rt_dbsp_handle_free, zed_rt_dbsp_integrator_len,
    zed_rt_dbsp_integrator_new, zed_rt_dbsp_integrator_step, zed_rt_dbsp_integrator_weight_of,
    zed_rt_dbsp_live_handles, zed_rt_dbsp_sliding_window_new, zed_rt_dbsp_sliding_window_push,
    zed_rt_dbsp_wave_advance, zed_rt_dbsp_wave_depth, zed_rt_dbsp_wave_enter_scope,
    zed_rt_dbsp_wave_leave_scope, zed_rt_dbsp_wave_new, zed_rt_dbsp_wave_validate_graph,
    zed_rt_dbsp_window_active, zed_rt_dbsp_window_new, zed_rt_dbsp_window_push,
};
use zed_rt::abi_dbsp_ops::{
    FILTER_ALWAYS_TRUE, FILTER_KEY_GE, FILTER_KEY_LT, FILTER_POS_WEIGHT, FILTER_VAL_GT,
    FILTER_VAL_LT, FILTER_VAL_MOD_ZERO, MAP_ADD_KEY, MAP_ADD_VAL, MAP_IDENTITY, MAP_KEY_MOD,
    MAP_MUL_KEY, MAP_MUL_VAL,
};
use zed_rt::abi_dbsp_word::dbsp_op;
use zed_rt::{RtContext, Word, builtin_atom};

const INVALID: u32 = 101;
const OVERFLOW: u32 = 102;
const FUEL: u32 = 103;
const ALLOC: u32 = 104;

fn pack_atoms() -> (u64, u64) {
    (
        u64::from(INVALID) | (u64::from(OVERFLOW) << 32),
        u64::from(FUEL) | (u64::from(ALLOC) << 32),
    )
}

#[test]
fn zset_cabi_signed_deltas_cancellation_ops_and_error_paths() {
    #[expect(
        unsafe_code,
        reason = "testing raw zed-rt C-ABI ZSet lifecycle and null guards"
    )]
    // SAFETY: Every non-null `ctx` is created by `zed_rt_ctx_new` and freed once at end.
    unsafe {
        let null_ctx: *mut RtContext = ptr::null_mut();
        assert_eq!(zed_rt_dbsp_live_handles(null_ctx), 0);
        assert_eq!(zed_rt_dbsp_handle_free(null_ctx, 1), 0);
        assert_eq!(zed_rt_zset_new(null_ctx), 0);
        assert_eq!(zed_rt_zset_insert(null_ctx, 1, 1, 2, 1), -1);
        assert_eq!(
            zed_rt_zset_insert_batch(null_ctx, 1, ptr::null(), ptr::null(), ptr::null(), 0),
            -1
        );
        assert_eq!(zed_rt_zset_add(null_ctx, 1, 2), 0);
        assert_eq!(zed_rt_zset_negate(null_ctx, 1), 0);
        assert_eq!(zed_rt_zset_filter(null_ctx, 1, 0, 0), 0);
        assert_eq!(zed_rt_zset_map(null_ctx, 1, 0, 0), 0);
        assert_eq!(zed_rt_zset_join(null_ctx, 1, 2), 0);
        assert_eq!(zed_rt_zset_distinct(null_ctx, 1), 0);
        let mut total = 0i64;
        assert_eq!(zed_rt_zset_count(null_ctx, 1, &raw mut total), -1);
        assert_eq!(zed_rt_zset_len(null_ctx, 1), -1);
        assert_eq!(zed_rt_zset_weight_of(null_ctx, 1, 0, 0), 0);

        let ctx = zed_rt_ctx_new(64);
        assert_eq!(zed_rt_dbsp_live_handles(ctx), 0);

        let a = zed_rt_zset_new(ctx);
        let b = zed_rt_zset_new(ctx);
        assert_ne!(a, 0);
        assert_ne!(b, 0);
        assert_eq!(zed_rt_zset_insert(ctx, a, 1, 10, 0), 0);
        assert_eq!(zed_rt_zset_len(ctx, a), 0);

        let ks = [1, 2, 1, 3];
        let vs = [10, 20, 10, 30];
        let ws = [2, 3, -2, -1];
        assert_eq!(
            zed_rt_zset_insert_batch(ctx, a, ks.as_ptr(), vs.as_ptr(), ws.as_ptr(), ks.len()),
            0
        );
        // (1, 10) canceled (+2 - 2 == 0), leaving (2, 20, +3) and (3, 30, -1).
        assert_eq!(zed_rt_zset_len(ctx, a), 2);
        assert_eq!(zed_rt_zset_weight_of(ctx, a, 1, 10), 0);
        assert_eq!(zed_rt_zset_weight_of(ctx, a, 2, 20), 3);
        assert_eq!(zed_rt_zset_weight_of(ctx, a, 3, 30), -1);
        assert_eq!(zed_rt_zset_count(ctx, a, &raw mut total), 0);
        assert_eq!(total, 2);

        // Negate and add back -> exact zero cancellation (`a + (-a) == empty`).
        let neg_a = zed_rt_zset_negate(ctx, a);
        let zero = zed_rt_zset_add(ctx, a, neg_a);
        assert_eq!(zed_rt_zset_len(ctx, zero), 0);

        // Checked overflow on `i64::MAX + 1` and `i64::MIN.negate()`.
        assert_eq!(zed_rt_zset_insert(ctx, b, 9, 9, i64::MAX), 0);
        assert_eq!(zed_rt_zset_insert(ctx, b, 9, 9, 1), -2);
        let ov_neg = zed_rt_zset_new(ctx);
        assert_eq!(zed_rt_zset_insert(ctx, ov_neg, 1, 1, i64::MIN), 0);
        assert_eq!(zed_rt_zset_negate(ctx, ov_neg), 0);

        // All 7 filter predicates + error branches.
        for (pred, p) in [
            (FILTER_ALWAYS_TRUE, 0),
            (FILTER_VAL_GT, 15),
            (FILTER_VAL_LT, 25),
            (FILTER_KEY_GE, 2),
            (FILTER_KEY_LT, 3),
            (FILTER_VAL_MOD_ZERO, 10),
            (FILTER_POS_WEIGHT, 0),
        ] {
            let fh = zed_rt_zset_filter(ctx, a, pred, p);
            assert_ne!(fh, 0);
            assert_eq!(zed_rt_dbsp_handle_free(ctx, fh), 1);
        }
        assert_eq!(zed_rt_zset_filter(ctx, a, FILTER_VAL_MOD_ZERO, 0), 0);
        assert_eq!(zed_rt_zset_filter(ctx, a, 99, 0), 0);

        // All 6 map operators + error branches.
        for (tag, p) in [
            (MAP_IDENTITY, 0),
            (MAP_ADD_VAL, 5),
            (MAP_MUL_VAL, 2),
            (MAP_ADD_KEY, 1),
            (MAP_MUL_KEY, 3),
            (MAP_KEY_MOD, 2),
        ] {
            let mh = zed_rt_zset_map(ctx, a, tag, p);
            assert_ne!(mh, 0);
            assert_eq!(zed_rt_dbsp_handle_free(ctx, mh), 1);
        }
        assert_eq!(zed_rt_zset_map(ctx, a, MAP_KEY_MOD, 0), 0);
        assert_eq!(zed_rt_zset_map(ctx, a, 99, 0), 0);

        // Distinct & bilinear equijoin.
        let dist = zed_rt_zset_distinct(ctx, a);
        assert_eq!(zed_rt_zset_len(ctx, dist), 1);
        assert_eq!(zed_rt_zset_weight_of(ctx, dist, 2, 20), 1);
        let rhs = zed_rt_zset_new(ctx);
        assert_eq!(zed_rt_zset_insert(ctx, rhs, 2, 5, 2), 0);
        let joined = zed_rt_zset_join(ctx, a, rhs);
        assert_eq!(zed_rt_zset_weight_of(ctx, joined, 2, 25), 6);

        // Free all handles and verify stale handle rejection + zero leaks.
        for h in [a, b, neg_a, zero, ov_neg, dist, rhs, joined] {
            assert_eq!(zed_rt_dbsp_handle_free(ctx, h), 1);
        }
        assert_eq!(zed_rt_dbsp_handle_free(ctx, a), 0);
        assert_eq!(zed_rt_zset_len(ctx, a), -1);
        assert_eq!(zed_rt_dbsp_live_handles(ctx), 0);
        assert_eq!(zed_rt_live_objects(ctx), 0);
        assert_eq!(zed_rt_ctx_try_free(ctx), 0);
    }
}

#[test]
fn temporal_window_wave_and_nested_fix_cabi_roundtrip() {
    #[expect(
        unsafe_code,
        reason = "testing raw zed-rt C-ABI delay, window, wave, and fix"
    )]
    // SAFETY: `ctx` is created by `zed_rt_ctx_new` and freed after releasing all handles.
    unsafe {
        let ctx = zed_rt_ctx_new(64);
        assert_eq!(zed_rt_dbsp_delay_new(ctx, 0), 0);
        assert_eq!(zed_rt_dbsp_window_new(ctx, 0, 0, 3), 0);
        assert_eq!(zed_rt_dbsp_window_new(ctx, 10, -1, 3), 0);
        assert_eq!(zed_rt_dbsp_window_new(ctx, 10, 0, 9), 0);
        assert_eq!(zed_rt_dbsp_sliding_window_new(ctx, 0, 5), 0);
        assert_eq!(zed_rt_dbsp_sliding_window_new(ctx, 10, 0), 0);
        assert_eq!(zed_rt_dbsp_sliding_window_new(ctx, 2000, 1), 0);

        // D(I(s)) == s + bounded Z^-1 delay + empty-delta fast path.
        let delay = zed_rt_dbsp_delay_new(ctx, 1);
        let integ = zed_rt_dbsp_integrator_new(ctx);
        let diff = zed_rt_dbsp_differentiator_new(ctx);
        let empty = zed_rt_zset_new(ctx);
        let w0 = zed_rt_zset_new(ctx);
        assert_eq!(zed_rt_zset_insert(ctx, w0, 1, 10, 2), 0);
        assert_eq!(zed_rt_dbsp_integrator_step(ctx, integ, empty), 0);
        assert_eq!(zed_rt_dbsp_integrator_step(ctx, integ, w0), 0);
        assert_eq!(zed_rt_dbsp_integrator_len(ctx, integ), 1);
        assert_eq!(zed_rt_dbsp_integrator_weight_of(ctx, integ, 1, 10), 2);
        let d0 = zed_rt_dbsp_delay_step(ctx, delay, w0);
        assert_eq!(zed_rt_zset_len(ctx, d0), 0);
        let d1 = zed_rt_dbsp_delay_step(ctx, delay, empty);
        assert_eq!(zed_rt_zset_weight_of(ctx, d1, 1, 10), 2);
        let df0 = zed_rt_dbsp_differentiator_step(ctx, diff, w0);
        assert_eq!(zed_rt_zset_weight_of(ctx, df0, 1, 10), 2);
        let df1 = zed_rt_dbsp_differentiator_step(ctx, diff, w0);
        assert_eq!(zed_rt_zset_len(ctx, df1), 0);

        // Tumbling + sliding window watermark closure & late rejection.
        let twin = zed_rt_dbsp_window_new(ctx, 10, 0, 3);
        let swin = zed_rt_dbsp_sliding_window_new(ctx, 10, 5);
        let mut closed = 0usize;
        assert_eq!(
            zed_rt_dbsp_window_push(ctx, twin, 2, 1, 5, 1, &raw mut closed),
            0
        );
        assert_eq!(closed, 0);
        assert_eq!(zed_rt_dbsp_window_active(ctx, twin), 1);
        assert_eq!(
            zed_rt_dbsp_window_push(ctx, twin, 12, 1, 7, 1, &raw mut closed),
            0
        );
        assert_eq!(closed, 1);
        // Late event at t = 1 rejected under LatePolicy::Reject (3).
        assert_eq!(
            zed_rt_dbsp_window_push(ctx, twin, 1, 1, 9, 1, &raw mut closed),
            -2
        );
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(ctx, swin, 6, 1, 10, 1, &raw mut closed),
            0
        );
        assert!(zed_rt_dbsp_window_active(ctx, swin) >= 1);
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(ctx, swin, 20, 1, 20, 1, &raw mut closed),
            0
        );
        assert!(closed >= 1);

        // Scoped WaveScope EnterScope / LeaveScope / Advance & Delta(C) > 0 graph validation.
        let wave = zed_rt_dbsp_wave_new(ctx, 0);
        assert_eq!(zed_rt_dbsp_wave_depth(ctx, wave), 1);
        assert_eq!(zed_rt_dbsp_wave_leave_scope(ctx, wave), -1);
        assert_eq!(zed_rt_dbsp_wave_enter_scope(ctx, wave, 0), 0);
        assert_eq!(zed_rt_dbsp_wave_depth(ctx, wave), 2);
        assert_eq!(zed_rt_dbsp_wave_advance(ctx, wave, 1), 0);
        assert_eq!(zed_rt_dbsp_wave_leave_scope(ctx, wave), 0);
        assert_eq!(zed_rt_dbsp_wave_depth(ctx, wave), 1);

        // Valid scoped cycle with positive Delay at scope 0.
        let depths = [0usize, 1, 1, 0];
        let froms = [0usize, 1, 2, 3];
        let tos = [1usize, 2, 3, 0];
        let kinds_ok = [2u8, 1, 3, 1]; // Enter, Advance(1,+1), Leave, Advance(0,+1)
        let levels_ok = [0usize, 1, 0, 0];
        let deltas_ok = [0u64, 1, 0, 1];
        assert_eq!(
            zed_rt_dbsp_wave_validate_graph(
                depths.as_ptr(),
                depths.len(),
                froms.as_ptr(),
                tos.as_ptr(),
                kinds_ok.as_ptr(),
                levels_ok.as_ptr(),
                deltas_ok.as_ptr(),
                froms.len(),
            ),
            0
        );
        // Zero-delay outer cycle (only inner coordinate advanced, erased by LeaveScope) -> -1!
        let kinds_bad = [2u8, 1, 3, 0];
        assert_eq!(
            zed_rt_dbsp_wave_validate_graph(
                depths.as_ptr(),
                depths.len(),
                froms.as_ptr(),
                tos.as_ptr(),
                kinds_bad.as_ptr(),
                levels_ok.as_ptr(),
                deltas_ok.as_ptr(),
                froms.len(),
            ),
            -1
        );

        // Witnessed 2D NestedFixRunner on cycle 1->2->3->1 + retraction!
        let edges = zed_rt_zset_new(ctx);
        assert_eq!(zed_rt_zset_insert(ctx, edges, 1, 2, 1), 0);
        assert_eq!(zed_rt_zset_insert(ctx, edges, 2, 3, 1), 0);
        assert_eq!(zed_rt_zset_insert(ctx, edges, 3, 1, 1), 0);
        assert_eq!(zed_rt_dbsp_fix_new(ctx, edges, 0), 0);
        let fix = zed_rt_dbsp_fix_new(ctx, edges, 16);
        let seed0 = zed_rt_zset_new(ctx);
        assert_eq!(zed_rt_zset_insert(ctx, seed0, 1, 0, 1), 0);
        let mut iters = 0usize;
        let out0 = zed_rt_dbsp_fix_step_reach(ctx, fix, 0, seed0, &raw mut iters);
        assert_ne!(out0, 0);
        assert!(iters >= 2);
        assert_eq!(zed_rt_zset_len(ctx, out0), 3);
        let seed1 = zed_rt_zset_negate(ctx, seed0);
        let out1 = zed_rt_dbsp_fix_step_reach(ctx, fix, 1, seed1, &raw mut iters);
        assert_eq!(zed_rt_zset_len(ctx, out1), 3);
        assert_eq!(zed_rt_zset_weight_of(ctx, out1, 2, 0), -1);

        // `zed_rt_dbsp_apply` null context, atom passthrough, and invalid opcode controls.
        let (lo, hi) = pack_atoms();
        let u = Word::unit();
        let r_null = zed_rt_dbsp_apply(
            ptr::null_mut(),
            lo,
            hi,
            u.tag(),
            u.payload(),
            u.tag(),
            u.payload(),
            u.tag(),
            u.payload(),
            u.tag(),
            u.payload(),
        );
        assert_eq!(r_null, Word::atom(builtin_atom::TYPE_MISMATCH));
        let bad_op = Word::int(999);
        let r_bad = zed_rt_dbsp_apply(
            ctx,
            lo,
            hi,
            bad_op.tag(),
            bad_op.payload(),
            u.tag(),
            u.payload(),
            u.tag(),
            u.payload(),
            u.tag(),
            u.payload(),
        );
        assert_eq!(r_bad, Word::atom(INVALID));
        let user_atom = Word::atom(77);
        let op_ok = Word::int(dbsp_op::ZSET_COUNT);
        let r_atom = zed_rt_dbsp_apply(
            ctx,
            lo,
            hi,
            op_ok.tag(),
            op_ok.payload(),
            user_atom.tag(),
            user_atom.payload(),
            u.tag(),
            u.payload(),
            u.tag(),
            u.payload(),
        );
        assert_eq!(r_atom, user_atom);
        zed_rt_dec_rc(ctx, r_atom);

        for h in [
            delay, integ, diff, empty, w0, d0, d1, df0, df1, twin, swin, wave, edges, fix, seed0,
            out0, seed1, out1,
        ] {
            assert_eq!(zed_rt_dbsp_handle_free(ctx, h), 1);
        }
        assert_eq!(zed_rt_dbsp_live_handles(ctx), 0);
        assert_eq!(zed_rt_live_objects(ctx), 0);
        assert_eq!(zed_rt_ctx_try_free(ctx), 0);
    }
}

#[test]
fn cabi_null_wrong_slot_free_list_reuse_and_word_codec_edges() {
    use zed_rt::abi::{zed_rt_array_new, zed_rt_pvec_empty, zed_rt_str_new, zed_rt_tuple_new};
    use zed_rt::abi_dbsp_state::NestedReachHandle;
    use zed_rt::abi_dbsp_word::{DbspFail, DbspVal, eval_dbsp_value};
    use zed_rt::zset::{ZBatch, ZEntry};

    #[expect(
        unsafe_code,
        reason = "exercising all C-ABI null/wrong-slot/reuse/depth error branches"
    )]
    // SAFETY: Non-null `ctx` is allocated by `zed_rt_ctx_new` and freed after releasing all objects.
    unsafe {
        let null_ctx: *mut RtContext = ptr::null_mut();
        let mut cnt = 0usize;
        assert_eq!(zed_rt_dbsp_delay_new(null_ctx, 1), 0);
        assert_eq!(zed_rt_dbsp_delay_step(null_ctx, 1, 2), 0);
        assert_eq!(zed_rt_dbsp_integrator_new(null_ctx), 0);
        assert_eq!(zed_rt_dbsp_integrator_step(null_ctx, 1, 2), -1);
        assert_eq!(zed_rt_dbsp_integrator_len(null_ctx, 1), -1);
        assert_eq!(zed_rt_dbsp_integrator_weight_of(null_ctx, 1, 0, 0), 0);
        assert_eq!(zed_rt_dbsp_differentiator_new(null_ctx), 0);
        assert_eq!(zed_rt_dbsp_differentiator_step(null_ctx, 1, 2), 0);
        assert_eq!(zed_rt_dbsp_window_new(null_ctx, 10, 0, 0), 0);
        assert_eq!(
            zed_rt_dbsp_window_push(null_ctx, 1, 0, 0, 0, 1, &raw mut cnt),
            -1
        );
        assert_eq!(zed_rt_dbsp_window_active(null_ctx, 1), -1);
        assert_eq!(zed_rt_dbsp_sliding_window_new(null_ctx, 10, 5), 0);
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(null_ctx, 1, 0, 0, 0, 1, &raw mut cnt),
            -1
        );
        assert_eq!(zed_rt_dbsp_wave_new(null_ctx, 0), 0);
        assert_eq!(zed_rt_dbsp_wave_enter_scope(null_ctx, 1, 0), -1);
        assert_eq!(zed_rt_dbsp_wave_leave_scope(null_ctx, 1), -1);
        assert_eq!(zed_rt_dbsp_wave_advance(null_ctx, 1, 1), -1);
        assert_eq!(zed_rt_dbsp_wave_depth(null_ctx, 1), -1);
        assert_eq!(zed_rt_dbsp_fix_new(null_ctx, 1, 4), 0);
        assert_eq!(
            zed_rt_dbsp_fix_step_reach(null_ctx, 1, 0, 2, &raw mut cnt),
            0
        );
        assert_eq!(
            zed_rt_dbsp_wave_validate_graph(
                ptr::null(),
                1,
                ptr::null(),
                ptr::null(),
                ptr::null(),
                ptr::null(),
                ptr::null(),
                0
            ),
            -1
        );

        let ctx = zed_rt_ctx_new(64);
        // Allocate zset first (slot 0), then integrator/delay/diff/fix (slots > 0) so `ua > ub`
        // branch of `get_pair_mut` is exercised alongside free-list slot reuse!
        let z = zed_rt_zset_new(ctx);
        assert_eq!(zed_rt_zset_insert(ctx, z, 1, 2, 1), 0);
        let integ = zed_rt_dbsp_integrator_new(ctx);
        let delay = zed_rt_dbsp_delay_new(ctx, 1);
        let diff = zed_rt_dbsp_differentiator_new(ctx);
        let fix = zed_rt_dbsp_fix_new(ctx, z, 4);
        let w0 = zed_rt_dbsp_window_new(ctx, 10, 0, 0);
        let w1 = zed_rt_dbsp_window_new(ctx, 10, 0, 1);
        let w2 = zed_rt_dbsp_window_new(ctx, 10, 0, 2);
        let sw = zed_rt_dbsp_sliding_window_new(ctx, 10, 5);
        assert_eq!(zed_rt_dbsp_integrator_step(ctx, integ, z), 0);
        let d_out = zed_rt_dbsp_delay_step(ctx, delay, z);
        let df_out = zed_rt_dbsp_differentiator_step(ctx, diff, z);
        let fx_out = zed_rt_dbsp_fix_step_reach(ctx, fix, 0, z, &raw mut cnt);
        assert_ne!(d_out, 0);
        assert_ne!(df_out, 0);
        assert_ne!(fx_out, 0);

        // Wrong slot types & self-pair `a == b` fail closed.
        assert_eq!(zed_rt_dbsp_integrator_step(ctx, z, z), -1);
        assert_eq!(zed_rt_dbsp_integrator_len(ctx, z), -1);
        assert_eq!(zed_rt_dbsp_integrator_weight_of(ctx, z, 1, 2), 0);
        assert_eq!(
            zed_rt_dbsp_window_push(ctx, z, 0, 1, 2, 1, ptr::null_mut()),
            -1
        );
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(ctx, z, 0, 1, 2, 1, ptr::null_mut()),
            -1
        );
        assert_eq!(zed_rt_dbsp_window_active(ctx, z), -1);
        assert_eq!(zed_rt_dbsp_wave_enter_scope(ctx, z, 0), -1);
        assert_eq!(zed_rt_dbsp_wave_leave_scope(ctx, z), -1);
        assert_eq!(zed_rt_dbsp_wave_advance(ctx, z, 1), -1);
        assert_eq!(zed_rt_dbsp_wave_depth(ctx, z), -1);
        assert_eq!(zed_rt_dbsp_fix_new(ctx, integ, 4), 0);
        assert_eq!(zed_rt_dbsp_fix_step_reach(ctx, z, 0, z, ptr::null_mut()), 0);
        // Sliding window late rejection and weight cancellation.
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(ctx, sw, 20, 1, 2, 1, ptr::null_mut()),
            0
        );
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(ctx, sw, 20, 1, 2, -1, ptr::null_mut()),
            0
        );
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(ctx, sw, 0, 1, 2, 1, ptr::null_mut()),
            -2
        );

        // Free-list reuse + stale handle rejection.
        assert_eq!(zed_rt_dbsp_handle_free(ctx, w0), 1);
        let reused = zed_rt_zset_new(ctx);
        assert_ne!(reused, 0);
        assert_ne!(reused, w0);
        assert_eq!(zed_rt_dbsp_window_active(ctx, w0), -1);

        // `zed_rt_dbsp_apply` over Array, Tuple, PVec, Bool, and unsupported Rope (`#invalid`).
        let (lo, hi) = pack_atoms();
        let u = Word::unit();
        let arr = zed_rt_array_new(ctx, ptr::null(), 0);
        let pv = zed_rt_pvec_empty(ctx);
        let tup = zed_rt_tuple_new(ctx, ptr::null(), 0);
        let s = zed_rt_str_new(ctx, b"x".as_ptr(), 1);
        let op_cnt = Word::int(dbsp_op::ZSET_COUNT);
        assert_eq!(
            zed_rt_dbsp_apply(
                ctx,
                lo,
                hi,
                op_cnt.tag(),
                op_cnt.payload(),
                arr.tag(),
                arr.payload(),
                u.tag(),
                u.payload(),
                u.tag(),
                u.payload()
            ),
            Word::int(0)
        );
        assert_eq!(
            zed_rt_dbsp_apply(
                ctx,
                lo,
                hi,
                op_cnt.tag(),
                op_cnt.payload(),
                pv.tag(),
                pv.payload(),
                u.tag(),
                u.payload(),
                u.tag(),
                u.payload()
            ),
            Word::int(0)
        );
        assert_eq!(
            zed_rt_dbsp_apply(
                ctx,
                lo,
                hi,
                op_cnt.tag(),
                op_cnt.payload(),
                tup.tag(),
                tup.payload(),
                u.tag(),
                u.payload(),
                u.tag(),
                u.payload()
            ),
            Word::int(0)
        );
        assert_eq!(
            zed_rt_dbsp_apply(
                ctx,
                lo,
                hi,
                op_cnt.tag(),
                op_cnt.payload(),
                s.tag(),
                s.payload(),
                u.tag(),
                u.payload(),
                u.tag(),
                u.payload()
            ),
            Word::atom(INVALID)
        );
        for w in [arr, pv, tup, s] {
            zed_rt_dec_rc(ctx, w);
        }
        for h in [
            z, integ, delay, diff, fix, w1, w2, sw, d_out, df_out, fx_out, reused,
        ] {
            assert_eq!(zed_rt_dbsp_handle_free(ctx, h), 1);
        }
        assert_eq!(zed_rt_dbsp_live_handles(ctx), 0);
        assert_eq!(zed_rt_live_objects(ctx), 0);
        assert_eq!(zed_rt_ctx_try_free(ctx), 0);
    }

    // Pure `eval_dbsp_value` overflow, invalid, and `NestedReachHandle::distinct_snapshot`.
    let max_z = DbspVal::List(vec![DbspVal::Tuple(vec![
        DbspVal::Int(1),
        DbspVal::Int(1),
        DbspVal::Int(i64::MIN),
    ])]);
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_NEGATE, &max_z, &DbspVal::Unit, &DbspVal::Unit),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_JOIN,
            &DbspVal::List(vec![]),
            &DbspVal::List(vec![DbspVal::List(vec![])]),
            &DbspVal::Unit
        ),
        Err(DbspFail::Invalid)
    );
    let edges = ZBatch::from_unsorted([ZEntry::new(1, 2, 1)]).expect("edges");
    let mut nr = NestedReachHandle::new(&edges, 8).expect("runner");
    let _ = nr.step(0, &ZBatch::singleton(1, 0, 1)).expect("step reach");
    assert_eq!(nr.distinct_snapshot().len(), 2);
}
