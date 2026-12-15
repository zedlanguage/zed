//! Integration coverage for `dag_exec_abi` serial guards, speculative sub-budget
//! trip + mandatory retry, `AtomPayload` classification, and atomic output rollback.

use std::error::Error;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use zed_rt::abi::{PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn};
use zed_rt::{
    CancelToken, RtContext, Word, builtin_atom, resolve_executor_workers, zed_rt_par_fork_all,
    zed_rt_par_fork_spec_select,
};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(
    unsafe_code,
    reason = "C-ABI lane building AtomPayload, shared 4-leaf tuple, or speculative buffer"
)]
unsafe extern "C" fn lane_dag_modes(
    ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Exclusive `ctx` and `[mode, aux_addr]` in `env_ptr`.
    let (c, mode, aux) = unsafe {
        (
            &mut *ctx,
            (*env_ptr).as_int().unwrap_or(0),
            (*env_ptr.add(1)).payload_bits() as usize,
        )
    };
    match mode {
        1 => Word::bool(true),
        2 => Word::int(9),
        3 => {
            // SAFETY: Scalar payload on `c.heap`.
            unsafe {
                c.heap
                    .alloc_atom_payload(555, Word::int(9))
                    .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
            }
        }
        4 => {
            // Reserved internal tag (`>= u32::MAX - 3`) is NOT treated as failure.
            // SAFETY: Scalar payload on `c.heap`.
            unsafe {
                c.heap
                    .alloc_atom_payload(u32::MAX - 1, Word::int(9))
                    .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
            }
        }
        5 => {
            // Shared 4-slot tuple over one 4_000B buffer (~4.1KB in lane, ~16.2KB unshared!).
            let Ok(leaf) = c.heap.alloc_bytes(&[0x77u8; 4_000]) else {
                return Word::atom(builtin_atom::ALLOC_FAILED);
            };
            // SAFETY: `leaf` is live on `c.heap`; `alloc_tuple` retains 4 refs, then drop 1.
            unsafe {
                let tup = c
                    .heap
                    .alloc_tuple(&[leaf, leaf, leaf, leaf])
                    .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
                let _ = c.heap.dec_rc(leaf);
                tup
            }
        }
        6 => {
            let entered_ptr = std::ptr::with_exposed_provenance::<AtomicBool>(aux);
            // SAFETY: `entered_ptr` points to caller stack `AtomicBool` outliving the call.
            let entered = unsafe { &*entered_ptr };
            let dl = Instant::now() + Duration::from_millis(50);
            while !entered.load(Ordering::Acquire) && Instant::now() < dl {
                std::thread::yield_now();
            }
            Word::int(0)
        }
        _ => {
            let entered_ptr = std::ptr::with_exposed_provenance::<AtomicBool>(aux);
            let res = c
                .heap
                .alloc_bytes(&[0x55u8; 8_192])
                .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
            // SAFETY: `entered_ptr` points to caller stack `AtomicBool` outliving the call.
            let entered = unsafe { &*entered_ptr };
            entered.store(true, Ordering::Release);
            res
        }
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI speculative arm thunk tripping 25% sub-budget"
)]
unsafe extern "C" fn spec_arm_alloc(
    c_ptr: *mut RtContext,
    e_ptr: *const Word,
    _f: *const u8,
) -> Word {
    // SAFETY: `e_ptr` has 2 initialized `Word` elements; forwards `mode = 7`.
    let aux = unsafe { *e_ptr.add(1) };
    let local_env = [Word::int(7), aux];
    // SAFETY: Valid `c_ptr` and `local_env`.
    unsafe { lane_dag_modes(c_ptr, local_env.as_ptr(), ptr::null()) }
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI dag_exec_abi edges, spec trip, and rollback"
)]
fn dag_exec_abi_spec_budget_trip_atom_payload_and_materialize_rollback() -> TestRes {
    let mut ctx = RtContext::with_limits(128, 1 << 20);
    let lanes3: [ParBoolLaneFn; 3] = [lane_dag_modes, lane_dag_modes, lane_dag_modes];
    let mut out1 = [Word::unit(); 1];
    let mut out2 = [Word::unit(); 2];

    // SAFETY: Valid pointers for null-env, 0-lane, 1-lane, pre-cancelled, and serial-guard edges.
    unsafe {
        assert_eq!(
            zed_rt_par_fork_all(
                &raw mut ctx,
                lanes3.as_ptr(),
                1,
                ptr::null(),
                1,
                out1.as_mut_ptr()
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_fork_all(
                &raw mut ctx,
                ptr::null(),
                0,
                ptr::null(),
                0,
                ptr::null_mut()
            ),
            Word::unit()
        );
        let env_true = [Word::int(1), Word::int(0)];
        assert_eq!(
            zed_rt_par_fork_all(
                &raw mut ctx,
                lanes3.as_ptr(),
                1,
                env_true.as_ptr(),
                2,
                out1.as_mut_ptr(),
            ),
            Word::unit()
        );
        assert_eq!(out1[0], Word::bool(true));

        let pre = CancelToken::new();
        pre.cancel();
        let _ = ctx.set_cancel_token(Some(pre));
        assert_eq!(
            zed_rt_par_fork_all(
                &raw mut ctx,
                lanes3.as_ptr(),
                1,
                env_true.as_ptr(),
                2,
                out1.as_mut_ptr(),
            ),
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        );
        let _ = ctx.set_cancel_token(None);

        assert_eq!(
            zed_rt_par_fork_spec_select(&raw mut ctx, lanes3.as_ptr(), 3, 0b11, 25, ptr::null(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_fork_spec_select(
                &raw mut ctx,
                lanes3.as_ptr(),
                2,
                0b11,
                25,
                env_true.as_ptr(),
                2
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        for (mask, pct) in [(0u32, 25u8), (0b11, 0), (0b11, 51)] {
            assert_eq!(
                zed_rt_par_fork_spec_select(
                    &raw mut ctx,
                    lanes3.as_ptr(),
                    3,
                    mask,
                    pct,
                    env_true.as_ptr(),
                    2,
                ),
                Word::bool(true)
            );
        }
        let env_oob = [Word::int(2), Word::int(0)];
        assert_eq!(
            zed_rt_par_fork_spec_select(
                &raw mut ctx,
                lanes3.as_ptr(),
                3,
                0b11,
                25,
                env_oob.as_ptr(),
                2
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // `no_spec == true` when `limit = 3` (`3 * 25 / 100 == 0`).
        let mut tiny = RtContext::with_limits(64, 3);
        assert_eq!(
            zed_rt_par_fork_spec_select(
                &raw mut tiny,
                lanes3.as_ptr(),
                3,
                0b11,
                25,
                env_true.as_ptr(),
                2
            ),
            Word::bool(true)
        );

        // Heap `AtomPayload` failure (`id = 555`) vs reserved non-failure (`id = u32::MAX - 1`).
        let env_ap_fail = [Word::int(3), Word::int(0)];
        let ap_err = zed_rt_par_fork_all(
            &raw mut ctx,
            lanes3.as_ptr(),
            2,
            env_ap_fail.as_ptr(),
            2,
            out2.as_mut_ptr(),
        );
        assert_eq!(ctx.heap.atom_payload_parts(ap_err)?.0, 555);
        ctx.heap.dec_rc(ap_err)?;

        let env_ap_res = [Word::int(4), Word::int(0)];
        assert_eq!(
            zed_rt_par_fork_all(
                &raw mut ctx,
                lanes3.as_ptr(),
                2,
                env_ap_res.as_ptr(),
                2,
                out2.as_mut_ptr(),
            ),
            Word::unit()
        );
        for w in out2 {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);

        // Synchronized speculative arm budget trip + mandatory retry under 16_384B budget.
        let spec_entered = AtomicBool::new(false);
        let env_spec = [
            Word::int(6),
            Word::int((&raw const spec_entered).expose_provenance() as i64),
        ];
        let spec_lanes: [ParBoolLaneFn; 3] = [lane_dag_modes, spec_arm_alloc, spec_arm_alloc];
        let mut spec_ctx = RtContext::with_limits(256, 16_384);
        let won = zed_rt_par_fork_spec_select(
            &raw mut spec_ctx,
            spec_lanes.as_ptr(),
            3,
            0b11,
            25,
            env_spec.as_ptr(),
            2,
        );
        assert!(won.is_heap_ptr());
        spec_ctx.heap.dec_rc(won)?;
        assert_eq!(spec_ctx.heap.live_objects(), 0);

        // Shared-DAG unsharing rollback in `materialize_outputs_atomic` (`i = 1` hits ALLOC_FAILED).
        let env_unshare = [Word::int(5), Word::int(0)];
        let mut mat_ctx = RtContext::with_limits(256, 20_000);
        let mat_res = zed_rt_par_fork_all(
            &raw mut mat_ctx,
            lanes3.as_ptr(),
            2,
            env_unshare.as_ptr(),
            2,
            out2.as_mut_ptr(),
        );
        if resolve_executor_workers(0, None, 2, 2, 2, 4).min(2) >= 2 {
            assert_eq!(mat_res, Word::atom(builtin_atom::ALLOC_FAILED));
        } else if mat_res == Word::unit() {
            for w in out2 {
                mat_ctx.heap.dec_rc(w)?;
            }
        }
        assert_eq!(mat_ctx.heap.live_objects(), 0);
    }
    Ok(())
}
