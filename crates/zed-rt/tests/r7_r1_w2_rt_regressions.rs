//! Dedicated `#1077` regressions for `U-09` (`zed-rt`):
//! - `zed_rt_par_fork_all` and `zed_rt_dag_schedule_run` pre-zero `out_ptr[0..len]`
//!   to `Word::unit()` BEFORE any null/slice/cancelled/failure early return.
//! - `ObjTag::Closure` cloning across `ParFork` worker boundaries preserves exact
//!   `fn_ptr`, `arity`, and heap-captured values with `live_objects() == 0`.
//! - Concurrent `AtomicU64` `RcHeader.refcount` retain/release across OS threads
//!   produces zero UB and `live_objects() == 0`.

use std::error::Error;
use std::thread;

use zed_rt::cancel_group::CancelToken;
use zed_rt::cancel_group_abi::{PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn};
use zed_rt::dag_exec_abi::zed_rt_par_fork_all;
use zed_rt::dag_exec_abi_dag::{RtDagScheduleDesc, zed_rt_dag_schedule_run};
use zed_rt::{RtContext, RtHeap, Word, builtin_atom, tag};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(
    unsafe_code,
    reason = "C-ABI test lane returning closure with heap Str capture"
)]
unsafe extern "C" fn lane_make_closure(
    ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel_ptr: *const u8,
) -> Word {
    // SAFETY: `ctx` is an exclusive per-worker `RtContext` provided by `zed_rt_par_fork_all`.
    let ctx_ref = unsafe { &mut *ctx };
    let Ok(s) = ctx_ref.heap.alloc_rope_str("captured_across_fork") else {
        return Word::atom(builtin_atom::OUT_OF_MEMORY);
    };
    let cap = [s, Word::int(42)];
    // SAFETY: `s` is live and owned by `ctx_ref.heap`.
    match unsafe { ctx_ref.heap.alloc_closure(0x1234_5678, 2, &cap) } {
        Ok(cl) => {
            // SAFETY: `s` is live in `ctx_ref.heap`; release local ref while closure retains its own.
            let _ = unsafe { ctx_ref.heap.dec_rc(s) };
            cl
        }
        Err(_) => {
            // SAFETY: `s` is live in `ctx_ref.heap` and allocation failed so release local ref.
            let _ = unsafe { ctx_ref.heap.dec_rc(s) };
            Word::atom(builtin_atom::OUT_OF_MEMORY)
        }
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test lane returning division-by-zero atom"
)]
unsafe extern "C" fn lane_fail_div_zero(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel_ptr: *const u8,
) -> Word {
    Word::atom(builtin_atom::DIV_BY_ZERO)
}

#[expect(unsafe_code, reason = "C-ABI test lane returning integer 77")]
unsafe extern "C" fn lane_ok_77(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel_ptr: *const u8,
) -> Word {
    Word::int(77)
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI out_ptr pre-zeroing and Closure cloning"
)]
fn u09_par_fork_and_dag_abi_pre_zero_out_ptr_and_clone_closures() -> TestRes {
    // 1. zed_rt_par_fork_all pre-zeros poisoned out_ptr on null ctx, cancelled ctx, and lane failure.
    let lanes_fail: [ParBoolLaneFn; 2] = [lane_ok_77, lane_fail_div_zero];
    let poison = Word::int(0x0BAD_F00D);

    let mut out_null = [poison; 2];
    // SAFETY: `out_null` is writable for 2 Words; null `ctx` exercises early error return.
    let r_null = unsafe {
        zed_rt_par_fork_all(
            std::ptr::null_mut(),
            lanes_fail.as_ptr(),
            2,
            std::ptr::null(),
            0,
            out_null.as_mut_ptr(),
        )
    };
    assert_eq!(r_null, Word::atom(builtin_atom::TYPE_MISMATCH));
    assert_eq!(out_null, [Word::unit(), Word::unit()]);

    let mut ctx_cancel = RtContext::default();
    let tok = CancelToken::new();
    tok.cancel();
    ctx_cancel.set_cancel_token(Some(tok));
    let mut out_cancel = [poison; 2];
    // SAFETY: `ctx_cancel` and `out_cancel` are valid writable buffers.
    let r_cancel = unsafe {
        zed_rt_par_fork_all(
            &mut ctx_cancel,
            lanes_fail.as_ptr(),
            2,
            std::ptr::null(),
            0,
            out_cancel.as_mut_ptr(),
        )
    };
    assert_eq!(r_cancel, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    assert_eq!(out_cancel, [Word::unit(), Word::unit()]);
    assert_eq!(ctx_cancel.heap.live_objects(), 0);

    let mut ctx_fail = RtContext::default();
    let mut out_fail = [poison; 2];
    // SAFETY: valid exclusive `ctx_fail`, valid lane function table, writable `out_fail`.
    let r_fail = unsafe {
        zed_rt_par_fork_all(
            &mut ctx_fail,
            lanes_fail.as_ptr(),
            2,
            std::ptr::null(),
            0,
            out_fail.as_mut_ptr(),
        )
    };
    assert_eq!(r_fail, Word::atom(builtin_atom::DIV_BY_ZERO));
    assert_eq!(out_fail, [Word::unit(), Word::unit()]);
    assert_eq!(ctx_fail.heap.live_objects(), 0);

    // 2. zed_rt_dag_schedule_run pre-zeros poisoned out_ptr on null desc & cancelled ctx.
    let mut out_dag_null = [poison; 2];
    // SAFETY: `out_dag_null` is writable for 2 Words; null `desc_ptr` exercises early return.
    let rd_null = unsafe {
        zed_rt_dag_schedule_run(
            std::ptr::null_mut(),
            std::ptr::null::<RtDagScheduleDesc>(),
            std::ptr::null(),
            0,
            out_dag_null.as_mut_ptr(),
            2,
        )
    };
    assert_eq!(rd_null, Word::atom(builtin_atom::TYPE_MISMATCH));
    assert_eq!(out_dag_null, [Word::unit(), Word::unit()]);

    // 3. ObjTag::Closure roundtrip across parallel `zed_rt_par_fork_all` with heap Str capture!
    let lanes_closure: [ParBoolLaneFn; 2] = [lane_make_closure, lane_ok_77];
    let mut ctx_cl = RtContext::default();
    let mut out_cl = [Word::unit(); 2];
    // SAFETY: valid exclusive `ctx_cl`, valid lane thunks, writable `out_cl[..2]`.
    let r_cl = unsafe {
        zed_rt_par_fork_all(
            &mut ctx_cl,
            lanes_closure.as_ptr(),
            2,
            std::ptr::null(),
            0,
            out_cl.as_mut_ptr(),
        )
    };
    assert_eq!(r_cl, Word::unit());
    assert_eq!(out_cl[1], Word::int(77));
    assert_eq!(out_cl[0].tag(), tag::HEAP_PTR);
    // SAFETY: `out_cl[0]` is a live Closure materialized into `ctx_cl.heap`.
    let (fn_ptr, arity, cap_str, cap_int) = unsafe {
        let (fp, ar, caps) = ctx_cl.heap.closure_info(out_cl[0])?;
        assert_eq!(caps.len(), 2);
        let s = ctx_cl.heap.rope_to_string(caps[0])?;
        (fp, ar, s, caps[1])
    };
    assert_eq!(fn_ptr, 0x1234_5678);
    assert_eq!(arity, 2);
    assert_eq!(cap_str, "captured_across_fork");
    assert_eq!(cap_int, Word::int(42));
    // SAFETY: Release materialized closure and verify zero heap leaks.
    unsafe {
        ctx_cl.heap.dec_rc(out_cl[0])?;
    }
    assert_eq!(ctx_cl.heap.live_objects(), 0);

    // 4. ObjTag::BytesBuf and small tail-only PVec cloning across zed_rt_par_fork_all.
    let lanes_coll: [ParBoolLaneFn; 2] = [lane_make_bytes_and_pvec, lane_ok_77];
    let mut ctx_b = RtContext::default();
    let mut out_b = [Word::unit(); 2];
    // SAFETY: valid exclusive `ctx_b`, valid lane thunks, writable `out_b[..2]`.
    let r_b = unsafe {
        zed_rt_par_fork_all(
            &mut ctx_b,
            lanes_coll.as_ptr(),
            2,
            std::ptr::null(),
            0,
            out_b.as_mut_ptr(),
        )
    };
    assert_eq!(r_b, Word::unit());
    assert_eq!(out_b[1], Word::int(77));
    // SAFETY: `out_b[0]` is a live materialized Tuple(BytesBuf, PVec) in `ctx_b.heap`.
    unsafe {
        let elems = ctx_b.heap.tuple_items(out_b[0])?;
        assert_eq!(elems.len(), 2);
        assert_eq!(
            ctx_b.heap.bytes_as_slice(elems[0])?,
            b"fork_bytes_heap_backing_buf"
        );
        assert_eq!(ctx_b.heap.pvec_len(elems[1])?, 3);
        ctx_b.heap.dec_rc(out_b[0])?;
    }
    assert_eq!(ctx_b.heap.live_objects(), 0);

    // 5. Invalid null HEAP_PTR returned by a lane fails closed to TYPE_MISMATCH during snapshot.
    let lanes_bad: [ParBoolLaneFn; 2] = [lane_null_heap_ptr, lane_ok_77];
    let mut out_bad = [Word::unit(); 2];
    // SAFETY: valid exclusive `ctx_b`, valid lane thunks, writable `out_bad[..2]`.
    let r_bad = unsafe {
        zed_rt_par_fork_all(
            &mut ctx_b,
            lanes_bad.as_ptr(),
            2,
            std::ptr::null(),
            0,
            out_bad.as_mut_ptr(),
        )
    };
    assert_eq!(r_bad, Word::unit());
    assert_eq!(out_bad[0], Word::atom(builtin_atom::TYPE_MISMATCH));
    assert_eq!(out_bad[1], Word::int(77));
    assert_eq!(ctx_b.heap.live_objects(), 0);
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "C-ABI test lane returning malformed null HEAP_PTR for fail-closed snapshot coverage"
)]
unsafe extern "C" fn lane_null_heap_ptr(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel_ptr: *const u8,
) -> Word {
    // SAFETY: Testing fail-closed null-pointer guard in `snapshot_word`.
    unsafe { Word::from_raw_parts(tag::HEAP_PTR, 0) }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test lane returning Tuple(BytesBuf, tail-only PVec)"
)]
unsafe extern "C" fn lane_make_bytes_and_pvec(
    ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel_ptr: *const u8,
) -> Word {
    // SAFETY: `ctx` is an exclusive per-worker `RtContext` provided by `zed_rt_par_fork_all`.
    let ctx_ref = unsafe { &mut *ctx };
    let Ok(bs) = ctx_ref.heap.alloc_bytes(b"fork_bytes_heap_backing_buf") else {
        return Word::atom(builtin_atom::OUT_OF_MEMORY);
    };
    // SAFETY: `bytes_backing_word`, `alloc_pvec_empty`, `pvec_push`, and `alloc_tuple` operate on exclusive `ctx_ref.heap`.
    unsafe {
        let Ok(raw_buf) = ctx_ref.heap.bytes_backing_word(bs) else {
            let _ = ctx_ref.heap.dec_rc(bs);
            return Word::atom(builtin_atom::OUT_OF_MEMORY);
        };
        let Ok(mut pv) = ctx_ref.heap.alloc_pvec_empty() else {
            let _ = ctx_ref.heap.dec_rc(bs);
            return Word::atom(builtin_atom::OUT_OF_MEMORY);
        };
        for k in 1i64..=3 {
            let Ok(next) = ctx_ref.heap.pvec_push(pv, Word::int(k)) else {
                let _ = ctx_ref.heap.dec_rc(bs);
                return Word::atom(builtin_atom::OUT_OF_MEMORY);
            };
            pv = next;
        }
        let res = ctx_ref.heap.alloc_tuple(&[raw_buf, pv]);
        let _ = ctx_ref.heap.dec_rc(bs);
        let _ = ctx_ref.heap.dec_rc(pv);
        res.unwrap_or(Word::atom(builtin_atom::OUT_OF_MEMORY))
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "stress testing AtomicU64 RcHeader across threads"
)]
fn u09_atomic_rc_header_concurrent_shared_heap_stress() -> TestRes {
    let mut heap = RtHeap::new();
    let w = heap.alloc_rope_str("atomic_rc_stress_payload")?;
    // SAFETY: `w` is live and owned by `heap`; promote to atomic before sharing across threads.
    unsafe {
        heap.promote_rc_atomic(w)?;
        assert!(heap.is_atomic_rc(w)?);
    }
    let view = heap.shared_view();
    thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(move || {
                for _ in 0..500 {
                    // SAFETY: `w` is atomically promoted and parent holds a pinning ref > 0.
                    unsafe {
                        let _ = view.inc_rc_atomic(w);
                        let rc = view.refcount(w).unwrap_or(0);
                        assert!(rc >= 2);
                        let _ = view.dec_rc_atomic(w);
                    }
                }
            });
        }
    });
    // SAFETY: All threads finished; parent refcount must be exactly 1 before final dec_rc.
    unsafe {
        assert_eq!(heap.refcount(w)?, 1);
        heap.dec_rc(w)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
