#![expect(
    unsafe_code,
    reason = "adversarial tests invoking unsafe C-ABI and raw RC heap APIs"
)]

//! Adversarial regression & negative-control tests for the pre-`v0.0.1`
//! `unsafe` memory-safety and C-ABI security audit (`BUG-1`, `BUG-2`, `BUG-3`).

use std::ffi::c_void;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};

use zed_rt::abi::zed_rt_export_invoke;
use zed_rt::word::{CANON_NAN_BITS, tag};
use zed_rt::{ExportInvokeArg, RcHeader, RtContext, RtHeap, Word, rc_is_atomic};

const RC_FRAME_IMMORTAL: u64 = u64::MAX;

static CANARY_CALLED: AtomicBool = AtomicBool::new(false);

unsafe extern "C" fn canary_entry(_ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
    CANARY_CALLED.store(true, Ordering::SeqCst);
    Word::int(999)
}

unsafe extern "C" fn echo_first_entry(_ctx: *mut RtContext, args: *const Word, len: usize) -> Word {
    if len == 0 || args.is_null() {
        return Word::unit();
    }
    // SAFETY: `zed_rt_export_invoke` passes `len` initialized `Word`s.
    unsafe { *args }
}

unsafe extern "C" fn count_args_entry(
    _ctx: *mut RtContext,
    _args: *const Word,
    len: usize,
) -> Word {
    Word::int(len as i64)
}

#[test]
fn bug1_shallow_tuple2_drop_preserves_immortal_child_refcount() {
    let mut heap = RtHeap::new();
    let imm = heap.alloc_rope_str("immortal-frame-child").expect("alloc");
    let imm_ptr = imm.payload() as usize as *const RcHeader;

    // Mark `imm` as `RC_FRAME_IMMORTAL` (`u64::MAX`), as emitted for stack FrameCallables.
    // SAFETY: `imm` is a live `RcHeader` owned by `heap`.
    unsafe {
        (*imm_ptr)
            .refcount
            .store(RC_FRAME_IMMORTAL, Ordering::Relaxed);
    }

    // Exercise both single-child (`p0` immortal, `p1` scalar) and aliased (`p0 == p1` immortal)
    // unique `Tuple(2)` shallow-drop paths in `try_drop_shallow_tuple2_raw`.
    // SAFETY: `imm`, `t_single`, and `t_aliased` are live `Word`s owned by `heap`.
    unsafe {
        let t_single = heap.alloc_tuple(&[imm, Word::int(7)]).expect("tuple 1");
        let t_aliased = heap.alloc_tuple(&[imm, imm]).expect("tuple 2");
        heap.dec_rc(t_single).expect("dec t_single");
        heap.dec_rc(t_aliased).expect("dec t_aliased");
        let after = (*imm_ptr).refcount.load(Ordering::Relaxed);
        assert_eq!(
            after, RC_FRAME_IMMORTAL,
            "shallow tuple2 drop must never decrement RC_FRAME_IMMORTAL"
        );
        assert!(
            !rc_is_atomic(after),
            "immortal sentinel must not flip into atomic RC"
        );
        // Subsequent inc_rc / dec_rc on the immortal object must remain no-ops.
        heap.inc_rc(imm).expect("inc_rc on immortal must succeed");
        heap.dec_rc(imm).expect("dec_rc on immortal must succeed");
        assert_eq!(
            (*imm_ptr).refcount.load(Ordering::Relaxed),
            RC_FRAME_IMMORTAL
        );

        // Restore to rc == 1 and release cleanly so `live_objects() == 0`.
        (*imm_ptr).refcount.store(1, Ordering::Relaxed);
        heap.dec_rc(imm).expect("final drop");
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn bug1_negative_control_normal_tuple2_shallow_drop_still_decrements() {
    let mut heap = RtHeap::new();
    let child = heap
        .alloc_rope_str("normal-heap-rope-child-1")
        .expect("alloc");
    // SAFETY: `tup` and `child` are live `Word`s owned by `heap`.
    unsafe {
        let tup = heap.alloc_tuple(&[child, child]).expect("tuple");
        assert_eq!(heap.refcount(child).expect("rc"), 3);
        heap.dec_rc(tup).expect("dec tup");
        assert_eq!(heap.refcount(child).expect("rc after tuple drop"), 1);
        heap.dec_rc(child).expect("dec child");
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn bug2_export_invoke_rejects_forged_heap_ptr_and_invalid_scalars() {
    let valid_s = b"prefix-string";
    let str_arg = ExportInvokeArg {
        kind: 1,
        a: valid_s.as_ptr() as usize as u64,
        b: valid_s.len() as u64,
    };
    let bad_scalars = [
        // Forged HEAP_PTR pointing to unmapped attacker-controlled address.
        ExportInvokeArg {
            kind: 0,
            a: tag::HEAP_PTR,
            b: 0x0000_dead_beef_0000,
        },
        // Non-canonical UNIT payload.
        ExportInvokeArg {
            kind: 0,
            a: tag::UNIT,
            b: 1,
        },
        // Non-canonical BOOL payload (> 1).
        ExportInvokeArg {
            kind: 0,
            a: tag::BOOL,
            b: 2,
        },
        // Out-of-range ATOM payload (> u32::MAX).
        ExportInvokeArg {
            kind: 0,
            a: tag::ATOM,
            b: u64::from(u32::MAX) + 1,
        },
        // Unknown tag.
        ExportInvokeArg {
            kind: 0,
            a: 99,
            b: 0,
        },
    ];

    for bad in bad_scalars {
        CANARY_CALLED.store(false, Ordering::SeqCst);
        let args = [str_arg, bad];
        let mut out_word = Word::unit();
        let mut out_ptr: *mut c_void = ptr::null_mut();
        let mut out_len: usize = 0;
        // SAFETY: `args` is a valid slice of 2 `ExportInvokeArg`s; `out_*` are valid pointers.
        let rc = unsafe {
            zed_rt_export_invoke(
                canary_entry,
                args.as_ptr(),
                args.len(),
                0,
                0,
                &raw mut out_word,
                &raw mut out_ptr,
                &raw mut out_len,
            )
        };
        assert_eq!(
            rc, 1,
            "bad scalar tag={} payload={} must fail closed",
            bad.a, bad.b
        );
        assert!(
            !CANARY_CALLED.load(Ordering::SeqCst),
            "entry must never be called when arg validation fails"
        );
    }
}

#[test]
fn bug2_export_invoke_rejects_null_and_oversized_slices() {
    let valid_s = b"ok";
    let mut out_word = Word::unit();
    let mut out_ptr: *mut c_void = ptr::null_mut();
    let mut out_len: usize = 0;

    // 1. Null `args_ptr` with non-zero `args_len`.
    CANARY_CALLED.store(false, Ordering::SeqCst);
    // SAFETY: Testing fail-closed null-pointer validation.
    let rc1 = unsafe {
        zed_rt_export_invoke(
            canary_entry,
            ptr::null(),
            1,
            0,
            0,
            &raw mut out_word,
            &raw mut out_ptr,
            &raw mut out_len,
        )
    };
    assert_eq!(rc1, 1);
    assert!(!CANARY_CALLED.load(Ordering::SeqCst));

    // 2. Oversized `args_len` exceeding `isize::MAX / size_of::<ExportInvokeArg>()`.
    let dummy = ExportInvokeArg {
        kind: 0,
        a: tag::INT,
        b: 0,
    };
    // SAFETY: Testing fail-closed length-bound validation before `from_raw_parts`.
    let rc2 = unsafe {
        zed_rt_export_invoke(
            canary_entry,
            &raw const dummy,
            usize::MAX,
            0,
            0,
            &raw mut out_word,
            &raw mut out_ptr,
            &raw mut out_len,
        )
    };
    assert_eq!(rc2, 1);
    assert!(!CANARY_CALLED.load(Ordering::SeqCst));

    // 3. `kind == 1` with null pointer and non-zero byte length.
    let null_str = ExportInvokeArg {
        kind: 1,
        a: 0,
        b: 5,
    };
    // SAFETY: Testing fail-closed null-pointer string-slice validation.
    let rc3 = unsafe {
        zed_rt_export_invoke(
            canary_entry,
            &raw const null_str,
            1,
            0,
            0,
            &raw mut out_word,
            &raw mut out_ptr,
            &raw mut out_len,
        )
    };
    assert_eq!(rc3, 1);
    assert!(!CANARY_CALLED.load(Ordering::SeqCst));

    // 4. `kind == 1` with byte length > `isize::MAX`.
    let huge_str = ExportInvokeArg {
        kind: 1,
        a: valid_s.as_ptr() as usize as u64,
        b: (isize::MAX as u64) + 1,
    };
    // SAFETY: Testing fail-closed oversized string-slice validation before `from_raw_parts`.
    let rc4 = unsafe {
        zed_rt_export_invoke(
            canary_entry,
            &raw const huge_str,
            1,
            0,
            0,
            &raw mut out_word,
            &raw mut out_ptr,
            &raw mut out_len,
        )
    };
    assert_eq!(rc4, 1);
    assert!(!CANARY_CALLED.load(Ordering::SeqCst));
}

#[test]
fn bug2_export_invoke_canonicalizes_nan_and_accepts_valid_scalars_and_empty_str() {
    let non_canon_nan = ExportInvokeArg {
        kind: 0,
        a: tag::F64,
        b: 0x7ff8_0000_0000_0001,
    };
    let mut out_word = Word::unit();
    let mut out_ptr: *mut c_void = ptr::null_mut();
    let mut out_len: usize = 0;
    // SAFETY: Valid single `ExportInvokeArg` and output pointers.
    let rc = unsafe {
        zed_rt_export_invoke(
            echo_first_entry,
            &raw const non_canon_nan,
            1,
            0,
            0,
            &raw mut out_word,
            &raw mut out_ptr,
            &raw mut out_len,
        )
    };
    assert_eq!(rc, 0);
    assert_eq!(out_word.tag(), tag::F64);
    assert_eq!(
        out_word.payload(),
        CANON_NAN_BITS,
        "non-canonical NaN bits must be canonicalized at the C-ABI boundary"
    );

    // Valid mix: UNIT, BOOL(0/1), INT, F64, ATOM, empty string (a=0, b=0), non-empty string.
    let msg = b"hello";
    let valid_args = [
        ExportInvokeArg {
            kind: 0,
            a: tag::UNIT,
            b: 0,
        },
        ExportInvokeArg {
            kind: 0,
            a: tag::BOOL,
            b: 1,
        },
        ExportInvokeArg {
            kind: 0,
            a: tag::INT,
            b: (-42i64) as u64,
        },
        ExportInvokeArg {
            kind: 0,
            a: tag::F64,
            b: 3.25f64.to_bits(),
        },
        ExportInvokeArg {
            kind: 0,
            a: tag::ATOM,
            b: 7,
        },
        ExportInvokeArg {
            kind: 1,
            a: 0,
            b: 0,
        },
        ExportInvokeArg {
            kind: 1,
            a: msg.as_ptr() as usize as u64,
            b: msg.len() as u64,
        },
    ];
    // SAFETY: All `valid_args` are well-formed.
    let rc_ok = unsafe {
        zed_rt_export_invoke(
            count_args_entry,
            valid_args.as_ptr(),
            valid_args.len(),
            0,
            0,
            &raw mut out_word,
            &raw mut out_ptr,
            &raw mut out_len,
        )
    };
    assert_eq!(rc_ok, 0);
    assert_eq!(out_word, Word::int(valid_args.len() as i64));
}
