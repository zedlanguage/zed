//! Regression tests for C-ABI slice and out-pointer precondition validation in
//! `zed_rt_ffi_call_direct`, `zed_rt_ffi_call_isolated`, and `zed_rt_export_invoke`.

use std::ffi::c_void;
use std::ptr;

use zed_rt::ffi_runtime_dl::{
    ExportInvokeArg, zed_rt_export_invoke, zed_rt_ffi_call_direct, zed_rt_ffi_call_isolated,
};
use zed_rt::{RtContext, Word, builtin_atom, tag};

extern "C" fn stub_return_int(_ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
    Word::int(42)
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI precondition guards on zed_rt_ffi_call_direct and isolated"
)]
fn ffi_call_direct_and_isolated_reject_oversized_and_misaligned_slices() {
    let mut ctx = RtContext::default();
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let dummy_byte: u8 = 0;
    let unaligned_word_ptr = ptr::without_provenance::<Word>(1);
    let unaligned_ctx_ptr = ptr::without_provenance_mut::<RtContext>(1);

    // SAFETY: Intentionally passing invalid C-ABI pointers/lengths to verify fail-closed
    // precondition checks before any slice creation or dereference.
    unsafe {
        // 1. Misaligned `ctx` pointer.
        assert_eq!(
            zed_rt_ffi_call_direct(unaligned_ctx_ptr, &raw const dummy_byte, 1, ptr::null(), 0),
            tm
        );
        assert_eq!(
            zed_rt_ffi_call_isolated(unaligned_ctx_ptr, &raw const dummy_byte, 1, ptr::null(), 0),
            tm
        );

        // 2. Oversized `desc_len > isize::MAX` (UB in raw `slice::from_raw_parts`).
        assert_eq!(
            zed_rt_ffi_call_direct(
                &raw mut ctx,
                &raw const dummy_byte,
                usize::MAX,
                ptr::null(),
                0
            ),
            tm
        );
        assert_eq!(
            zed_rt_ffi_call_isolated(
                &raw mut ctx,
                &raw const dummy_byte,
                usize::MAX,
                ptr::null(),
                0
            ),
            tm
        );

        // 3. Misaligned `args_ptr` with `args_len > 0` (UB in raw `slice::from_raw_parts`).
        assert_eq!(
            zed_rt_ffi_call_direct(
                &raw mut ctx,
                &raw const dummy_byte,
                1,
                unaligned_word_ptr,
                1
            ),
            tm
        );
        assert_eq!(
            zed_rt_ffi_call_isolated(
                &raw mut ctx,
                &raw const dummy_byte,
                1,
                unaligned_word_ptr,
                1
            ),
            tm
        );

        // 4. Null `args_ptr` with non-zero `args_len` must fail closed, not silently become `&[]`.
        assert_eq!(
            zed_rt_ffi_call_direct(&raw mut ctx, &raw const dummy_byte, 1, ptr::null(), 1),
            tm
        );
        assert_eq!(
            zed_rt_ffi_call_isolated(&raw mut ctx, &raw const dummy_byte, 1, ptr::null(), 1),
            tm
        );

        // 5. Oversized `args_len` overflowing `args_len * size_of::<Word>() <= isize::MAX`.
        let valid_word = Word::int(0);
        assert_eq!(
            zed_rt_ffi_call_direct(
                &raw mut ctx,
                &raw const dummy_byte,
                1,
                &raw const valid_word,
                usize::MAX
            ),
            tm
        );
        assert_eq!(
            zed_rt_ffi_call_isolated(
                &raw mut ctx,
                &raw const dummy_byte,
                1,
                &raw const valid_word,
                usize::MAX
            ),
            tm
        );
    }

    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI alignment and precondition guards on zed_rt_export_invoke"
)]
fn export_invoke_rejects_misaligned_args_and_out_pointers() {
    let mut out_word = Word::unit();
    let mut arena_ptr: *mut c_void = ptr::null_mut();
    let mut arena_len: usize = 0;

    let unaligned_args = ptr::without_provenance::<ExportInvokeArg>(1);
    let unaligned_out_word = ptr::without_provenance_mut::<Word>(1);
    let unaligned_arena_ptr = ptr::without_provenance_mut::<*mut c_void>(1);
    let unaligned_arena_len = ptr::without_provenance_mut::<usize>(1);

    // SAFETY: Intentionally passing misaligned pointers to verify fail-closed checks
    // before any slice creation or pointer write.
    unsafe {
        // 1. Misaligned `args_ptr` with `args_len > 0`.
        assert_eq!(
            zed_rt_export_invoke(
                stub_return_int,
                unaligned_args,
                1,
                0,
                0,
                &raw mut out_word,
                &raw mut arena_ptr,
                &raw mut arena_len,
            ),
            1
        );

        // 2. Misaligned `out_word`.
        assert_eq!(
            zed_rt_export_invoke(
                stub_return_int,
                ptr::null(),
                0,
                0,
                0,
                unaligned_out_word,
                &raw mut arena_ptr,
                &raw mut arena_len,
            ),
            1
        );

        // 3. Misaligned `out_arena_ptr`.
        assert_eq!(
            zed_rt_export_invoke(
                stub_return_int,
                ptr::null(),
                0,
                0,
                1,
                &raw mut out_word,
                unaligned_arena_ptr,
                &raw mut arena_len,
            ),
            1
        );

        // 4. Misaligned `out_arena_len`.
        assert_eq!(
            zed_rt_export_invoke(
                stub_return_int,
                ptr::null(),
                0,
                0,
                1,
                &raw mut out_word,
                &raw mut arena_ptr,
                unaligned_arena_len,
            ),
            1
        );
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI scalar/string marshaling and fail-closed arg validation in zed_rt_export_invoke"
)]
fn export_invoke_marshals_all_scalars_and_rejects_invalid_args() {
    let mut out_word = Word::unit();
    let valid_scalars = [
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
            b: 7,
        },
        ExportInvokeArg {
            kind: 0,
            a: tag::F64,
            b: 1.5_f64.to_bits(),
        },
        ExportInvokeArg {
            kind: 0,
            a: tag::ATOM,
            b: u64::from(builtin_atom::TYPE_MISMATCH),
        },
    ];
    let bad_scalar = [ExportInvokeArg {
        kind: 0,
        a: 99,
        b: 0,
    }];
    let null_str = [ExportInvokeArg {
        kind: 1,
        a: 0,
        b: 5,
    }];
    let oversized_str = [ExportInvokeArg {
        kind: 1,
        a: 1,
        b: u64::MAX,
    }];

    // SAFETY: All `args_ptr` slices and `out_word` are valid aligned stack pointers.
    unsafe {
        assert_eq!(
            zed_rt_export_invoke(
                stub_return_int,
                valid_scalars.as_ptr(),
                valid_scalars.len(),
                0,
                0,
                &raw mut out_word,
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            0
        );
        assert_eq!(out_word, Word::int(42));

        for bad in [&bad_scalar[..], &null_str[..], &oversized_str[..]] {
            assert_eq!(
                zed_rt_export_invoke(
                    stub_return_int,
                    bad.as_ptr(),
                    bad.len(),
                    0,
                    0,
                    &raw mut out_word,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                1
            );
        }
    }
}
