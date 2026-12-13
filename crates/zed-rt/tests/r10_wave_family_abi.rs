//! Direct C-ABI coverage tests for `abi_gen_wave_family::zed_rt_wavefront_tiled_2d_family_run`.

use std::ptr;

use zed_rt::abi::{
    WF_FAM_B_IS_U8, WF_FAM_HAS_A, WF_FAM_HAS_A_DEFAULT, WF_FAM_HAS_B, WF_FAM_HAS_B_DEFAULT,
    WF_FAM_NEEDS_LAST_COL, WF_FAM_UNBOXED_PROVEN, WavefrontFamily2DCallArgs, WavefrontFamilyEnv,
    zed_rt_wavefront_tiled_2d_family_run,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, Word};

unsafe extern "C" fn col0_linear(i: i64, extras_ptr: *const i64) -> i64 {
    let scale = if extras_ptr.is_null() {
        1
    } else {
        // SAFETY: tests pass either null or a valid 1-element i64 slice.
        unsafe { *extras_ptr }
    };
    i * scale
}

unsafe extern "C" fn col0_huge(i: i64, _extras: *const i64) -> i64 {
    i.saturating_mul(2_000_000_000_000)
}

unsafe extern "C" fn disp_ok(
    m: usize,
    n: usize,
    top_row: *const i64,
    left_col: *const i64,
    last_row_out: *mut i64,
    last_col_out: *mut i64,
    _workers: usize,
    env_ptr: *const u8,
    result_out: *mut i64,
    _fail_w: *mut usize,
    _fail_c: *mut usize,
) -> i64 {
    // SAFETY: validated buffers allocated by zed_rt_wavefront_tiled_2d_family_run.
    unsafe {
        let env = &*(env_ptr.cast::<WavefrontFamilyEnv>());
        let bonus = i64::from(!env.a_ptr.is_null()) + i64::from(!env.b_ptr.is_null());
        for j in 0..=n {
            *last_row_out.add(j) = *top_row.add(j) + bonus + m as i64;
        }
        if !last_col_out.is_null() {
            for i in 0..=m {
                *last_col_out.add(i) = *left_col.add(i) + n as i64;
            }
        }
        *result_out = *last_row_out.add(n);
    }
    -1
}

unsafe extern "C" fn disp_fail(
    _m: usize,
    _n: usize,
    _top_row: *const i64,
    _left_col: *const i64,
    _last_row_out: *mut i64,
    _last_col_out: *mut i64,
    _workers: usize,
    _env_ptr: *const u8,
    _result_out: *mut i64,
    _fail_w: *mut usize,
    _fail_c: *mut usize,
) -> i64 {
    7
}

fn base_args(
    row0: Word,
    scratch: Word,
    init_col: Word,
    out_row: *mut Word,
    out_col: *mut Word,
) -> WavefrontFamily2DCallArgs {
    WavefrontFamily2DCallArgs {
        m: 3,
        n: 4,
        row0,
        scratch_row: scratch,
        init_col,
        a_seq: Word::unit(),
        b_seq: Word::unit(),
        a_default: 9,
        b_default: 11,
        flags: 0,
        workers: 1,
        col0_fn: col0_linear,
        disp_fn: disp_ok,
        extras_ptr: ptr::null(),
        extras_len: 0,
        out_final_row: out_row,
        out_last_col: out_col,
    }
}

#[test]
fn wave_family_abi_covers_seq_kinds_defaults_bounds_and_null_guards() {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut out_row = Word::unit();
    let mut out_col = Word::unit();

    // 1. Null/invalid guards
    let dummy = base_args(
        Word::unit(),
        Word::unit(),
        Word::unit(),
        &raw mut out_row,
        &raw mut out_col,
    );
    unsafe {
        assert_eq!(
            zed_rt_wavefront_tiled_2d_family_run(ptr::null_mut(), &raw const dummy),
            -1
        );
        assert_eq!(
            zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, ptr::null()),
            -1
        );
    }
    let mut bad_m = dummy;
    bad_m.m = -1;
    unsafe {
        assert_eq!(
            zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const bad_m),
            -1
        );
    }
    let mut zero_m = dummy;
    zero_m.m = 0;
    unsafe {
        assert_eq!(
            zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const zero_m),
            -1
        );
    }
    let mut null_lc = dummy;
    null_lc.flags = WF_FAM_NEEDS_LAST_COL;
    null_lc.out_last_col = ptr::null_mut();
    unsafe {
        assert_eq!(
            zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const null_lc),
            -1
        );
    }

    // 2. BorrowI64 + OwnedI64 padded + needs_lc + extras
    let row0 = ctx.heap.alloc_flat_i64(&[0, 1, 2, 3, 4], 5).unwrap();
    let scratch = ctx.heap.alloc_flat_i64(&[0; 5], 5).unwrap();
    let init_col = ctx.heap.alloc_flat_i64(&[0], 1).unwrap();
    let a_flat = ctx.heap.alloc_flat_i64(&[10, 20, 30], 3).unwrap();
    let b_short = ctx.heap.alloc_flat_i64(&[5, 6], 2).unwrap();
    let extra = [2i64];
    let mut a1 = base_args(row0, scratch, init_col, &raw mut out_row, &raw mut out_col);
    a1.a_seq = a_flat;
    a1.b_seq = b_short;
    a1.extras_ptr = extra.as_ptr();
    a1.extras_len = 1;
    a1.flags = WF_FAM_NEEDS_LAST_COL | WF_FAM_HAS_A | WF_FAM_HAS_B | WF_FAM_HAS_B_DEFAULT;
    let rc = unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const a1) };
    assert_eq!(rc, 0);
    assert_eq!(
        ctx.heap
            .inspect_flat_i64_slice(out_row.as_ref(&ctx.heap).unwrap())
            .unwrap()[4],
        9
    );
    assert_eq!(
        ctx.heap
            .inspect_flat_i64_slice(out_col.as_ref(&ctx.heap).unwrap())
            .unwrap()[3],
        10
    );
    ctx.heap.release(out_row).unwrap();
    ctx.heap.release(out_col).unwrap();

    // 3. Short flat without default fails closed; disp_fail fails closed; unproven huge col0 fails closed
    let scratch2 = ctx.heap.alloc_flat_i64(&[0; 5], 5).unwrap();
    let mut no_def = base_args(
        row0,
        scratch2,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    no_def.b_seq = b_short;
    no_def.flags = WF_FAM_HAS_B;
    assert_eq!(
        unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const no_def) },
        -1
    );

    let mut fail_d = base_args(
        row0,
        scratch2,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    fail_d.disp_fn = disp_fail;
    assert_eq!(
        unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const fail_d) },
        -1
    );

    let mut huge_c = base_args(
        row0,
        scratch2,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    huge_c.col0_fn = col0_huge;
    assert_eq!(
        unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const huge_c) },
        -1
    );

    // Same huge col0 succeeds when WF_FAM_UNBOXED_PROVEN is set!
    huge_c.flags = WF_FAM_UNBOXED_PROVEN;
    assert_eq!(
        unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const huge_c) },
        0
    );
    ctx.heap.release(out_row).unwrap();

    // 4. Boxed ArrayAny + Bytes u8 (with and without default)
    let boxed_row0 = ctx
        .heap
        .alloc_array(&[Word::int(0), Word::int(1), Word::int(2)])
        .unwrap();
    let boxed_a = ctx.heap.alloc_array(&[Word::int(7)]).unwrap();
    let bytes_b = ctx.heap.alloc_bytes(b"xy").unwrap();
    let scratch3 = ctx.heap.alloc_flat_i64(&[0; 3], 3).unwrap();
    let mut ab = base_args(
        boxed_row0,
        scratch3,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    ab.m = 2;
    ab.n = 2;
    ab.a_seq = boxed_a;
    ab.b_seq = bytes_b;
    // Missing a_default on short boxed array -> fail closed
    ab.flags = WF_FAM_HAS_A | WF_FAM_HAS_B | WF_FAM_B_IS_U8;
    assert_eq!(
        unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const ab) },
        -1
    );
    // Missing b_default on short bytes -> fail closed
    ab.n = 4;
    ab.flags = WF_FAM_HAS_A | WF_FAM_HAS_A_DEFAULT | WF_FAM_HAS_B | WF_FAM_B_IS_U8;
    assert_eq!(
        unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const ab) },
        -1
    );
    // With both defaults -> succeeds!
    ab.n = 2;
    ab.flags =
        WF_FAM_HAS_A | WF_FAM_HAS_A_DEFAULT | WF_FAM_HAS_B | WF_FAM_B_IS_U8 | WF_FAM_HAS_B_DEFAULT;
    assert_eq!(
        unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut ctx, &raw const ab) },
        0
    );
    ctx.heap.release(out_row).unwrap();

    // Release all owned test inputs and assert zero RC leaks!
    for w in [row0, a_flat, b_short, boxed_row0, boxed_a, bytes_b] {
        ctx.heap.release(w).unwrap();
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
