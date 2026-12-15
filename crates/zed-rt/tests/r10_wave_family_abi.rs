//! Direct C-ABI coverage tests for `abi_gen_wave_family::zed_rt_wavefront_tiled_2d_family_run`.

#![expect(
    unsafe_code,
    reason = "C-ABI integration tests for zed_rt_wavefront_tiled_2d_family_run"
)]

use std::error::Error;
use std::ptr;

use zed_rt::abi::{
    WF_FAM_B_IS_U8, WF_FAM_HAS_A, WF_FAM_HAS_A_DEFAULT, WF_FAM_HAS_B, WF_FAM_HAS_B_DEFAULT,
    WF_FAM_NEEDS_LAST_COL, WF_FAM_UNBOXED_PROVEN, WavefrontFamily2DCallArgs, WavefrontFamilyEnv,
    zed_rt_wavefront_tiled_2d_family_run,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

fn take_owned(ctx: &RtContext, w: Word) -> Result<OwnedWord, Box<dyn Error>> {
    // SAFETY: `w` is an owned heap Word allocated on `ctx.heap` with refcount >= 1.
    Ok(unsafe { OwnedWord::from_raw_word(&ctx.heap, w)? })
}

fn release_raw(ctx: &mut RtContext, w: Word) -> Result<(), Box<dyn Error>> {
    let ow = take_owned(ctx, w)?;
    ctx.heap
        .release(ow)
        .map_err(|e| Box::new(e.error) as Box<dyn Error>)
}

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

fn run_abi(ctx: &mut RtContext, args: &WavefrontFamily2DCallArgs) -> i64 {
    // SAFETY: `ctx` and `args` are valid aligned references for the duration of the FFI call.
    unsafe { zed_rt_wavefront_tiled_2d_family_run(&raw mut *ctx, &raw const *args) }
}

#[test]
fn wave_family_abi_covers_seq_kinds_defaults_bounds_and_null_guards() -> Result<(), Box<dyn Error>>
{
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
    // SAFETY: deliberately testing null-pointer rejection guards in the C-ABI entrypoint.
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
    assert_eq!(run_abi(&mut ctx, &bad_m), -1);
    let mut zero_m = dummy;
    zero_m.m = 0;
    assert_eq!(run_abi(&mut ctx, &zero_m), -1);
    let mut null_lc = dummy;
    null_lc.flags = WF_FAM_NEEDS_LAST_COL;
    null_lc.out_last_col = ptr::null_mut();
    assert_eq!(run_abi(&mut ctx, &null_lc), -1);
    let mut bad_n = dummy;
    bad_n.n = -1;
    assert_eq!(run_abi(&mut ctx, &bad_n), -1);
    let mut null_row = dummy;
    null_row.out_final_row = ptr::null_mut();
    assert_eq!(run_abi(&mut ctx, &null_row), -1);
    // Non-array row0 fails closed in read_word_as_i64_slice
    assert_eq!(run_abi(&mut ctx, &dummy), -1);
    // Cover Debug impls on WavefrontFamily2DCallArgs and WavefrontFamilyEnv
    let env_dbg = WavefrontFamilyEnv {
        a_ptr: ptr::null(),
        b_ptr: ptr::null(),
        cols_stride: 1,
        extras_ptr: ptr::null(),
    };
    assert!(!format!("{dummy:?}{env_dbg:?}").is_empty());

    // 2. BorrowI64 + OwnedI64 padded + needs_lc + extras
    let row0 = ctx.heap.alloc_flat_i64(&[0, 1, 2, 3, 4], 5)?;
    let scratch = ctx.heap.alloc_flat_i64(&[0; 5], 5)?;
    let init_col = ctx.heap.alloc_flat_i64(&[0], 1)?;
    let a_flat = ctx.heap.alloc_flat_i64(&[10, 20, 30], 3)?;
    let b_short = ctx.heap.alloc_flat_i64(&[5, 6], 2)?;
    let extra = [2i64];
    let mut a1 = base_args(row0, scratch, init_col, &raw mut out_row, &raw mut out_col);
    a1.a_seq = a_flat;
    a1.b_seq = b_short;
    a1.extras_ptr = extra.as_ptr();
    a1.extras_len = 1;
    a1.flags = WF_FAM_NEEDS_LAST_COL | WF_FAM_HAS_A | WF_FAM_HAS_B | WF_FAM_HAS_B_DEFAULT;
    assert_eq!(run_abi(&mut ctx, &a1), 0);
    let ow_row = take_owned(&ctx, out_row)?;
    let ow_col = take_owned(&ctx, out_col)?;
    assert_eq!(
        ctx.heap.inspect_flat_i64_slice(ow_row.as_ref(&ctx.heap)?)?[4],
        9
    );
    assert_eq!(
        ctx.heap.inspect_flat_i64_slice(ow_col.as_ref(&ctx.heap)?)?[3],
        10
    );
    ctx.heap.release(ow_row).map_err(|e| e.error)?;
    ctx.heap.release(ow_col).map_err(|e| e.error)?;

    // 3. Short flat without default fails closed; disp_fail fails closed; unproven huge col0 fails closed
    let scratch2 = ctx.heap.alloc_flat_i64(&[0; 5], 5)?;
    let mut no_def = base_args(
        row0,
        scratch2,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    no_def.b_seq = b_short;
    no_def.flags = WF_FAM_HAS_B;
    assert_eq!(run_abi(&mut ctx, &no_def), -1);

    let mut fail_d = base_args(
        row0,
        scratch2,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    fail_d.disp_fn = disp_fail;
    assert_eq!(run_abi(&mut ctx, &fail_d), -1);

    let mut huge_c = base_args(
        row0,
        scratch2,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    huge_c.col0_fn = col0_huge;
    assert_eq!(run_abi(&mut ctx, &huge_c), -1);

    // Same huge col0 succeeds when WF_FAM_UNBOXED_PROVEN is set!
    huge_c.flags = WF_FAM_UNBOXED_PROVEN;
    assert_eq!(run_abi(&mut ctx, &huge_c), 0);
    release_raw(&mut ctx, out_row)?;

    // 4. Boxed ArrayAny + Bytes u8 (with and without default)
    // SAFETY: inline `Word::int` elements hold no heap pointers or refcounts.
    let boxed_row0 = unsafe {
        ctx.heap
            .alloc_array(&[Word::int(0), Word::int(1), Word::int(2)])?
    };
    // SAFETY: inline `Word::int(7)` holds no heap pointers or refcounts.
    let boxed_a = unsafe { ctx.heap.alloc_array(&[Word::int(7)])? };
    let bytes_b = ctx.heap.alloc_bytes(b"xy")?;
    let scratch3 = ctx.heap.alloc_flat_i64(&[0; 3], 3)?;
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
    assert_eq!(run_abi(&mut ctx, &ab), -1);
    // Missing b_default on short bytes -> fail closed
    ab.n = 4;
    ab.flags = WF_FAM_HAS_A | WF_FAM_HAS_A_DEFAULT | WF_FAM_HAS_B | WF_FAM_B_IS_U8;
    assert_eq!(run_abi(&mut ctx, &ab), -1);
    // With both defaults -> succeeds!
    ab.n = 2;
    ab.flags =
        WF_FAM_HAS_A | WF_FAM_HAS_A_DEFAULT | WF_FAM_HAS_B | WF_FAM_B_IS_U8 | WF_FAM_HAS_B_DEFAULT;
    assert_eq!(run_abi(&mut ctx, &ab), 0);
    release_raw(&mut ctx, out_row)?;

    // Non-int element in boxed array fails closed
    // SAFETY: inline `Word::bool(true)` holds no heap pointers or refcounts.
    let bad_boxed = unsafe { ctx.heap.alloc_array(&[Word::bool(true), Word::int(1)])? };
    let mut bad_elem = ab;
    bad_elem.a_seq = bad_boxed;
    bad_elem.flags = WF_FAM_HAS_A;
    assert_eq!(run_abi(&mut ctx, &bad_elem), -1);
    release_raw(&mut ctx, bad_boxed)?;

    // Non-bytes word passed as u8 sequence fails closed
    let mut bad_u8 = ab;
    bad_u8.b_seq = Word::unit();
    bad_u8.flags = WF_FAM_HAS_B | WF_FAM_B_IS_U8;
    assert_eq!(run_abi(&mut ctx, &bad_u8), -1);

    // Unproven dimension > MAX_UNPROVEN_DIM fails closed in check_unproven_bounds
    let mut huge_m = base_args(
        row0,
        scratch2,
        Word::unit(),
        &raw mut out_row,
        ptr::null_mut(),
    );
    huge_m.m = 1_000_001;
    huge_m.n = 4;
    assert_eq!(run_abi(&mut ctx, &huge_m), -1);

    // Release all owned test inputs and assert zero RC leaks!
    for w in [row0, a_flat, b_short, boxed_row0, boxed_a, bytes_b] {
        release_raw(&mut ctx, w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn abi_gen_wave_null_and_invalid_input_guards() {
    use zed_rt::abi::{zed_rt_wavefront_edit_distance, zed_rt_wavefront_stencil_1d_run};
    let w = [1_i64, 2, 1];
    let mut buf = [0_i64; 4];
    // SAFETY: Null and invalid-arg sentinel calls are explicitly guarded to return -2.
    unsafe {
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(4, 1, ptr::null(), 4, 1, 1, buf.as_mut_ptr(), 1),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(0, 1, w.as_ptr(), 4, 1, 1, buf.as_mut_ptr(), 1),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(4, 1, w.as_ptr(), 0, 1, 1, buf.as_mut_ptr(), 1),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(
                4,
                1,
                w.as_ptr(),
                4,
                usize::MAX,
                1,
                buf.as_mut_ptr(),
                1
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(4, 1, w.as_ptr(), 4, 1, 1, ptr::null_mut(), 1),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_edit_distance(ptr::null(), 3, b"abc".as_ptr(), 3, 1),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_edit_distance(b"abc".as_ptr(), 3, ptr::null(), 3, 1),
            -2
        );
    }
}

#[test]
fn wave_family_abi_large_m_heap_left_col_fallback() -> Result<(), Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let row0 = ctx.heap.alloc_flat_i64(&[0, 1, 2, 3, 4], 5)?;
    let scratch = ctx.heap.alloc_flat_i64(&[0, 0, 0, 0, 0], 5)?;
    let mut out_row = Word::unit();
    let mut out_col = Word::unit();
    let mut args = base_args(
        row0,
        scratch,
        Word::unit(),
        &raw mut out_row,
        &raw mut out_col,
    );
    args.m = 512;
    args.n = 4;
    assert_eq!(run_abi(&mut ctx, &args), 0);
    release_raw(&mut ctx, out_row)?;
    release_raw(&mut ctx, row0)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn wave_family_abi_oom_and_a_seq_fail_closed() -> Result<(), Box<dyn Error>> {
    // Probe exact live byte cost of inputs and one 5-element FlatI64 output row.
    const PROBE_CAP: u64 = 1_000_000;
    let mut probe = RtContext::with_limits(DEFAULT_STACK_LIMIT, PROBE_CAP);
    let p_row0 = probe.heap.alloc_flat_i64(&[0, 1, 2, 3, 4], 5)?;
    let p_scratch = probe.heap.alloc_flat_i64(&[0; 5], 5)?;
    let p_init_col = probe.heap.alloc_flat_i64(&[0], 1)?;
    let inputs_bytes = PROBE_CAP - probe.heap.remaining_budget().unwrap_or(0) as u64;
    let p_extra = probe.heap.alloc_flat_i64(&[0; 5], 5)?;
    let one_row_bytes =
        (PROBE_CAP - probe.heap.remaining_budget().unwrap_or(0) as u64) - inputs_bytes;
    for w in [p_row0, p_scratch, p_init_col, p_extra] {
        release_raw(&mut probe, w)?;
    }

    // 1. OOM on `final_row_w` allocation in `commit_family_outputs` fails closed with zero leaks.
    let mut ctx1 = RtContext::with_limits(DEFAULT_STACK_LIMIT, inputs_bytes + 8);
    let r1 = ctx1.heap.alloc_flat_i64(&[0, 1, 2, 3, 4], 5)?;
    let s1 = ctx1.heap.alloc_flat_i64(&[0; 5], 5)?;
    let c1 = ctx1.heap.alloc_flat_i64(&[0], 1)?;
    let mut out_row = Word::unit();
    let mut out_col = Word::unit();
    let mut args1 = base_args(r1, s1, c1, &raw mut out_row, &raw mut out_col);
    args1.flags = WF_FAM_NEEDS_LAST_COL;
    assert_eq!(run_abi(&mut ctx1, &args1), -1);
    for w in [r1, s1, c1] {
        release_raw(&mut ctx1, w)?;
    }
    assert_eq!(ctx1.heap.live_objects(), 0);

    // 2. OOM on `final_lc_w` allocation releases `final_row_w` and fails closed with zero leaks.
    let mut ctx2 = RtContext::with_limits(DEFAULT_STACK_LIMIT, inputs_bytes + one_row_bytes + 8);
    let r2 = ctx2.heap.alloc_flat_i64(&[0, 1, 2, 3, 4], 5)?;
    let s2 = ctx2.heap.alloc_flat_i64(&[0; 5], 5)?;
    let c2 = ctx2.heap.alloc_flat_i64(&[0], 1)?;
    let mut args2 = base_args(r2, s2, c2, &raw mut out_row, &raw mut out_col);
    args2.flags = WF_FAM_NEEDS_LAST_COL;
    assert_eq!(run_abi(&mut ctx2, &args2), -1);
    for w in [r2, s2, c2] {
        release_raw(&mut ctx2, w)?;
    }
    assert_eq!(ctx2.heap.live_objects(), 0);
    Ok(())
}
