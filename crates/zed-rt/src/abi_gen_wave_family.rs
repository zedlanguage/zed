//! Safe-delegating C-ABI (`extern "C"`) bridge wiring declarative 2D `Ring2`
//! hyperplane families directly into `W7` `256x256` tiled wavefront dispatch
//! (`zed_rt_wavefront_tiled_2d_run` / serial ring-2 fast path) with zero
//! Perceus RC leaks and fail-closed fallback.

use crate::abi::ctx_mut;
use crate::heap::RtHeap;
use crate::stack::RtContext;
use crate::word::Word;

/// Bit 0: caller requires `last_col[0..=m]` output array.
pub const WF_FAM_NEEDS_LAST_COL: u64 = 1 << 0;
/// Bit 1: sequence `a` is used by the 2D cell kernel.
pub const WF_FAM_HAS_A: u64 = 1 << 1;
/// Bit 2: sequence `a` is read as `u8` (`Bytes`); otherwise `i64` (`[int]`).
pub const WF_FAM_A_IS_U8: u64 = 1 << 2;
/// Bit 3: sequence `a` has an out-of-bounds default value (`a_default`).
pub const WF_FAM_HAS_A_DEFAULT: u64 = 1 << 3;
/// Bit 4: sequence `b` is used by the 2D cell kernel.
pub const WF_FAM_HAS_B: u64 = 1 << 4;
/// Bit 5: sequence `b` is read as `u8` (`Bytes`); otherwise `i64` (`[int]`).
pub const WF_FAM_B_IS_U8: u64 = 1 << 5;
/// Bit 6: sequence `b` has an out-of-bounds default value (`b_default`).
pub const WF_FAM_HAS_B_DEFAULT: u64 = 1 << 6;
/// Bit 7: cell recurrence is statically proven overflow-free `i64`.
pub const WF_FAM_UNBOXED_PROVEN: u64 = 1 << 7;

const MAX_UNPROVEN_DIM: usize = 1_000_000;
const MAX_UNPROVEN_ABS_VAL: i64 = 1_000_000_000_000;

/// C-ABI callback computing left-column boundary `D[i][0]` for `i in 1..=m`.
pub type WavefrontCol0Cb = unsafe extern "C" fn(i: i64, extras_ptr: *const i64) -> i64;

/// C-ABI callback signature of a compiled `{symbol}_dispatch` wavefront wrapper.
pub type WavefrontTiledDispCb = unsafe extern "C" fn(
    m: usize,
    n: usize,
    top_row: *const i64,
    left_col: *const i64,
    last_row_out: *mut i64,
    last_col_out: *mut i64,
    workers: usize,
    env_ptr: *const u8,
    result_out: *mut i64,
    fail_wave_out: *mut usize,
    fail_cell_out: *mut usize,
) -> i64;

/// C-ABI environment header passed via `env_ptr` to compiled 2D family tile kernels.
///
/// Prefix-compatible with `WavefrontEditEnv` (`a_ptr`, `b_ptr`, `cols_stride` at
/// offsets `0`, `8`, `16`), adding `extras_ptr` at offset `24`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct WavefrontFamilyEnv {
    /// Pointer to sequence `a` elements (`*const u8` or `*const i64`, or null).
    pub a_ptr: *const u8,
    /// Pointer to sequence `b` elements (`*const u8` or `*const i64`, or null).
    pub b_ptr: *const u8,
    /// Row stride `n + 1` for deterministic failing `cell_idx = r * (n + 1) + c`.
    pub cols_stride: usize,
    /// Pointer to loop-invariant captured `i64` scalars (or null).
    pub extras_ptr: *const i64,
}

/// C-ABI call descriptor passed by stack pointer to [`zed_rt_wavefront_tiled_2d_family_run`].
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct WavefrontFamily2DCallArgs {
    /// Outer row bound `m` (`1..=m`).
    pub m: i64,
    /// Inner column bound `n` (`1..=n`).
    pub n: i64,
    /// Owned initial row `D[0][0..=n]` (kept alive as `prev_row` on success).
    pub row0: Word,
    /// Owned scratch row (dropped via `dec_rc` on success).
    pub scratch_row: Word,
    /// Owned initial `last_col` array `[D[0][n]]` when `WF_FAM_NEEDS_LAST_COL` is set.
    pub init_col: Word,
    /// Borrowed read-only sequence `a` (or unit when `WF_FAM_HAS_A` is unset).
    pub a_seq: Word,
    /// Borrowed read-only sequence `b` (or unit when `WF_FAM_HAS_B` is unset).
    pub b_seq: Word,
    /// Default element when `a_seq` is shorter than `m` (`WF_FAM_HAS_A_DEFAULT`).
    pub a_default: i64,
    /// Default element when `b_seq` is shorter than `n` (`WF_FAM_HAS_B_DEFAULT`).
    pub b_default: i64,
    /// Bitflags (`WF_FAM_*`).
    pub flags: u64,
    /// Worker count (`0` = auto via `ZED_THREADS` / `ZED_RT_WORKERS` / host).
    pub workers: usize,
    /// Compiled left-column boundary evaluator `D[i][0]`.
    pub col0_fn: WavefrontCol0Cb,
    /// Compiled `{symbol}_dispatch` tiled/serial wavefront entrypoint.
    pub disp_fn: WavefrontTiledDispCb,
    /// Pointer to loop-invariant captured `i64` scalars (or null when `extras_len == 0`).
    pub extras_ptr: *const i64,
    /// Number of captured `i64` scalars in `extras_ptr`.
    pub extras_len: usize,
    /// Output slot receiving owned `final_row` (`FlatI64`) on success (`rc == 0`).
    pub out_final_row: *mut Word,
    /// Output slot receiving owned `final_last_col` (`FlatI64`) when `WF_FAM_NEEDS_LAST_COL`.
    pub out_last_col: *mut Word,
}

enum I64Seq<'a> {
    Borrow(&'a [i64]),
    Owned(Vec<i64>),
}

impl I64Seq<'_> {
    fn as_slice(&self) -> &[i64] {
        match self {
            Self::Borrow(s) => s,
            Self::Owned(v) => v.as_slice(),
        }
    }
}

enum SeqBuf<'a> {
    Empty,
    I64(I64Seq<'a>),
    OwnedU8(Vec<u8>),
}

impl SeqBuf<'_> {
    fn as_raw_ptr(&self) -> *const u8 {
        match self {
            Self::Empty => core::ptr::null(),
            Self::I64(s) => s.as_slice().as_ptr().cast::<u8>(),
            Self::OwnedU8(v) => v.as_ptr(),
        }
    }
}

fn read_word_as_i64_slice<'a>(
    heap: &'a RtHeap,
    word: Word,
    need: usize,
    has_default: bool,
    default_val: i64,
) -> Option<I64Seq<'a>> {
    if let Ok(slice) = heap.flat_i64_slice_inner(word) {
        if slice.len() >= need {
            return Some(I64Seq::Borrow(&slice[..need]));
        }
        if !has_default {
            return None;
        }
        let mut owned = Vec::with_capacity(need);
        owned.extend_from_slice(slice);
        owned.resize(need, default_val);
        return Some(I64Seq::Owned(owned));
    }
    let len = usize::try_from(heap.array_any_len_inner(word).ok()?).ok()?;
    if len < need && !has_default {
        return None;
    }
    let take = len.min(need);
    let mut owned = Vec::with_capacity(need);
    for idx in 0..take {
        let item = heap.array_any_get_inner(word, idx).ok()?;
        owned.push(item.as_int()?);
    }
    owned.resize(need, default_val);
    Some(I64Seq::Owned(owned))
}

fn read_word_as_u8_slice(
    heap: &RtHeap,
    word: Word,
    need: usize,
    has_default: bool,
    default_val: i64,
) -> Option<SeqBuf<'static>> {
    let len = heap.bytes_len_inner(word).ok()?;
    if len < need && !has_default {
        return None;
    }
    let def_u8 = u8::try_from(default_val).ok().unwrap_or(0);
    let take = len.min(need);
    let mut owned = Vec::with_capacity(need);
    for idx in 0..take {
        owned.push(heap.bytes_get_inner(word, idx).ok()?);
    }
    owned.resize(need, def_u8);
    Some(SeqBuf::OwnedU8(owned))
}

fn read_seq<'a>(
    heap: &'a RtHeap,
    word: Word,
    need: usize,
    has_seq: bool,
    is_u8: bool,
    has_default: bool,
    default_val: i64,
) -> Option<SeqBuf<'a>> {
    if !has_seq {
        return Some(SeqBuf::Empty);
    }
    if is_u8 {
        read_word_as_u8_slice(heap, word, need, has_default, default_val)
    } else {
        read_word_as_i64_slice(heap, word, need, has_default, default_val).map(SeqBuf::I64)
    }
}

fn check_unproven_bounds(m: usize, n: usize, top_row: &[i64], left_col: &[i64]) -> bool {
    if m > MAX_UNPROVEN_DIM || n > MAX_UNPROVEN_DIM {
        return false;
    }
    top_row
        .iter()
        .chain(left_col.iter())
        .all(|&v| v.unsigned_abs() <= MAX_UNPROVEN_ABS_VAL as u64)
}

#[expect(
    unsafe_code,
    reason = "invoking compiled col0_fn C-ABI callback into stack/heap left_col slice"
)]
unsafe fn fill_left_col<'a>(
    stack_left: &'a mut [i64; 512],
    heap_left: &'a mut Vec<i64>,
    m: usize,
    top0: i64,
    args: &WavefrontFamily2DCallArgs,
) -> &'a [i64] {
    let left_col: &mut [i64] = if m < stack_left.len() {
        &mut stack_left[..=m]
    } else {
        heap_left.resize(m + 1, 0);
        heap_left.as_mut_slice()
    };
    left_col[0] = top0;
    for (i, slot) in left_col.iter_mut().enumerate().skip(1) {
        // SAFETY: `col0_fn` is a pure compiled Cranelift callback reading `extras_ptr[0..extras_len]`.
        *slot = unsafe { (args.col0_fn)(i as i64, args.extras_ptr) };
    }
    left_col
}

#[expect(
    unsafe_code,
    reason = "invoking compiled col0_fn and disp_fn C-ABI callbacks on validated stack/heap buffers"
)]
unsafe fn exec_family_dispatch(
    heap: &RtHeap,
    args: &WavefrontFamily2DCallArgs,
    m: usize,
    n: usize,
    needs_lc: bool,
) -> Option<(Vec<i64>, Vec<i64>)> {
    let top_buf = read_word_as_i64_slice(heap, args.row0, n + 1, false, 0)?;
    let top_row = top_buf.as_slice();
    let a_buf = read_seq(
        heap,
        args.a_seq,
        m,
        (args.flags & WF_FAM_HAS_A) != 0,
        (args.flags & WF_FAM_A_IS_U8) != 0,
        (args.flags & WF_FAM_HAS_A_DEFAULT) != 0,
        args.a_default,
    )?;
    let b_buf = read_seq(
        heap,
        args.b_seq,
        n,
        (args.flags & WF_FAM_HAS_B) != 0,
        (args.flags & WF_FAM_B_IS_U8) != 0,
        (args.flags & WF_FAM_HAS_B_DEFAULT) != 0,
        args.b_default,
    )?;
    let mut stack_left = [0i64; 512];
    let mut heap_left = Vec::new();
    // SAFETY: `col0_fn` and `extras_ptr` satisfy C-ABI preconditions checked by caller.
    let left_col = unsafe { fill_left_col(&mut stack_left, &mut heap_left, m, top_row[0], args) };
    if (args.flags & WF_FAM_UNBOXED_PROVEN) == 0 && !check_unproven_bounds(m, n, top_row, left_col)
    {
        return None;
    }
    let mut last_row = vec![0i64; n + 1];
    let mut last_col = if needs_lc {
        vec![0i64; m + 1]
    } else {
        Vec::new()
    };
    let lc_ptr = if needs_lc {
        last_col.as_mut_ptr()
    } else {
        core::ptr::null_mut()
    };
    let env = WavefrontFamilyEnv {
        a_ptr: a_buf.as_raw_ptr(),
        b_ptr: b_buf.as_raw_ptr(),
        cols_stride: n + 1,
        extras_ptr: args.extras_ptr,
    };
    let (mut result, mut fail_wave, mut fail_cell) = (0i64, 0usize, 0usize);
    // SAFETY: `top_row`, `left_col`, `last_row`, optional `last_col`, and `env` are valid
    // non-aliasing aligned buffers for `m x n`; `disp_fn` is the compiled wavefront dispatcher.
    let rc = unsafe {
        (args.disp_fn)(
            m,
            n,
            top_row.as_ptr(),
            left_col.as_ptr(),
            last_row.as_mut_ptr(),
            lc_ptr,
            args.workers,
            (&raw const env).cast::<u8>(),
            &raw mut result,
            &raw mut fail_wave,
            &raw mut fail_cell,
        )
    };
    (rc == -1).then_some((last_row, last_col))
}

#[expect(
    unsafe_code,
    reason = "writing validated owned Word outputs and balancing Perceus RC on success"
)]
unsafe fn commit_family_outputs(
    heap: &mut RtHeap,
    args: &WavefrontFamily2DCallArgs,
    needs_lc: bool,
    last_row: &[i64],
    last_col: &[i64],
) -> i64 {
    let Ok(final_row_w) = heap.alloc_flat_i64(last_row, last_row.len()) else {
        return -1;
    };
    let final_lc_w = if needs_lc {
        match heap.alloc_flat_i64(last_col, last_col.len()) {
            Ok(w) => Some(w),
            Err(_) => {
                let _ = heap.dec_rc_inner(final_row_w);
                return -1;
            }
        }
    } else {
        None
    };
    // Consume owned `scratch_row` (and `init_col` if `needs_lc`); `row0` transfers as `prev_row`.
    let _ = heap.dec_rc_inner(args.scratch_row);
    if needs_lc {
        let _ = heap.dec_rc_inner(args.init_col);
    }
    // SAFETY: `out_final_row` and optional `out_last_col` are validated non-null aligned slots.
    unsafe {
        *args.out_final_row = final_row_w;
        if let Some(lc_w) = final_lc_w {
            *args.out_last_col = lc_w;
        }
    }
    0
}

/// Executes a declarative 2D `Ring2` hyperplane family via `W7` `256x256` tiled
/// wavefront dispatch (`zed_rt_wavefront_tiled_2d_run` or serial ring-2 fallback).
///
/// - Returns `0` on success (populating `*out_final_row` and optional `*out_last_col`,
///   consuming `scratch_row` and optional `init_col`, and transferring `row0` as `prev_row`).
/// - Returns `-1` on any fail-closed fallback (leaving all input RC counts untouched).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `args` must be null or point to a
/// valid aligned [`WavefrontFamily2DCallArgs`] whose `out_*` pointers are valid.
#[expect(
    unsafe_code,
    reason = "C-ABI declarative 2D hyperplane family tiled-wavefront bridge"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_tiled_2d_family_run(
    ctx: *mut RtContext,
    args: *const WavefrontFamily2DCallArgs,
) -> i64 {
    // SAFETY: Caller satisfies C-ABI preconditions for `ctx` and `args`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return -1;
    };
    if args.is_null() || !args.is_aligned() {
        return -1;
    }
    // SAFETY: `args` is non-null, aligned, and readable for the duration of this call.
    let a = unsafe { &*args };
    let (Ok(m), Ok(n)) = (usize::try_from(a.m), usize::try_from(a.n)) else {
        return -1;
    };
    let needs_lc = (a.flags & WF_FAM_NEEDS_LAST_COL) != 0;
    if m == 0
        || a.out_final_row.is_null()
        || !a.out_final_row.is_aligned()
        || (needs_lc && (a.out_last_col.is_null() || !a.out_last_col.is_aligned()))
    {
        return -1;
    }
    // SAFETY: All pointers inside `a` are validated before dereferencing.
    let Some((last_row, last_col)) = (unsafe { exec_family_dispatch(&c.heap, a, m, n, needs_lc) })
    else {
        return -1;
    };
    // SAFETY: `out_final_row` and optional `out_last_col` were validated above.
    unsafe { commit_family_outputs(&mut c.heap, a, needs_lc, &last_row, &last_col) }
}
