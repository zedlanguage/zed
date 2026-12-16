//! Zero-copy `FlatF64` / `FlatI64` runtime marshalers for Wave O27 ML
//! compiler-pushdown Cranelift kernels (`Q4_0 x Q8_0` GEMV, flat dense GEMM,
//! RMSNorm, AdamW, and elementwise `[f64] -> [f64]` maps).
//!
//! Included as a submodule of [`crate::rt_linalg`] so it compiles into both
//! Cranelift JIT and `libzed_aot_rt.a` with zero new exported runtime symbols.

#[path = "rt_linalg_ml_ext.rs"]
mod ext;

use std::mem::MaybeUninit;

use zed_rt::{RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_linalg::op_tag;
use crate::rt_linalg_buf::DynLinalgFn;

/// Uninitialized stack-scratch capacity (in `f64` elements) avoiding both heap
/// allocation and stack zero-fill (`memset`) for common ML layer buffers.
const STACK_F64_CAP: usize = 2048;

enum Buf<'a, T> {
    Borrowed(&'a [T]),
    Owned(Vec<T>),
}

impl<T> Buf<'_, T> {
    fn as_slice(&self) -> &[T] {
        match self {
            Self::Borrowed(s) => s,
            Self::Owned(v) => v.as_slice(),
        }
    }
}

#[expect(unsafe_code, reason = "zero-copy borrow of FlatF64 slice from RtHeap")]
unsafe fn borrow_f64<'a>(c: &'a RtContext, word: Word) -> Option<Buf<'a, f64>> {
    // SAFETY: Caller guarantees `word` is a live Word in `c.heap`.
    unsafe {
        if let Ok(slice) = c.heap.flat_f64_slice(word) {
            return Some(Buf::Borrowed(slice));
        }
        let len = c.heap.pvec_len(word).ok()? as usize;
        let mut out = Vec::with_capacity(len);
        let mut ok = true;
        let _ = c.heap.pvec_for_each(word, |elem| {
            if let Some(v) = elem.as_f64() {
                out.push(v);
            } else {
                ok = false;
            }
        });
        ok.then_some(Buf::Owned(out))
    }
}

#[expect(unsafe_code, reason = "zero-copy borrow of FlatI64 slice from RtHeap")]
unsafe fn borrow_i64<'a>(c: &'a RtContext, word: Word) -> Option<Buf<'a, i64>> {
    // SAFETY: Caller guarantees `word` is a live Word in `c.heap`.
    unsafe {
        if let Ok(slice) = c.heap.flat_i64_slice(word) {
            return Some(Buf::Borrowed(slice));
        }
        let len = c.heap.pvec_len(word).ok()? as usize;
        let mut out = Vec::with_capacity(len);
        let mut ok = true;
        let _ = c.heap.pvec_for_each(word, |elem| {
            if let Some(v) = elem.as_int() {
                out.push(v);
            } else {
                ok = false;
            }
        });
        ok.then_some(Buf::Owned(out))
    }
}

fn alloc_flat_f64_word(c: &mut RtContext, at: &AtomTable, data: &[f64]) -> Word {
    match c.heap.alloc_flat_f64(data, data.len()) {
        Ok(w) => w,
        Err(_) => Word::atom(at.alloc_failed),
    }
}

/// Runs `fill(out_ptr)` into an uninitialized stack (or heap) `f64` buffer of
/// length `n` with zero `memset` overhead, then moves the result into `RtHeap`.
#[expect(unsafe_code, reason = "reading caller stack-packed Word array")]
unsafe fn read_arg_words(ptr: u64, count: u64) -> &'static [(u64, u64)] {
    // SAFETY: Trampoline wrote `count` `(u64, u64)` pairs to an aligned stack slot.
    unsafe {
        let n = usize::try_from(count).unwrap_or(0);
        if ptr == 0 || n == 0 {
            &[]
        } else {
            std::slice::from_raw_parts(ptr as *const (u64, u64), n)
        }
    }
}

#[expect(unsafe_code, reason = "reading caller stack-packed i64 metadata array")]
unsafe fn read_meta_i64(ptr: u64, count: u64) -> &'static [i64] {
    // SAFETY: Trampoline wrote `count` `i64` values to an aligned stack slot.
    unsafe {
        let n = usize::try_from(count).unwrap_or(0);
        if ptr == 0 || n == 0 {
            &[]
        } else {
            std::slice::from_raw_parts(ptr as *const i64, n)
        }
    }
}

#[expect(
    unsafe_code,
    reason = "reconstructing live Word from stack-packed parts"
)]
unsafe fn word_at(args: &[(u64, u64)], idx: usize) -> Option<Word> {
    // SAFETY: Caller guarantees stack-packed parts come from live Words.
    args.get(idx)
        .map(|&(t, p)| unsafe { Word::from_raw_parts(t, p) })
}

#[expect(
    unsafe_code,
    reason = "reading integer dim Word from stack-packed args"
)]
unsafe fn dim_from_meta(meta: &[i64], args: &[(u64, u64)], idx: usize) -> Option<usize> {
    let raw = *meta.get(idx)?;
    let val = if raw >= 0 {
        raw
    } else {
        let p_idx = raw.saturating_add(1).unsigned_abs() as usize;
        // SAFETY: Caller guarantees `args` contains live Words.
        unsafe { word_at(args, p_idx)? }.as_int()?
    };
    usize::try_from(val).ok()
}

/// Dispatches Wave O27 ML compiler-pushdown kernels (`op >= op_tag::ML_Q4_Q8_GEMV`).
#[expect(
    unsafe_code,
    reason = "dispatching verified Cranelift ML kernels on flat RtHeap slices"
)]
pub(super) unsafe fn dispatch_ml_op(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    op: u32,
    (a_tag, a_pay): (u64, u64),
    (b_tag, b_pay): (u64, u64),
) -> Word {
    // SAFETY: Trampoline passes valid stack-packed arg Words and metadata arrays.
    unsafe {
        let args = read_arg_words(a_pay, a_tag);
        let meta = read_meta_i64(b_pay, b_tag);
        match op {
            op_tag::ML_Q4_Q8_GEMV => run_q4_q8_gemv(c, at, kfn, args, meta),
            op_tag::ML_LINEAR_FWD => run_linear_fwd(c, at, kfn, args, meta),
            op_tag::ML_LINEAR_DW => run_linear_dw(c, at, kfn, args, meta),
            op_tag::ML_LINEAR_DX => run_linear_dx(c, at, kfn, args, meta),
            op_tag::ML_LINEAR_DB => run_linear_db(c, at, kfn, args, meta),
            op_tag::ML_RMS_NORM => ext::run_rms_norm(c, at, kfn, args, meta),
            op_tag::ML_ADAMW => ext::run_adamw(c, at, kfn, args, meta),
            op_tag::ML_ELEM_MAP => ext::run_elem_map(c, at, kfn, args),
            op_tag::ML_MHA_ATTN => ext::run_mha_attn(c, at, kfn, args, meta),
            _ => Word::atom(at.type_mismatch),
        }
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling Q4_0 and Q8_0 Record slices into Cranelift kernel"
)]
unsafe fn run_q4_q8_gemv(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates Record fields and flat slice bounds before calling `kfn`.
    unsafe {
        if meta.len() < 10 {
            return Word::atom(at.type_mismatch);
        }
        let (Some(w_rec), Some(x_rec)) = (word_at(args, 0), word_at(args, 1)) else {
            return Word::atom(at.type_mismatch);
        };
        let (Ok(rw), Ok(cw), Ok(wsw), Ok(wqw), Ok(xsw), Ok(xqw)) = (
            c.heap.record_get(w_rec, meta[0] as u32),
            c.heap.record_get(w_rec, meta[1] as u32),
            c.heap.record_get(w_rec, meta[2] as u32),
            c.heap.record_get(w_rec, meta[3] as u32),
            c.heap.record_get(x_rec, meta[4] as u32),
            c.heap.record_get(x_rec, meta[5] as u32),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(rows), Some(cols), Ok(blk)) = (
            rw.as_int().and_then(|v| usize::try_from(v).ok()),
            cw.as_int().and_then(|v| usize::try_from(v).ok()),
            usize::try_from(meta[6]),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        if blk == 0 || !blk.is_multiple_of(2) || !cols.is_multiple_of(blk) {
            return Word::atom(at.type_mismatch);
        }
        let (nb, half_blk) = (cols / blk, blk / 2);
        let (Some(w_sc), Some(w_qs), Some(x_sc), Some(x_qs)) = (
            borrow_f64(c, wsw),
            borrow_i64(c, wqw),
            borrow_f64(c, xsw),
            borrow_i64(c, xqw),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (wss, wqs, xss, xqs) = (
            w_sc.as_slice(),
            w_qs.as_slice(),
            x_sc.as_slice(),
            x_qs.as_slice(),
        );
        if wss.len() < rows * nb
            || wqs.len() < rows * nb * half_blk
            || xss.len() < nb
            || xqs.len() < nb * blk
        {
            return Word::atom(at.type_mismatch);
        }
        let w_ptrs = [wss.as_ptr() as usize, wqs.as_ptr() as usize];
        let x_ptrs = [xss.as_ptr() as usize, xqs.as_ptr() as usize];
        let dims = [
            rows as i64,
            nb as i64,
            blk as i64,
            meta[7],
            meta[8],
            meta[9],
        ];
        let (wp, xp) = (w_ptrs.as_ptr().cast::<f64>(), x_ptrs.as_ptr().cast::<f64>());
        let (mut out_s, mut out_v) = ([MaybeUninit::<f64>::uninit(); STACK_F64_CAP], Vec::new());
        let out_ptr = select_f64_scratch(rows, &mut out_s, &mut out_v);
        let _ = kfn(wp, xp, out_ptr, dims.as_ptr());
        drop((w_sc, w_qs, x_sc, x_qs));
        alloc_flat_f64_word(
            c,
            at,
            std::slice::from_raw_parts(out_ptr.cast_const(), rows),
        )
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling flat linear forward slices into Cranelift kernel"
)]
unsafe fn run_linear_fwd(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates slice lengths before invoking `kfn`.
    unsafe {
        let (Some(rows), Some(in_d), Some(out_d)) = (
            dim_from_meta(meta, args, 0),
            dim_from_meta(meta, args, 1),
            dim_from_meta(meta, args, 2),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(xw), Some(ww), Some(bw)) = (word_at(args, 0), word_at(args, 1), word_at(args, 2))
        else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(x), Some(w), Some(b)) = (borrow_f64(c, xw), borrow_f64(c, ww), borrow_f64(c, bw))
        else {
            return Word::atom(at.type_mismatch);
        };
        let (xs, ws, bs) = (x.as_slice(), w.as_slice(), b.as_slice());
        if xs.len() < rows * in_d || ws.len() < out_d * in_d || bs.len() < out_d {
            return Word::atom(at.type_mismatch);
        }
        let dims = [
            rows as i64,
            in_d as i64,
            out_d as i64,
            bs.as_ptr() as usize as i64,
        ];
        let (xp, wp) = (xs.as_ptr(), ws.as_ptr());
        let total = rows * out_d;
        if total <= STACK_F64_CAP {
            let mut buf = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
            let op = buf.as_mut_ptr().cast::<f64>();
            let _ = kfn(xp, wp, op, dims.as_ptr());
            drop((x, w, b));
            alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), total))
        } else {
            let mut buf = Vec::<f64>::with_capacity(total);
            let _ = kfn(xp, wp, buf.as_mut_ptr(), dims.as_ptr());
            buf.set_len(total);
            drop((x, w, b));
            alloc_flat_f64_word(c, at, &buf)
        }
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling flat linear dW slices into Cranelift kernel"
)]
unsafe fn run_linear_dw(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates slice lengths before invoking `kfn`.
    unsafe {
        let (Some(rows), Some(in_d), Some(out_d)) = (
            dim_from_meta(meta, args, 0),
            dim_from_meta(meta, args, 1),
            dim_from_meta(meta, args, 2),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(xw), Some(dyw)) = (word_at(args, 0), word_at(args, 1)) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(x), Some(dy)) = (borrow_f64(c, xw), borrow_f64(c, dyw)) else {
            return Word::atom(at.type_mismatch);
        };
        let (xs, dys) = (x.as_slice(), dy.as_slice());
        if xs.len() < rows * in_d || dys.len() < rows * out_d {
            return Word::atom(at.type_mismatch);
        }
        let dims = [rows as i64, in_d as i64, out_d as i64];
        let (dyp, xp) = (dys.as_ptr(), xs.as_ptr());
        let total = out_d * in_d;
        if total <= STACK_F64_CAP {
            let mut buf = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
            let op = buf.as_mut_ptr().cast::<f64>();
            let _ = kfn(dyp, xp, op, dims.as_ptr());
            drop((x, dy));
            alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), total))
        } else {
            let mut buf = Vec::<f64>::with_capacity(total);
            let _ = kfn(dyp, xp, buf.as_mut_ptr(), dims.as_ptr());
            buf.set_len(total);
            drop((x, dy));
            alloc_flat_f64_word(c, at, &buf)
        }
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling flat linear dX slices into Cranelift kernel"
)]
unsafe fn run_linear_dx(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates slice lengths before invoking `kfn`.
    unsafe {
        let (Some(rows), Some(in_d), Some(out_d)) = (
            dim_from_meta(meta, args, 0),
            dim_from_meta(meta, args, 1),
            dim_from_meta(meta, args, 2),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(dyw), Some(ww)) = (word_at(args, 0), word_at(args, 1)) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(dy), Some(w)) = (borrow_f64(c, dyw), borrow_f64(c, ww)) else {
            return Word::atom(at.type_mismatch);
        };
        let (dys, ws) = (dy.as_slice(), w.as_slice());
        if dys.len() < rows * out_d || ws.len() < out_d * in_d {
            return Word::atom(at.type_mismatch);
        }
        let dims = [rows as i64, in_d as i64, out_d as i64];
        let (dyp, wp) = (dys.as_ptr(), ws.as_ptr());
        let total = rows * in_d;
        if total <= STACK_F64_CAP {
            let mut buf = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
            let op = buf.as_mut_ptr().cast::<f64>();
            let _ = kfn(dyp, wp, op, dims.as_ptr());
            drop((dy, w));
            alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), total))
        } else {
            let mut buf = Vec::<f64>::with_capacity(total);
            let _ = kfn(dyp, wp, buf.as_mut_ptr(), dims.as_ptr());
            buf.set_len(total);
            drop((dy, w));
            alloc_flat_f64_word(c, at, &buf)
        }
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling flat linear db slice into Cranelift kernel"
)]
unsafe fn run_linear_db(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates slice lengths before invoking `kfn`.
    unsafe {
        let (Some(rows), Some(out_d)) =
            (dim_from_meta(meta, args, 0), dim_from_meta(meta, args, 1))
        else {
            return Word::atom(at.type_mismatch);
        };
        let Some(dyw) = word_at(args, 0) else {
            return Word::atom(at.type_mismatch);
        };
        let Some(dy) = borrow_f64(c, dyw) else {
            return Word::atom(at.type_mismatch);
        };
        let dys = dy.as_slice();
        if dys.len() < rows * out_d {
            return Word::atom(at.type_mismatch);
        }
        let dims = [rows as i64, out_d as i64];
        let dyp = dys.as_ptr();
        let mut buf = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
        if out_d <= STACK_F64_CAP {
            let op = buf.as_mut_ptr().cast::<f64>();
            let _ = kfn(dyp, std::ptr::null(), op, dims.as_ptr());
            drop(dy);
            alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), out_d))
        } else {
            let mut v = Vec::<f64>::with_capacity(out_d);
            let _ = kfn(dyp, std::ptr::null(), v.as_mut_ptr(), dims.as_ptr());
            v.set_len(out_d);
            drop(dy);
            alloc_flat_f64_word(c, at, &v)
        }
    }
}

fn select_f64_scratch(
    n: usize,
    stack: &mut [MaybeUninit<f64>; STACK_F64_CAP],
    heap: &mut Vec<f64>,
) -> *mut f64 {
    if n <= STACK_F64_CAP {
        stack.as_mut_ptr().cast::<f64>()
    } else {
        heap.reserve_exact(n);
        heap.as_mut_ptr()
    }
}

#[cfg(test)]
#[path = "rt_linalg_ml_tests.rs"]
mod rt_linalg_ml_tests;
