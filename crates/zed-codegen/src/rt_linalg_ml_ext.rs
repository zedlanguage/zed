//! Extended zero-copy ML runtime marshalers (`RMSNorm`, `AdamW`, `ElemF64Map`,
//! and `MultiHeadAttnStep`) for Wave O27 (`<= 300` LOC).

use std::mem::MaybeUninit;

use zed_rt::{RtContext, Word};

use super::{STACK_F64_CAP, alloc_flat_f64_word, borrow_f64, word_at};
use crate::abi_map::AtomTable;
use crate::rt_linalg_buf::DynLinalgFn;
use crate::rt_shims::release_items;

/// Stack scratch capacity for AdamW 3-output small layers (biases & small weights).
const ADAMW_STACK_CAP: usize = 256;

#[expect(
    unsafe_code,
    reason = "marshaling flat RMSNorm slices into Cranelift kernel"
)]
pub(super) unsafe fn run_rms_norm(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates flat slices before invoking `kfn`.
    unsafe {
        let (Some(xw), Some(ww), Some(&eps_bits)) =
            (word_at(args, 0), word_at(args, 1), meta.first())
        else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(x), Some(w)) = (borrow_f64(c, xw), borrow_f64(c, ww)) else {
            return Word::atom(at.type_mismatch);
        };
        let (xs, ws) = (x.as_slice(), w.as_slice());
        let n = xs.len();
        if ws.len() < n {
            return Word::atom(at.type_mismatch);
        }
        let dims = [n as i64, eps_bits];
        let (xp, wp) = (xs.as_ptr(), ws.as_ptr());
        if n <= STACK_F64_CAP {
            let mut buf = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
            let op = buf.as_mut_ptr().cast::<f64>();
            let _ = kfn(xp, wp, op, dims.as_ptr());
            drop((x, w));
            alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), n))
        } else {
            let mut v = Vec::<f64>::with_capacity(n);
            let _ = kfn(xp, wp, v.as_mut_ptr(), dims.as_ptr());
            v.set_len(n);
            drop((x, w));
            alloc_flat_f64_word(c, at, &v)
        }
    }
}

fn pow_i_f64(mut base: f64, mut exp: i64) -> f64 {
    let mut acc = 1.0f64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc *= base;
        }
        base *= base;
        exp >>= 1;
    }
    acc
}

#[expect(
    unsafe_code,
    reason = "marshaling AdamW Record slices into Cranelift kernel"
)]
pub(super) unsafe fn run_adamw(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates Record fields and flat slices before invoking `kfn`.
    unsafe {
        if meta.len() < 8 {
            return Word::atom(at.type_mismatch);
        }
        let (Some(po_w), Some(grad_w), Some(step_w)) =
            (word_at(args, 0), word_at(args, 1), word_at(args, 2))
        else {
            return Word::atom(at.type_mismatch);
        };
        let Some(step) = step_w.as_int() else {
            return Word::atom(at.type_mismatch);
        };
        let (wf, mf, vf) = (meta[0] as u32, meta[1] as u32, meta[2] as u32);
        let (Ok(ww), Ok(mw), Ok(vw)) = (
            c.heap.record_get(po_w, wf),
            c.heap.record_get(po_w, mf),
            c.heap.record_get(po_w, vf),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(wb), Some(mb), Some(vb), Some(gb)) = (
            borrow_f64(c, ww),
            borrow_f64(c, mw),
            borrow_f64(c, vw),
            borrow_f64(c, grad_w),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (ws, ms, vs, gs) = (wb.as_slice(), mb.as_slice(), vb.as_slice(), gb.as_slice());
        let n = ws.len();
        if ms.len() < n || vs.len() < n || gs.len() < n {
            return Word::atom(at.type_mismatch);
        }
        let bc1 = 1.0 - pow_i_f64(f64::from_bits(meta[4] as u64), step);
        let bc2 = 1.0 - pow_i_f64(f64::from_bits(meta[5] as u64), step);
        let in_ptrs = [
            ws.as_ptr() as usize,
            ms.as_ptr() as usize,
            vs.as_ptr() as usize,
            gs.as_ptr() as usize,
        ];
        let params = [
            n as i64,
            meta[3],
            meta[4],
            meta[5],
            meta[6],
            meta[7],
            bc1.to_bits() as i64,
            bc2.to_bits() as i64,
        ];
        let mut sw = [MaybeUninit::<f64>::uninit(); ADAMW_STACK_CAP];
        let mut sm = [MaybeUninit::<f64>::uninit(); ADAMW_STACK_CAP];
        let mut sv = [MaybeUninit::<f64>::uninit(); ADAMW_STACK_CAP];
        let (mut hw, mut hm, mut hv) = (Vec::new(), Vec::new(), Vec::new());
        let (pw, pm, pv) =
            select_adamw_ptrs(n, (&mut sw, &mut sm, &mut sv), (&mut hw, &mut hm, &mut hv));
        let out_ptrs = [pw as usize, pm as usize, pv as usize];
        let _ = kfn(
            in_ptrs.as_ptr().cast::<f64>(),
            out_ptrs.as_ptr().cast::<f64>(),
            std::ptr::null_mut(),
            params.as_ptr(),
        );
        drop((wb, mb, vb, gb));
        finish_adamw_record(c, at, (wf, mf, vf), (pw, pm, pv), n)
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling flat f64 vector into Cranelift elem map kernel"
)]
pub(super) unsafe fn run_elem_map(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
) -> Word {
    // SAFETY: Validates flat slice before invoking `kfn`.
    unsafe {
        let Some(xw) = word_at(args, 0) else {
            return Word::atom(at.type_mismatch);
        };
        let Some(x) = borrow_f64(c, xw) else {
            return Word::atom(at.type_mismatch);
        };
        let xs = x.as_slice();
        let n = xs.len();
        let dims = [n as i64];
        let xp = xs.as_ptr();
        if n <= STACK_F64_CAP {
            let mut buf = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
            let op = buf.as_mut_ptr().cast::<f64>();
            let _ = kfn(xp, std::ptr::null(), op, dims.as_ptr());
            drop(x);
            alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), n))
        } else {
            let mut v = Vec::<f64>::with_capacity(n);
            let _ = kfn(xp, std::ptr::null(), v.as_mut_ptr(), dims.as_ptr());
            v.set_len(n);
            drop(x);
            alloc_flat_f64_word(c, at, &v)
        }
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling multi-head attention slices into Cranelift kernel"
)]
pub(super) unsafe fn run_mha_attn(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    args: &[(u64, u64)],
    meta: &[i64],
) -> Word {
    // SAFETY: Validates Record fields and flat slice bounds before calling `kfn`.
    unsafe {
        if meta.len() < 5 {
            return Word::atom(at.type_mismatch);
        }
        let (Some(qw), Some(kv_w), Some(win_w)) =
            (word_at(args, 0), word_at(args, 1), word_at(args, 2))
        else {
            return Word::atom(at.type_mismatch);
        };
        let Some(win_len) = win_w.as_int().and_then(|v| usize::try_from(v).ok()) else {
            return Word::atom(at.type_mismatch);
        };
        let (Ok(kw), Ok(vw)) = (
            c.heap.record_get(kv_w, meta[0] as u32),
            c.heap.record_get(kv_w, meta[1] as u32),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(qb), Some(kb), Some(vb)) =
            (borrow_f64(c, qw), borrow_f64(c, kw), borrow_f64(c, vw))
        else {
            return Word::atom(at.type_mismatch);
        };
        let (qs, ks, vs) = (qb.as_slice(), kb.as_slice(), vb.as_slice());
        let d_model = usize::try_from(meta[4]).unwrap_or(0);
        if d_model == 0
            || qs.len() < d_model
            || ks.len() < win_len.saturating_mul(d_model)
            || vs.len() < win_len.saturating_mul(d_model)
        {
            return Word::atom(at.type_mismatch);
        }
        let ptrs = [
            qs.as_ptr() as usize,
            ks.as_ptr() as usize,
            vs.as_ptr() as usize,
        ];
        let dims = [win_len as i64, meta[2], meta[3], meta[4]];
        let pp = ptrs.as_ptr().cast::<f64>();
        let mut sc_stack = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
        let mut sc_heap = Vec::<f64>::new();
        let sc_ptr = if win_len <= STACK_F64_CAP {
            sc_stack.as_mut_ptr().cast::<f64>()
        } else {
            sc_heap.reserve_exact(win_len);
            sc_heap.as_mut_ptr()
        };
        if d_model <= STACK_F64_CAP {
            let mut out_s = [MaybeUninit::<f64>::uninit(); STACK_F64_CAP];
            let op = out_s.as_mut_ptr().cast::<f64>();
            let _ = kfn(pp, sc_ptr.cast_const(), op, dims.as_ptr());
            drop((qb, kb, vb));
            alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), d_model))
        } else {
            let mut v = Vec::<f64>::with_capacity(d_model);
            let _ = kfn(pp, sc_ptr.cast_const(), v.as_mut_ptr(), dims.as_ptr());
            v.set_len(d_model);
            drop((qb, kb, vb));
            alloc_flat_f64_word(c, at, &v)
        }
    }
}

type AdamWStack = [MaybeUninit<f64>; ADAMW_STACK_CAP];

fn select_adamw_ptrs(
    n: usize,
    (sw, sm, sv): (&mut AdamWStack, &mut AdamWStack, &mut AdamWStack),
    (hw, hm, hv): (&mut Vec<f64>, &mut Vec<f64>, &mut Vec<f64>),
) -> (*mut f64, *mut f64, *mut f64) {
    if n <= ADAMW_STACK_CAP {
        (
            sw.as_mut_ptr().cast::<f64>(),
            sm.as_mut_ptr().cast::<f64>(),
            sv.as_mut_ptr().cast::<f64>(),
        )
    } else {
        hw.reserve_exact(n);
        hm.reserve_exact(n);
        hv.reserve_exact(n);
        (hw.as_mut_ptr(), hm.as_mut_ptr(), hv.as_mut_ptr())
    }
}

#[expect(unsafe_code, reason = "reading initialized AdamW scratch buffers")]
unsafe fn finish_adamw_record(
    c: &mut RtContext,
    at: &AtomTable,
    (wf, mf, vf): (u32, u32, u32),
    (pw, pm, pv): (*mut f64, *mut f64, *mut f64),
    n: usize,
) -> Word {
    // SAFETY: Caller wrote `n` initialized `f64` elements to each output buffer.
    unsafe {
        let nw_w = alloc_flat_f64_word(c, at, std::slice::from_raw_parts(pw.cast_const(), n));
        let nm_w = alloc_flat_f64_word(c, at, std::slice::from_raw_parts(pm.cast_const(), n));
        let nv_w = alloc_flat_f64_word(c, at, std::slice::from_raw_parts(pv.cast_const(), n));
        let rec = match c.heap.alloc_record(&[(wf, nw_w), (mf, nm_w), (vf, nv_w)]) {
            Ok(w) => w,
            Err(_) => Word::atom(at.alloc_failed),
        };
        release_items(c, &[nw_w, nm_w, nv_w]);
        rec
    }
}
