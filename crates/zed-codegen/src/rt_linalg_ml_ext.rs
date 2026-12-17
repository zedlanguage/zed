//! Extended zero-copy ML runtime marshalers (`RMSNorm`, `AdamW`, `ElemF64Map`,
//! and `MultiHeadAttnStep`) for Wave O27 (`<= 300` LOC).

use std::mem::MaybeUninit;

use zed_rt::{RtContext, Word};

use super::{STACK_F64_CAP, alloc_flat_f64_word, borrow_f64, select_f64_scratch, word_at};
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
        let Some(step) = step_w.as_int().filter(|&s| s > 0) else {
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
        if !bc1.is_finite() || bc1 == 0.0 || !bc2.is_finite() || bc2 == 0.0 {
            return Word::atom(at.type_mismatch);
        }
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
        let (mut s, mut h) = (
            [[MaybeUninit::<f64>::uninit(); ADAMW_STACK_CAP]; 3],
            [Vec::new(), Vec::new(), Vec::new()],
        );
        let Some((pw, pm, pv)) = select_adamw_ptrs(n, &mut s, &mut h) else {
            return Word::atom(at.alloc_failed);
        };
        let out_ptrs = [pw as usize, pm as usize, pv as usize];
        let _ = kfn(
            in_ptrs.as_ptr().cast(),
            out_ptrs.as_ptr().cast(),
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
        let (Ok(n_heads), Ok(head_dim), Ok(d_model)) = (
            usize::try_from(meta[2]),
            usize::try_from(meta[3]),
            usize::try_from(meta[4]),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(kv_need), Some(heads_dim)) =
            (win_len.checked_mul(d_model), n_heads.checked_mul(head_dim))
        else {
            return Word::atom(at.type_mismatch);
        };
        if d_model == 0
            || head_dim == 0
            || heads_dim > d_model
            || qs.len() < d_model
            || ks.len() < kv_need
            || vs.len() < kv_need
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
        let (mut sc_s, mut sc_h) = ([MaybeUninit::<f64>::uninit(); STACK_F64_CAP], Vec::new());
        let Some(sc_ptr) = select_f64_scratch(win_len, &mut sc_s, &mut sc_h) else {
            return Word::atom(at.alloc_failed);
        };
        let (mut out_s, mut out_h) = ([MaybeUninit::<f64>::uninit(); STACK_F64_CAP], Vec::new());
        let Some(op) = select_f64_scratch(d_model, &mut out_s, &mut out_h) else {
            return Word::atom(at.alloc_failed);
        };
        let _ = kfn(pp, sc_ptr.cast_const(), op, dims.as_ptr());
        drop((qb, kb, vb));
        alloc_flat_f64_word(c, at, std::slice::from_raw_parts(op.cast_const(), d_model))
    }
}

type AdamWStack = [MaybeUninit<f64>; ADAMW_STACK_CAP];

fn select_adamw_ptrs(
    n: usize,
    s: &mut [AdamWStack; 3],
    h: &mut [Vec<f64>; 3],
) -> Option<(*mut f64, *mut f64, *mut f64)> {
    if n <= ADAMW_STACK_CAP {
        Some((
            s[0].as_mut_ptr().cast(),
            s[1].as_mut_ptr().cast(),
            s[2].as_mut_ptr().cast(),
        ))
    } else {
        for v in h.iter_mut() {
            v.try_reserve_exact(n).ok()?;
        }
        Some((h[0].as_mut_ptr(), h[1].as_mut_ptr(), h[2].as_mut_ptr()))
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
        let Ok(nw_w) = c
            .heap
            .alloc_flat_f64(std::slice::from_raw_parts(pw.cast_const(), n), n)
        else {
            return Word::atom(at.alloc_failed);
        };
        let Ok(nm_w) = c
            .heap
            .alloc_flat_f64(std::slice::from_raw_parts(pm.cast_const(), n), n)
        else {
            release_items(c, &[nw_w]);
            return Word::atom(at.alloc_failed);
        };
        let Ok(nv_w) = c
            .heap
            .alloc_flat_f64(std::slice::from_raw_parts(pv.cast_const(), n), n)
        else {
            release_items(c, &[nw_w, nm_w]);
            return Word::atom(at.alloc_failed);
        };
        let rec = match c.heap.alloc_record(&[(wf, nw_w), (mf, nm_w), (vf, nv_w)]) {
            Ok(w) => w,
            Err(_) => Word::atom(at.alloc_failed),
        };
        release_items(c, &[nw_w, nm_w, nv_w]);
        rec
    }
}

#[expect(unsafe_code, reason = "reading Q4_0 and Q8_0 Record fields")]
pub(super) unsafe fn read_q4_q8_fields(
    c: &RtContext,
    w_rec: Word,
    x_rec: Word,
    meta: &[i64],
) -> Option<(usize, usize, usize, Word, Word, Word, Word)> {
    // SAFETY: Caller guarantees `w_rec` and `x_rec` are live Words in `c.heap`.
    unsafe {
        let rows =
            usize::try_from(c.heap.record_get(w_rec, meta[0] as u32).ok()?.as_int()?).ok()?;
        let cols =
            usize::try_from(c.heap.record_get(w_rec, meta[1] as u32).ok()?.as_int()?).ok()?;
        let blk = usize::try_from(meta[6]).ok()?;
        Some((
            rows,
            cols,
            blk,
            c.heap.record_get(w_rec, meta[2] as u32).ok()?,
            c.heap.record_get(w_rec, meta[3] as u32).ok()?,
            c.heap.record_get(x_rec, meta[4] as u32).ok()?,
            c.heap.record_get(x_rec, meta[5] as u32).ok()?,
        ))
    }
}

pub(super) fn q4_q8_bounds_ok(
    rows: usize,
    nb: usize,
    blk: usize,
    half_blk: usize,
    (ws, wq, xs, xq): (usize, usize, usize, usize),
) -> bool {
    let Some(rnb) = rows.checked_mul(nb) else {
        return false;
    };
    rnb.checked_mul(half_blk).is_some_and(|n| wq >= n)
        && nb.checked_mul(blk).is_some_and(|n| xq >= n)
        && ws >= rnb
        && xs >= nb
}

#[cfg(test)]
#[expect(
    unsafe_code,
    reason = "unit tests exercising internal linalg/owned/type-test shims"
)]
mod c1_cov_tests {
    use std::ptr;
    use zed_rt::{RtContext, Word, tag};

    use super::{finish_adamw_record, q4_q8_bounds_ok, run_adamw, run_mha_attn, run_rms_norm};
    use crate::AtomTable;
    use crate::rt_linalg::zed_jit_linalg_dyn_f64;
    use crate::rt_linalg_buf::try_zero_f64;

    extern "C" fn noop_kfn(_: *const f64, _: *const f64, _: *mut f64, _: *const i64) -> i64 {
        0
    }

    #[test]
    fn c1_linalg_and_ml_edges() {
        let mut ctx = RtContext::new(256);
        let at = AtomTable::default();
        let kfn = noop_kfn as *const () as usize;
        assert_eq!(
            noop_kfn(ptr::null(), ptr::null(), ptr::null_mut(), ptr::null()),
            0
        );
        assert!(try_zero_f64(usize::MAX).is_none());
        assert!(!q4_q8_bounds_ok(usize::MAX, 4, 8, 8, (8, 8, 8, 8)));
        // SAFETY: Valid ctx/atoms and intentional error-path edge inputs.
        unsafe {
            for (c_ptr, kf, op) in [
                (ptr::null_mut(), kfn, 0u32),
                (&mut ctx as *mut _, 0, 0),
                (&mut ctx as *mut _, kfn, 19),
                (&mut ctx as *mut _, kfn, 20),
            ] {
                assert!(
                    zed_jit_linalg_dyn_f64(c_ptr, &at, kf, op, 1, 2, 0, 0, 0, 0)
                        .as_atom()
                        .is_some()
                );
            }

            let fv1 = ctx.heap.alloc_flat_f64(&[1.0, 2.0], 2).unwrap();

            let err_a = Word::atom(at.div_by_zero);
            let args_err = [(err_a.tag(), err_a.payload_bits())];
            let meta0 = [0i64; 4];
            let (ap, mp) = (args_err.as_ptr() as u64, meta0.as_ptr() as u64);
            let r_prop = zed_jit_linalg_dyn_f64(&mut ctx, &at, kfn, 20, 1, 2, 1, ap, 4, mp);
            assert_eq!(r_prop.as_atom(), Some(at.div_by_zero));

            let bad_step_args = [(tag::INT, 0); 3];
            for (args, meta) in [
                (&[][..], &[0i64; 4][..]),
                (&[][..], &[0i64; 8][..]),
                (&bad_step_args[..], &[0i64; 8][..]),
            ] {
                assert!(
                    run_adamw(&mut ctx, &at, noop_kfn, args, meta)
                        .as_atom()
                        .is_some()
                );
            }
            let rec = ctx
                .heap
                .alloc_record(&[(1, fv1), (2, fv1), (3, fv1)])
                .unwrap();
            let (b1, b2) = (1.0f64.to_bits() as i64, 0.9f64.to_bits() as i64);
            let meta_bc0 = [1, 2, 3, 0, b1, b2, 0, 0];
            let ok_step_args = [
                (rec.tag(), rec.payload_bits()),
                (fv1.tag(), fv1.payload_bits()),
                (tag::INT, 1),
            ];
            assert!(
                run_adamw(&mut ctx, &at, noop_kfn, &ok_step_args, &meta_bc0)
                    .as_atom()
                    .is_some()
            );

            for (args, meta) in [
                (&[][..], &[0i64; 2][..]),
                (&[][..], &[0i64, 4, 0][..]),
                (&ok_step_args[..], &[4i64, 4, 0][..]),
            ] {
                assert!(
                    run_mha_attn(&mut ctx, &at, noop_kfn, args, meta)
                        .as_atom()
                        .is_some()
                );
            }

            assert!(
                run_rms_norm(&mut ctx, &at, noop_kfn, &ok_step_args[..2], &[1, 1, 0])
                    .as_atom()
                    .is_some()
            );
            let mut b = [1.0f64; 2];
            for lim in [0u64, 40, 80, 120] {
                let mut tc = RtContext::with_limits(64, lim);
                let r = finish_adamw_record(
                    &mut tc,
                    &at,
                    (1, 2, 3),
                    (b.as_mut_ptr(), b.as_mut_ptr(), b.as_mut_ptr()),
                    2,
                );
                let _ = tc.heap.dec_rc(r);
            }
            for w in [fv1, rec] {
                let _ = ctx.heap.dec_rc(w);
            }
        }
    }
}
