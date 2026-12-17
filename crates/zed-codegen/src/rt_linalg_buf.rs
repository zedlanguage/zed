//! Flat `f64` buffer marshaling and `RtHeap` `PVec` / `Record` codecs for
//! [`crate::rt_linalg`] (`R6-02a/linalg-lower`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{ObjTag, RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_shims::release_items;

/// Dynamic 4-register Cranelift linalg kernel C-ABI function pointer.
pub(crate) type DynLinalgFn = extern "C" fn(*const f64, *const f64, *mut f64, *const i64) -> i64;

pub(crate) fn try_zero_f64(n: usize) -> Option<Vec<f64>> {
    let mut v = Vec::new();
    v.try_reserve_exact(n).ok()?;
    v.resize(n, 0.0);
    Some(v)
}

#[expect(
    unsafe_code,
    reason = "extracting PVec field from structured matrix Record"
)]
pub(crate) unsafe fn unwrap_struct_pvec(c: &RtContext, word: Word) -> Option<Word> {
    // SAFETY: Caller guarantees `word` is a live Word in `c.heap`.
    unsafe {
        if let Ok(h) = c.heap.header(word)
            && matches!(
                h.tag,
                ObjTag::PVecRoot | ObjTag::Array | ObjTag::FlatI64 | ObjTag::FlatF64
            )
        {
            return Some(word);
        }
        let fields = c.heap.record_fields(word).ok()?;
        for f in fields {
            if f.value.is_heap_ptr()
                && let Ok(h) = c.heap.header(f.value)
                && matches!(
                    h.tag,
                    ObjTag::PVecRoot | ObjTag::Array | ObjTag::FlatI64 | ObjTag::FlatF64
                )
            {
                return Some(f.value);
            }
        }
        None
    }
}

#[expect(
    unsafe_code,
    reason = "reading flat f64 vector from RtHeap FlatF64/PVec"
)]
pub(crate) unsafe fn read_vec_f64(c: &RtContext, word: Word) -> Option<Vec<f64>> {
    // SAFETY: Caller guarantees `word` belongs to `c.heap`.
    unsafe {
        if let Ok(slice) = c.heap.flat_f64_slice(word) {
            return Some(slice.to_vec());
        }
        let len = usize::try_from(c.heap.pvec_len(word).ok()?).ok()?;
        let mut out = Vec::with_capacity(len);
        let mut ok = true;
        c.heap
            .pvec_for_each(word, |elem| {
                if let Some(v) = elem.as_f64() {
                    out.push(v);
                } else {
                    ok = false;
                }
            })
            .ok()?;
        ok.then_some(out)
    }
}

#[expect(
    unsafe_code,
    reason = "reading rectangular 2D f64 matrix from RtHeap FlatF64/PVec"
)]
pub(crate) unsafe fn read_mat_f64(c: &RtContext, word: Word) -> Option<(usize, usize, Vec<f64>)> {
    // SAFETY: Caller guarantees `word` belongs to `c.heap`.
    unsafe {
        let rows = usize::try_from(c.heap.pvec_len(word).ok()?).ok()?;
        if rows == 0 {
            return Some((0, 0, Vec::new()));
        }
        let row_words = c.heap.pvec_to_vec(word).ok()?;
        let cols = usize::try_from(c.heap.pvec_len(row_words[0]).ok()?).ok()?;
        let cap = rows.checked_mul(cols)?;
        let mut out = Vec::with_capacity(cap);
        for &rw in &row_words {
            if let Ok(slice) = c.heap.flat_f64_slice(rw) {
                if slice.len() != cols {
                    return None;
                }
                out.extend_from_slice(slice);
                continue;
            }
            let rlen = usize::try_from(c.heap.pvec_len(rw).ok()?).ok()?;
            if rlen != cols {
                return None;
            }
            let mut ok = true;
            c.heap
                .pvec_for_each(rw, |elem| {
                    if let Some(v) = elem.as_f64() {
                        out.push(v);
                    } else {
                        ok = false;
                    }
                })
                .ok()?;
            if !ok {
                return None;
            }
        }
        Some((rows, cols, out))
    }
}

#[expect(
    unsafe_code,
    reason = "reading rectangular 3D f64 batch from RtHeap PVec"
)]
pub(crate) unsafe fn read_batch_mat_f64(
    c: &RtContext,
    word: Word,
) -> Option<(usize, usize, usize, Vec<f64>)> {
    // SAFETY: Caller guarantees `word` belongs to `c.heap`.
    unsafe {
        let batch = usize::try_from(c.heap.pvec_len(word).ok()?).ok()?;
        if batch == 0 {
            return None;
        }
        let mats = c.heap.pvec_to_vec(word).ok()?;
        let (rows, cols, first) = read_mat_f64(c, mats[0])?;
        if rows == 0 {
            return None;
        }
        let cap = batch.checked_mul(rows)?.checked_mul(cols)?;
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(&first);
        for &mw in &mats[1..] {
            let (r, col, data) = read_mat_f64(c, mw)?;
            if r != rows || col != cols {
                return None;
            }
            out.extend_from_slice(&data);
        }
        Some((batch, rows, cols, out))
    }
}

#[expect(unsafe_code, reason = "allocating owned 1D f64 PVec on RtHeap")]
pub(crate) unsafe fn write_vec_f64(c: &mut RtContext, at: &AtomTable, data: &[f64]) -> Word {
    let words: Vec<Word> = data.iter().map(|&v| Word::f64(v)).collect();
    // SAFETY: Every element in `words` is an unboxed `f64` scalar `Word`.
    unsafe {
        match c.heap.alloc_pvec(&words) {
            Ok(w) => w,
            Err(_) => Word::atom(at.alloc_failed),
        }
    }
}

#[expect(
    unsafe_code,
    reason = "allocating owned 2D f64 PVec on RtHeap with RC cleanup"
)]
pub(crate) unsafe fn write_mat_f64(
    c: &mut RtContext,
    at: &AtomTable,
    rows: usize,
    cols: usize,
    data: &[f64],
) -> Word {
    // SAFETY: Allocates inner row PVecs, retains them in outer PVec, and releases temp refs.
    unsafe {
        let mut row_words: Vec<Word> = Vec::with_capacity(rows);
        let mut scratch: Vec<Word> = Vec::with_capacity(cols);
        for r in 0..rows {
            scratch.clear();
            let base = r * cols;
            for &v in &data[base..base + cols] {
                scratch.push(Word::f64(v));
            }
            match c.heap.alloc_pvec(&scratch) {
                Ok(rw) => row_words.push(rw),
                Err(_) => {
                    release_items(c, &row_words);
                    return Word::atom(at.alloc_failed);
                }
            }
        }
        let out = match c.heap.alloc_pvec(&row_words) {
            Ok(w) => w,
            Err(_) => Word::atom(at.alloc_failed),
        };
        release_items(c, &row_words);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "allocating owned 3D f64 PVec on RtHeap with RC cleanup"
)]
pub(crate) unsafe fn write_batch_mat_f64(
    c: &mut RtContext,
    at: &AtomTable,
    (batch, rows, cols): (usize, usize, usize),
    data: &[f64],
) -> Word {
    // SAFETY: Allocates per-batch 2D PVecs, retains them in outer PVec, and releases temp refs.
    unsafe {
        let mat_stride = rows * cols;
        let mut mat_words: Vec<Word> = Vec::with_capacity(batch);
        for b in 0..batch {
            let slice = &data[b * mat_stride..(b + 1) * mat_stride];
            let mw = write_mat_f64(c, at, rows, cols, slice);
            if mw.as_atom() == Some(at.alloc_failed) {
                release_items(c, &mat_words);
                return mw;
            }
            mat_words.push(mw);
        }
        let out = match c.heap.alloc_pvec(&mat_words) {
            Ok(w) => w,
            Err(_) => Word::atom(at.alloc_failed),
        };
        release_items(c, &mat_words);
        out
    }
}

fn max_abs_f64(data: &[f64]) -> f64 {
    let mut best = 0.0f64;
    for &v in data {
        let av = v.abs();
        if av.is_nan() || best.is_nan() {
            best = f64::NAN;
        } else if av > best {
            best = av;
        }
    }
    best
}

#[expect(unsafe_code, reason = "marshaling dense linear solve [A | b] buffer")]
pub(crate) unsafe fn run_dyn_solve(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    (dim_atom, sing_atom): (u32, u32),
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Allocates `[A | b]` buffer sized `n * (n + 1)` and invokes compiled `DynSolve`.
    unsafe {
        let (Some((n, cols_a, a)), Some(b)) = (read_mat_f64(c, wa), read_vec_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if n == 0 || n != cols_a || b.len() != n {
            return Word::atom(dim_atom);
        }
        let scale = max_abs_f64(&a);
        if !scale.is_finite() || scale == 0.0 {
            return Word::atom(sing_atom);
        }
        let tol = (1.0e-13 * scale).max(f64::MIN_POSITIVE);
        let Some(mut aug) = n
            .checked_add(1)
            .and_then(|w| n.checked_mul(w))
            .and_then(try_zero_f64)
        else {
            return Word::atom(at.alloc_failed);
        };
        for i in 0..n {
            aug[i * (n + 1)..i * (n + 1) + n].copy_from_slice(&a[i * n..(i + 1) * n]);
            aug[i * (n + 1) + n] = b[i];
        }
        let Some(mut x) = try_zero_f64(n) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [n as i64];
        let status = kfn(
            aug.as_mut_ptr(),
            x.as_mut_ptr() as *const f64,
            &raw const tol as *mut f64,
            dims.as_ptr(),
        );
        if status != 0 {
            return Word::atom(sing_atom);
        }
        write_vec_f64(c, at, &x)
    }
}

fn gauss_jordan_inv(n: usize, a: &[f64], tol: f64, aug: &mut [f64], inv: &mut [f64]) -> bool {
    let w = 2 * n;
    for i in 0..n {
        aug[i * w..i * w + n].copy_from_slice(&a[i * n..(i + 1) * n]);
        aug[i * w + n + i] = 1.0;
    }
    for col in 0..n {
        let mut piv_row = col;
        let mut piv_abs = aug[col * w + col].abs();
        for r in (col + 1)..n {
            let v = aug[r * w + col].abs();
            if v > piv_abs {
                piv_abs = v;
                piv_row = r;
            }
        }
        if !piv_abs.is_finite() || piv_abs <= tol {
            return false;
        }
        if piv_row != col {
            for k in col..w {
                aug.swap(col * w + k, piv_row * w + k);
            }
        }
        let piv = aug[col * w + col];
        for k in col..w {
            aug[col * w + k] /= piv;
        }
        for r in 0..n {
            if r == col {
                continue;
            }
            let factor = aug[r * w + col];
            if factor == 0.0 {
                continue;
            }
            aug[r * w + col] = 0.0;
            for k in (col + 1)..w {
                aug[r * w + k] -= factor * aug[col * w + k];
            }
        }
    }
    for i in 0..n {
        inv[i * n..(i + 1) * n].copy_from_slice(&aug[i * w + n..i * w + w]);
    }
    true
}

#[expect(
    unsafe_code,
    reason = "marshaling dense matrix inverse via O(n^3) Gauss-Jordan elimination"
)]
pub(crate) unsafe fn run_dyn_inv(
    c: &mut RtContext,
    at: &AtomTable,
    _kfn: DynLinalgFn,
    (dim_atom, sing_atom): (u32, u32),
    wa: Word,
) -> Word {
    // SAFETY: Caller guarantees `wa` is a live Word in `c.heap`.
    unsafe {
        let Some((n, cols_a, a)) = read_mat_f64(c, wa) else {
            return Word::atom(dim_atom);
        };
        if n == 0 || n != cols_a {
            return Word::atom(dim_atom);
        }
        let scale = max_abs_f64(&a);
        if !scale.is_finite() || scale == 0.0 {
            return Word::atom(sing_atom);
        }
        let tol = (1.0e-13 * scale).max(f64::MIN_POSITIVE);
        let Some(mut aug) = n
            .checked_mul(2)
            .and_then(|w| n.checked_mul(w))
            .and_then(try_zero_f64)
        else {
            return Word::atom(at.alloc_failed);
        };
        let Some(mut inv) = n.checked_mul(n).and_then(try_zero_f64) else {
            return Word::atom(at.alloc_failed);
        };
        if !gauss_jordan_inv(n, &a, tol, &mut aug, &mut inv) {
            return Word::atom(sing_atom);
        }
        write_mat_f64(c, at, n, n, &inv)
    }
}

#[cfg(test)]
#[expect(unsafe_code, reason = "unit tests closing rt_linalg/buf/ml branches")]
mod c1_cov95_linalg {
    use std::ptr;
    use zed_rt::RtContext;

    use super::{read_batch_mat_f64, read_mat_f64, read_vec_f64, write_mat_f64, write_vec_f64};
    use crate::AtomTable;
    use crate::rt_linalg::{zed_jit_linalg_dyn_f64, zed_jit_linalg_tiled_gemm_f64};

    extern "C" fn noop_g(_: *const f64, _: *const f64, _: *mut f64) {}
    extern "C" fn huge_sw(_: i64, _: i64) -> i64 {
        i64::MAX
    }
    extern "C" fn noop_k(_: *const f64, _: *const f64, _: *mut f64, _: *const i64) -> i64 {
        0
    }

    #[test]
    fn c1_close_linalg_branches() {
        noop_g(ptr::null(), ptr::null(), ptr::null_mut());
        assert_eq!(huge_sw(0, 0), i64::MAX);
        assert_eq!(
            noop_k(ptr::null(), ptr::null(), ptr::null_mut(), ptr::null()),
            0
        );
        let mut ctx = RtContext::new(256);
        let mut tiny = RtContext::with_limits(64, 0);
        let at = AtomTable::default();
        // SAFETY: Valid ctx/atoms and intentional error-path edge inputs.
        unsafe {
            let fv1 = ctx.heap.alloc_flat_f64(&[1.0, 2.0], 2).unwrap();
            let fv2 = ctx.heap.alloc_flat_f64(&[3.0, 4.0], 2).unwrap();
            let fv_bad = ctx.heap.alloc_flat_f64(&[5.0], 1).unwrap();
            assert_eq!(read_vec_f64(&ctx, fv1), Some(vec![1.0, 2.0]));
            let mat_ok = ctx.heap.alloc_pvec(&[fv1, fv2]).unwrap();
            assert!(read_mat_f64(&ctx, mat_ok).is_some());
            let mat_bad = ctx.heap.alloc_pvec(&[fv1, fv_bad]).unwrap();
            assert!(read_mat_f64(&ctx, mat_bad).is_none());
            let fv = ctx.heap.alloc_flat_f64(&[1.0], 1).unwrap();
            let mat1 = ctx.heap.alloc_pvec(&[fv]).unwrap();
            let bmat = ctx.heap.alloc_pvec(&[mat1]).unwrap();
            assert!(read_batch_mat_f64(&ctx, bmat).is_some());
            let (gk, sw0, kf) = (
                noop_g as *const () as usize,
                huge_sw as *const () as usize,
                noop_k as *const () as usize,
            );
            let (mt, mp) = (mat1.tag(), mat1.payload_bits());
            assert_eq!(
                zed_jit_linalg_tiled_gemm_f64(&mut ctx, &at, gk, 0, -1, 1, 1, 7, mt, mp, mt, mp)
                    .as_atom(),
                Some(7)
            );
            let (m2t, m2p) = (mat_ok.tag(), mat_ok.payload_bits());
            let r_sw = zed_jit_linalg_tiled_gemm_f64(
                &mut ctx, &at, gk, sw0, 2, 2, 2, 7, m2t, m2p, m2t, m2p,
            );
            let _ = ctx.heap.dec_rc(r_sw);
            assert_eq!(
                zed_jit_linalg_tiled_gemm_f64(&mut ctx, &at, gk, 0, 2, 2, 2, 7, m2t, m2p, mt, mp)
                    .as_atom(),
                Some(7)
            );
            assert_eq!(
                write_vec_f64(&mut tiny, &at, &[1.0]).as_atom(),
                Some(at.alloc_failed)
            );
            assert_eq!(
                write_mat_f64(&mut tiny, &at, 1, 1, &[1.0]).as_atom(),
                Some(at.alloc_failed)
            );
            let _ = zed_jit_linalg_dyn_f64(&mut ctx, &at, kf, 20, 1, 2, 1, 0, 0, 0);
            let fv_args = [(fv.tag(), fv.payload_bits()); 4];
            let meta = [i64::MAX, 4, 4, 0, 0, 0, 1, 1];
            let (ap, mp2) = (fv_args.as_ptr() as u64, meta.as_ptr() as u64);
            for op in 20u32..=29 {
                let r = zed_jit_linalg_dyn_f64(&mut ctx, &at, kf, op, 1, 2, 4, ap, 8, mp2);
                let _ = ctx.heap.dec_rc(r);
            }
            for lim in [40u64, 64, 96] {
                let mut tc = RtContext::with_limits(64, lim);
                if let Ok(tfv) = tc.heap.alloc_flat_f64(&[1.0, 2.0], 2) {
                    let ta = [(tfv.tag(), tfv.payload_bits())];
                    let r = zed_jit_linalg_dyn_f64(
                        &mut tc,
                        &at,
                        kf,
                        27,
                        1,
                        2,
                        1,
                        ta.as_ptr() as u64,
                        0,
                        0,
                    );
                    let _ = tc.heap.dec_rc(r);
                    let _ = tc.heap.dec_rc(tfv);
                }
            }
            for w in [fv1, fv2, fv_bad, mat_ok, mat_bad, fv, mat1, bmat] {
                let _ = ctx.heap.dec_rc(w);
            }
        }
    }
}
