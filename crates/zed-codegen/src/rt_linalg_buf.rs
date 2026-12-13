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
        if scale.is_nan() || scale == 0.0 {
            return Word::atom(sing_atom);
        }
        let tol = 1.0e-13 * scale;
        let mut aug = vec![0.0f64; n * (n + 1)];
        for i in 0..n {
            aug[i * (n + 1)..i * (n + 1) + n].copy_from_slice(&a[i * n..(i + 1) * n]);
            aug[i * (n + 1) + n] = b[i];
        }
        let mut x = vec![0.0f64; n];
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

#[expect(
    unsafe_code,
    reason = "marshaling dense matrix inverse via compiled DynSolve"
)]
pub(crate) unsafe fn run_dyn_inv(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    (dim_atom, sing_atom): (u32, u32),
    wa: Word,
) -> Word {
    // SAFETY: Solves `A x_col = e_col` for each column using compiled `DynSolve` kernel.
    unsafe {
        let Some((n, cols_a, a)) = read_mat_f64(c, wa) else {
            return Word::atom(dim_atom);
        };
        if n == 0 || n != cols_a {
            return Word::atom(dim_atom);
        }
        let scale = max_abs_f64(&a);
        if scale.is_nan() || scale == 0.0 {
            return Word::atom(sing_atom);
        }
        let tol = 1.0e-13 * scale;
        let mut aug = vec![0.0f64; n * (n + 1)];
        let mut col_x = vec![0.0f64; n];
        let mut inv = vec![0.0f64; n * n];
        let dims = [n as i64];
        for col in 0..n {
            for i in 0..n {
                aug[i * (n + 1)..i * (n + 1) + n].copy_from_slice(&a[i * n..(i + 1) * n]);
                aug[i * (n + 1) + n] = if i == col { 1.0 } else { 0.0 };
            }
            col_x.fill(0.0);
            let status = kfn(
                aug.as_mut_ptr(),
                col_x.as_mut_ptr() as *const f64,
                &raw const tol as *mut f64,
                dims.as_ptr(),
            );
            if status != 0 {
                return Word::atom(sing_atom);
            }
            for row in 0..n {
                inv[row * n + col] = col_x[row];
            }
        }
        write_mat_f64(c, at, n, n, &inv)
    }
}
