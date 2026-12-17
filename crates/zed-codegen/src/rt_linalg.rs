//! C-ABI runtime marshaling shims bridging Zed `PVec` / `Record` `Word` values
//! to native Cranelift SSA linear-algebra kernels (`R6-02a/linalg-lower`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::propagate_borrowed_atoms;
use crate::rt_linalg_buf::{
    DynLinalgFn, read_batch_mat_f64, read_mat_f64, read_vec_f64, run_dyn_inv, run_dyn_solve,
    try_zero_f64, unwrap_struct_pvec, write_batch_mat_f64, write_mat_f64, write_vec_f64,
};
use crate::rt_shims::{atoms_ref, ctx_mut};

#[path = "rt_linalg_ml.rs"]
mod rt_linalg_ml;

/// Static-shape 3-register Cranelift linalg kernel C-ABI function pointer.
type StaticLinalgFn = extern "C" fn(*const f64, *const f64, *mut f64) -> i64;
/// Compiled GF(2) XOR swizzle address evaluator `(r, c) -> phys_elem_offset`.
type SwizzleAddrFn = extern "C" fn(i64, i64) -> i64;

/// Operation discriminator shared between `linalg::lower_bridge` and `rt_linalg`.
pub(crate) mod op_tag {
    pub(crate) const DYN_GEMM: u32 = 1;
    pub(crate) const DYN_BATCHED_GEMM: u32 = 2;
    pub(crate) const DYN_GEMV: u32 = 3;
    pub(crate) const DYN_DOT: u32 = 4;
    pub(crate) const DYN_OUTER: u32 = 5;
    pub(crate) const DYN_STRUCT_MATMUL_DIAG: u32 = 6;
    pub(crate) const DYN_STRUCT_MATMUL_MAT: u32 = 7;
    pub(crate) const DYN_STRUCT_MATVEC_DIAG: u32 = 8;
    pub(crate) const DYN_STRUCT_MATVEC_MAT: u32 = 9;
    pub(crate) const CROSS3: u32 = 10;
    pub(crate) const CROSS7: u32 = 11;
    pub(crate) const DYN_SOLVE: u32 = 12;
    pub(crate) const DYN_INV: u32 = 13;
    pub(crate) const ML_Q4_Q8_GEMV: u32 = 20;
    pub(crate) const ML_LINEAR_FWD: u32 = 21;
    pub(crate) const ML_LINEAR_DW: u32 = 22;
    pub(crate) const ML_LINEAR_DX: u32 = 23;
    pub(crate) const ML_LINEAR_DB: u32 = 24;
    pub(crate) const ML_RMS_NORM: u32 = 25;
    pub(crate) const ML_ADAMW: u32 = 26;
    pub(crate) const ML_ELEM_MAP: u32 = 27;
    pub(crate) const ML_MHA_ATTN: u32 = 28;
}

/// Dispatches a dynamic-dimension native Cranelift linalg kernel.
///
/// Borrows `a` and `b` without altering their refcounts and returns one owned `Word`.
#[expect(
    unsafe_code,
    reason = "C-ABI marshal calling compiled Cranelift dynamic linalg kernel"
)]
pub(crate) unsafe extern "C" fn zed_jit_linalg_dyn_f64(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    kernel_fn: usize,
    op: u32,
    dim_atom: u32,
    sing_atom: u32,
    a_tag: u64,
    a_pay: u64,
    b_tag: u64,
    b_pay: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, compiled `DynLinalgFn` pointer, and live Words.
    unsafe {
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if kernel_fn == 0 {
            return Word::atom(at.type_mismatch);
        }
        let kfn: DynLinalgFn = std::mem::transmute(kernel_fn);
        if op >= op_tag::ML_Q4_Q8_GEMV {
            return rt_linalg_ml::dispatch_ml_op(c, at, kfn, op, (a_tag, a_pay), (b_tag, b_pay));
        }
        let wa = Word::from_raw_parts(a_tag, a_pay);
        let wb = Word::from_raw_parts(b_tag, b_pay);
        let inputs = if op == op_tag::DYN_INV {
            &[wa][..]
        } else {
            &[wa, wb][..]
        };
        if let Some(err) = propagate_borrowed_atoms(c, at, inputs) {
            return err;
        }
        dispatch_dyn_op(c, at, kfn, op, (dim_atom, sing_atom), (wa, wb))
    }
}

#[expect(
    unsafe_code,
    reason = "invoking verified compiled Cranelift linalg kernel on flat f64 buffers"
)]
unsafe fn dispatch_dyn_op(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    op: u32,
    (dim_atom, sing_atom): (u32, u32),
    (wa, wb): (Word, Word),
) -> Word {
    // SAFETY: Buffers allocated from validated PVec dimensions match `kfn`'s C-ABI contract.
    unsafe {
        match op {
            op_tag::DYN_GEMM => run_dyn_gemm(c, at, kfn, dim_atom, wa, wb),
            op_tag::DYN_BATCHED_GEMM => run_dyn_batched_gemm(c, at, kfn, dim_atom, wa, wb),
            op_tag::DYN_GEMV => run_dyn_gemv(c, at, kfn, dim_atom, wa, wb),
            op_tag::DYN_DOT => run_dyn_dot(c, kfn, dim_atom, wa, wb),
            op_tag::DYN_OUTER => run_dyn_outer(c, at, kfn, wa, wb),
            op_tag::DYN_STRUCT_MATMUL_DIAG => run_struct_matmul_diag(c, at, kfn, dim_atom, wa, wb),
            op_tag::DYN_STRUCT_MATMUL_MAT => run_struct_matmul_mat(c, at, kfn, dim_atom, wa, wb),
            op_tag::DYN_STRUCT_MATVEC_DIAG => run_struct_matvec_diag(c, at, kfn, dim_atom, wa, wb),
            op_tag::DYN_STRUCT_MATVEC_MAT => run_struct_matvec_mat(c, at, kfn, dim_atom, wa, wb),
            op_tag::CROSS3 | op_tag::CROSS7 => {
                let want = if op == op_tag::CROSS3 { 3 } else { 7 };
                run_cross(c, at, kfn, dim_atom, want, wa, wb)
            }
            op_tag::DYN_SOLVE => run_dyn_solve(c, at, kfn, (dim_atom, sing_atom), wa, wb),
            op_tag::DYN_INV => run_dyn_inv(c, at, kfn, (dim_atom, sing_atom), wa),
            _ => Word::atom(at.type_mismatch),
        }
    }
}

#[expect(unsafe_code, reason = "marshaling dense f64 GEMM buffers")]
unsafe fn run_dyn_gemm(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Live PVecs validated before invoking `kfn`.
    unsafe {
        let (Some((m, k, a)), Some((bk, n, b))) = (read_mat_f64(c, wa), read_mat_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if m == 0 || bk == 0 || k != bk {
            return Word::atom(dim_atom);
        }
        let Some(mut out) = m.checked_mul(n).and_then(try_zero_f64) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [m as i64, k as i64, n as i64];
        let _ = kfn(a.as_ptr(), b.as_ptr(), out.as_mut_ptr(), dims.as_ptr());
        write_mat_f64(c, at, m, n, &out)
    }
}

#[expect(unsafe_code, reason = "marshaling batched 3D f64 GEMM buffers")]
unsafe fn run_dyn_batched_gemm(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Live 3D PVecs validated before invoking `kfn`.
    unsafe {
        let (Some((ba, m, k, a)), Some((bb, bk, n, b))) =
            (read_batch_mat_f64(c, wa), read_batch_mat_f64(c, wb))
        else {
            return Word::atom(dim_atom);
        };
        if ba == 0 || ba != bb || m == 0 || bk == 0 || k != bk {
            return Word::atom(dim_atom);
        }
        let Some(mut out) = ba
            .checked_mul(m)
            .and_then(|x| x.checked_mul(n))
            .and_then(try_zero_f64)
        else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [ba as i64, m as i64, k as i64, n as i64];
        let _ = kfn(a.as_ptr(), b.as_ptr(), out.as_mut_ptr(), dims.as_ptr());
        write_batch_mat_f64(c, at, (ba, m, n), &out)
    }
}

#[expect(unsafe_code, reason = "marshaling dense f64 GEMV buffers")]
unsafe fn run_dyn_gemv(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Live matrix and vector PVecs validated before invoking `kfn`.
    unsafe {
        let (Some((m, k, a)), Some(x)) = (read_mat_f64(c, wa), read_vec_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if m == 0 || k != x.len() {
            return Word::atom(dim_atom);
        }
        let Some(mut y) = try_zero_f64(m) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [m as i64, k as i64];
        let _ = kfn(a.as_ptr(), x.as_ptr(), y.as_mut_ptr(), dims.as_ptr());
        write_vec_f64(c, at, &y)
    }
}

#[expect(unsafe_code, reason = "marshaling f64 dot product buffers")]
unsafe fn run_dyn_dot(c: &RtContext, kfn: DynLinalgFn, dim_atom: u32, wa: Word, wb: Word) -> Word {
    // SAFETY: Live vector PVecs validated before invoking `kfn`.
    unsafe {
        let (Some(u), Some(v)) = (read_vec_f64(c, wa), read_vec_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if u.len() != v.len() {
            return Word::atom(dim_atom);
        }
        let mut out = 0.0f64;
        let dims = [u.len() as i64];
        let _ = kfn(u.as_ptr(), v.as_ptr(), &raw mut out, dims.as_ptr());
        Word::f64(out)
    }
}

#[expect(unsafe_code, reason = "marshaling f64 outer product buffers")]
unsafe fn run_dyn_outer(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Live vector PVecs validated before invoking `kfn`.
    unsafe {
        let (Some(u), Some(v)) = (read_vec_f64(c, wa), read_vec_f64(c, wb)) else {
            return Word::atom(at.type_mismatch);
        };
        let (m, n) = (u.len(), v.len());
        let Some(mut out) = m.checked_mul(n).and_then(try_zero_f64) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [m as i64, n as i64];
        let _ = kfn(u.as_ptr(), v.as_ptr(), out.as_mut_ptr(), dims.as_ptr());
        write_mat_f64(c, at, m, n, &out)
    }
}

#[expect(unsafe_code, reason = "marshaling Diagonal structured matmul")]
unsafe fn run_struct_matmul_diag(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Unwraps Diagonal.diag PVec and RHS matrix PVec before invoking `kfn`.
    unsafe {
        let Some(d_word) = unwrap_struct_pvec(c, wa) else {
            return Word::atom(dim_atom);
        };
        let (Some(d), Some((br, p, b))) = (read_vec_f64(c, d_word), read_mat_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if d.is_empty() || d.len() != br {
            return Word::atom(dim_atom);
        }
        let Some(mut out) = d.len().checked_mul(p).and_then(try_zero_f64) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [d.len() as i64, p as i64];
        let _ = kfn(d.as_ptr(), b.as_ptr(), out.as_mut_ptr(), dims.as_ptr());
        write_mat_f64(c, at, d.len(), p, &out)
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling Upper/Lower/Symmetric structured matmul"
)]
unsafe fn run_struct_matmul_mat(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Unwraps structured matrix `.rows` PVec and RHS matrix PVec before invoking `kfn`.
    unsafe {
        let Some(a_word) = unwrap_struct_pvec(c, wa) else {
            return Word::atom(dim_atom);
        };
        let (Some((ar, ac, a)), Some((br, p, b))) = (read_mat_f64(c, a_word), read_mat_f64(c, wb))
        else {
            return Word::atom(dim_atom);
        };
        if ar == 0 || ar != ac || br != ar {
            return Word::atom(dim_atom);
        }
        let Some(mut out) = ar.checked_mul(p).and_then(try_zero_f64) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [ar as i64, p as i64];
        let _ = kfn(a.as_ptr(), b.as_ptr(), out.as_mut_ptr(), dims.as_ptr());
        write_mat_f64(c, at, ar, p, &out)
    }
}

#[expect(unsafe_code, reason = "marshaling Diagonal structured matvec")]
unsafe fn run_struct_matvec_diag(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Unwraps Diagonal.diag PVec and vector PVec before invoking `kfn`.
    unsafe {
        let Some(d_word) = unwrap_struct_pvec(c, wa) else {
            return Word::atom(dim_atom);
        };
        let (Some(d), Some(x)) = (read_vec_f64(c, d_word), read_vec_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if d.len() != x.len() {
            return Word::atom(dim_atom);
        }
        let Some(mut y) = try_zero_f64(d.len()) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [d.len() as i64];
        let _ = kfn(d.as_ptr(), x.as_ptr(), y.as_mut_ptr(), dims.as_ptr());
        write_vec_f64(c, at, &y)
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling Upper/Lower/Symmetric structured matvec"
)]
unsafe fn run_struct_matvec_mat(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Unwraps structured matrix `.rows` PVec and vector PVec before invoking `kfn`.
    unsafe {
        let Some(a_word) = unwrap_struct_pvec(c, wa) else {
            return Word::atom(dim_atom);
        };
        let (Some((ar, ac, a)), Some(x)) = (read_mat_f64(c, a_word), read_vec_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if ar == 0 || ar != ac || x.len() != ar {
            return Word::atom(dim_atom);
        }
        let Some(mut y) = try_zero_f64(ar) else {
            return Word::atom(at.alloc_failed);
        };
        let dims = [ar as i64];
        let _ = kfn(a.as_ptr(), x.as_ptr(), y.as_mut_ptr(), dims.as_ptr());
        write_vec_f64(c, at, &y)
    }
}

#[expect(unsafe_code, reason = "marshaling Hurwitz cross3 / cross7 buffers")]
unsafe fn run_cross(
    c: &mut RtContext,
    at: &AtomTable,
    kfn: DynLinalgFn,
    dim_atom: u32,
    want: usize,
    wa: Word,
    wb: Word,
) -> Word {
    // SAFETY: Verified 3- or 7-element f64 vectors passed to compiled `Cross3`/`Cross7` kernel.
    unsafe {
        let (Some(u), Some(v)) = (read_vec_f64(c, wa), read_vec_f64(c, wb)) else {
            return Word::atom(dim_atom);
        };
        if u.len() != want || v.len() != want {
            return Word::atom(dim_atom);
        }
        let mut out = vec![0.0f64; want];
        let dims = [want as i64];
        let _ = kfn(u.as_ptr(), v.as_ptr(), out.as_mut_ptr(), dims.as_ptr());
        write_vec_f64(c, at, &out)
    }
}

/// Dispatches a static-shape 3-level cache-blocked Cranelift `TiledGemm` kernel
/// (`(a_ptr, b_ptr, c_ptr) -> 0`), optionally scattering `A` through a compiled
/// GF(2) `SwizzleAddrEval(r, c) -> phys_off` kernel when `swizzle_fn != 0`.
#[expect(
    unsafe_code,
    reason = "C-ABI marshal calling compiled Cranelift TiledGemm and optional SwizzleAddrEval"
)]
pub(crate) unsafe extern "C" fn zed_jit_linalg_tiled_gemm_f64(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    kernel_fn: usize,
    swizzle_fn: usize,
    m: i64,
    k: i64,
    n: i64,
    dim_atom: u32,
    a_tag: u64,
    a_pay: u64,
    b_tag: u64,
    b_pay: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, compiled `TiledGemm` & optional `SwizzleAddrEval`.
    unsafe {
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let wa = Word::from_raw_parts(a_tag, a_pay);
        let wb = Word::from_raw_parts(b_tag, b_pay);
        if let Some(err) = propagate_borrowed_atoms(c, at, &[wa, wb]) {
            return err;
        }
        let (Ok(mu), Ok(ku), Ok(nu)) = (usize::try_from(m), usize::try_from(k), usize::try_from(n))
        else {
            return Word::atom(dim_atom);
        };
        let (Some((am, ak, a)), Some((bk, bn, b))) = (read_mat_f64(c, wa), read_mat_f64(c, wb))
        else {
            return Word::atom(dim_atom);
        };
        if kernel_fn == 0 || am != mu || ak != ku || bk != ku || bn != nu {
            return Word::atom(dim_atom);
        }
        let a_buf = if swizzle_fn != 0 && mu > 0 && ku > 0 {
            let sfn: SwizzleAddrFn = std::mem::transmute(swizzle_fn);
            match scatter_swizzled_a(sfn, mu, ku, &a, dim_atom, at.alloc_failed) {
                Ok(phys) => phys,
                Err(err_atom) => return Word::atom(err_atom),
            }
        } else {
            a
        };
        let Some(mut out) = mu.checked_mul(nu).and_then(try_zero_f64) else {
            return Word::atom(at.alloc_failed);
        };
        let kfn: StaticLinalgFn = std::mem::transmute(kernel_fn);
        let _ = kfn(a_buf.as_ptr(), b.as_ptr(), out.as_mut_ptr());
        write_mat_f64(c, at, mu, nu, &out)
    }
}

fn scatter_swizzled_a(
    sfn: SwizzleAddrFn,
    mu: usize,
    ku: usize,
    a: &[f64],
    dim_atom: u32,
    alloc_failed: u32,
) -> Result<Vec<f64>, u32> {
    let mut offs = Vec::new();
    offs.try_reserve_exact(a.len()).map_err(|_| alloc_failed)?;
    let mut max_off = 0usize;
    for r in 0..mu {
        for col in 0..ku {
            let off = usize::try_from(sfn(r as i64, col as i64)).map_err(|_| dim_atom)?;
            max_off = max_off.max(off);
            offs.push(off);
        }
    }
    let phys_len = max_off.checked_add(1).ok_or(alloc_failed)?;
    let mut phys = try_zero_f64(phys_len).ok_or(alloc_failed)?;
    for (&off, &val) in offs.iter().zip(a.iter()) {
        phys[off] = val;
    }
    Ok(phys)
}
