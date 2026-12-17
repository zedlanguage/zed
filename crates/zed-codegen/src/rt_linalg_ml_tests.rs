//! Unit coverage tests for `rt_linalg_ml` and `rt_linalg_ml_ext` exercising
//! every validation guard, error path, and stack/heap scratch branch.

use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, Word};

use super::dispatch_ml_op;
use crate::abi_map::AtomTable;
use crate::rt_linalg::op_tag;
use crate::rt_linalg_buf::DynLinalgFn;

extern "C" fn dummy_k(_a: *const f64, _b: *const f64, _c: *mut f64, _d: *const i64) -> i64 {
    0
}

extern "C" fn zero_k(_a: *const f64, _b: *const f64, c: *mut f64, _d: *const i64) -> i64 {
    #[expect(unsafe_code, reason = "test kernel writing output sentinel")]
    // SAFETY: Caller passes a valid output pointer or null.
    unsafe {
        if !c.is_null() {
            *c = 0.0;
        }
    }
    0
}

extern "C" fn adamw_k(_i: *const f64, outs: *const f64, _u: *mut f64, p: *const i64) -> i64 {
    #[expect(unsafe_code, reason = "test kernel writing zeroed AdamW outputs")]
    // SAFETY: Caller passes valid AdamW output pointer array and length.
    unsafe {
        let n = (*p).clamp(0, 1024) as usize;
        for &ptr in std::slice::from_raw_parts(outs.cast::<usize>(), 3) {
            let fp = ptr as *mut f64;
            for j in 0..n {
                *fp.add(j) = 1.0;
            }
        }
    }
    0
}

struct Harness {
    c: RtContext,
    at: AtomTable,
}

impl Harness {
    fn new() -> Self {
        Self {
            c: RtContext::new(DEFAULT_STACK_LIMIT),
            at: AtomTable::default(),
        }
    }

    fn call(&mut self, kfn: DynLinalgFn, op: u32, args: &[Word], meta: &[i64]) -> Word {
        let raw: Vec<(u64, u64)> = args.iter().map(|w| (w.tag(), w.payload())).collect();
        #[expect(unsafe_code, reason = "unit testing rt_linalg_ml::dispatch_ml_op")]
        // SAFETY: Test passes live RtHeap Words and valid slices.
        unsafe {
            dispatch_ml_op(
                &mut self.c,
                &self.at,
                kfn,
                op,
                (raw.len() as u64, raw.as_ptr() as u64),
                (meta.len() as u64, meta.as_ptr() as u64),
            )
        }
    }

    fn tm(&mut self, op: u32, args: &[Word], meta: &[i64]) {
        assert_eq!(
            self.call(dummy_k, op, args, meta),
            Word::atom(self.at.type_mismatch)
        );
    }

    fn ok(&mut self, kfn: DynLinalgFn, op: u32, args: &[Word], meta: &[i64]) {
        assert_ne!(
            self.call(kfn, op, args, meta),
            Word::atom(self.at.type_mismatch)
        );
    }

    fn f64v(&mut self, xs: &[f64]) -> Word {
        self.c
            .heap
            .alloc_flat_f64(xs, xs.len())
            .unwrap_or(Word::unit())
    }

    fn i64v(&mut self, xs: &[i64]) -> Word {
        self.c
            .heap
            .alloc_flat_i64(xs, xs.len())
            .unwrap_or(Word::unit())
    }

    fn rec(&mut self, fields: &[(u32, Word)]) -> Word {
        #[expect(unsafe_code, reason = "unit testing record marshaling")]
        // SAFETY: All field Words are live in self.c.heap.
        unsafe {
            self.c.heap.alloc_record(fields).unwrap_or(Word::unit())
        }
    }

    fn pvec(&mut self, items: &[Word]) -> Word {
        #[expect(unsafe_code, reason = "unit testing pvec marshaling")]
        // SAFETY: All item Words are live in self.c.heap.
        unsafe {
            self.c.heap.alloc_pvec(items).unwrap_or(Word::unit())
        }
    }
}

#[test]
fn rt_linalg_ml_covers_all_guards_and_heap_paths() {
    let mut h = Harness::new();
    let f2 = h.f64v(&[1.0, 2.0]);
    let i4 = h.i64v(&[1, 2, 3, 4]);
    let big_f = h.f64v(&vec![0.5; 2100]);
    let big_i = h.i64v(&vec![1; 4200]);
    let bad = Word::int(1);
    let qm = [0, 1, 2, 3, 4, 5, 4, 15, 4, 8];

    // Unknown op + Q4_Q8_GEMV guards & heap path.
    h.tm(99, &[], &[]);
    h.tm(op_tag::ML_Q4_Q8_GEMV, &[], &[]);
    h.tm(op_tag::ML_Q4_Q8_GEMV, &[bad], &[0; 10]);
    h.tm(op_tag::ML_Q4_Q8_GEMV, &[bad, bad], &qm);
    let x_rec = h.rec(&[(4, f2), (5, i4)]);
    let w_bad_blk = h.rec(&[(0, Word::int(2)), (1, Word::int(4)), (2, f2), (3, i4)]);
    h.tm(
        op_tag::ML_Q4_Q8_GEMV,
        &[w_bad_blk, x_rec],
        &[0, 1, 2, 3, 4, 5, 3, 15, 4, 8],
    );
    let w_neg = h.rec(&[(0, Word::int(-1)), (1, Word::int(4)), (2, f2), (3, i4)]);
    h.tm(op_tag::ML_Q4_Q8_GEMV, &[w_neg, x_rec], &qm);
    let w_bad_sc = h.rec(&[(0, Word::int(1)), (1, Word::int(4)), (2, bad), (3, i4)]);
    h.tm(op_tag::ML_Q4_Q8_GEMV, &[w_bad_sc, x_rec], &qm);
    let w_short = h.rec(&[(0, Word::int(4)), (1, Word::int(4)), (2, f2), (3, i4)]);
    h.tm(op_tag::ML_Q4_Q8_GEMV, &[w_short, x_rec], &qm);
    let w_big = h.rec(&[
        (0, Word::int(2100)),
        (1, Word::int(4)),
        (2, big_f),
        (3, big_i),
    ]);
    h.ok(zero_k, op_tag::ML_Q4_Q8_GEMV, &[w_big, x_rec], &qm);

    // RMS_NORM guards + stack + heap paths.
    h.tm(op_tag::ML_RMS_NORM, &[], &[]);
    h.tm(op_tag::ML_RMS_NORM, &[bad, f2], &[]);
    h.tm(op_tag::ML_RMS_NORM, &[f2, big_f], &[]);
    h.ok(zero_k, op_tag::ML_RMS_NORM, &[f2, f2], &[0]);
    h.ok(zero_k, op_tag::ML_RMS_NORM, &[big_f, big_f], &[0]);

    // Linear FWD/DW/DX/DB guards + stack + heap + param-dim paths.
    for op in [
        op_tag::ML_LINEAR_FWD,
        op_tag::ML_LINEAR_DW,
        op_tag::ML_LINEAR_DX,
        op_tag::ML_LINEAR_DB,
    ] {
        h.tm(op, &[], &[]);
        h.tm(op, &[], &[1, 1, 1]);
        h.tm(op, &[bad, f2, f2], &[1, 1, 1]);
        h.tm(op, &[f2, f2, f2], &[10, 10, 10]);
        h.tm(op, &[f2, f2, f2], &[-9, 1, 1]);
        h.tm(op, &[f2, f2, f2, Word::int(-1)], &[-4, 1, 1]);
    }
    h.ok(zero_k, op_tag::ML_LINEAR_FWD, &[f2, f2, f2], &[1, 1, 1]);
    h.ok(
        zero_k,
        op_tag::ML_LINEAR_FWD,
        &[big_f, big_f, big_f],
        &[2100, 1, 1],
    );
    h.ok(zero_k, op_tag::ML_LINEAR_DW, &[f2, f2], &[1, 1, 1]);
    h.ok(zero_k, op_tag::ML_LINEAR_DW, &[big_f, big_f], &[1, 2100, 1]);
    h.ok(zero_k, op_tag::ML_LINEAR_DX, &[f2, f2], &[1, 1, 1]);
    h.ok(zero_k, op_tag::ML_LINEAR_DX, &[big_f, big_f], &[2100, 1, 1]);
    h.ok(zero_k, op_tag::ML_LINEAR_DB, &[f2], &[1, 1]);
    h.ok(zero_k, op_tag::ML_LINEAR_DB, &[big_f], &[1, 2100]);

    // ADAMW guards + stack + heap paths.
    let am = [0, 1, 2, 0, 0, 0, 0, 0];
    let po_ok = h.rec(&[(0, f2), (1, f2), (2, f2)]);
    let po_bad = h.rec(&[(0, bad), (1, f2), (2, f2)]);
    let po_len = h.rec(&[(0, big_f), (1, f2), (2, big_f)]);
    let po_big = h.rec(&[(0, big_f), (1, big_f), (2, big_f)]);
    h.tm(op_tag::ML_ADAMW, &[], &[]);
    h.tm(op_tag::ML_ADAMW, &[bad, f2, Word::int(1)], &am);
    h.tm(op_tag::ML_ADAMW, &[po_ok, f2, Word::f64(1.0)], &am);
    h.tm(op_tag::ML_ADAMW, &[po_bad, f2, Word::int(1)], &am);
    h.tm(op_tag::ML_ADAMW, &[po_len, f2, Word::int(1)], &am);
    h.ok(adamw_k, op_tag::ML_ADAMW, &[po_ok, f2, Word::int(3)], &am);
    h.ok(
        adamw_k,
        op_tag::ML_ADAMW,
        &[po_big, big_f, Word::int(2)],
        &am,
    );

    // ELEM_MAP guards + extra args + stack + heap paths.
    h.tm(op_tag::ML_ELEM_MAP, &[], &[]);
    h.tm(op_tag::ML_ELEM_MAP, &[bad], &[]);
    h.ok(
        zero_k,
        op_tag::ML_ELEM_MAP,
        &[f2, Word::f64(1.0), Word::f64(2.0)],
        &[],
    );
    h.ok(zero_k, op_tag::ML_ELEM_MAP, &[big_f], &[]);

    // MHA_ATTN guards + stack + heap paths.
    let kv_ok = h.rec(&[(0, f2), (1, f2)]);
    let kv_bad = h.rec(&[(0, bad), (1, f2)]);
    let kv_big = h.rec(&[(0, big_f), (1, big_f)]);
    h.tm(op_tag::ML_MHA_ATTN, &[], &[]);
    h.tm(
        op_tag::ML_MHA_ATTN,
        &[bad, kv_ok, Word::int(1)],
        &[0, 1, 2, 2, 4],
    );
    h.tm(
        op_tag::ML_MHA_ATTN,
        &[f2, kv_ok, Word::int(-1)],
        &[0, 1, 1, 1, 1],
    );
    h.tm(
        op_tag::ML_MHA_ATTN,
        &[f2, bad, Word::int(1)],
        &[0, 1, 1, 1, 1],
    );
    h.tm(
        op_tag::ML_MHA_ATTN,
        &[f2, kv_bad, Word::int(1)],
        &[0, 1, 2, 2, 4],
    );
    h.tm(
        op_tag::ML_MHA_ATTN,
        &[f2, kv_ok, Word::int(1)],
        &[0, 1, 2, 2, 4],
    );
    h.ok(
        zero_k,
        op_tag::ML_MHA_ATTN,
        &[f2, kv_ok, Word::int(1)],
        &[0, 1, 1, 1, 1],
    );
    h.ok(
        zero_k,
        op_tag::ML_MHA_ATTN,
        &[big_f, kv_big, Word::int(1)],
        &[0, 1, 1, 2100, 2100],
    );
    h.ok(
        zero_k,
        op_tag::ML_MHA_ATTN,
        &[f2, kv_big, Word::int(2100)],
        &[0, 1, 1, 1, 1],
    );

    // PVec boxed-element fallbacks for borrow_f64 & borrow_i64.
    let pv_f = h.pvec(&[Word::f64(1.0), Word::f64(2.0)]);
    let pv_bad_f = h.pvec(&[Word::int(1)]);
    h.ok(zero_k, op_tag::ML_ELEM_MAP, &[pv_f], &[]);
    h.tm(op_tag::ML_ELEM_MAP, &[pv_bad_f], &[]);
    let pv_i = h.pvec(&[Word::int(1), Word::int(2), Word::int(3), Word::int(4)]);
    let pv_bad_i = h.pvec(&[Word::f64(1.0)]);
    let q4_pvi = h.rec(&[(0, Word::int(1)), (1, Word::int(2)), (2, f2), (3, pv_i)]);
    let q8_pvi = h.rec(&[(0, f2), (1, pv_i)]);
    let q8_bad_i = h.rec(&[(0, f2), (1, pv_bad_i)]);
    h.ok(
        zero_k,
        op_tag::ML_Q4_Q8_GEMV,
        &[q4_pvi, q8_pvi],
        &[0, 1, 2, 3, 0, 1, 2, 15, 4, 8],
    );
    h.tm(
        op_tag::ML_Q4_Q8_GEMV,
        &[q4_pvi, q8_bad_i],
        &[0, 1, 2, 3, 0, 1, 2, 15, 4, 8],
    );
}

#[expect(
    unsafe_code,
    reason = "dummy C-ABI DynLinalgFn returning 0 for rt_linalg bridge tests"
)]
extern "C" fn c4_dummy_linalg_ok(
    _a: *const f64,
    _b: *const f64,
    out: *mut f64,
    _d0: usize,
    _d1: usize,
    _d2: usize,
) -> i64 {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        if !out.is_null() {
            *out = 1.0;
        }
    }
    0
}

extern "C" fn c4_dummy_linalg_sing(
    _a: *const f64,
    _b: *const f64,
    _out: *mut f64,
    _d0: usize,
    _d1: usize,
    _d2: usize,
) -> i64 {
    1
}

#[expect(
    unsafe_code,
    reason = "dummy StaticLinalgFn for rt_linalg static gemm test"
)]
extern "C" fn c4_dummy_static_gemm(_a: *const f64, _b: *const f64, out: *mut f64) -> i64 {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        if !out.is_null() {
            *out = 2.0;
        }
    }
    0
}

extern "C" fn c4_dummy_swizzle(row: i64, col: i64) -> i64 {
    row * 2 + col
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing all rt_linalg and rt_linalg_buf branches"
)]
fn c4_rt_linalg_all_dyn_ops_and_buf_helpers() {
    use crate::rt_linalg::{op_tag, zed_jit_linalg_dyn_f64, zed_jit_linalg_tiled_gemm_f64};
    use zed_rt::{RtContext, Word};

    let mut ctx = RtContext::new(64);
    let at = crate::AtomTable::default();
    let c = &raw mut ctx;
    let a = &raw const at;
    let k_ok = c4_dummy_linalg_ok as *const () as usize;
    let k_sing = c4_dummy_linalg_sing as *const () as usize;
    let k_static = c4_dummy_static_gemm as *const () as usize;
    let k_swiz = c4_dummy_swizzle as *const () as usize;
    let dim_atom = at.type_mismatch;
    let sing_atom = at.not_found;

    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let r2 = (*c)
            .heap
            .alloc_flat_f64(&[1.0, 2.0], 2)
            .unwrap_or(Word::unit());
        let r3 = (*c)
            .heap
            .alloc_flat_f64(&[1.0, 2.0, 3.0], 3)
            .unwrap_or(Word::unit());
        let r7 = (*c)
            .heap
            .alloc_flat_f64(&[1.0; 7], 7)
            .unwrap_or(Word::unit());
        let r_nan = (*c)
            .heap
            .alloc_flat_f64(&[1.0, f64::NAN], 2)
            .unwrap_or(Word::unit());
        let pv_ok = (*c)
            .heap
            .alloc_pvec(&[Word::f64(1.0), Word::f64(2.0)])
            .unwrap_or(Word::unit());
        let pv_bad = (*c)
            .heap
            .alloc_pvec(&[Word::f64(1.0), Word::bool(true)])
            .unwrap_or(Word::unit());
        let mat0 = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        let mat2x2 = (*c).heap.alloc_pvec(&[r2, r2]).unwrap_or(Word::unit());
        let mat2x3 = (*c).heap.alloc_pvec(&[r3, r3]).unwrap_or(Word::unit());
        let mat_ragged = (*c).heap.alloc_pvec(&[r2, r3]).unwrap_or(Word::unit());
        let mat_bad_row = (*c)
            .heap
            .alloc_pvec(&[pv_bad, pv_bad])
            .unwrap_or(Word::unit());
        let mat_pv = (*c)
            .heap
            .alloc_pvec(&[pv_ok, pv_ok])
            .unwrap_or(Word::unit());
        let batch_ok = (*c)
            .heap
            .alloc_pvec(&[mat2x2, mat2x2])
            .unwrap_or(Word::unit());
        let batch_bad = (*c)
            .heap
            .alloc_pvec(&[mat2x2, mat2x3])
            .unwrap_or(Word::unit());
        let batch_empty = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        let rec_diag2 = (*c).heap.alloc_record(&[(0, r2)]).unwrap_or(Word::unit());
        let rec_mat2 = (*c)
            .heap
            .alloc_record(&[(0, mat2x2)])
            .unwrap_or(Word::unit());
        let rec_mat2x3 = (*c)
            .heap
            .alloc_record(&[(0, mat2x3)])
            .unwrap_or(Word::unit());
        let rec_diag_bad = (*c)
            .heap
            .alloc_record(&[(0, pv_bad)])
            .unwrap_or(Word::unit());
        let rec_mat_bad = (*c)
            .heap
            .alloc_record(&[(0, mat_ragged)])
            .unwrap_or(Word::unit());

        let call = |c: *mut RtContext, kf: usize, op: u32, wa: Word, wb: Word| {
            zed_jit_linalg_dyn_f64(
                c,
                a,
                kf,
                op,
                dim_atom,
                sing_atom,
                wa.tag(),
                wa.payload_bits(),
                wb.tag(),
                wb.payload_bits(),
            )
        };

        for &(kf, op, wa, wb) in &[
            // Happy paths + dim mismatches across every dynamic linalg op
            (k_ok, op_tag::DYN_GEMM, mat2x2, mat2x2),
            (k_ok, op_tag::DYN_GEMM, mat2x3, mat2x2),
            (k_ok, op_tag::DYN_GEMM, mat0, mat0),
            (k_ok, op_tag::DYN_GEMM, mat_bad_row, mat2x2),
            (k_ok, op_tag::DYN_GEMM, mat_pv, mat_pv),
            (k_ok, op_tag::DYN_BATCHED_GEMM, batch_ok, batch_ok),
            (k_ok, op_tag::DYN_BATCHED_GEMM, batch_bad, batch_ok),
            (k_ok, op_tag::DYN_BATCHED_GEMM, batch_empty, batch_empty),
            (k_ok, op_tag::DYN_GEMV, mat2x2, r2),
            (k_ok, op_tag::DYN_GEMV, mat2x3, r2),
            (k_ok, op_tag::DYN_GEMV, mat_ragged, r2),
            (k_ok, op_tag::DYN_DOT, r2, r2),
            (k_ok, op_tag::DYN_DOT, r2, r3),
            (k_ok, op_tag::DYN_DOT, pv_bad, r2),
            (k_ok, op_tag::DYN_OUTER, r2, r2),
            (k_ok, op_tag::DYN_OUTER, pv_bad, r2),
            (k_ok, op_tag::DYN_OUTER, r_nan, r2),
            (k_ok, op_tag::DYN_STRUCT_MATMUL_DIAG, rec_diag2, mat2x2),
            (k_ok, op_tag::DYN_STRUCT_MATMUL_DIAG, rec_diag_bad, mat2x2),
            (k_ok, op_tag::DYN_STRUCT_MATMUL_DIAG, rec_diag2, mat2x3),
            (k_ok, op_tag::DYN_STRUCT_MATMUL_MAT, rec_mat2, mat2x2),
            (k_ok, op_tag::DYN_STRUCT_MATMUL_MAT, rec_mat_bad, mat2x2),
            (k_ok, op_tag::DYN_STRUCT_MATMUL_MAT, rec_mat2x3, mat2x2),
            (k_ok, op_tag::DYN_STRUCT_MATVEC_DIAG, rec_diag2, r2),
            (k_ok, op_tag::DYN_STRUCT_MATVEC_DIAG, rec_diag_bad, r2),
            (k_ok, op_tag::DYN_STRUCT_MATVEC_DIAG, rec_diag2, r3),
            (k_ok, op_tag::DYN_STRUCT_MATVEC_MAT, rec_mat2, r2),
            (k_ok, op_tag::DYN_STRUCT_MATVEC_MAT, rec_mat_bad, r2),
            (k_ok, op_tag::DYN_STRUCT_MATVEC_MAT, rec_mat2x3, r2),
            (k_ok, op_tag::CROSS3, r3, r3),
            (k_ok, op_tag::CROSS3, r2, r3),
            (k_ok, op_tag::CROSS7, r7, r7),
            (k_ok, op_tag::CROSS7, r3, r2),
            (k_ok, op_tag::DYN_SOLVE, mat2x2, r2),
            (k_sing, op_tag::DYN_SOLVE, mat2x2, r2),
            (k_ok, op_tag::DYN_SOLVE, mat2x2, r3),
            (k_ok, op_tag::DYN_SOLVE, mat2x3, r2),
            (k_ok, op_tag::DYN_SOLVE, mat0, r2),
            (k_ok, op_tag::DYN_INV, mat2x2, Word::unit()),
            (k_sing, op_tag::DYN_INV, mat2x2, Word::unit()),
            (k_ok, op_tag::DYN_INV, mat2x3, Word::unit()),
            (k_ok, op_tag::DYN_INV, mat0, Word::unit()),
            (k_ok, 19, mat2x2, mat2x2),
        ] {
            let r = call(c, kf, op, wa, wb);
            let _ = (*c).heap.dec_rc(r);
        }

        // Static tiled GEMM: without swizzle, with swizzle, and with failure atom
        for &(swiz, wa, wb) in &[
            (0usize, mat2x2, mat2x2),
            (k_swiz, mat2x2, mat2x2),
            (0usize, Word::atom(at.not_found), mat2x2),
        ] {
            let r = zed_jit_linalg_tiled_gemm_f64(
                c,
                a,
                k_static,
                swiz,
                2,
                2,
                2,
                dim_atom,
                wa.tag(),
                wa.payload_bits(),
                wb.tag(),
                wb.payload_bits(),
            );
            let _ = (*c).heap.dec_rc(r);
        }

        for w in [
            rec_mat_bad,
            rec_diag_bad,
            rec_mat2x3,
            rec_mat2,
            rec_diag2,
            batch_empty,
            batch_bad,
            batch_ok,
            mat_pv,
            mat_bad_row,
            mat_ragged,
            mat2x3,
            mat2x2,
            mat0,
            pv_bad,
            pv_ok,
            r_nan,
            r7,
            r3,
            r2,
        ] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!((*c).heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing remaining rt_linalg and rt_linalg_buf lines"
)]
fn c4_rt_linalg_singular_nan_and_atom_prop_edges() {
    use crate::rt_linalg::{op_tag, zed_jit_linalg_dyn_f64};
    use zed_rt::{RtContext, Word};

    let mut ctx = RtContext::new(64);
    let at = crate::AtomTable::default();
    let c = &raw mut ctx;
    let a = &raw const at;
    let k_ok = c4_dummy_linalg_ok as *const () as usize;
    let dim_atom = at.type_mismatch;
    let sing_atom = at.not_found;

    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let r2 = (*c)
            .heap
            .alloc_flat_f64(&[1.0, 2.0], 2)
            .unwrap_or(Word::unit());
        let r_zero = (*c)
            .heap
            .alloc_flat_f64(&[0.0, 0.0], 2)
            .unwrap_or(Word::unit());
        let r_piv0 = (*c)
            .heap
            .alloc_flat_f64(&[0.0, 1.0], 2)
            .unwrap_or(Word::unit());
        let mat_nonsing = (*c).heap.alloc_pvec(&[r_piv0, r2]).unwrap_or(Word::unit());
        let r_nan = (*c)
            .heap
            .alloc_flat_f64(&[f64::NAN, 1.0], 2)
            .unwrap_or(Word::unit());
        let mat_sing = (*c)
            .heap
            .alloc_pvec(&[r_zero, r_zero])
            .unwrap_or(Word::unit());
        let mat_nan = (*c).heap.alloc_pvec(&[r_nan, r2]).unwrap_or(Word::unit());
        let mat2x2 = (*c).heap.alloc_pvec(&[r2, r2]).unwrap_or(Word::unit());
        let empty_rec = (*c).heap.alloc_record(&[]).unwrap_or(Word::unit());
        let bad_atom = Word::atom(at.not_found);

        let call = |c: *mut RtContext, op: u32, wa: Word, wb: Word| {
            zed_jit_linalg_dyn_f64(
                c,
                a,
                k_ok,
                op,
                dim_atom,
                sing_atom,
                wa.tag(),
                wa.payload_bits(),
                wb.tag(),
                wb.payload_bits(),
            )
        };

        for &(op, wa, wb) in &[
            // Propagate borrowed failure atom in zed_jit_linalg_dyn_f64 (line 90)
            (op_tag::DYN_GEMM, bad_atom, mat2x2),
            // Non-matrix / non-record / empty-record / direct-pvec in struct ops
            (op_tag::DYN_BATCHED_GEMM, Word::int(0), mat2x2),
            (op_tag::DYN_STRUCT_MATMUL_DIAG, r2, mat2x2),
            (op_tag::DYN_STRUCT_MATMUL_DIAG, empty_rec, mat2x2),
            (op_tag::DYN_STRUCT_MATMUL_DIAG, Word::int(0), mat2x2),
            (op_tag::DYN_STRUCT_MATMUL_MAT, mat2x2, mat2x2),
            (op_tag::DYN_STRUCT_MATMUL_MAT, empty_rec, mat2x2),
            (op_tag::DYN_STRUCT_MATVEC_DIAG, r2, r2),
            (op_tag::DYN_STRUCT_MATVEC_DIAG, empty_rec, r2),
            (op_tag::DYN_STRUCT_MATVEC_MAT, mat2x2, r2),
            (op_tag::DYN_STRUCT_MATVEC_MAT, empty_rec, r2),
            (op_tag::CROSS3, Word::int(0), r2),
            (op_tag::CROSS7, Word::int(0), r2),
            // Singular & NaN matrices in DYN_SOLVE and DYN_INV (hits rt_linalg_buf lines 244, 264, 271, 364)
            (op_tag::DYN_SOLVE, mat_sing, r2),
            (op_tag::DYN_SOLVE, mat_nan, r2),
            (op_tag::DYN_SOLVE, Word::int(0), r2),
            (op_tag::DYN_INV, mat_nonsing, Word::unit()),
            (op_tag::DYN_INV, mat_sing, Word::unit()),
            (op_tag::DYN_INV, mat_nan, Word::unit()),
            (op_tag::DYN_INV, Word::int(0), Word::unit()),
        ] {
            let r = call(c, op, wa, wb);
            let _ = (*c).heap.dec_rc(r);
        }

        // OOM sweep on DYN_SOLVE and DYN_INV to cover alloc_failed returns in rt_linalg_buf
        for limit in [16u64, 32, 64, 128, 256] {
            let mut oom = RtContext::with_limits(64, limit);
            let oc = &raw mut oom;
            if let Ok(or2) = (*oc).heap.alloc_flat_f64(&[1.0, 2.0], 2) {
                if let Ok(omat) = (*oc).heap.alloc_pvec(&[or2, or2]) {
                    let r1 = call(oc, op_tag::DYN_SOLVE, omat, or2);
                    let r2_res = call(oc, op_tag::DYN_INV, omat, Word::unit());
                    let _ = (*oc).heap.dec_rc(r1);
                    let _ = (*oc).heap.dec_rc(r2_res);
                    let _ = (*oc).heap.dec_rc(omat);
                }
                let _ = (*oc).heap.dec_rc(or2);
            }
            assert_eq!((*oc).heap.live_objects(), 0);
        }

        for w in [
            empty_rec,
            mat_nonsing,
            r_piv0,
            mat2x2,
            mat_nan,
            mat_sing,
            r_nan,
            r_zero,
            r2,
        ] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!((*c).heap.live_objects(), 0);
    }
}
