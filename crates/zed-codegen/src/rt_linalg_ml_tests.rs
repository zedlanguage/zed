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
