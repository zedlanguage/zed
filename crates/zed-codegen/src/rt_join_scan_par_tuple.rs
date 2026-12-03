//! Parallel Blelloch homogeneous-matrix summary execution for coupled
//! `dim`-element integer tuple recurrences (`2 <= dim <= 4`, `v_i = A_i v_{i-1} + b_i`)
//! over `zed_rt::par_fold::try_par_scan_canonical`.
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::heartbeat::HeartbeatScheduler;
use zed_rt::par_fold::{ScanKind, try_par_scan_canonical};
use zed_rt::{ObjTag, RtContext, Word};

use crate::rt_join_scan_par::ProbeCtx;
use crate::rt_join_seq::invoke_closure_borrowed;
use crate::rt_shims::release_items;

pub(crate) const PAR_SUMMARY_TUPLE_AFFINE: i64 = 6;
const MAX_TUPLE_DIM: usize = 4;
const MAT_CAP: usize = MAX_TUPLE_DIM + 1;

#[derive(Clone, Copy)]
struct AffineMat {
    m: [[i64; MAT_CAP]; MAT_CAP],
}

fn identity_mat(dim: usize) -> AffineMat {
    let mut m = [[0i64; MAT_CAP]; MAT_CAP];
    for (i, row) in m.iter_mut().enumerate().take(dim + 1) {
        row[i] = 1;
    }
    AffineMat { m }
}

fn mul_mat(lhs: AffineMat, rhs: AffineMat, dim: usize) -> Result<AffineMat, ()> {
    let n = dim + 1;
    let mut out = [[0i64; MAT_CAP]; MAT_CAP];
    for (r, out_row) in out.iter_mut().enumerate().take(n) {
        for (c, cell) in out_row.iter_mut().enumerate().take(n) {
            let mut sum = 0i64;
            for k in 0..n {
                let prod = lhs.m[r][k].checked_mul(rhs.m[k][c]).ok_or(())?;
                sum = sum.checked_add(prod).ok_or(())?;
            }
            *cell = sum;
        }
    }
    Ok(AffineMat { m: out })
}

fn apply_mat(
    mat: &AffineMat,
    s0: &[i64; MAX_TUPLE_DIM],
    dim: usize,
) -> Option<[i64; MAX_TUPLE_DIM]> {
    let mut out = [0i64; MAX_TUPLE_DIM];
    for (r, slot) in out.iter_mut().enumerate().take(dim) {
        let mut acc = mat.m[r][dim];
        for (j, &sv) in s0.iter().enumerate().take(dim) {
            acc = acc.checked_add(mat.m[r][j].checked_mul(sv)?)?;
        }
        *slot = acc;
    }
    Some(out)
}

#[expect(unsafe_code, reason = "reading borrowed Tuple fields in RtHeap")]
unsafe fn extract_int_tuple(c: &RtContext, w: Word, dim: usize) -> Option<[i64; MAX_TUPLE_DIM]> {
    // SAFETY: Caller guarantees `w` is a live Word in `c.heap`.
    unsafe {
        let hdr = c.heap.header(w).ok()?;
        if hdr.tag != ObjTag::Tuple || (hdr.len as usize) != dim {
            return None;
        }
        let mut vals = [0i64; MAX_TUPLE_DIM];
        for (j, slot) in vals.iter_mut().enumerate().take(dim) {
            *slot = c.heap.tuple_get(w, j).ok()?.as_int()?;
        }
        Some(vals)
    }
}

#[expect(unsafe_code, reason = "probing pure int-tuple scan closure")]
unsafe fn probe_tuple_step(
    probe: &mut ProbeCtx<'_>,
    state: Word,
    elem: Word,
    dim: usize,
) -> Option<[i64; MAX_TUPLE_DIM]> {
    // SAFETY: Caller guarantees `probe.step_fn`, `state`, and `elem` are live in `probe.c.heap`.
    unsafe {
        let res = invoke_closure_borrowed(probe.c, probe.at, probe.step_fn, &[state, elem]);
        let vals = extract_int_tuple(probe.c, res, dim);
        let _ = probe.c.heap.dec_rc(res);
        vals
    }
}

#[expect(
    unsafe_code,
    reason = "allocating basis tuples for affine recurrence probe"
)]
unsafe fn alloc_basis_tuples(c: &mut RtContext, dim: usize) -> Option<Vec<Word>> {
    let mut basis = Vec::with_capacity(dim + 1);
    let mut words = [Word::int(0); MAX_TUPLE_DIM];
    // SAFETY: All `Word::int` entries are inline scalars; any partial allocation is freed on OOM.
    unsafe {
        let Ok(zero_t) = c.heap.alloc_tuple(&words[..dim]) else {
            return None;
        };
        basis.push(zero_t);
        for j in 0..dim {
            words[j] = Word::int(1);
            match c.heap.alloc_tuple(&words[..dim]) {
                Ok(t) => basis.push(t),
                Err(_) => {
                    release_items(c, &basis);
                    return None;
                }
            }
            words[j] = Word::int(0);
        }
    }
    Some(basis)
}

#[expect(unsafe_code, reason = "probing AddMul affine coefficients")]
pub(crate) unsafe fn blelloch_affine_add_mul(
    probe: &mut ProbeCtx<'_>,
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init: Word,
    kind: ScanKind,
) -> Option<Vec<Word>> {
    let s0 = init.as_int()?;
    let mut ops = Vec::with_capacity(elems.len());
    for &elem in elems {
        // SAFETY: `probe.step_fn` and `elem` are live in `probe.c.heap`.
        let b = unsafe { probe.int_step(0, elem)? };
        // SAFETY: `probe.step_fn` and `elem` are live in `probe.c.heap`.
        let f1 = unsafe { probe.int_step(1, elem)? };
        ops.push((f1.checked_sub(b)?, b));
    }
    let combine = |(a1, b1): (i64, i64), (a2, b2): (i64, i64)| -> Result<(i64, i64), ()> {
        let a = a2.checked_mul(a1).ok_or(())?;
        let b = a2
            .checked_mul(b1)
            .and_then(|t| t.checked_add(b2))
            .ok_or(())?;
        Ok((a, b))
    };
    let (prefixes, _) =
        try_par_scan_canonical(sched, &ops, kind, &|| (1i64, 0i64), &|&p| Ok(p), &combine).ok()?;
    prefixes
        .into_iter()
        .map(|(a, b)| a.checked_mul(s0)?.checked_add(b).map(Word::int))
        .collect()
}

#[expect(
    unsafe_code,
    reason = "probing and executing parallel tuple-matrix scan"
)]
pub(crate) unsafe fn blelloch_tuple_matrix_scan(
    probe: &mut ProbeCtx<'_>,
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init: Word,
    kind: ScanKind,
    dim: usize,
) -> Option<Vec<Word>> {
    if !(2..=MAX_TUPLE_DIM).contains(&dim) {
        return None;
    }
    // SAFETY: Caller guarantees `init`, `elems`, and `probe.step_fn` are live in `probe.c.heap`.
    unsafe {
        let s0 = extract_int_tuple(probe.c, init, dim)?;
        let basis = alloc_basis_tuples(probe.c, dim)?;
        let mut mats = Vec::with_capacity(elems.len());
        for &elem in elems {
            let Some(b) = probe_tuple_step(probe, basis[0], elem, dim) else {
                release_items(probe.c, &basis);
                return None;
            };
            let mut mat = identity_mat(dim);
            for (r, &bv) in b.iter().enumerate().take(dim) {
                mat.m[r][dim] = bv;
            }
            for j in 0..dim {
                let Some(y) = probe_tuple_step(probe, basis[j + 1], elem, dim) else {
                    release_items(probe.c, &basis);
                    return None;
                };
                for r in 0..dim {
                    let Some(diff) = y[r].checked_sub(b[r]) else {
                        release_items(probe.c, &basis);
                        return None;
                    };
                    mat.m[r][j] = diff;
                }
            }
            mats.push(mat);
        }
        release_items(probe.c, &basis);

        let (prefixes, _) = try_par_scan_canonical(
            sched,
            &mats,
            kind,
            &|| identity_mat(dim),
            &|&m| Ok(m),
            &|left, right| mul_mat(right, left, dim),
        )
        .ok()?;

        let mut out = Vec::with_capacity(prefixes.len());
        for p in &prefixes {
            let Some(vals) = apply_mat(p, &s0, dim) else {
                release_items(probe.c, &out);
                return None;
            };
            let mut ws = [Word::int(0); MAX_TUPLE_DIM];
            for (j, &v) in vals.iter().enumerate().take(dim) {
                ws[j] = Word::int(v);
            }
            match probe.c.heap.alloc_tuple(&ws[..dim]) {
                Ok(t) => out.push(t),
                Err(_) => {
                    release_items(probe.c, &out);
                    return None;
                }
            }
        }
        Some(out)
    }
}
