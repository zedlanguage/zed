//! `d == 1` linear constant-coefficient recursion lowering for
//! recursive-to-DP (`Wave O22A`): `f(n) = sum_{l=1..L} a_l f(n - l) + c`
//! becomes `s(n) = A s(n - 1)` over `s(n) = [f(n), ..., f(n - L + 1), (1)]`, and
//! `f(p) = (A^(p - n0 + 1) s(n0 - 1))_0` is computed by LSB-first binary
//! exponentiation in one `Theta` (`O(L^3 log p)` exact `int` operations).
//! Powers of one matrix commute, so multiplying the running vector by each
//! selected `A^(2^i)` in any order yields `A^e s`; the final squaring is
//! skipped once the exponent is exhausted so no entry exceeds `A^e`.

#![forbid(unsafe_code)]

use zed_zir::{PrimOp, RegionId, RegionKind, ValueId, ZirModule};

use super::RecDpError;
use super::analyze::{MatrixPlan, RecDpPlan};
use super::emit::{CallImpl, Em, clone_body, dummy_value, int_fact, param_map};

/// Lowers a matrix-power plan inside DP region `dp_r`; returns `f(p)`.
pub(crate) fn lower_matrix(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    m: &MatrixPlan,
    (dp_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
) -> Result<ValueId, RecDpError> {
    let lag = m.coeffs.len();
    let affine = m.constant != 0;
    let n = lag + usize::from(affine);
    let nn = n * n;
    let dummy = dummy_value(plan);
    let mut init = Vec::with_capacity(1 + nn + n);
    let base = em.int(dp_r, m.n0.checked_sub(1).ok_or(RecDpError::Malformed)?)?;
    let p0 = *p.first().ok_or(RecDpError::Malformed)?;
    init.push(em.sub(dp_r, p0, base)?);
    for i in 0..n {
        for j in 0..n {
            init.push(em.int(dp_r, matrix_entry(m, i, j))?);
        }
    }
    for l in 1..=lag {
        let off = i64::try_from(l).map_err(|_| RecDpError::Malformed)?;
        let point = m.n0.checked_sub(off).ok_or(RecDpError::Malformed)?;
        let pv = em.int(dp_r, point)?;
        let pm = param_map(plan, fparams, &[pv]);
        init.push(clone_body(
            src,
            em,
            plan,
            dp_r,
            &pm,
            &CallImpl::Dummy(dummy),
        )?);
    }
    if affine {
        init.push(em.int(dp_r, 1)?);
    }
    let facts = vec![int_fact(); 1 + nn + n];
    let (body, ps) = em.region(RegionKind::ThetaBody, &facts)?;
    let e = ps[0];
    let two = em.exact_int(body, 2)?;
    let one = em.exact_int(body, 1)?;
    let zero = em.exact_int(body, 0)?;
    let bit = em.prim(body, PrimOp::Mod, &[e, two], int_fact())?;
    let odd = em.cmp(body, PrimOp::Eq, bit, one)?;
    let v_next = em.select(body, odd, &ps[1..], nn..nn + n, |em, r, fw| {
        mat_vec(em, r, &fw[..nn], &fw[nn..], n)
    })?;
    let e_next = em.prim(body, PrimOp::Div, &[e, two], int_fact())?;
    let more = em.cmp(body, PrimOp::Gt, e_next, zero)?;
    let p_next = em.select(body, more, &ps[1..=nn], 0..nn, |em, r, fw| {
        mat_sq(em, r, fw, n)
    })?;
    let mut res = Vec::with_capacity(2 + nn + n);
    res.extend([more, e_next]);
    res.extend(p_next);
    res.extend(v_next);
    em.b.set_region_results(body, &res)?;
    let outs = em.theta(dp_r, body, &init, &facts)?;
    outs.get(1 + nn).copied().ok_or(RecDpError::Malformed)
}

/// Companion-matrix entry `A[i][j]` (row 0 = coefficients `| c`, shift rows,
/// and an identity row for the affine constant).
fn matrix_entry(m: &MatrixPlan, i: usize, j: usize) -> i64 {
    let lag = m.coeffs.len();
    if i == 0 {
        return if j < lag { m.coeffs[j] } else { m.constant };
    }
    if i < lag {
        return i64::from(j + 1 == i);
    }
    i64::from(j == lag)
}

/// `P v` for row-major `n x n` matrix `P`.
fn mat_vec(
    em: &mut Em<'_>,
    r: RegionId,
    pm: &[ValueId],
    v: &[ValueId],
    n: usize,
) -> Result<Vec<ValueId>, RecDpError> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let row: Vec<(ValueId, ValueId)> = (0..n).map(|j| (pm[i * n + j], v[j])).collect();
        out.push(dot(em, r, &row)?);
    }
    Ok(out)
}

/// `P P` for row-major `n x n` matrix `P`.
fn mat_sq(
    em: &mut Em<'_>,
    r: RegionId,
    pm: &[ValueId],
    n: usize,
) -> Result<Vec<ValueId>, RecDpError> {
    let mut out = Vec::with_capacity(n * n);
    for i in 0..n {
        for k in 0..n {
            let row: Vec<(ValueId, ValueId)> =
                (0..n).map(|j| (pm[i * n + j], pm[j * n + k])).collect();
            out.push(dot(em, r, &row)?);
        }
    }
    Ok(out)
}

/// `sum_j a_j * b_j` (`row` non-empty).
fn dot(em: &mut Em<'_>, r: RegionId, row: &[(ValueId, ValueId)]) -> Result<ValueId, RecDpError> {
    let mut acc: Option<ValueId> = None;
    for &(a, b) in row {
        let t = em.mul(r, a, b)?;
        acc = Some(match acc {
            Some(x) => em.add(r, x, t)?,
            None => t,
        });
    }
    acc.ok_or(RecDpError::Malformed)
}
