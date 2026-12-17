//! General-purpose flat-buffer dense contraction recognizer (`Wave O27`).
//!
//! Matches 2-level `Theta` loops computing flat row-major linear-layer forward,
//! weight-gradient (`dW = dY^T @ X`), input-gradient (`dX = dY @ W`), and
//! bias-gradient (`db = sum_b dY[b, o]`) contractions, handling both dynamic
//! dimension parameters and PE-specialized / strength-reduced modulo counters.

#![forbid(unsafe_code)]

use zed_zir::{PrimOp, ValueId};

use super::ml_match::{MlKernel, strip_add};
use super::ml_view_cg::ZirView;

/// A dimension resolved either from a function parameter or a compile-time constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DimVal {
    Param(usize),
    Const(i64),
}

/// Three-dimensional contraction shape `(rows, in_d, out_d)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DimSpec {
    pub(crate) rows: DimVal,
    pub(crate) in_d: DimVal,
    pub(crate) out_d: DimVal,
}

fn resolve_dim(v: &ZirView<'_>, val: ValueId, params: &[ValueId]) -> Option<DimVal> {
    let r = v.resolve(val);
    v.const_int(r)
        .map(|c| (c > 0).then_some(DimVal::Const(c)))
        .unwrap_or_else(|| params.iter().position(|&p| p == r).map(DimVal::Param))
}

/// Checks whether `bound` equals `d0 * d1` (either as `Mul(a, b)` or folded constant).
fn match_product_bound(
    v: &ZirView<'_>,
    bound: ValueId,
    d0: DimVal,
    d1: DimVal,
    params: &[ValueId],
) -> bool {
    let const_ok = matches!(
        (d0, d1),
        (DimVal::Const(a), DimVal::Const(b)) if v.const_int(bound) == a.checked_mul(b)
    );
    const_ok
        || v.binary(bound, PrimOp::Mul)
            .and_then(|(l, r)| resolve_dim(v, l, params).zip(resolve_dim(v, r, params)))
            .is_some_and(|(la, rb)| (la == d0 && rb == d1) || (la == d1 && rb == d0))
}

/// Extracts `(row_idx, stride_dim, col_idx)` from `row * stride + col` or `(row << k) + col`.
fn affine_parts(
    v: &ZirView<'_>,
    idx: ValueId,
    params: &[ValueId],
) -> Option<(ValueId, DimVal, ValueId)> {
    v.binary(idx, PrimOp::Add).and_then(|(lhs, rhs)| {
        extract_scaled(v, lhs, params)
            .map(|(row, s)| (v.resolve(row), s, v.resolve(rhs)))
            .or_else(|| {
                extract_scaled(v, rhs, params).map(|(row, s)| (v.resolve(row), s, v.resolve(lhs)))
            })
    })
}

fn extract_scaled(v: &ZirView<'_>, val: ValueId, params: &[ValueId]) -> Option<(ValueId, DimVal)> {
    let mul = v.binary(val, PrimOp::Mul).and_then(|(a, b)| {
        resolve_dim(v, b, params)
            .map(|d| (a, d))
            .or_else(|| resolve_dim(v, a, params).map(|d| (b, d)))
    });
    mul.or_else(|| {
        v.binary(val, PrimOp::Shl).and_then(|(a, sh)| {
            v.const_int(sh)
                .and_then(|k| u32::try_from(k).ok())
                .filter(|&k| k < 30)
                .map(|k| (a, DimVal::Const(1i64 << k)))
        })
    })
}

/// Checks if `val` is `idx mod stride` or `idx & (stride - 1)`.
fn is_mod_by(
    v: &ZirView<'_>,
    val: ValueId,
    idx: ValueId,
    stride: DimVal,
    params: &[ValueId],
) -> bool {
    let mod_ok = v
        .binary(val, PrimOp::Mod)
        .is_some_and(|(a, b)| v.resolve(a) == idx && resolve_dim(v, b, params) == Some(stride));
    let mask_ok = matches!(
        stride,
        DimVal::Const(c)
            if c > 0
                && (c & (c - 1)) == 0
                && v.binary(val, PrimOp::BitAnd)
                    .is_some_and(|(a, m)| v.resolve(a) == idx && v.const_int(m) == Some(c - 1))
    );
    mod_ok || mask_ok
}

fn outer_push_loop(v: &ZirView<'_>, res: ValueId) -> Option<(ValueId, ValueId, ValueId)> {
    let (th, body) = v.theta_of(res)?;
    let slots = v.theta_slots(th, body);
    let idx = v.induction_slot(&slots)?.param;
    let bound = v.theta_upper_bound(body, idx)?;
    let elem = slots.iter().find_map(|&s| v.push_builder_elem(s))?;
    Some((idx, bound, elem))
}

fn inner_sum_loop(
    v: &ZirView<'_>,
    acc_val: ValueId,
    require_zero: bool,
    params: &[ValueId],
) -> Option<(ValueId, DimVal, ValueId, ValueId)> {
    let (th, body) = v.theta_of(acc_val)?;
    let slots = v.theta_slots(th, body);
    let k_slot = v.induction_slot(&slots)?;
    let bound_d = v
        .theta_upper_bound(body, k_slot.param)
        .and_then(|b| resolve_dim(v, b, params))?;
    let (init, term) = slots.iter().find_map(|&s| {
        let ok = s.index != k_slot.index && (!require_zero || v.const_f64(s.init) == Some(0.0));
        ok.then(|| strip_add(v, s.next, s.param).map(|t| (s.init, t)))
            .flatten()
    })?;
    Some((k_slot.param, bound_d, init, term))
}

fn mul_array_reads(
    v: &ZirView<'_>,
    term: ValueId,
    lhs_p: ValueId,
    rhs_p: ValueId,
) -> Option<(ValueId, ValueId)> {
    v.binary(term, PrimOp::Mul).and_then(|(ml, mr)| {
        let li = v
            .array_read(ml)
            .filter(|&(a, _)| v.resolve(a) == lhs_p)
            .map(|(_, i)| i);
        let ri = v
            .array_read(mr)
            .filter(|&(a, _)| v.resolve(a) == rhs_p)
            .map(|(_, i)| i);
        li.zip(ri)
    })
}

/// Matches `Y[b*out_d + o] = bias[o] + sum_k X[b*in_d + k] * W[o*in_d + k]`.
pub(crate) fn match_flat_linear_fwd(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 3 && params.len() != 6 {
        return None;
    }
    let (x_p, w_p, b_p) = (params[0], params[1], params[2]);
    let (idx_p, outer_bound, acc_val) = outer_push_loop(v, res)?;
    let (k_p, in_d, s_init, term) = inner_sum_loop(v, acc_val, false, params)?;
    let o_val = v
        .array_read(s_init)
        .filter(|&(a, _)| v.resolve(a) == b_p)
        .map(|(_, o)| o)?;
    let (xi, wi) = mul_array_reads(v, term, x_p, w_p)?;
    let (b_var, x_stride, x_k) = affine_parts(v, xi, params)?;
    let (o_var, w_stride, w_k) = affine_parts(v, wi, params)?;
    let out_d = (x_stride == in_d
        && w_stride == in_d
        && x_k == k_p
        && w_k == k_p
        && v.resolve(o_val) == o_var)
        .then(|| extract_div_divisor(v, b_var, idx_p, params))
        .flatten()?;
    let rows = is_mod_by(v, o_var, idx_p, out_d, params)
        .then(|| infer_other_factor(v, outer_bound, out_d, params))
        .flatten()
        .filter(|&r| match_product_bound(v, outer_bound, r, out_d, params))?;
    Some(MlKernel::FlatLinearFwd {
        dims: DimSpec { rows, in_d, out_d },
        has_bias: true,
    })
}

/// Matches `dW[o*in_d + k] = sum_b dY[b*out_d + o] * X[b*in_d + k]`.
pub(crate) fn match_flat_linear_dw(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 2 && params.len() != 5 {
        return None;
    }
    let (x_p, dy_p) = (params[0], params[1]);
    let (idx_p, outer_bound, acc_val) = outer_push_loop(v, res)?;
    let (b_p, rows, _, term) = inner_sum_loop(v, acc_val, true, params)?;
    let (dyi, xi) = mul_array_reads(v, term, dy_p, x_p)?;
    let (dy_b, out_d, o_var) = affine_parts(v, dyi, params)?;
    let (x_b, in_d, k_var) = affine_parts(v, xi, params)?;
    let ok = dy_b == b_p
        && x_b == b_p
        && extract_div_divisor(v, o_var, idx_p, params) == Some(in_d)
        && is_mod_by(v, k_var, idx_p, in_d, params)
        && match_product_bound(v, outer_bound, out_d, in_d, params);
    ok.then_some(MlKernel::FlatLinearDw {
        dims: DimSpec { rows, in_d, out_d },
    })
}

/// Matches `dX[b*in_d + k] = sum_o dY[b*out_d + o] * W[o*in_d + k]`.
pub(crate) fn match_flat_linear_dx(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 2 && params.len() != 5 {
        return None;
    }
    let (dy_p, w_p) = (params[0], params[1]);
    let (idx_p, outer_bound, acc_val) = outer_push_loop(v, res)?;
    let (o_p, out_d, _, term) = inner_sum_loop(v, acc_val, true, params)?;
    let (dyi, wi) = mul_array_reads(v, term, dy_p, w_p)?;
    let (b_var, dy_stride, dy_o) = affine_parts(v, dyi, params)?;
    let (w_o, in_d, k_var) = affine_parts(v, wi, params)?;
    let ok = dy_stride == out_d
        && dy_o == o_p
        && w_o == o_p
        && extract_div_divisor(v, b_var, idx_p, params) == Some(in_d)
        && is_mod_by(v, k_var, idx_p, in_d, params);
    let rows = ok
        .then(|| infer_other_factor(v, outer_bound, in_d, params))
        .flatten()
        .filter(|&r| match_product_bound(v, outer_bound, r, in_d, params))?;
    Some(MlKernel::FlatLinearDx {
        dims: DimSpec { rows, in_d, out_d },
    })
}

/// Matches `db[o] = sum_b dY[b*out_d + o]`.
pub(crate) fn match_flat_linear_db(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 1 && params.len() != 3 {
        return None;
    }
    let dy_p = params[0];
    let (o_p, outer_bound, acc_val) = outer_push_loop(v, res)?;
    let out_d = resolve_dim(v, outer_bound, params)?;
    let (b_p, rows, _, term) = inner_sum_loop(v, acc_val, true, params)?;
    let dyi = v
        .array_read(term)
        .filter(|&(a, _)| v.resolve(a) == dy_p)
        .map(|(_, i)| i)?;
    let (dy_b, dy_stride, dy_o) = affine_parts(v, dyi, params)?;
    (dy_b == b_p && dy_stride == out_d && dy_o == o_p)
        .then_some(MlKernel::FlatLinearDb { rows, out_d })
}

fn extract_div_divisor(
    v: &ZirView<'_>,
    val: ValueId,
    idx: ValueId,
    params: &[ValueId],
) -> Option<DimVal> {
    let by_div = v
        .binary(val, PrimOp::Div)
        .filter(|&(a, _)| v.resolve(a) == idx)
        .and_then(|(_, b)| resolve_dim(v, b, params));
    by_div.or_else(|| {
        v.binary(val, PrimOp::Shr)
            .filter(|&(a, _)| v.resolve(a) == idx)
            .and_then(|(_, sh)| v.const_int(sh))
            .and_then(|k| u32::try_from(k).ok())
            .filter(|&k| k < 30)
            .map(|k| DimVal::Const(1i64 << k))
    })
}

fn infer_other_factor(
    v: &ZirView<'_>,
    bound: ValueId,
    known: DimVal,
    params: &[ValueId],
) -> Option<DimVal> {
    let by_const = match (v.const_int(bound), known) {
        (Some(total), DimVal::Const(k)) if k > 0 && total > 0 && total % k == 0 => {
            Some(DimVal::Const(total / k))
        }
        _ => None,
    };
    by_const.or_else(|| {
        v.binary(bound, PrimOp::Mul)
            .and_then(|(l, r)| resolve_dim(v, l, params).zip(resolve_dim(v, r, params)))
            .and_then(|(la, rb)| {
                (la == known)
                    .then_some(rb)
                    .or_else(|| (rb == known).then_some(la))
            })
    })
}

#[cfg(test)]
#[path = "ml_match_dense_tests.rs"]
mod ml_match_dense_tests;
