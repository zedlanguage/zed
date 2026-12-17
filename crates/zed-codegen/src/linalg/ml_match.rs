//! General-purpose ZIR structural pattern matcher for ML compiler-pushdown
//! kernels (`Wave O27`).
//!
//! Recognizes quantized contractions (`Q4_0 x Q8_0`), two-pass `RMSNorm`,
//! fused `AdamW` updates, flat dense contractions, pure elementwise `[f64]`
//! maps, and scalar IEEE-754 `trunc`/`pow2` loops purely from ZIR structure.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::{FuncId, PrimOp, ValueId, ZirModule};

use super::ml_match_attn::{
    match_adamw_weight, match_ema_linear, match_ema_sq, match_exp_f64, match_mha_attn,
};
use super::ml_match_dense::{
    DimSpec, DimVal, match_flat_linear_db, match_flat_linear_dw, match_flat_linear_dx,
    match_flat_linear_fwd,
};
use super::ml_match_scalar::{match_elem_f64_map, match_pow2_f64, match_trunc_f64};
use super::ml_view_cg::ZirView;

/// Record field symbols extracted structurally from `RecordGet` nodes for a
/// packed `Q4_0` matrix parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Q4Fields {
    pub(crate) rows: SymId,
    pub(crate) cols: SymId,
    pub(crate) scales: SymId,
    pub(crate) qs: SymId,
}

/// Record field symbols extracted structurally from `RecordGet` nodes for a
/// quantized `Q8_0` activation parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Q8Fields {
    pub(crate) scales: SymId,
    pub(crate) qs: SymId,
}

/// Pure scalar `f64` expression tree over element `x = row[j]` for
/// general elementwise `[f64] -> [f64]` map lowering.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ScalarF64Expr {
    Input,
    Const(f64),
    Neg(Box<Self>),
    Add(Box<Self>, Box<Self>),
    Sub(Box<Self>, Box<Self>),
    Mul(Box<Self>, Box<Self>),
    Div(Box<Self>, Box<Self>),
}

/// Recognized general-purpose ML kernel ready for native Cranelift lowering.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum MlKernel {
    /// 3-level integer-domain block-quantized `Q4_0 x Q8_0` GEMV.
    Q4Q8Gemv {
        w_fields: Q4Fields,
        x_fields: Q8Fields,
        block_size: i64,
        nibble_mask: i64,
        nibble_shift: i64,
        zero_point: i64,
    },
    /// Flat biased dense forward linear layer `Y = X @ W^T + bias`.
    FlatLinearFwd { dims: DimSpec, has_bias: bool },
    /// Flat transposed dense GEMM `dW = dY^T @ X`.
    FlatLinearDw { dims: DimSpec },
    /// Flat right-multiply dense GEMM `dX = dY @ W`.
    FlatLinearDx { dims: DimSpec },
    /// Flat column reduction `db[o] = sum_b dY[b, o]`.
    FlatLinearDb { rows: DimVal, out_d: DimVal },
    /// Two-pass RMSNorm `out[i] = x[i] / sqrt(mean(x^2) + eps) * w[i]`.
    RmsNorm { eps: f64 },
    /// Fused 3-output AdamW update over `(ParamOpt{w, m, v}, grad, step)`.
    AdamW {
        w_field: SymId,
        m_field: SymId,
        v_field: SymId,
        lr: f64,
        beta1: f64,
        beta2: f64,
        eps: f64,
        wd: f64,
    },
    /// Pure elementwise `[f64] -> [f64]` map.
    ElemF64Map { expr: ScalarF64Expr },
    /// IEEE-754 binary-search `f64 -> int` truncation toward zero.
    TruncF64ToInt,
    /// Binary-exponentiation `int -> f64` power of two (`2^exp`).
    Pow2IntToF64,
    /// Range-reduced degree-10 Horner `exp(x)`.
    ExpF64,
    /// Multi-head scaled dot-product causal attention step.
    MultiHeadAttnStep {
        k_field: SymId,
        v_field: SymId,
        n_heads: i64,
        head_dim: i64,
        d_model: i64,
    },
}

/// Attempts to recognize a general-purpose ML kernel from `fid`'s ZIR body.
/// Fails closed (`None`) for `@cryptosafe`, effectful, or non-matching functions.
pub(crate) fn recognize_ml_kernel(zir: &ZirModule, fid: FuncId) -> Option<MlKernel> {
    let fdef = (!zir.cryptosafe_funcs.contains(&fid))
        .then(|| zir.funcs.get(fid))
        .flatten()?;
    let reg = zir
        .regions
        .get(fdef.body)
        .filter(|r| r.results.len() == 1)?;
    let v = ZirView::for_region(zir, fdef.body);
    if v.has_effects_or_indirect(fdef.body) {
        return None;
    }
    let (params, res) = (&reg.params, reg.results[0]);
    match_q4_q8_gemv(&v, params, res)
        .or_else(|| match_flat_linear_fwd(&v, params, res))
        .or_else(|| match_flat_linear_dw(&v, params, res))
        .or_else(|| match_flat_linear_dx(&v, params, res))
        .or_else(|| match_flat_linear_db(&v, params, res))
        .or_else(|| match_rms_norm(&v, params, res))
        .or_else(|| match_adamw(&v, params, res))
        .or_else(|| match_elem_f64_map(&v, params, res))
        .or_else(|| match_trunc_f64(&v, params, res))
        .or_else(|| match_pow2_f64(&v, params, res))
        .or_else(|| match_exp_f64(&v, params, res))
        .or_else(|| match_mha_attn(&v, params, res))
}

/// Checks `a * b` in either operand order.
pub(crate) fn match_mul_comm(
    v: &ZirView<'_>,
    val: ValueId,
    p: impl Fn(ValueId) -> bool,
) -> Option<(ValueId, ValueId)> {
    v.binary(val, PrimOp::Mul)
        .and_then(|(a, b)| p(a).then_some((a, b)).or_else(|| p(b).then_some((b, a))))
}

/// Strips `a + b` where one side equals `target`, returning the other side.
pub(crate) fn strip_add(v: &ZirView<'_>, val: ValueId, target: ValueId) -> Option<ValueId> {
    v.binary(val, PrimOp::Add).and_then(|(a, b)| {
        (v.resolve(a) == target)
            .then_some(b)
            .or_else(|| (v.resolve(b) == target).then_some(a))
    })
}

fn theta_ind(
    v: &ZirView<'_>,
    val: ValueId,
) -> Option<(
    zed_zir::RegionId,
    Vec<super::ml_view_cg::ThetaSlot>,
    super::ml_view_cg::ThetaSlot,
)> {
    v.theta_of(val).and_then(|(th, body)| {
        let slots = v.theta_slots(th, body);
        v.induction_slot(&slots).map(|ind| (body, slots, ind))
    })
}

fn record_field_of(v: &ZirView<'_>, val: ValueId, rec_p: ValueId) -> Option<SymId> {
    v.record_get(val)
        .filter(|&(r, _)| v.resolve(r) == rec_p)
        .map(|(_, f)| f)
}

fn match_q4_q8_gemv(v: &ZirView<'_>, params: &[ValueId], res: ValueId) -> Option<MlKernel> {
    if params.len() != 2 {
        return None;
    }
    let (w_param, x_param) = (params[0], params[1]);
    let (outer_body, outer_slots, r_slot) = theta_ind(v, res)?;
    let row_val = outer_slots.iter().find_map(|&s| v.push_builder_elem(s))?;
    let w_rows_f = v
        .theta_upper_bound(outer_body, r_slot.param)
        .and_then(|b| record_field_of(v, b, w_param))?;
    let (mid_body, mid_slots, b_slot) = theta_ind(v, row_val)?;
    let term = mid_slots.iter().find_map(|&s| {
        (v.const_f64(s.init) == Some(0.0))
            .then(|| strip_add(v, s.next, s.param))
            .flatten()
    })?;
    let (w_cols_f, block_size) = v
        .theta_upper_bound(mid_body, b_slot.param)
        .and_then(|b| match_div_or_shr_const(v, b))
        .filter(|&(_, bs)| bs > 0 && bs % 2 == 0)
        .and_then(|(cols_v, bs)| record_field_of(v, cols_v, w_param).map(|f| (f, bs)))?;
    let ((w_scales_f, x_scales_f), (w_qs_f, x_qs_f, mask, shift, zp)) =
        match_mul_comm(v, term, |u| v.unary(u, PrimOp::CastToF64).is_none()).and_then(
            |(scales_prod, idot_f64)| {
                let sc = v.binary(scales_prod, PrimOp::Mul).and_then(|(sa, sb)| {
                    match_q4_q8_scales(v, sa, sb, w_param, x_param, b_slot.param)
                });
                let id = v
                    .unary(idot_f64, PrimOp::CastToF64)
                    .and_then(|idv| match_q4_inner_dot(v, idv, w_param, x_param, block_size));
                sc.zip(id)
            },
        )?;
    Some(MlKernel::Q4Q8Gemv {
        w_fields: Q4Fields {
            rows: w_rows_f,
            cols: w_cols_f,
            scales: w_scales_f,
            qs: w_qs_f,
        },
        x_fields: Q8Fields {
            scales: x_scales_f,
            qs: x_qs_f,
        },
        block_size,
        nibble_mask: mask,
        nibble_shift: shift,
        zero_point: zp,
    })
}

fn match_div_or_shr_const(v: &ZirView<'_>, val: ValueId) -> Option<(ValueId, i64)> {
    v.binary(val, PrimOp::Div)
        .and_then(|(a, b)| v.const_int(b).map(|c| (a, c)))
        .or_else(|| {
            v.binary(val, PrimOp::Shr).and_then(|(a, sh)| {
                v.const_int(sh)
                    .and_then(|k| u32::try_from(k).ok())
                    .filter(|&k| k < 30)
                    .map(|k| (a, 1i64 << k))
            })
        })
}

fn match_q4_q8_scales(
    v: &ZirView<'_>,
    a: ValueId,
    b: ValueId,
    w_param: ValueId,
    x_param: ValueId,
    b_idx: ValueId,
) -> Option<(SymId, SymId)> {
    v.array_read(a)
        .zip(v.array_read(b))
        .and_then(|((arr_a, idx_a), (arr_b, idx_b))| {
            v.record_get(arr_a)
                .zip(v.record_get(arr_b))
                .and_then(|((ra, fa), (rb, fb))| {
                    if v.resolve(ra) == w_param
                        && v.resolve(rb) == x_param
                        && v.resolve(idx_b) == b_idx
                    {
                        Some((fa, fb))
                    } else {
                        (v.resolve(rb) == w_param
                            && v.resolve(ra) == x_param
                            && v.resolve(idx_a) == b_idx)
                            .then_some((fb, fa))
                    }
                })
        })
}

fn match_q4_inner_dot(
    v: &ZirView<'_>,
    idot_val: ValueId,
    w_param: ValueId,
    x_param: ValueId,
    block_size: i64,
) -> Option<(SymId, SymId, i64, i64, i64)> {
    let (in_body, in_slots, j_slot) = theta_ind(v, idot_val)?;
    let bound_ok = v
        .theta_upper_bound(in_body, j_slot.param)
        .and_then(|b| v.const_int(b))
        == Some(block_size / 2);
    let isum_slot = bound_ok
        .then(|| {
            in_slots
                .iter()
                .copied()
                .find(|s| s.index != j_slot.index && v.const_int(s.init) == Some(0))
        })
        .flatten()?;
    let (t1, t2) = match_two_acc_terms(v, isum_slot.next, isum_slot.param)?;
    let ((bv1, m1, sh1, zp1, xf1), (bv2, m2, sh2, zp2, xf2)) =
        match_nibble_mul(v, t1, w_param, x_param).zip(match_nibble_mul(v, t2, w_param, x_param))?;
    let same = bv1 == bv2 && m1 == m2 && zp1 == zp2 && xf1 == xf2;
    let shift = same
        .then(|| {
            (sh1 == 0 && sh2 > 0)
                .then_some(sh2)
                .or_else(|| (sh2 == 0 && sh1 > 0).then_some(sh1))
        })
        .flatten()?;
    let w_qs_f = v
        .array_read(bv1)
        .and_then(|(w_arr, _)| record_field_of(v, w_arr, w_param))?;
    Some((w_qs_f, xf1, m1, shift, zp1))
}

fn match_two_acc_terms(v: &ZirView<'_>, next: ValueId, acc: ValueId) -> Option<(ValueId, ValueId)> {
    v.binary(next, PrimOp::Add).and_then(|(lhs, rhs)| {
        strip_add(v, lhs, acc)
            .map(|t1| (t1, rhs))
            .or_else(|| strip_add(v, rhs, acc).map(|t1| (t1, lhs)))
            .or_else(|| {
                (v.resolve(lhs) == acc)
                    .then(|| v.binary(rhs, PrimOp::Add))
                    .flatten()
            })
            .or_else(|| {
                (v.resolve(rhs) == acc)
                    .then(|| v.binary(lhs, PrimOp::Add))
                    .flatten()
            })
    })
}

fn match_nibble_mul(
    v: &ZirView<'_>,
    term: ValueId,
    w_param: ValueId,
    x_param: ValueId,
) -> Option<(ValueId, i64, i64, i64, SymId)> {
    let try_pair = |nib: ValueId, act: ValueId| {
        match_nibble_decode(v, nib, w_param).and_then(|(bv, mask, sh, zp)| {
            v.array_read(act)
                .and_then(|(x_arr, _)| record_field_of(v, x_arr, x_param))
                .map(|xf| (bv, mask, sh, zp, xf))
        })
    };
    v.binary(term, PrimOp::Mul)
        .and_then(|(a, b)| try_pair(a, b).or_else(|| try_pair(b, a)))
}

fn match_nibble_decode(
    v: &ZirView<'_>,
    val: ValueId,
    w_param: ValueId,
) -> Option<(ValueId, i64, i64, i64)> {
    let (masked, zp) = v
        .binary(val, PrimOp::Sub)
        .and_then(|(m, z)| v.const_int(z).map(|zv| (m, zv)))?;
    let (src, mask) = v.binary(masked, PrimOp::BitAnd).and_then(|(ba, bb)| {
        v.const_int(bb)
            .map(|m| (ba, m))
            .or_else(|| v.const_int(ba).map(|m| (bb, m)))
    })?;
    let (byte_v, shift) = v
        .binary(src, PrimOp::Shr)
        .and_then(|(s, sh_v)| v.const_int(sh_v).map(|sh| (s, sh)))
        .unwrap_or((src, 0));
    v.array_read(byte_v)
        .and_then(|(arr, _)| record_field_of(v, arr, w_param))
        .map(|_| (v.resolve(byte_v), mask, shift, zp))
}

fn match_rms_norm(v: &ZirView<'_>, params: &[ValueId], res: ValueId) -> Option<MlKernel> {
    if params.len() != 2 {
        return None;
    }
    let (x_p, w_p) = (params[0], params[1]);
    let (_out_body, out_slots, i_slot) = theta_ind(v, res)?;
    let elem = out_slots.iter().find_map(|&s| v.push_builder_elem(s))?;
    let (_, inv_val) = v.binary(elem, PrimOp::Mul).and_then(|(p1, w_rd)| {
        let w_ok = v
            .array_read(w_rd)
            .is_some_and(|(wa, wi)| v.resolve(wa) == w_p && v.resolve(wi) == i_slot.param);
        w_ok.then(|| v.binary(p1, PrimOp::Mul))
            .flatten()
            .filter(|&(x_rd, _)| {
                v.array_read(x_rd)
                    .is_some_and(|(xa, xi)| v.resolve(xa) == x_p && v.resolve(xi) == i_slot.param)
            })
    })?;
    let (mean_v, eps) = v
        .binary(inv_val, PrimOp::Div)
        .filter(|&(one, _)| v.const_f64(one) == Some(1.0))
        .and_then(|(_, sq)| v.is_intrinsic_call(sq, IntrinsicId::MathSqrt))
        .and_then(|args| args.first().copied())
        .and_then(|arg| v.binary(arg, PrimOp::Add))
        .and_then(|(mv, ev)| v.const_f64(ev).map(|e| (mv, e)))?;
    let ss_val = v.binary(mean_v, PrimOp::Div).and_then(|(ss, n_f64)| {
        let len_ok = v
            .unary(n_f64, PrimOp::CastToF64)
            .and_then(|ni| v.unary(ni, PrimOp::ArrayLen))
            .is_some_and(|a| v.resolve(a) == x_p);
        len_ok.then_some(ss)
    })?;
    let (_ss_body, ss_slots, si) = theta_ind(v, ss_val)?;
    let sq_ok = ss_slots
        .iter()
        .find_map(|&s| {
            (v.const_f64(s.init) == Some(0.0))
                .then(|| strip_add(v, s.next, s.param))
                .flatten()
        })
        .and_then(|t| v.binary(t, PrimOp::Mul))
        .is_some_and(|(a, b)| {
            v.array_read(a)
                .zip(v.array_read(b))
                .is_some_and(|((ax, ai), (bx, bi))| {
                    v.resolve(ax) == x_p
                        && v.resolve(bx) == x_p
                        && v.resolve(ai) == si.param
                        && v.resolve(bi) == si.param
                })
        });
    sq_ok.then_some(MlKernel::RmsNorm { eps })
}

fn match_adamw(v: &ZirView<'_>, params: &[ValueId], res: ValueId) -> Option<MlKernel> {
    if params.len() != 3 {
        return None;
    }
    let (po_p, grad_p) = (params[0], params[1]);
    let rec_ins = v
        .prim(res)
        .filter(|&(op, ins)| op == PrimOp::RecordMake && ins.len() == 6)
        .map(|(_, ins)| ins)?;
    let out_fields_opt = v
        .const_atom(rec_ins[0])
        .zip(v.const_atom(rec_ins[2]))
        .zip(v.const_atom(rec_ins[4]));
    let ((f0, f1), f2) = out_fields_opt?;
    let (body, slots, i_slot) = theta_ind(v, rec_ins[1])?;
    let elems: Vec<ValueId> = slots
        .iter()
        .filter_map(|&s| v.push_builder_elem(s))
        .collect();
    let w_field = (elems.len() == 3)
        .then(|| v.theta_upper_bound(body, i_slot.param))
        .flatten()
        .and_then(|b| v.unary(b, PrimOp::ArrayLen))
        .and_then(|a| record_field_of(v, a, po_p))?;
    let (((m_field, beta1), (v_field, beta2)), (lr, eps, decay)) = elems
        .iter()
        .find_map(|&e| match_ema_linear(v, e, po_p, grad_p, i_slot.param))
        .zip(
            elems
                .iter()
                .find_map(|&e| match_ema_sq(v, e, po_p, grad_p, i_slot.param)),
        )
        .zip(
            elems
                .iter()
                .find_map(|&e| match_adamw_weight(v, e, po_p, w_field, i_slot.param)),
        )?;
    let mut out_fields = [f0, f1, f2];
    let mut in_fields = [w_field, m_field, v_field];
    out_fields.sort_unstable();
    in_fields.sort_unstable();
    (out_fields == in_fields).then_some(MlKernel::AdamW {
        w_field,
        m_field,
        v_field,
        lr,
        beta1,
        beta2,
        eps,
        wd: (1.0 - decay) / lr,
    })
}

#[cfg(test)]
#[path = "ml_match_tests.rs"]
mod ml_match_tests;
