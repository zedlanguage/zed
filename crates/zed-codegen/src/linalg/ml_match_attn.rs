//! General-purpose structural recognizers for multi-head scaled dot-product
//! causal attention, range-reduced `exp(x)`, and AdamW helper sub-expressions
//! (`Wave O27`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::ml_match::MlKernel;
use super::ml_view_cg::ZirView;

const EXP_INV_LN2: f64 = std::f64::consts::LOG2_E;
const EXP_LN2: f64 = std::f64::consts::LN_2;
const EXP_FACT10: f64 = 3_628_800.0;
const EXP_CLAMP_VAL: f64 = 700.0;

/// Matches a 1-arg `f64 -> f64` range-reduced degree-10 Horner `exp(x)` helper
/// by its exact mathematical constants (`1/ln(2)`, `ln(2)`, `10!`, clamp `700.0`).
pub(crate) fn match_exp_f64(v: &ZirView<'_>, params: &[ValueId], res: ValueId) -> Option<MlKernel> {
    if params.len() != 1 {
        return None;
    }
    let fbody = v
        .producer(res)
        .and_then(|n| v.m.nodes.get(n))
        .map(|n| n.region)?;
    let ok = has_f64_approx(v.m, fbody, EXP_INV_LN2, 1.0e-12)
        && has_f64_approx(v.m, fbody, EXP_LN2, 1.0e-12)
        && has_f64_approx(v.m, fbody, EXP_FACT10, 1.0e-6)
        && has_f64_approx(v.m, fbody, EXP_CLAMP_VAL, 1.0e-6);
    ok.then_some(MlKernel::ExpF64)
}

/// Matches multi-head scaled dot-product causal attention:
/// `(q: [f64], kv: {k, v, ..}, win_len: int) -> [f64]`.
pub(crate) fn match_mha_attn(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 3 {
        return None;
    }
    let (q_p, kv_p, win_p) = (params[0], params[1], params[2]);
    let (outer_th, outer_body) = v.theta_of(res)?;
    let outer_slots = v.theta_slots(outer_th, outer_body);
    let n_heads = v
        .induction_slot(&outer_slots)
        .and_then(|s| v.theta_upper_bound(outer_body, s.param))
        .and_then(|b| v.const_int(b))
        .filter(|&n| n > 0)?;
    let head_dim =
        v.m.nodes
            .get(outer_th)
            .and_then(|n| find_inv_sqrt_head_dim(v, n.region))
            .filter(|&d| d > 0)?;
    let mut inner_thetas = Vec::new();
    collect_direct_thetas(v.m, outer_body, &mut inner_thetas);
    let win_bounded = count_bounded_thetas(v, &inner_thetas, |b| v.resolve(b) == win_p);
    let hd_bounded = count_bounded_thetas(v, &inner_thetas, |b| v.const_int(b) == Some(head_dim));
    let mut kv_fields = Vec::new();
    collect_record_fields_on(v, outer_body, kv_p, &mut kv_fields);
    if inner_thetas.len() < 3
        || win_bounded < 2
        || hd_bounded < 1
        || kv_fields.len() < 2
        || !region_reads_array(v, outer_body, q_p)
    {
        return None;
    }
    let (k_field, v_field) = (kv_fields[0], kv_fields[1]);
    n_heads
        .checked_mul(head_dim)
        .map(|d_model| MlKernel::MultiHeadAttnStep {
            k_field,
            v_field,
            n_heads,
            head_dim,
            d_model,
        })
}

fn count_bounded_thetas(
    v: &ZirView<'_>,
    thetas: &[(zed_zir::NodeId, RegionId)],
    pred: impl Fn(ValueId) -> bool,
) -> usize {
    thetas
        .iter()
        .filter(|&&(th, body)| {
            let slots = v.theta_slots(th, body);
            v.induction_slot(&slots)
                .and_then(|s| v.theta_upper_bound(body, s.param))
                .is_some_and(&pred)
        })
        .count()
}

fn has_f64_approx(m: &ZirModule, root: RegionId, target: f64, tol: f64) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for node in m
            .regions
            .get(rid)
            .into_iter()
            .flat_map(|r| r.nodes.iter())
            .filter_map(|&nid| m.nodes.get(nid))
        {
            match node.kind {
                NodeKind::Const(cid) => {
                    if let Some(ConstVal::F64(f)) = m.const_val(cid)
                        && (f.get() - target).abs() <= tol
                    {
                        return true;
                    }
                }
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                _ => {}
            }
        }
    }
    false
}

fn find_inv_sqrt_head_dim(v: &ZirView<'_>, root: RegionId) -> Option<i64> {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for (&nid, node) in
            v.m.regions
                .get(rid)
                .into_iter()
                .flat_map(|r| r.nodes.iter())
                .filter_map(|nid| v.m.nodes.get(*nid).map(|n| (nid, n)))
        {
            if let Some(dim) = inv_sqrt_arg_dim(v, nid) {
                return Some(dim);
            }
            match node.kind {
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(v.m.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } => stack.push(body),
                _ => {}
            }
        }
    }
    None
}

fn inv_sqrt_arg_dim(v: &ZirView<'_>, nid: zed_zir::NodeId) -> Option<i64> {
    let out = v.m.node_outputs(nid).and_then(|o| o.first().copied())?;
    let (one, sq) = v.binary(out, PrimOp::Div)?;
    let arg0 = (v.const_f64(one) == Some(1.0))
        .then(|| v.is_intrinsic_call(sq, IntrinsicId::MathSqrt))
        .flatten()
        .and_then(|args| args.first().copied())?;
    let from_cast = v
        .unary(arg0, PrimOp::CastToF64)
        .and_then(|iv| v.const_int(iv))
        .filter(|&c| c > 0);
    from_cast.or_else(|| {
        v.const_f64(arg0)
            .map(|f| (f as i64, f))
            .filter(|&(i, f)| i > 0 && (i as f64) == f)
            .map(|(i, _)| i)
    })
}

fn collect_direct_thetas(
    m: &ZirModule,
    root: RegionId,
    out: &mut Vec<(zed_zir::NodeId, RegionId)>,
) {
    for (&nid, node) in m
        .regions
        .get(root)
        .into_iter()
        .flat_map(|r| r.nodes.iter())
        .filter_map(|nid| m.nodes.get(*nid).map(|n| (nid, n)))
    {
        match node.kind {
            NodeKind::Theta { body } => out.push((nid, body)),
            NodeKind::Gamma { branches } => {
                for &b in m.gamma_branches(branches).unwrap_or(&[]) {
                    collect_direct_thetas(m, b, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_record_fields_on(v: &ZirView<'_>, root: RegionId, rec_p: ValueId, out: &mut Vec<SymId>) {
    for (&nid, node) in
        v.m.regions
            .get(root)
            .into_iter()
            .flat_map(|r| r.nodes.iter())
            .filter_map(|nid| v.m.nodes.get(*nid).map(|n| (nid, n)))
    {
        match node.kind {
            NodeKind::Prim(PrimOp::RecordGet(sym)) => {
                if let Some(&arg) = v.m.node_inputs(nid).and_then(|ins| ins.first())
                    && v.resolve(arg) == rec_p
                    && !out.contains(&sym)
                {
                    out.push(sym);
                }
            }
            NodeKind::Theta { body } => collect_record_fields_on(v, body, rec_p, out),
            NodeKind::Gamma { branches } => {
                for &b in v.m.gamma_branches(branches).unwrap_or(&[]) {
                    collect_record_fields_on(v, b, rec_p, out);
                }
            }
            _ => {}
        }
    }
}

fn region_reads_array(v: &ZirView<'_>, root: RegionId, arr_p: ValueId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for (&nid, node) in
            v.m.regions
                .get(rid)
                .into_iter()
                .flat_map(|r| r.nodes.iter())
                .filter_map(|nid| v.m.nodes.get(*nid).map(|n| (nid, n)))
        {
            if v.m
                .node_outputs(nid)
                .and_then(|o| o.first().copied())
                .and_then(|out| v.array_read(out))
                .is_some_and(|(a, _)| v.resolve(a) == arr_p)
            {
                return true;
            }
            match node.kind {
                NodeKind::Theta { body } | NodeKind::ElseHandle { body, .. } => stack.push(body),
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(v.m.gamma_branches(branches).unwrap_or(&[]));
                }
                _ => {}
            }
        }
    }
    false
}

fn record_elem_read(v: &ZirView<'_>, val: ValueId, rec_p: ValueId, idx: ValueId) -> Option<SymId> {
    v.array_read(val)
        .filter(|&(_, i)| v.resolve(i) == idx)
        .and_then(|(arr, _)| v.record_get(arr))
        .filter(|&(po_r, _)| v.resolve(po_r) == rec_p)
        .map(|(_, field)| field)
}

fn is_param_read(v: &ZirView<'_>, val: ValueId, arr_p: ValueId, idx: ValueId) -> bool {
    v.array_read(val)
        .is_some_and(|(a, i)| v.resolve(a) == arr_p && v.resolve(i) == idx)
}

pub(super) fn match_ema_linear(
    v: &ZirView<'_>,
    e: ValueId,
    po_p: ValueId,
    grad_p: ValueId,
    idx: ValueId,
) -> Option<(SymId, f64)> {
    v.binary(e, PrimOp::Add).and_then(|(lhs, rhs)| {
        let left = v
            .binary(lhs, PrimOp::Mul)
            .and_then(|(b1_v, m_rd)| v.const_f64(b1_v).zip(record_elem_read(v, m_rd, po_p, idx)));
        let right_ok = v.binary(rhs, PrimOp::Mul).is_some_and(|(c, g_rd)| {
            v.const_f64(c).is_some() && is_param_read(v, g_rd, grad_p, idx)
        });
        right_ok
            .then_some(left)
            .flatten()
            .map(|(beta1, mf)| (mf, beta1))
    })
}

pub(super) fn match_ema_sq(
    v: &ZirView<'_>,
    e: ValueId,
    po_p: ValueId,
    grad_p: ValueId,
    idx: ValueId,
) -> Option<(SymId, f64)> {
    v.binary(e, PrimOp::Add).and_then(|(lhs, rhs)| {
        let left = v
            .binary(lhs, PrimOp::Mul)
            .and_then(|(b2_v, v_rd)| v.const_f64(b2_v).zip(record_elem_read(v, v_rd, po_p, idx)));
        let right_ok = v.binary(rhs, PrimOp::Mul).is_some_and(|(p1, g2)| {
            is_param_read(v, g2, grad_p, idx)
                && v.binary(p1, PrimOp::Mul)
                    .is_some_and(|(_, g1)| is_param_read(v, g1, grad_p, idx))
        });
        right_ok
            .then_some(left)
            .flatten()
            .map(|(beta2, vf)| (vf, beta2))
    })
}

pub(super) fn match_adamw_weight(
    v: &ZirView<'_>,
    e: ValueId,
    po_p: ValueId,
    w_field: SymId,
    idx: ValueId,
) -> Option<(f64, f64, f64)> {
    v.binary(e, PrimOp::Sub).and_then(|(lhs, rhs)| {
        let decay = v
            .binary(lhs, PrimOp::Mul)
            .filter(|&(w_rd, _)| record_elem_read(v, w_rd, po_p, idx) == Some(w_field))
            .and_then(|(_, decay_v)| eval_const_f64(v, decay_v));
        let lr_eps = v.binary(rhs, PrimOp::Div).and_then(|(num, den)| {
            let lr = v
                .binary(num, PrimOp::Mul)
                .and_then(|(lr_v, _)| eval_const_f64(v, lr_v));
            let eps = v
                .binary(den, PrimOp::Add)
                .filter(|&(sq, _)| v.is_intrinsic_call(sq, IntrinsicId::MathSqrt).is_some())
                .and_then(|(_, eps_v)| eval_const_f64(v, eps_v));
            lr.zip(eps)
        });
        decay.zip(lr_eps).map(|(d, (lr, eps))| (lr, eps, d))
    })
}

fn eval_const_f64(v: &ZirView<'_>, val: ValueId) -> Option<f64> {
    v.const_f64(val).or_else(|| {
        v.prim(val).and_then(|(op, ins)| match (op, ins) {
            (PrimOp::Sub, [a, b]) => eval_const_f64(v, *a)
                .zip(eval_const_f64(v, *b))
                .map(|(x, y)| x - y),
            (PrimOp::Add, [a, b]) => eval_const_f64(v, *a)
                .zip(eval_const_f64(v, *b))
                .map(|(x, y)| x + y),
            (PrimOp::Mul, [a, b]) => eval_const_f64(v, *a)
                .zip(eval_const_f64(v, *b))
                .map(|(x, y)| x * y),
            (PrimOp::Div, [a, b]) => eval_const_f64(v, *a)
                .zip(eval_const_f64(v, *b))
                .map(|(x, y)| x / y),
            _ => None,
        })
    })
}

#[cfg(test)]
#[path = "ml_match_attn_tests.rs"]
mod ml_match_attn_tests;
