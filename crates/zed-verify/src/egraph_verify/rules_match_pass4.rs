#![forbid(unsafe_code)]

//! Pass 4 built-in algebraic pattern matchers (rules `31..=47`) for
//! [`super::rules`].

use zed_num::Int;

use super::term::{CertAcOp, CertBinOp, CertNode, CertTermId, CertUnaryOp};

/// Matches built-in Pass 4 algebraic rule `rule_id` (`31..=47`) on `(src, dst)`.
pub(super) fn match_builtin_pass4(
    terms: &[CertNode],
    rule_id: u32,
    src: CertTermId,
    dst: CertTermId,
) -> bool {
    match rule_id {
        31 => match_ac2_unary_self_const(terms, src, dst, CertAcOp::Add, CertUnaryOp::Neg, 0),
        32 => match_sub_zero_lhs_neg(terms, src, dst),
        33 => match_sub_neg_rhs_add(terms, src, dst),
        34 => match_abs_neg(terms, src, dst),
        35 => match_ac2_const_to_unary(terms, src, dst, CertAcOp::Mul, -1, CertUnaryOp::Neg),
        36 => match_ac_absorb(terms, src, dst, CertAcOp::Min, CertAcOp::Max, false),
        37 => match_ac_absorb(terms, src, dst, CertAcOp::Max, CertAcOp::Min, false),
        38 => match_ac2_unary_self_const(terms, src, dst, CertAcOp::BitAnd, CertUnaryOp::BitNot, 0),
        39 => match_ac2_unary_self_const(terms, src, dst, CertAcOp::BitOr, CertUnaryOp::BitNot, -1),
        40 => {
            match_ac2_unary_self_const(terms, src, dst, CertAcOp::BitXor, CertUnaryOp::BitNot, -1)
        }
        41 => match_ac2_const_to_unary(terms, src, dst, CertAcOp::BitXor, -1, CertUnaryOp::BitNot),
        42 => match_ac_absorb(terms, src, dst, CertAcOp::BitAnd, CertAcOp::BitOr, false),
        43 => match_ac_absorb(terms, src, dst, CertAcOp::BitOr, CertAcOp::BitAnd, false),
        44 => match_ac_absorb(terms, src, dst, CertAcOp::BitXor, CertAcOp::BitXor, true),
        45 => match_add_bitnot_one(terms, src, dst),
        46 => match_neg_bitnot(terms, src, dst),
        47 => match_bitnot_neg(terms, src, dst),
        _ => false,
    }
}

fn is_int(node: &CertNode, val: i64) -> bool {
    matches!(node, CertNode::ConstInt(v) if *v == Int::from(val))
}

fn unary_arg(terms: &[CertNode], tid: CertTermId, op: CertUnaryOp) -> Option<CertTermId> {
    match terms[tid.0 as usize] {
        CertNode::Unary(cur, a) if cur == op => Some(a),
        _ => None,
    }
}

fn match_ac2_unary_self_const(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    ac: CertAcOp,
    uop: CertUnaryOp,
    val: i64,
) -> bool {
    let CertNode::AcMulti(cur_op, xs) = &terms[src.0 as usize] else {
        return false;
    };
    *cur_op == ac
        && xs.len() == 2
        && is_int(&terms[dst.0 as usize], val)
        && (unary_arg(terms, xs[1], uop) == Some(xs[0])
            || unary_arg(terms, xs[0], uop) == Some(xs[1]))
}

fn match_sub_zero_lhs_neg(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let CertNode::Binary(CertBinOp::Sub, lhs, rhs) = terms[src.0 as usize] else {
        return false;
    };
    is_int(&terms[lhs.0 as usize], 0) && unary_arg(terms, dst, CertUnaryOp::Neg) == Some(rhs)
}

fn match_sub_neg_rhs_add(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let CertNode::Binary(CertBinOp::Sub, lhs, rhs) = terms[src.0 as usize] else {
        return false;
    };
    let Some(y) = unary_arg(terms, rhs, CertUnaryOp::Neg) else {
        return false;
    };
    let CertNode::AcMulti(CertAcOp::Add, ys) = &terms[dst.0 as usize] else {
        return false;
    };
    ys.len() == 2 && ((ys[0] == lhs && ys[1] == y) || (ys[0] == y && ys[1] == lhs))
}

fn match_abs_neg(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let Some(mid) = unary_arg(terms, src, CertUnaryOp::Abs) else {
        return false;
    };
    let Some(x) = unary_arg(terms, mid, CertUnaryOp::Neg) else {
        return false;
    };
    unary_arg(terms, dst, CertUnaryOp::Abs) == Some(x)
}

fn match_ac2_const_to_unary(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    ac: CertAcOp,
    val: i64,
    uop: CertUnaryOp,
) -> bool {
    let CertNode::AcMulti(cur_op, xs) = &terms[src.0 as usize] else {
        return false;
    };
    let Some(rx) = unary_arg(terms, dst, uop) else {
        return false;
    };
    *cur_op == ac
        && xs.len() == 2
        && ((xs[0] == rx && is_int(&terms[xs[1].0 as usize], val))
            || (xs[1] == rx && is_int(&terms[xs[0].0 as usize], val)))
}

fn match_ac_absorb(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    outer: CertAcOp,
    inner: CertAcOp,
    return_other: bool,
) -> bool {
    let CertNode::AcMulti(cur_op, xs) = &terms[src.0 as usize] else {
        return false;
    };
    if *cur_op != outer || xs.len() != 2 {
        return false;
    }
    for (x, sub_id) in [(xs[0], xs[1]), (xs[1], xs[0])] {
        let CertNode::AcMulti(sub_op, ys) = &terms[sub_id.0 as usize] else {
            continue;
        };
        if *sub_op != inner || ys.len() != 2 {
            continue;
        }
        if return_other {
            if (ys[0] == x && ys[1] == dst) || (ys[1] == x && ys[0] == dst) {
                return true;
            }
        } else if x == dst && (ys[0] == x || ys[1] == x) {
            return true;
        }
    }
    false
}

fn match_add_bitnot_one(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let CertNode::AcMulti(CertAcOp::Add, xs) = &terms[src.0 as usize] else {
        return false;
    };
    let Some(x) = unary_arg(terms, dst, CertUnaryOp::Neg) else {
        return false;
    };
    xs.len() == 2
        && ((unary_arg(terms, xs[0], CertUnaryOp::BitNot) == Some(x)
            && is_int(&terms[xs[1].0 as usize], 1))
            || (unary_arg(terms, xs[1], CertUnaryOp::BitNot) == Some(x)
                && is_int(&terms[xs[0].0 as usize], 1)))
}

fn match_neg_bitnot(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let Some(mid) = unary_arg(terms, src, CertUnaryOp::Neg) else {
        return false;
    };
    let Some(x) = unary_arg(terms, mid, CertUnaryOp::BitNot) else {
        return false;
    };
    let CertNode::AcMulti(CertAcOp::Add, ys) = &terms[dst.0 as usize] else {
        return false;
    };
    ys.len() == 2
        && ((ys[0] == x && is_int(&terms[ys[1].0 as usize], 1))
            || (ys[1] == x && is_int(&terms[ys[0].0 as usize], 1)))
}

fn match_bitnot_neg(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let Some(mid) = unary_arg(terms, src, CertUnaryOp::BitNot) else {
        return false;
    };
    let Some(x) = unary_arg(terms, mid, CertUnaryOp::Neg) else {
        return false;
    };
    matches!(
        &terms[dst.0 as usize],
        CertNode::Binary(CertBinOp::Sub, lhs, rhs)
            if *lhs == x && is_int(&terms[rhs.0 as usize], 1)
    )
}
