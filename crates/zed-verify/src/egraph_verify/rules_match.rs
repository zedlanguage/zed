#![forbid(unsafe_code)]

//! Built-in algebraic pattern matchers (rules `1..=30`, `100`) for
//! [`super::rules`].

use zed_num::{CanonF64, Int};

use super::term::{CertAcOp, CertBinOp, CertNode, CertTermId, CertUnaryOp};

/// Matches built-in algebraic rule `rule_id` (`1..=30`, `100`) on `(src, dst)`.
pub(crate) fn match_builtin_rule(
    terms: &[CertNode],
    rule_id: u32,
    src: CertTermId,
    dst: CertTermId,
) -> bool {
    match rule_id {
        1 => match_ac2_const_to_var(terms, src, dst, CertAcOp::Add, is_zero_int),
        2 => match_ac2_const_to_var(
            terms,
            src,
            dst,
            CertAcOp::Mul,
            |n| matches!(n, CertNode::ConstInt(v) if v == &Int::one()),
        ),
        3 => match_ac2_const_to_const(terms, src, dst, CertAcOp::Mul, is_zero_int),
        4 => matches!(
            (&terms[src.0 as usize], &terms[dst.0 as usize]),
            (CertNode::Binary(CertBinOp::Sub, a, b), CertNode::ConstInt(z))
                if a == b && z.is_zero()
        ),
        5 => match_double_unary(terms, src, dst, CertUnaryOp::Neg, false),
        6 => match_double_unary(terms, src, dst, CertUnaryOp::Abs, true),
        7 => match_add_self_double(terms, src, dst),
        8 => match_ac2_same_to_var(terms, src, dst, CertAcOp::BitAnd),
        9 => match_ac2_same_to_var(terms, src, dst, CertAcOp::BitOr),
        10 => matches!(
            (&terms[src.0 as usize], &terms[dst.0 as usize]),
            (CertNode::AcMulti(CertAcOp::BitXor, xs), CertNode::ConstInt(z))
                if xs.len() == 2 && xs[0] == xs[1] && z.is_zero()
        ),
        11 => match_double_unary(terms, src, dst, CertUnaryOp::Not, false),
        12 => match_ac2_const_to_const(terms, src, dst, CertAcOp::And, |n| {
            matches!(n, CertNode::ConstBool(false))
        }),
        13 => matches!(
            terms[src.0 as usize],
            CertNode::CtSelect { then_val, else_val, .. }
                if then_val == else_val && then_val == dst
        ),
        14 => matches!(
            terms[src.0 as usize],
            CertNode::CtSelect { cond, then_val, .. }
                if terms[cond.0 as usize] == CertNode::ConstBool(true) && then_val == dst
        ),
        15 => matches!(
            terms[src.0 as usize],
            CertNode::CtSelect { cond, else_val, .. }
                if terms[cond.0 as usize] == CertNode::ConstBool(false) && else_val == dst
        ),
        16 => match_distribute_pair(terms, dst, src),
        17 => match_ac2_const_to_var(terms, src, dst, CertAcOp::Add, |n| {
            *n == CertNode::ConstF64(CanonF64::new(0.0))
        }),
        18 => match_ac2_const_to_var(terms, src, dst, CertAcOp::Mul, |n| {
            *n == CertNode::ConstF64(CanonF64::new(1.0))
        }),
        19 => matches!(
            (&terms[src.0 as usize], &terms[dst.0 as usize]),
            (CertNode::Binary(CertBinOp::Sub, a, b), CertNode::ConstF64(z))
                if a == b && *z == CanonF64::new(0.0)
        ),
        20 => match_bin_const_zero_to_var(terms, src, dst, CertBinOp::Sub),
        21 => match_double_unary(terms, src, dst, CertUnaryOp::BitNot, false),
        22 => match_ac2_const_to_const(terms, src, dst, CertAcOp::BitAnd, is_zero_int),
        23 => match_ac2_const_to_var(terms, src, dst, CertAcOp::BitAnd, is_neg_one_int),
        24 => match_ac2_const_to_var(terms, src, dst, CertAcOp::BitOr, is_zero_int),
        25 => match_ac2_const_to_const(terms, src, dst, CertAcOp::BitOr, is_neg_one_int),
        26 => match_ac2_const_to_var(terms, src, dst, CertAcOp::BitXor, is_zero_int),
        27 => match_bin_const_zero_to_var(terms, src, dst, CertBinOp::Shl),
        28 => match_bin_const_zero_to_var(terms, src, dst, CertBinOp::Shr),
        29 => match_ac2_same_to_var(terms, src, dst, CertAcOp::Min),
        30 => match_ac2_same_to_var(terms, src, dst, CertAcOp::Max),
        100 => match_distribute_pair(terms, src, dst),
        _ => false,
    }
}

fn is_zero_int(node: &CertNode) -> bool {
    matches!(node, CertNode::ConstInt(v) if v.is_zero())
}

fn is_neg_one_int(node: &CertNode) -> bool {
    matches!(node, CertNode::ConstInt(v) if v.to_i64() == Some(-1))
}

fn match_bin_const_zero_to_var(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    op: CertBinOp,
) -> bool {
    matches!(
        &terms[src.0 as usize],
        CertNode::Binary(cur_op, lhs, rhs)
            if *cur_op == op && *lhs == dst && is_zero_int(&terms[rhs.0 as usize])
    )
}

fn match_ac2_const_to_var(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    op: CertAcOp,
    is_const: impl Fn(&CertNode) -> bool,
) -> bool {
    let CertNode::AcMulti(cur_op, xs) = &terms[src.0 as usize] else {
        return false;
    };
    *cur_op == op
        && xs.len() == 2
        && ((xs[0] == dst && is_const(&terms[xs[1].0 as usize]))
            || (xs[1] == dst && is_const(&terms[xs[0].0 as usize])))
}

fn match_ac2_const_to_const(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    op: CertAcOp,
    is_const: impl Fn(&CertNode) -> bool,
) -> bool {
    let CertNode::AcMulti(cur_op, xs) = &terms[src.0 as usize] else {
        return false;
    };
    *cur_op == op
        && xs.len() == 2
        && is_const(&terms[dst.0 as usize])
        && (is_const(&terms[xs[0].0 as usize]) || is_const(&terms[xs[1].0 as usize]))
}

fn match_ac2_same_to_var(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    op: CertAcOp,
) -> bool {
    let CertNode::AcMulti(cur_op, xs) = &terms[src.0 as usize] else {
        return false;
    };
    *cur_op == op && xs.len() == 2 && xs[0] == dst && xs[1] == dst
}

fn match_double_unary(
    terms: &[CertNode],
    src: CertTermId,
    dst: CertTermId,
    op: CertUnaryOp,
    keep_single: bool,
) -> bool {
    let CertNode::Unary(outer, mid) = terms[src.0 as usize] else {
        return false;
    };
    if outer != op {
        return false;
    }
    let CertNode::Unary(inner, leaf) = terms[mid.0 as usize] else {
        return false;
    };
    if inner != op {
        return false;
    }
    if keep_single {
        dst == mid || terms[dst.0 as usize] == CertNode::Unary(op, leaf)
    } else {
        dst == leaf
    }
}

fn match_add_self_double(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let CertNode::AcMulti(CertAcOp::Add, xs) = &terms[src.0 as usize] else {
        return false;
    };
    if xs.len() != 2 || xs[0] != xs[1] {
        return false;
    }
    let x = xs[0];
    let CertNode::AcMulti(CertAcOp::Mul, ys) = &terms[dst.0 as usize] else {
        return false;
    };
    let two = Int::from(2);
    ys.len() == 2
        && ((ys[0] == x && terms[ys[1].0 as usize] == CertNode::ConstInt(two.clone()))
            || (ys[1] == x && terms[ys[0].0 as usize] == CertNode::ConstInt(two)))
}

fn match_distribute_pair(terms: &[CertNode], factored: CertTermId, expanded: CertTermId) -> bool {
    let CertNode::AcMulti(CertAcOp::Mul, f_args) = &terms[factored.0 as usize] else {
        return false;
    };
    let CertNode::AcMulti(CertAcOp::Add, e_args) = &terms[expanded.0 as usize] else {
        return false;
    };
    if f_args.len() != 2 || e_args.len() != 2 {
        return false;
    }
    for (a, sum_id) in [(f_args[0], f_args[1]), (f_args[1], f_args[0])] {
        let CertNode::AcMulti(CertAcOp::Add, sum_args) = &terms[sum_id.0 as usize] else {
            continue;
        };
        if sum_args.len() != 2 {
            continue;
        }
        let (b, c) = (sum_args[0], sum_args[1]);
        if (is_mul_pair(terms, e_args[0], a, b) && is_mul_pair(terms, e_args[1], a, c))
            || (is_mul_pair(terms, e_args[0], a, c) && is_mul_pair(terms, e_args[1], a, b))
        {
            return true;
        }
    }
    false
}

fn is_mul_pair(terms: &[CertNode], tid: CertTermId, x: CertTermId, y: CertTermId) -> bool {
    let CertNode::AcMulti(CertAcOp::Mul, args) = &terms[tid.0 as usize] else {
        return false;
    };
    args.len() == 2 && ((args[0] == x && args[1] == y) || (args[0] == y && args[1] == x))
}

#[cfg(test)]
mod tests {
    use zed_num::Int;

    use super::*;

    #[test]
    fn match_builtin_rules_20_through_30_positive_and_negative() {
        let terms = vec![
            CertNode::Var(0),                                                        // 0: x
            CertNode::ConstInt(Int::zero()),                                         // 1: 0
            CertNode::ConstInt(Int::from(-1i64)),                                    // 2: -1
            CertNode::Binary(CertBinOp::Sub, CertTermId(0), CertTermId(1)),          // 3: x - 0
            CertNode::Unary(CertUnaryOp::BitNot, CertTermId(0)),                     // 4: ~x
            CertNode::Unary(CertUnaryOp::BitNot, CertTermId(4)),                     // 5: ~~x
            CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(1)]), // 6: x & 0
            CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(2)]), // 7: x & -1
            CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(0), CertTermId(1)]),  // 8: x | 0
            CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(0), CertTermId(2)]),  // 9: x | -1
            CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(0), CertTermId(1)]), // 10: x ^ 0
            CertNode::Binary(CertBinOp::Shl, CertTermId(0), CertTermId(1)),          // 11: x << 0
            CertNode::Binary(CertBinOp::Shr, CertTermId(0), CertTermId(1)),          // 12: x >> 0
            CertNode::AcMulti(CertAcOp::Min, vec![CertTermId(0), CertTermId(0)]),    // 13: min(x,x)
            CertNode::AcMulti(CertAcOp::Max, vec![CertTermId(0), CertTermId(0)]),    // 14: max(x,x)
        ];
        assert!(match_builtin_rule(&terms, 20, CertTermId(3), CertTermId(0)));
        assert!(match_builtin_rule(&terms, 21, CertTermId(5), CertTermId(0)));
        assert!(match_builtin_rule(&terms, 22, CertTermId(6), CertTermId(1)));
        assert!(match_builtin_rule(&terms, 23, CertTermId(7), CertTermId(0)));
        assert!(match_builtin_rule(&terms, 24, CertTermId(8), CertTermId(0)));
        assert!(match_builtin_rule(&terms, 25, CertTermId(9), CertTermId(2)));
        assert!(match_builtin_rule(
            &terms,
            26,
            CertTermId(10),
            CertTermId(0)
        ));
        assert!(match_builtin_rule(
            &terms,
            27,
            CertTermId(11),
            CertTermId(0)
        ));
        assert!(match_builtin_rule(
            &terms,
            28,
            CertTermId(12),
            CertTermId(0)
        ));
        assert!(match_builtin_rule(
            &terms,
            29,
            CertTermId(13),
            CertTermId(0)
        ));
        assert!(match_builtin_rule(
            &terms,
            30,
            CertTermId(14),
            CertTermId(0)
        ));
        // Negative controls: wrong target or wrong rule
        assert!(!match_builtin_rule(
            &terms,
            20,
            CertTermId(3),
            CertTermId(1)
        ));
        assert!(!match_builtin_rule(
            &terms,
            22,
            CertTermId(6),
            CertTermId(2)
        ));
        assert!(!match_builtin_rule(
            &terms,
            25,
            CertTermId(9),
            CertTermId(1)
        ));
        assert!(!match_builtin_rule(
            &terms,
            27,
            CertTermId(12),
            CertTermId(0)
        ));
    }
}
