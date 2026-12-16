#![forbid(unsafe_code)]

//! Independent tiny-TCB `ConstantFold` and `AcCanonicalize` step verifiers
//! (`R7-02a/egraph-cert`).

use zed_hash::FastHashMap;
use zed_num::Int;

use super::MAX_CERT_ARITY;
use super::analysis::{EClassUnionFind, TermAnalysis, unify_sorts};
use super::error::EGraphVerifyError;
use super::term::{CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp, TotalityFact};
use super::types::{CertLawFlags, CertRewriteSafety};

/// Shared read-only verification context passed to atomic step checkers.
#[derive(Clone, Copy)]
pub(crate) struct StepVerifyCtx<'a> {
    pub(crate) terms: &'a [CertNode],
    pub(crate) ta: &'a TermAnalysis,
    pub(crate) uf: &'a EClassUnionFind,
    pub(crate) flags: CertLawFlags,
}

/// Independently verifies one [`super::CertJustification::ConstantFold`] step.
pub(crate) fn verify_constant_fold_step(
    ctx: StepVerifyCtx<'_>,
    step_idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    forward: bool,
    claimed_safety: CertRewriteSafety,
) -> Result<(), EGraphVerifyError> {
    let (src, dst) = if forward { (lhs, rhs) } else { (rhs, lhs) };
    if ctx.ta.float_tainted[src.0 as usize]
        || ctx.ta.float_tainted[dst.0 as usize]
        || ctx.uf.class_float(src)
        || ctx.uf.class_float(dst)
    {
        return Err(EGraphVerifyError::FloatTaintViolation {
            step: step_idx,
            lhs,
            rhs,
        });
    }
    if ctx.ta.has_wipe[src.0 as usize] || ctx.ta.has_wipe[dst.0 as usize] {
        return Err(EGraphVerifyError::WipeElisionViolation {
            step: step_idx,
            lhs,
            rhs,
        });
    }
    let (expected_node, derived_safety) =
        eval_exact_fold_or_annihilate(ctx, step_idx, lhs, rhs, src)?;
    if ctx.terms[dst.0 as usize] != expected_node {
        return Err(EGraphVerifyError::InvalidConstantFold {
            step: step_idx,
            lhs,
            rhs,
        });
    }
    let effective_safety = if claimed_safety > derived_safety {
        claimed_safety
    } else {
        derived_safety
    };
    check_step_safety(ctx, step_idx, lhs, rhs, effective_safety)
}

/// Independently verifies one [`super::CertJustification::AcCanonicalize`] step:
/// AC flattening/permutation, n-ary identity stripping, or n-ary idempotent dedup.
pub(crate) fn verify_ac_canonicalize_step(
    ctx: StepVerifyCtx<'_>,
    step_idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    forward: bool,
) -> Result<(), EGraphVerifyError> {
    let (src, dst) = if forward { (lhs, rhs) } else { (rhs, lhs) };
    if ctx.ta.has_wipe[src.0 as usize] != ctx.ta.has_wipe[dst.0 as usize] {
        return Err(EGraphVerifyError::WipeElisionViolation {
            step: step_idx,
            lhs,
            rhs,
        });
    }
    let either_float = ctx.ta.float_tainted[src.0 as usize]
        || ctx.ta.float_tainted[dst.0 as usize]
        || ctx.uf.class_float(src)
        || ctx.uf.class_float(dst);
    if either_float && !ctx.flags.contains_bits(CertLawFlags::APPROX_OR_REALS_BIT) {
        if is_exact_binary_float_swap(ctx.terms, src, dst) {
            return Ok(());
        }
        return Err(EGraphVerifyError::FloatTaintViolation {
            step: step_idx,
            lhs,
            rhs,
        });
    }
    let CertNode::AcMulti(op, _) = &ctx.terms[src.0 as usize] else {
        return Err(EGraphVerifyError::InvalidAcCanonicalize {
            step: step_idx,
            lhs,
            rhs,
        });
    };
    let op = *op;
    let src_leaves = collect_ac_leaves(ctx.terms, src, op)?;
    let dst_leaves = collect_ac_leaves(ctx.terms, dst, op)?;
    if same_multiset(&src_leaves, &dst_leaves) {
        return Ok(());
    }
    if either_float {
        return Err(EGraphVerifyError::FloatTaintViolation {
            step: step_idx,
            lhs,
            rhs,
        });
    }
    if ac_identity_reduction_ok(ctx, op, &src_leaves, &dst_leaves)
        || ac_idempotent_reduction_ok(ctx, op, &src_leaves, &dst_leaves)
    {
        return Ok(());
    }
    Err(EGraphVerifyError::InvalidAcCanonicalize {
        step: step_idx,
        lhs,
        rhs,
    })
}

/// Checks exact binary IEEE 754 commutativity (`a + b == b + a` or `a * b == b * a`
/// with canonical NaNs), without reassociation or n-ary flattening.
fn is_exact_binary_float_swap(terms: &[CertNode], src: CertTermId, dst: CertTermId) -> bool {
    let (CertNode::AcMulti(op_s, xs), CertNode::AcMulti(op_d, ys)) =
        (&terms[src.0 as usize], &terms[dst.0 as usize])
    else {
        return false;
    };
    *op_s == *op_d
        && matches!(op_s, CertAcOp::Add | CertAcOp::Mul)
        && xs.len() == 2
        && ys.len() == 2
        && ((xs[0] == ys[0] && xs[1] == ys[1]) || (xs[0] == ys[1] && xs[1] == ys[0]))
}

pub(crate) fn check_step_safety(
    ctx: StepVerifyCtx<'_>,
    step_idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    safety: CertRewriteSafety,
) -> Result<(), EGraphVerifyError> {
    let either_secret = ctx.ta.secret[lhs.0 as usize].is_secret()
        || ctx.ta.secret[rhs.0 as usize].is_secret()
        || ctx.uf.class_secret(lhs).is_secret()
        || ctx.uf.class_secret(rhs).is_secret();
    let either_wipe = ctx.ta.has_wipe[lhs.0 as usize] || ctx.ta.has_wipe[rhs.0 as usize];
    match safety {
        CertRewriteSafety::SecretSafe => Ok(()),
        CertRewriteSafety::PublicOnly if either_secret => Err(EGraphVerifyError::SecretViolation {
            step: step_idx,
            lhs,
            rhs,
        }),
        CertRewriteSafety::PublicOnly => Ok(()),
        CertRewriteSafety::EliminatesWipe if either_secret || either_wipe => {
            Err(EGraphVerifyError::WipeElisionViolation {
                step: step_idx,
                lhs,
                rhs,
            })
        }
        CertRewriteSafety::EliminatesWipe => Ok(()),
    }
}

fn eval_exact_fold_or_annihilate(
    ctx: StepVerifyCtx<'_>,
    step_idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    src: CertTermId,
) -> Result<(CertNode, CertRewriteSafety), EGraphVerifyError> {
    let terms = ctx.terms;
    let invalid = || EGraphVerifyError::InvalidConstantFold {
        step: step_idx,
        lhs,
        rhs,
    };
    let int_of = |c: CertTermId| match &terms[c.0 as usize] {
        CertNode::ConstInt(v) => Some(v),
        _ => None,
    };
    let bool_of = |c: CertTermId| match terms[c.0 as usize] {
        CertNode::ConstBool(b) => Some(b),
        _ => None,
    };
    match &terms[src.0 as usize] {
        CertNode::Unary(CertUnaryOp::Neg, a) => Ok((
            CertNode::ConstInt(int_of(*a).ok_or_else(invalid)?.neg()),
            CertRewriteSafety::SecretSafe,
        )),
        CertNode::Unary(CertUnaryOp::Abs, a) => Ok((
            CertNode::ConstInt(int_of(*a).ok_or_else(invalid)?.abs()),
            CertRewriteSafety::SecretSafe,
        )),
        CertNode::Unary(CertUnaryOp::Not, a) => Ok((
            CertNode::ConstBool(!bool_of(*a).ok_or_else(invalid)?),
            CertRewriteSafety::SecretSafe,
        )),
        CertNode::Binary(CertBinOp::Sub, a, b) => Ok((
            CertNode::ConstInt(
                int_of(*a)
                    .ok_or_else(invalid)?
                    .sub(int_of(*b).ok_or_else(invalid)?),
            ),
            CertRewriteSafety::SecretSafe,
        )),
        CertNode::AcMulti(op, args) if !args.is_empty() => {
            eval_ac_fold_or_annihilate(ctx, step_idx, lhs, rhs, *op, args, &int_of, &bool_of)
        }
        _ => Err(invalid()),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "AC constant fold requires context, step coordinates, operator, args, and literal extractors"
)]
fn eval_ac_fold_or_annihilate<'a>(
    ctx: StepVerifyCtx<'a>,
    step_idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    op: CertAcOp,
    args: &[CertTermId],
    int_of: &impl Fn(CertTermId) -> Option<&'a Int>,
    bool_of: &impl Fn(CertTermId) -> Option<bool>,
) -> Result<(CertNode, CertRewriteSafety), EGraphVerifyError> {
    let invalid = || EGraphVerifyError::InvalidConstantFold {
        step: step_idx,
        lhs,
        rhs,
    };
    let all_total = args
        .iter()
        .all(|&a| ctx.ta.totality[a.0 as usize] == TotalityFact::Total);
    match op {
        CertAcOp::Add => {
            let mut acc = Int::zero();
            for &a in args {
                acc = acc.add(int_of(a).ok_or_else(invalid)?);
            }
            Ok((CertNode::ConstInt(acc), CertRewriteSafety::SecretSafe))
        }
        CertAcOp::Mul => eval_ac_mul(ctx, step_idx, lhs, rhs, args, all_total, int_of),
        CertAcOp::And | CertAcOp::Or => {
            eval_ac_bool(ctx, step_idx, lhs, rhs, op, args, all_total, bool_of)
        }
        _ => Err(invalid()),
    }
}

fn eval_ac_mul<'a>(
    ctx: StepVerifyCtx<'a>,
    step_idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    args: &[CertTermId],
    all_total: bool,
    int_of: &impl Fn(CertTermId) -> Option<&'a Int>,
) -> Result<(CertNode, CertRewriteSafety), EGraphVerifyError> {
    let mut acc = Int::one();
    let mut all_const = true;
    let mut has_zero = false;
    for &a in args {
        if let Some(v) = int_of(a) {
            if v.is_zero() {
                has_zero = true;
                acc = Int::zero();
            } else if all_const && !has_zero {
                acc = acc.mul(v);
            }
        } else {
            all_const = false;
        }
    }
    if all_const {
        return Ok((CertNode::ConstInt(acc), CertRewriteSafety::SecretSafe));
    }
    if has_zero && ctx.flags.contains_bits(CertLawFlags::EXACT_INTEGER_BIT) {
        if !all_total {
            return Err(EGraphVerifyError::TotalityViolation {
                step: step_idx,
                lhs,
                rhs,
            });
        }
        if unify_sorts(ctx.ta.sort[lhs.0 as usize], CertSort::Int).is_none()
            || unify_sorts(ctx.ta.sort[rhs.0 as usize], CertSort::Int).is_none()
        {
            return Err(EGraphVerifyError::SortMismatch {
                step: step_idx,
                lhs,
                rhs,
            });
        }
        return Ok((
            CertNode::ConstInt(Int::zero()),
            CertRewriteSafety::PublicOnly,
        ));
    }
    Err(EGraphVerifyError::InvalidConstantFold {
        step: step_idx,
        lhs,
        rhs,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "boolean AC fold requires context, step coordinates, operator, totality, and literal extractor"
)]
fn eval_ac_bool(
    ctx: StepVerifyCtx<'_>,
    step_idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    op: CertAcOp,
    args: &[CertTermId],
    all_total: bool,
    bool_of: &impl Fn(CertTermId) -> Option<bool>,
) -> Result<(CertNode, CertRewriteSafety), EGraphVerifyError> {
    let is_and = op == CertAcOp::And;
    let annihilator = !is_and;
    let mut acc = is_and;
    let mut all_const = true;
    let mut has_ann = false;
    for &a in args {
        if let Some(b) = bool_of(a) {
            has_ann |= b == annihilator;
            acc = if is_and { acc && b } else { acc || b };
        } else {
            all_const = false;
        }
    }
    if all_const {
        return Ok((CertNode::ConstBool(acc), CertRewriteSafety::SecretSafe));
    }
    if has_ann
        && ctx
            .flags
            .contains_bits(CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT)
    {
        if !all_total {
            return Err(EGraphVerifyError::TotalityViolation {
                step: step_idx,
                lhs,
                rhs,
            });
        }
        return Ok((
            CertNode::ConstBool(annihilator),
            CertRewriteSafety::PublicOnly,
        ));
    }
    Err(EGraphVerifyError::InvalidConstantFold {
        step: step_idx,
        lhs,
        rhs,
    })
}

fn collect_ac_leaves(
    terms: &[CertNode],
    root: CertTermId,
    op: CertAcOp,
) -> Result<Vec<CertTermId>, EGraphVerifyError> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    let mut visits = 0usize;
    let max_visits = MAX_CERT_ARITY.saturating_mul(2);
    while let Some(cur) = stack.pop() {
        visits += 1;
        if visits > max_visits {
            return Err(EGraphVerifyError::LimitExceeded {
                field: "ac_leaves",
                count: visits,
                limit: MAX_CERT_ARITY,
            });
        }
        if let CertNode::AcMulti(cur_op, args) = &terms[cur.0 as usize]
            && *cur_op == op
        {
            let projected = out
                .len()
                .saturating_add(stack.len())
                .saturating_add(args.len());
            if projected > MAX_CERT_ARITY {
                return Err(EGraphVerifyError::LimitExceeded {
                    field: "ac_leaves",
                    count: projected,
                    limit: MAX_CERT_ARITY,
                });
            }
            for &child in args.iter().rev() {
                stack.push(child);
            }
        } else {
            out.push(cur);
        }
    }
    Ok(out)
}

fn same_multiset(a: &[CertTermId], b: &[CertTermId]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut sa = a.to_vec();
    let mut sb = b.to_vec();
    sa.sort_unstable();
    sb.sort_unstable();
    sa == sb
}

fn ac_identity_reduction_ok(
    ctx: StepVerifyCtx<'_>,
    op: CertAcOp,
    src_leaves: &[CertTermId],
    dst_leaves: &[CertTermId],
) -> bool {
    let flag_ok = match op {
        CertAcOp::Add | CertAcOp::Mul => ctx.flags.contains_bits(CertLawFlags::EXACT_INTEGER_BIT),
        CertAcOp::And | CertAcOp::Or => ctx
            .flags
            .contains_bits(CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT),
        _ => false,
    };
    if !flag_ok || dst_leaves.len() >= src_leaves.len() {
        return false;
    }
    let mut dst_counts: FastHashMap<CertTermId, usize> = FastHashMap::default();
    for &d in dst_leaves {
        *dst_counts.entry(d).or_insert(0) += 1;
    }
    let mut removed_any = false;
    for &s in src_leaves {
        if let Some(cnt) = dst_counts.get_mut(&s)
            && *cnt > 0
        {
            *cnt -= 1;
            continue;
        }
        if ctx.ta.has_wipe[s.0 as usize] || !is_ac_identity_term(ctx.terms, op, s) {
            return false;
        }
        removed_any = true;
    }
    removed_any && dst_counts.values().all(|&c| c == 0)
}

fn is_ac_identity_term(terms: &[CertNode], op: CertAcOp, tid: CertTermId) -> bool {
    match (op, &terms[tid.0 as usize]) {
        (CertAcOp::Add, CertNode::ConstInt(v)) => v.is_zero(),
        (CertAcOp::Mul, CertNode::ConstInt(v)) => v == &Int::one(),
        (CertAcOp::And, CertNode::ConstBool(true)) => true,
        (CertAcOp::Or, CertNode::ConstBool(false)) => true,
        _ => false,
    }
}

fn ac_idempotent_reduction_ok(
    ctx: StepVerifyCtx<'_>,
    op: CertAcOp,
    src_leaves: &[CertTermId],
    dst_leaves: &[CertTermId],
) -> bool {
    let ok_op = match op {
        CertAcOp::And | CertAcOp::Or | CertAcOp::BitAnd | CertAcOp::BitOr => ctx
            .flags
            .contains_bits(CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT),
        CertAcOp::Min | CertAcOp::Max | CertAcOp::SetUnion | CertAcOp::SetInter => true,
        CertAcOp::Add | CertAcOp::Mul | CertAcOp::BitXor => false,
    };
    if !ok_op || dst_leaves.len() >= src_leaves.len() {
        return false;
    }
    let (mut s_set, mut d_set) = (src_leaves.to_vec(), dst_leaves.to_vec());
    s_set.sort_unstable();
    d_set.sort_unstable();
    let keep = |t: &&CertTermId| ctx.ta.has_wipe[t.0 as usize];
    if !s_set.iter().filter(keep).eq(d_set.iter().filter(keep)) {
        return false;
    }
    s_set.dedup();
    d_set.dedup();
    s_set == d_set
}
