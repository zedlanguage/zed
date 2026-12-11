#![forbid(unsafe_code)]

//! Independent tiny-TCB rewrite-rule kernel verifying built-in algebraic rules
//! (`1..=19`, `100`) and policy-authorized custom `Grade::Proved` rules
//! (`R7-02a/egraph-cert`).

use zed_hash::FastHashMap;
use zed_num::{CanonF64, Int};

use super::analysis::unify_sorts;
use super::custom_rules::{CustomMatchOutcome, match_custom_rule};
use super::error::EGraphVerifyError;
use super::eval::{StepVerifyCtx, check_step_safety};
use super::policy::VerifiedCustomRule;
use super::term::{CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp, TotalityFact};
use super::types::{CertLawFlags, CertRewriteSafety, CertRuleGuard};

/// Step metadata bundled for [`verify_rule_step`].
#[derive(Clone, Copy)]
pub(crate) struct RuleStepArgs {
    pub(crate) step_idx: usize,
    pub(crate) lhs: CertTermId,
    pub(crate) rhs: CertTermId,
    pub(crate) rule_id: u32,
    pub(crate) forward: bool,
    pub(crate) claimed_safety: CertRewriteSafety,
}

#[derive(Clone, Copy)]
struct RuleMeta {
    safety: CertRewriteSafety,
    guard: CertRuleGuard,
    required_flag_bit: Option<u8>,
}

/// Independently verifies one [`super::CertJustification::Rule`] step against
/// the trusted built-in rule kernel or caller-authorized `policy.custom_rules`.
pub(crate) fn verify_rule_step(
    ctx: StepVerifyCtx<'_>,
    custom_rules: &FastHashMap<u32, &VerifiedCustomRule>,
    args: RuleStepArgs,
) -> Result<(), EGraphVerifyError> {
    if ctx.ta.has_wipe[args.lhs.0 as usize] != ctx.ta.has_wipe[args.rhs.0 as usize] {
        return Err(EGraphVerifyError::WipeElisionViolation {
            step: args.step_idx,
            lhs: args.lhs,
            rhs: args.rhs,
        });
    }
    let (src, dst) = if args.forward {
        (args.lhs, args.rhs)
    } else {
        (args.rhs, args.lhs)
    };
    if let Some(spec) = builtin_rule_meta(args.rule_id, args.forward) {
        verify_rule_guards(ctx, args, spec)?;
        if !match_builtin_rule(ctx.terms, args.rule_id, src, dst) {
            return Err(EGraphVerifyError::RuleMismatch {
                step: args.step_idx,
                rule_id: args.rule_id,
                lhs: args.lhs,
                rhs: args.rhs,
            });
        }
        verify_builtin_carrier_totality_and_finiteness(ctx, args, src)?;
        if discarded_builtin_wipe(ctx.terms, &ctx.ta.has_wipe, args.rule_id, src) {
            return Err(EGraphVerifyError::WipeElisionViolation {
                step: args.step_idx,
                lhs: args.lhs,
                rhs: args.rhs,
            });
        }
        return Ok(());
    }
    let Some(&custom) = custom_rules.get(&args.rule_id) else {
        return Err(EGraphVerifyError::UnknownRule {
            step: args.step_idx,
            rule_id: args.rule_id,
        });
    };
    let meta = RuleMeta {
        safety: custom.safety,
        guard: custom.guard,
        required_flag_bit: custom.required_flag_bit,
    };
    verify_rule_guards(ctx, args, meta)?;
    match match_custom_rule(ctx.terms, ctx.ta, custom, src, dst) {
        CustomMatchOutcome::Matched => Ok(()),
        CustomMatchOutcome::WipeElided => Err(EGraphVerifyError::WipeElisionViolation {
            step: args.step_idx,
            lhs: args.lhs,
            rhs: args.rhs,
        }),
        CustomMatchOutcome::NonTotalElided => Err(EGraphVerifyError::TotalityViolation {
            step: args.step_idx,
            lhs: args.lhs,
            rhs: args.rhs,
        }),
        CustomMatchOutcome::NonFiniteElided => Err(EGraphVerifyError::NonFiniteFloatViolation {
            step: args.step_idx,
            lhs: args.lhs,
            rhs: args.rhs,
        }),
        CustomMatchOutcome::NoMatch => Err(EGraphVerifyError::RuleMismatch {
            step: args.step_idx,
            rule_id: args.rule_id,
            lhs: args.lhs,
            rhs: args.rhs,
        }),
    }
}

fn discarded_builtin_wipe(
    terms: &[CertNode],
    has_wipe: &[bool],
    rule_id: u32,
    src: CertTermId,
) -> bool {
    match (rule_id, &terms[src.0 as usize]) {
        (13, CertNode::CtSelect { cond, .. }) => has_wipe[cond.0 as usize],
        (14, CertNode::CtSelect { else_val, .. }) => has_wipe[else_val.0 as usize],
        (15, CertNode::CtSelect { then_val, .. }) => has_wipe[then_val.0 as usize],
        _ => false,
    }
}

fn verify_builtin_carrier_totality_and_finiteness(
    ctx: StepVerifyCtx<'_>,
    args: RuleStepArgs,
    src: CertTermId,
) -> Result<(), EGraphVerifyError> {
    let required_sort = match args.rule_id {
        1..=10 | 16 | 100 => Some(CertSort::Int),
        11 | 12 => Some(CertSort::Bool),
        17..=19 => Some(CertSort::F64),
        _ => None,
    };
    if let Some(req) = required_sort {
        let ls = ctx.uf.class_sort(args.lhs);
        let rs = ctx.uf.class_sort(args.rhs);
        if unify_sorts(ls, req).is_none() || unify_sorts(rs, req).is_none() {
            return Err(EGraphVerifyError::SortMismatch {
                step: args.step_idx,
                lhs: args.lhs,
                rhs: args.rhs,
            });
        }
    }
    let discarded_may_fault = match (args.rule_id, &ctx.terms[src.0 as usize]) {
        (3 | 12, CertNode::AcMulti(_, xs)) if xs.len() == 2 => {
            ctx.ta.totality[xs[0].0 as usize] == TotalityFact::MayFault
                || ctx.ta.totality[xs[1].0 as usize] == TotalityFact::MayFault
        }
        (4 | 19, CertNode::Binary(CertBinOp::Sub, a, _)) => {
            ctx.ta.totality[a.0 as usize] == TotalityFact::MayFault
        }
        (10, CertNode::AcMulti(CertAcOp::BitXor, xs)) if xs.len() == 2 => {
            ctx.ta.totality[xs[0].0 as usize] == TotalityFact::MayFault
        }
        (13, CertNode::CtSelect { cond, .. }) => {
            ctx.ta.totality[cond.0 as usize] == TotalityFact::MayFault
        }
        (14, CertNode::CtSelect { else_val, .. }) => {
            ctx.ta.totality[else_val.0 as usize] == TotalityFact::MayFault
        }
        (15, CertNode::CtSelect { then_val, .. }) => {
            ctx.ta.totality[then_val.0 as usize] == TotalityFact::MayFault
        }
        _ => false,
    };
    if discarded_may_fault {
        return Err(EGraphVerifyError::TotalityViolation {
            step: args.step_idx,
            lhs: args.lhs,
            rhs: args.rhs,
        });
    }
    if args.rule_id == 19
        && let CertNode::Binary(CertBinOp::Sub, a, _) = ctx.terms[src.0 as usize]
        && ctx.ta.may_be_nan_or_inf[a.0 as usize]
    {
        return Err(EGraphVerifyError::NonFiniteFloatViolation {
            step: args.step_idx,
            lhs: args.lhs,
            rhs: args.rhs,
        });
    }
    Ok(())
}

fn builtin_rule_meta(rule_id: u32, forward: bool) -> Option<RuleMeta> {
    let int_f = Some(CertLawFlags::EXACT_INTEGER_BIT);
    let bit_f = Some(CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT);
    let flt_f = Some(CertLawFlags::APPROX_OR_REALS_BIT);
    let dist_f = Some(CertLawFlags::DISTRIBUTIVE_BIT);
    let (safety, guard, required_flag_bit) = match rule_id {
        1 | 2 | 4 | 5 | 6 | 7 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::NonFloatClass,
            int_f,
        ),
        16 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::NonFloatClass,
            if forward { int_f } else { dist_f },
        ),
        3 => (
            CertRewriteSafety::PublicOnly,
            CertRuleGuard::NonFloatClass,
            int_f,
        ),
        8 | 9 | 11 | 13 => (CertRewriteSafety::SecretSafe, CertRuleGuard::Always, bit_f),
        10 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::NonFloatClass,
            bit_f,
        ),
        12 | 14 | 15 => (CertRewriteSafety::PublicOnly, CertRuleGuard::Always, bit_f),
        17..=19 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::FloatClassOnly,
            flt_f,
        ),
        100 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::NonFloatClass,
            dist_f,
        ),
        _ => return None,
    };
    Some(RuleMeta {
        safety,
        guard,
        required_flag_bit,
    })
}

fn verify_rule_guards(
    ctx: StepVerifyCtx<'_>,
    args: RuleStepArgs,
    meta: RuleMeta,
) -> Result<(), EGraphVerifyError> {
    if let Some(bit) = meta.required_flag_bit
        && !ctx.flags.contains_bits(bit)
    {
        return Err(EGraphVerifyError::UnauthorizedLawFlags {
            requested: bit,
            permitted: ctx.flags.bits(),
        });
    }
    let effective_safety = if args.claimed_safety > meta.safety {
        args.claimed_safety
    } else {
        meta.safety
    };
    check_step_safety(ctx, args.step_idx, args.lhs, args.rhs, effective_safety)?;
    let any_float = ctx.ta.float_tainted[args.lhs.0 as usize]
        || ctx.ta.float_tainted[args.rhs.0 as usize]
        || ctx.uf.class_float(args.lhs)
        || ctx.uf.class_float(args.rhs);
    let any_wipe = ctx.ta.has_wipe[args.lhs.0 as usize] || ctx.ta.has_wipe[args.rhs.0 as usize];
    match meta.guard {
        CertRuleGuard::Always => Ok(()),
        CertRuleGuard::NonFloatClass if any_float => Err(EGraphVerifyError::FloatTaintViolation {
            step: args.step_idx,
            lhs: args.lhs,
            rhs: args.rhs,
        }),
        CertRuleGuard::FloatClassOnly if !any_float => {
            Err(EGraphVerifyError::FloatTaintViolation {
                step: args.step_idx,
                lhs: args.lhs,
                rhs: args.rhs,
            })
        }
        CertRuleGuard::NoWipeInMatched if any_wipe => {
            Err(EGraphVerifyError::WipeElisionViolation {
                step: args.step_idx,
                lhs: args.lhs,
                rhs: args.rhs,
            })
        }
        CertRuleGuard::NonFloatClass
        | CertRuleGuard::FloatClassOnly
        | CertRuleGuard::NoWipeInMatched => Ok(()),
    }
}

fn match_builtin_rule(terms: &[CertNode], rule_id: u32, src: CertTermId, dst: CertTermId) -> bool {
    match rule_id {
        1 => match_ac2_const_to_var(
            terms,
            src,
            dst,
            CertAcOp::Add,
            |n| matches!(n, CertNode::ConstInt(v) if v.is_zero()),
        ),
        2 => match_ac2_const_to_var(
            terms,
            src,
            dst,
            CertAcOp::Mul,
            |n| matches!(n, CertNode::ConstInt(v) if v == &Int::one()),
        ),
        3 => match_ac2_const_to_const(
            terms,
            src,
            dst,
            CertAcOp::Mul,
            |n| matches!(n, CertNode::ConstInt(v) if v.is_zero()),
        ),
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
        100 => match_distribute_pair(terms, src, dst),
        _ => false,
    }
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
