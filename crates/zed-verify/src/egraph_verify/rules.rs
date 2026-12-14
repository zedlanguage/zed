#![forbid(unsafe_code)]

//! Independent tiny-TCB rewrite-rule kernel verifying built-in algebraic rules
//! (`1..=30`, `100`) and policy-authorized custom `Grade::Proved` rules
//! (`R7-02a/egraph-cert`).

use zed_hash::FastHashMap;

use super::analysis::unify_sorts;
use super::custom_rules::{CustomMatchOutcome, match_custom_rule};
use super::error::EGraphVerifyError;
use super::eval::{StepVerifyCtx, check_step_safety};
use super::policy::VerifiedCustomRule;
use super::rules_match::match_builtin_rule;
use super::term::{CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, TotalityFact};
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
        if discarded_builtin_wipe(ctx.terms, &ctx.ta.has_wipe, args.rule_id, src, dst) {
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
    dst: CertTermId,
) -> bool {
    match (rule_id, &terms[src.0 as usize]) {
        (13, CertNode::CtSelect { cond, .. }) => has_wipe[cond.0 as usize],
        (14, CertNode::CtSelect { else_val, .. }) => has_wipe[else_val.0 as usize],
        (15, CertNode::CtSelect { then_val, .. }) => has_wipe[then_val.0 as usize],
        (36 | 37 | 42 | 43, CertNode::AcMulti(_, xs)) if xs.len() == 2 => {
            let sub = if xs[0] == dst { xs[1] } else { xs[0] };
            matches!(
                &terms[sub.0 as usize],
                CertNode::AcMulti(_, ys)
                    if ys.len() == 2 && has_wipe[if ys[0] == dst { ys[1] } else { ys[0] }.0 as usize]
            )
        }
        (44, CertNode::AcMulti(_, xs)) if xs.len() == 2 => {
            let x = if matches!(
                &terms[xs[1].0 as usize],
                CertNode::AcMulti(CertAcOp::BitXor, ys)
                    if ys.len() == 2 && (ys[0] == dst || ys[1] == dst)
            ) {
                xs[0]
            } else {
                xs[1]
            };
            has_wipe[x.0 as usize]
        }
        _ => false,
    }
}

fn verify_builtin_carrier_totality_and_finiteness(
    ctx: StepVerifyCtx<'_>,
    args: RuleStepArgs,
    src: CertTermId,
) -> Result<(), EGraphVerifyError> {
    let required_sort = match args.rule_id {
        1..=10 | 16 | 20..=47 | 100 => Some(CertSort::Int),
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
        (3 | 12 | 22 | 25 | 31 | 36..=40 | 42..=44, CertNode::AcMulti(_, xs)) if xs.len() == 2 => {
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
        1 | 2 | 4 | 5 | 6 | 7 | 20 | 29 | 30 | 32..=35 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::NonFloatClass,
            int_f,
        ),
        16 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::NonFloatClass,
            if forward { int_f } else { dist_f },
        ),
        3 | 31 | 36 | 37 => (
            CertRewriteSafety::PublicOnly,
            CertRuleGuard::NonFloatClass,
            int_f,
        ),
        8 | 9 | 11 | 13 => (CertRewriteSafety::SecretSafe, CertRuleGuard::Always, bit_f),
        10 | 21 | 23 | 24 | 26 | 27 | 28 | 41 | 45..=47 => (
            CertRewriteSafety::SecretSafe,
            CertRuleGuard::NonFloatClass,
            bit_f,
        ),
        22 | 25 | 38..=40 | 42..=44 => (
            CertRewriteSafety::PublicOnly,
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
