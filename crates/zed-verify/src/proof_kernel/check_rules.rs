//! Rule checkers for `#rewrite`, `#cases`, `#induction`, and `#use`.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::proof_kernel::MAX_CASE_ARMS;
use crate::proof_kernel::check::{CheckState, Work};
use crate::proof_kernel::error::ProofError;
use crate::proof_kernel::expr::{BinOp, ProofExpr, ProofVal};
use crate::proof_kernel::hash::collect_free_vars;
use crate::proof_kernel::linear_bind::{
    hyps_justify_finite_atoms, hyps_justify_int_range, is_nonneg_guard,
};
use crate::proof_kernel::rewrite::{rewrite_at_path, subst_expr};
use crate::proof_kernel::term::{CaseArm, CaseDomain, LawId, ProofPath, ProofTerm, RewriteDir};

pub(crate) fn check_rewrite(
    state: &mut CheckState<'_>,
    goal: &ProofExpr,
    rule: LawId,
    direction: RewriteDir,
    at: &ProofPath,
    bindings: &[(SymId, ProofExpr)],
) -> Result<(), ProofError> {
    let law = state
        .ctx
        .get(rule)
        .ok_or(ProofError::UnknownLaw { law: rule })?;
    let bind_map = build_rewrite_bindings(rule, law.binders(), bindings)?;
    for (index, prem) in law.premises().iter().enumerate() {
        let inst_prem = subst_expr(prem, &bind_map)?;
        if !state.has_hyp(&inst_prem) {
            return Err(ProofError::UnsatisfiedLawPremise { law: rule, index });
        }
    }
    let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = law.conclusion()
    else {
        return Err(ProofError::RewriteLawNotEquality { law: rule });
    };
    let inst_lhs = subst_expr(lhs, &bind_map)?;
    let inst_rhs = subst_expr(rhs, &bind_map)?;
    let (pat, repl) = match direction {
        RewriteDir::LeftToRight => (&inst_lhs, &inst_rhs),
        RewriteDir::RightToLeft => (&inst_rhs, &inst_lhs),
    };
    let rewritten = rewrite_at_path(goal, at, pat, repl)?;
    if !is_discharged(&rewritten, state) {
        return Err(ProofError::RewriteNotDischarged);
    }
    state.law_deps.insert(rule);
    state.lower_grade(law.grade());
    Ok(())
}

fn build_rewrite_bindings(
    rule: LawId,
    binders: &[SymId],
    bindings: &[(SymId, ProofExpr)],
) -> Result<FastHashMap<SymId, ProofExpr>, ProofError> {
    let mut map: FastHashMap<SymId, ProofExpr> =
        FastHashMap::with_capacity_and_hasher(bindings.len(), Default::default());
    for (sym, expr) in bindings {
        if map.insert(*sym, expr.clone()).is_some() {
            return Err(ProofError::DuplicateBinder { var: *sym });
        }
    }
    if map.len() != binders.len() || !binders.iter().all(|b| map.contains_key(b)) {
        return Err(ProofError::RewriteBindingsMismatch { law: rule });
    }
    Ok(map)
}

fn is_discharged(expr: &ProofExpr, state: &CheckState<'_>) -> bool {
    if *expr == ProofExpr::bool_lit(true) || state.has_hyp(expr) {
        return true;
    }
    matches!(
        expr,
        ProofExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } if lhs == rhs
    )
}

pub(crate) fn check_cases<'a>(
    state: &CheckState<'a>,
    goal: ProofExpr,
    on: &'a ProofExpr,
    domain: &CaseDomain,
    arms: &'a [CaseArm],
    work: &mut Vec<Work<'a>>,
) -> Result<(), ProofError> {
    let expected_vals = expected_case_values(&state.hyps, on, domain)?;
    if arms.len() != expected_vals.len() {
        return Err(ProofError::NonExhaustiveCases);
    }
    let mut covered: FastHashSet<&ProofVal> =
        FastHashSet::with_capacity_and_hasher(arms.len(), Default::default());
    for arm in arms {
        if !expected_vals.contains(&arm.value) || !covered.insert(&arm.value) {
            return Err(ProofError::NonExhaustiveCases);
        }
    }
    work.push(Work::CasesArm {
        on,
        is_bool: matches!(domain, CaseDomain::Bool),
        goal,
        arms,
        idx: 0,
    });
    Ok(())
}

fn expected_case_values(
    hyps: &[ProofExpr],
    on: &ProofExpr,
    domain: &CaseDomain,
) -> Result<FastHashSet<ProofVal>, ProofError> {
    match domain {
        CaseDomain::Bool => {
            let mut set = FastHashSet::with_capacity_and_hasher(2, Default::default());
            set.insert(ProofVal::Bool(false));
            set.insert(ProofVal::Bool(true));
            Ok(set)
        }
        CaseDomain::FiniteAtoms(atoms) => {
            if atoms.is_empty() || atoms.len() > MAX_CASE_ARMS {
                return Err(ProofError::UnjustifiedCaseDomain);
            }
            let mut allowed =
                FastHashSet::with_capacity_and_hasher(atoms.len(), Default::default());
            let mut vals = FastHashSet::with_capacity_and_hasher(atoms.len(), Default::default());
            for &a in atoms {
                if !allowed.insert(a) {
                    return Err(ProofError::UnjustifiedCaseDomain);
                }
                vals.insert(ProofVal::Atom(a));
            }
            if !hyps_justify_finite_atoms(hyps, on, &allowed) {
                return Err(ProofError::UnjustifiedCaseDomain);
            }
            Ok(vals)
        }
        CaseDomain::IntRange { lo, hi } => {
            if lo > hi {
                return Err(ProofError::UnjustifiedCaseDomain);
            }
            let span = hi.sub(lo).add(&Int::one());
            let Some(count_i64) = span.as_small() else {
                return Err(ProofError::UnjustifiedCaseDomain);
            };
            if count_i64 < 1
                || count_i64 > MAX_CASE_ARMS as i64
                || !hyps_justify_int_range(hyps, on, lo, hi)
            {
                return Err(ProofError::UnjustifiedCaseDomain);
            }
            let count = usize::try_from(count_i64).unwrap_or(0);
            let mut vals = FastHashSet::with_capacity_and_hasher(count, Default::default());
            let mut cur = lo.clone();
            let one = Int::one();
            for _ in 0..count {
                vals.insert(ProofVal::Int(cur.clone()));
                cur = cur.add(&one);
            }
            Ok(vals)
        }
    }
}

pub(crate) fn check_induction<'a>(
    state: &mut CheckState<'a>,
    goal: &ProofExpr,
    on: SymId,
    base: &'a ProofTerm,
    step: &'a ProofTerm,
    work: &mut Vec<Work<'a>>,
) -> Result<(), ProofError> {
    let (body, guard_from_goal) = match goal {
        ProofExpr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
        } if is_nonneg_guard(lhs, on) => (rhs.as_ref(), Some(lhs.as_ref().clone())),
        _ => (goal, None),
    };

    let mut has_hyp_guard = false;
    for h in &state.hyps {
        if is_nonneg_guard(h, on) {
            has_hyp_guard = true;
            continue;
        }
        let mut fvs = FastHashSet::default();
        collect_free_vars(h, &mut fvs);
        if fvs.contains(&on) {
            return Err(ProofError::InvalidInduction { on });
        }
    }
    if guard_from_goal.is_none() && !has_hyp_guard {
        return Err(ProofError::InvalidInduction { on });
    }

    let mut zero_bind = FastHashMap::with_capacity_and_hasher(1, Default::default());
    zero_bind.insert(on, ProofExpr::int_lit(0));
    let base_goal = subst_expr(body, &zero_bind)?;

    let mut succ_bind = FastHashMap::with_capacity_and_hasher(1, Default::default());
    succ_bind.insert(
        on,
        ProofExpr::binary(BinOp::Add, ProofExpr::Var(on), ProofExpr::int_lit(1)),
    );
    let step_goal = subst_expr(body, &succ_bind)?;

    let hidden = state.remove_matching_hyps(|h| is_nonneg_guard(h, on));
    let guard_expr = guard_from_goal
        .unwrap_or_else(|| ProofExpr::binary(BinOp::Ge, ProofExpr::Var(on), ProofExpr::int_lit(0)));

    if !hidden.is_empty() {
        work.push(Work::RestoreHidden(hidden));
    }
    work.push(Work::PopHyps(2));
    work.push(Work::Verify {
        goal: step_goal,
        proof: step,
    });
    work.push(Work::PushHyps(vec![guard_expr, body.clone()]));
    work.push(Work::Verify {
        goal: base_goal,
        proof: base,
    });
    Ok(())
}

pub(crate) fn check_use(
    state: &mut CheckState<'_>,
    goal: &ProofExpr,
    rule: LawId,
    args: &[ProofExpr],
) -> Result<(), ProofError> {
    let law = state
        .ctx
        .get(rule)
        .ok_or(ProofError::UnknownLaw { law: rule })?;
    if args.len() != law.binders().len() {
        return Err(ProofError::LawArityMismatch {
            law: rule,
            expected: law.binders().len(),
            found: args.len(),
        });
    }
    let mut bind_map: FastHashMap<SymId, ProofExpr> =
        FastHashMap::with_capacity_and_hasher(args.len(), Default::default());
    for (&binder, arg) in law.binders().iter().zip(args.iter()) {
        bind_map.insert(binder, arg.clone());
    }
    let inst_full = subst_expr(law.full_prop(), &bind_map)?;
    if &inst_full == goal {
        state.law_deps.insert(rule);
        state.lower_grade(law.grade());
        return Ok(());
    }
    let inst_conc = subst_expr(law.conclusion(), &bind_map)?;
    if &inst_conc != goal {
        return Err(ProofError::UseGoalMismatch { law: rule });
    }
    for (index, prem) in law.premises().iter().enumerate() {
        let inst_prem = subst_expr(prem, &bind_map)?;
        if !state.has_hyp(&inst_prem) {
            return Err(ProofError::UnsatisfiedLawPremise { law: rule, index });
        }
    }
    state.law_deps.insert(rule);
    state.lower_grade(law.grade());
    Ok(())
}
