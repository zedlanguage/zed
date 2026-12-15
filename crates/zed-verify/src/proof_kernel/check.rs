//! Strictly iterative worklist driver for the sealed LCF proof kernel.

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};

use crate::Grade;
use crate::proof_kernel::MAX_PROOF_STEPS;
use crate::proof_kernel::check_rules::{check_cases, check_induction, check_rewrite, check_use};
use crate::proof_kernel::context::{LawContext, THEOREM_HASH_TAG, Theorem, grade_tag};
use crate::proof_kernel::error::ProofError;
use crate::proof_kernel::eval::eval_exhaustive;
use crate::proof_kernel::expr::{BinOp, ProofExpr, ProofVal, UnOp};
use crate::proof_kernel::hash::expr_digest;
use crate::proof_kernel::linear_bind::verify_domain_step;
use crate::proof_kernel::reflect::run_reflect_proc;
use crate::proof_kernel::term::{CaseArm, ChainKind, LawId, ProofTerm};

pub(crate) enum Work<'a> {
    Verify {
        goal: ProofExpr,
        proof: &'a ProofTerm,
    },
    PopHyps(usize),
    PushHyps(Vec<ProofExpr>),
    RestoreHidden(Vec<(usize, ProofExpr)>),
    ChainStep {
        kind: ChainKind,
        claims: &'a [ProofExpr],
        steps: &'a [ProofTerm],
        idx: usize,
    },
    CasesArm {
        on: &'a ProofExpr,
        is_bool: bool,
        goal: ProofExpr,
        arms: &'a [CaseArm],
        idx: usize,
    },
}

pub(crate) struct CheckState<'a> {
    pub(crate) ctx: &'a LawContext,
    pub(crate) hyps: Vec<ProofExpr>,
    hyp_counts: FastHashMap<ProofExpr, u32>,
    grade: Grade,
    pub(crate) law_deps: FastHashSet<LawId>,
}

impl<'a> CheckState<'a> {
    fn new(ctx: &'a LawContext) -> Self {
        Self {
            ctx,
            hyps: Vec::new(),
            hyp_counts: FastHashMap::default(),
            grade: Grade::Proved,
            law_deps: FastHashSet::default(),
        }
    }

    pub(crate) fn push_hyp(&mut self, hyp: ProofExpr) {
        *self.hyp_counts.entry(hyp.clone()).or_insert(0) += 1;
        self.hyps.push(hyp);
    }

    fn pop_hyps(&mut self, count: usize) {
        for _ in 0..count {
            if let Some(h) = self.hyps.pop()
                && let Some(c) = self.hyp_counts.get_mut(&h)
            {
                *c -= 1;
                if *c == 0 {
                    self.hyp_counts.remove(&h);
                }
            }
        }
    }

    pub(crate) fn has_hyp(&self, expr: &ProofExpr) -> bool {
        self.hyp_counts.contains_key(expr)
    }

    pub(crate) fn lower_grade(&mut self, sub: Grade) {
        self.grade = self.grade.min(sub.min(Grade::Proved));
    }

    /// Removes every hypothesis matching `pred`, returning each one with its
    /// original stack index so [`Self::restore_hidden_hyps`] can put it back
    /// in place.
    pub(crate) fn remove_matching_hyps(
        &mut self,
        pred: impl Fn(&ProofExpr) -> bool,
    ) -> Vec<(usize, ProofExpr)> {
        let mut kept = Vec::with_capacity(self.hyps.len());
        let mut removed = Vec::new();
        for (index, h) in std::mem::take(&mut self.hyps).into_iter().enumerate() {
            if pred(&h) {
                if let Some(c) = self.hyp_counts.get_mut(&h) {
                    *c -= 1;
                    if *c == 0 {
                        self.hyp_counts.remove(&h);
                    }
                }
                removed.push((index, h));
            } else {
                kept.push(h);
            }
        }
        self.hyps = kept;
        removed
    }

    /// Re-inserts hypotheses hidden by [`Self::remove_matching_hyps`] at their
    /// original stack indices (ascending), so every enclosing `PopHyps` still
    /// pops exactly the hypotheses its own scope pushed.
    fn restore_hidden_hyps(&mut self, hidden: Vec<(usize, ProofExpr)>) {
        let mut merged = Vec::with_capacity(self.hyps.len() + hidden.len());
        let mut kept = std::mem::take(&mut self.hyps).into_iter();
        for (index, hyp) in hidden {
            while merged.len() < index
                && let Some(h) = kept.next()
            {
                merged.push(h);
            }
            *self.hyp_counts.entry(hyp.clone()).or_insert(0) += 1;
            merged.push(hyp);
        }
        merged.extend(kept);
        self.hyps = merged;
    }
}

/// Verifies `proof` against `goal` under `ctx` using a strictly iterative worklist.
pub(crate) fn verify_proof(
    ctx: &LawContext,
    goal: &ProofExpr,
    proof: &ProofTerm,
) -> Result<Theorem, ProofError> {
    let mut state = CheckState::new(ctx);
    let mut work = vec![Work::Verify {
        goal: goal.clone(),
        proof,
    }];
    let mut steps_used: u64 = 0;

    while let Some(item) = work.pop() {
        if steps_used >= MAX_PROOF_STEPS {
            return Err(ProofError::EvalFailed {
                reason: "proof verification step budget exceeded",
            });
        }
        steps_used += 1;
        match item {
            Work::Verify { goal, proof } => step_verify(&mut state, goal, proof, &mut work)?,
            other => step_control_work(&mut state, other, &mut work),
        }
    }

    let mut law_deps: Vec<LawId> = state.law_deps.into_iter().collect();
    law_deps.sort_unstable();
    let digest = compute_theorem_digest(ctx, goal, state.grade, &law_deps);
    Ok(Theorem::seal(goal.clone(), state.grade, digest, law_deps))
}

fn step_control_work<'a>(state: &mut CheckState<'a>, item: Work<'a>, work: &mut Vec<Work<'a>>) {
    match item {
        Work::Verify { .. } => {}
        Work::PopHyps(n) => state.pop_hyps(n),
        Work::PushHyps(hs) => {
            for h in hs {
                state.push_hyp(h);
            }
        }
        Work::RestoreHidden(hidden) => state.restore_hidden_hyps(hidden),
        Work::ChainStep {
            kind,
            claims,
            steps,
            idx,
        } => {
            if idx + 1 < steps.len() {
                work.push(Work::ChainStep {
                    kind,
                    claims,
                    steps,
                    idx: idx + 1,
                });
            }
            let step_goal =
                ProofExpr::binary(chain_op(kind), claims[idx].clone(), claims[idx + 1].clone());
            work.push(Work::Verify {
                goal: step_goal,
                proof: &steps[idx],
            });
        }
        Work::CasesArm {
            on,
            is_bool,
            goal,
            arms,
            idx,
        } => {
            let arm = &arms[idx];
            let hyp = case_arm_hypothesis(on, is_bool, &arm.value);
            if idx + 1 < arms.len() {
                work.push(Work::CasesArm {
                    on,
                    is_bool,
                    goal: goal.clone(),
                    arms,
                    idx: idx + 1,
                });
            }
            work.push(Work::PopHyps(1));
            work.push(Work::Verify {
                goal,
                proof: &arm.proof,
            });
            state.push_hyp(hyp);
        }
    }
}

fn step_verify<'a>(
    state: &mut CheckState<'a>,
    goal: ProofExpr,
    proof: &'a ProofTerm,
    work: &mut Vec<Work<'a>>,
) -> Result<(), ProofError> {
    match proof {
        ProofTerm::Eval {
            domains,
            max_points,
        } => eval_exhaustive(domains, *max_points, &state.hyps, &goal),
        ProofTerm::Domain {
            var_map,
            problem,
            cert,
        } => verify_domain_step(var_map, problem, cert, &state.hyps, &goal),
        ProofTerm::Rewrite {
            rule,
            direction,
            at,
            bindings,
        } => check_rewrite(state, &goal, *rule, *direction, at, bindings),
        ProofTerm::Chain {
            kind,
            claims,
            steps,
        } => check_chain(&goal, *kind, claims, steps, work),
        ProofTerm::Cases { on, domain, arms } => check_cases(state, goal, on, domain, arms, work),
        ProofTerm::Induction { on, base, step } => {
            check_induction(state, &goal, *on, base, step, work)
        }
        ProofTerm::Use { rule, args } => check_use(state, &goal, *rule, args),
        ProofTerm::Implies { assume, then } => check_implies(state, goal, assume, then, work),
        ProofTerm::Reflect {
            sound,
            formula,
            formula_digest,
        } => check_reflect(state, &goal, *sound, formula, *formula_digest),
        ProofTerm::Assume { why } => {
            if why.trim().is_empty() {
                return Err(ProofError::EmptyAssumeReason);
            }
            state.lower_grade(Grade::Assumed);
            Ok(())
        }
    }
}

fn check_chain<'a>(
    goal: &ProofExpr,
    kind: ChainKind,
    claims: &'a [ProofExpr],
    steps: &'a [ProofTerm],
    work: &mut Vec<Work<'a>>,
) -> Result<(), ProofError> {
    if steps.is_empty() || claims.len() != steps.len() + 1 {
        return Err(ProofError::InvalidChainStructure);
    }
    if (steps.len() as u64) > MAX_PROOF_STEPS {
        return Err(ProofError::EvalFailed {
            reason: "proof verification step budget exceeded",
        });
    }
    let expected_op = chain_op(kind);
    let ProofExpr::Binary { op, lhs, rhs } = goal else {
        return Err(ProofError::ChainGoalMismatch);
    };
    let (Some(first), Some(last)) = (claims.first(), claims.last()) else {
        return Err(ProofError::InvalidChainStructure);
    };
    if *op != expected_op || lhs.as_ref() != first || rhs.as_ref() != last {
        return Err(ProofError::ChainGoalMismatch);
    }
    work.push(Work::ChainStep {
        kind,
        claims,
        steps,
        idx: 0,
    });
    Ok(())
}

const fn chain_op(kind: ChainKind) -> BinOp {
    match kind {
        ChainKind::Equality => BinOp::Eq,
        ChainKind::Implication => BinOp::Implies,
    }
}

fn case_arm_hypothesis(on: &ProofExpr, is_bool: bool, val: &ProofVal) -> ProofExpr {
    if is_bool {
        match val {
            ProofVal::Bool(true) => on.clone(),
            _ => ProofExpr::unary(UnOp::Not, on.clone()),
        }
    } else {
        ProofExpr::eq(on.clone(), ProofExpr::Val(val.clone()))
    }
}

fn check_implies<'a>(
    state: &mut CheckState<'a>,
    mut goal: ProofExpr,
    assume: &ProofExpr,
    then: &'a ProofTerm,
    work: &mut Vec<Work<'a>>,
) -> Result<(), ProofError> {
    let ProofExpr::Binary {
        op: BinOp::Implies,
        lhs,
        rhs,
    } = &mut goal
    else {
        return Err(ProofError::ImpliesGoalMismatch);
    };
    if lhs.as_ref() != assume {
        return Err(ProofError::ImpliesGoalMismatch);
    }
    let hyp = std::mem::replace(lhs.as_mut(), ProofExpr::bool_lit(false));
    let next_goal = std::mem::replace(rhs.as_mut(), ProofExpr::bool_lit(false));
    work.push(Work::PopHyps(1));
    work.push(Work::Verify {
        goal: next_goal,
        proof: then,
    });
    state.push_hyp(hyp);
    Ok(())
}

fn check_reflect(
    state: &mut CheckState<'_>,
    goal: &ProofExpr,
    sound: LawId,
    formula: &ProofExpr,
    formula_digest: Digest,
) -> Result<(), ProofError> {
    let law = state
        .ctx
        .get(sound)
        .ok_or(ProofError::UnknownLaw { law: sound })?;
    if law.grade() < Grade::Proved {
        return Err(ProofError::ReflectSoundnessNotProved {
            law: sound,
            grade: law.grade(),
        });
    }
    let proc = state
        .ctx
        .reflect_proc(sound)
        .ok_or(ProofError::ReflectNotBound { law: sound })?;
    let actual = expr_digest(formula);
    if actual != formula_digest {
        return Err(ProofError::ReflectDigestMismatch {
            expected: formula_digest,
            actual,
        });
    }
    if formula != goal {
        return Err(ProofError::ReflectFormulaGoalMismatch);
    }
    if !run_reflect_proc(proc, formula) {
        return Err(ProofError::ReflectDecisionFalse);
    }
    state.law_deps.insert(sound);
    state.lower_grade(law.grade());
    Ok(())
}

fn compute_theorem_digest(
    ctx: &LawContext,
    prop: &ProofExpr,
    grade: Grade,
    law_deps: &[LawId],
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(THEOREM_HASH_TAG);
    h.write_digest(expr_digest(prop));
    h.write_tag(grade_tag(grade));
    h.write_u64(law_deps.len() as u64);
    for &id in law_deps {
        h.write_u64(u64::from(id.0));
        if let Some(law) = ctx.get(id) {
            h.write_digest(law.digest());
        }
    }
    h.finish()
}
