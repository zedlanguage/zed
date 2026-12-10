//! `ProofExpr` lowering, substitution, contradiction extraction, and
//! Omega/Presburger + Farkas discharge execution for Layer-4 contracts.

#![forbid(unsafe_code)]

use zed_check::contracts::target_requirement;
use zed_check::lit::eval_const_int;
use zed_domains::Interval;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp as AstOp, Expr, ExprId, Param, TypeId, UnaryOp};
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, KernelOmegaOutcome, LawContext,
    LinearProblem, LinearWitness, ObligationBinder, OmegaVerdict, OmegaWorkBudget, ProofExpr,
    ProofTerm, ProofVal, RungId, UnOp, VarDomain, discharge_obligation, expr_digest,
    linear_witness_digest, prove_omega_contradiction, prove_presburger_with_kernel,
};

use super::callsites::require_predicate;
use super::linear_ast::{
    DefGuard, ast_conj_to_linear_rows, extract_negated_contradiction_rows, int_param_domains,
    peel_ast_implies, peel_expr,
};
use super::{
    DischargedCert, DischargedObligation, ObligationOwner, verify_linear_certificate,
    verify_omega_certificate,
};

/// Iteratively translates a linear integer / boolean AST expression to `(ProofExpr, used_any_var)`.
pub(crate) fn ast_to_proof_expr(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    allowed_vars: &FastHashSet<SymId>,
    guard: Option<&DefGuard<'_>>,
) -> Option<(ProofExpr, bool)> {
    enum Step {
        Visit(ExprId),
        Unary(UnOp),
        Binary(BinOp),
    }
    let mut work = vec![Step::Visit(root)];
    let mut vals = Vec::new();
    let mut used_var = false;
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(raw) => {
                let id = peel_expr(ast, raw);
                match ast.expr(id)? {
                    Expr::Int(_) => vals.push(ProofExpr::Val(ProofVal::Int(eval_const_int(
                        ast, interner, id,
                    )?))),
                    Expr::Name(sym) if allowed_vars.contains(sym) => {
                        if guard.is_some_and(|g| !g.check_name(id, *sym)) {
                            return None;
                        }
                        vals.push(ProofExpr::var(*sym));
                        used_var = true;
                    }
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        operand,
                    } => {
                        work.extend([Step::Unary(UnOp::Neg), Step::Visit(*operand)]);
                    }
                    Expr::Binary {
                        op: AstOp::Mul,
                        lhs,
                        rhs,
                    } if eval_const_int(ast, interner, *lhs).is_none()
                        && eval_const_int(ast, interner, *rhs).is_none() =>
                    {
                        return None;
                    }
                    Expr::Binary { op, lhs, rhs } => {
                        let bop = map_bin_op(*op)?;
                        work.extend([Step::Binary(bop), Step::Visit(*rhs), Step::Visit(*lhs)]);
                    }
                    _ => return None,
                }
            }
            Step::Unary(op) => {
                let operand = vals.pop()?;
                vals.push(ProofExpr::unary(op, operand));
            }
            Step::Binary(op) => {
                let (rhs, lhs) = (vals.pop()?, vals.pop()?);
                vals.push(ProofExpr::binary(op, lhs, rhs));
            }
        }
    }
    vals.pop().map(|e| (e, used_var))
}

const fn map_bin_op(op: AstOp) -> Option<BinOp> {
    match op {
        AstOp::Ge => Some(BinOp::Ge),
        AstOp::Gt => Some(BinOp::Gt),
        AstOp::Le => Some(BinOp::Le),
        AstOp::Lt => Some(BinOp::Lt),
        AstOp::Eq => Some(BinOp::Eq),
        AstOp::Add => Some(BinOp::Add),
        AstOp::Sub => Some(BinOp::Sub),
        AstOp::Mul => Some(BinOp::Mul),
        AstOp::And => Some(BinOp::And),
        _ => None,
    }
}

/// Iteratively substitutes formal parameter variables in `root` using `subst`.
pub(crate) fn subst_proof_expr(
    root: &ProofExpr,
    subst: &FastHashMap<SymId, ProofExpr>,
) -> ProofExpr {
    enum Step<'a> {
        Visit(&'a ProofExpr),
        Unary(UnOp),
        Binary(BinOp),
    }
    let mut work = vec![Step::Visit(root)];
    let mut vals: Vec<ProofExpr> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(node) => match node {
                ProofExpr::Var(sym) => {
                    let replacement = match subst.get(sym) {
                        Some(expr) => expr.clone(),
                        None => ProofExpr::var(*sym),
                    };
                    vals.push(replacement);
                }
                ProofExpr::Unary { op, arg } => {
                    work.extend([Step::Unary(*op), Step::Visit(arg)]);
                }
                ProofExpr::Binary { op, lhs, rhs } => {
                    work.extend([Step::Binary(*op), Step::Visit(rhs), Step::Visit(lhs)]);
                }
                other => vals.push(other.clone()),
            },
            Step::Unary(op) => {
                if let Some(arg) = vals.pop() {
                    vals.push(ProofExpr::unary(op, arg));
                }
            }
            Step::Binary(op) => {
                if let (Some(rhs), Some(lhs)) = (vals.pop(), vals.pop()) {
                    vals.push(ProofExpr::binary(op, lhs, rhs));
                }
            }
        }
    }
    match vals.pop() {
        Some(expr) => expr,
        None => root.clone(),
    }
}

/// Splits conjunctions and equalities into atomic linear inequality goals.
pub(crate) fn split_linear_goals(root: ProofExpr) -> Vec<ProofExpr> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match &node {
            ProofExpr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => {
                stack.push((**rhs).clone());
                stack.push((**lhs).clone());
            }
            ProofExpr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } => {
                out.push(ProofExpr::le((**lhs).clone(), (**rhs).clone()));
                out.push(ProofExpr::le((**rhs).clone(), (**lhs).clone()));
            }
            _ => out.push(node),
        }
    }
    out
}

/// Extracts a canonical Farkas linear-contradiction [`LinearProblem`] (`goal: None`)
/// from a surface obligation AST expression (either `!(C_1 && ...)` or `L_1 || ...`)
/// combined with its owner's integer parameter domains and `@require` premises.
#[must_use]
pub fn extract_contradiction_problem(
    ast: &AstArena,
    interner: &Interner,
    params: &[Param],
    annots: &[Annot],
    expr: ExprId,
    member_bound: Option<&(TypeId, Interval)>,
) -> Option<LinearProblem> {
    let (vars, _, mut premises) = int_param_domains(ast, interner, params, member_bound);
    if vars.is_empty() {
        return None;
    }
    let var_idx: FastHashMap<SymId, u32> = vars
        .iter()
        .enumerate()
        .map(|(i, &s)| (s, i as u32))
        .collect();
    for annot in annots {
        if interner.resolve(annot.name) == Some("require")
            && target_requirement(ast, interner, annot).is_none()
        {
            let pred = require_predicate(annot)?;
            if !matches!(ast.expr(peel_expr(ast, pred)), Some(Expr::Bool(true))) {
                let (rows, _) = ast_conj_to_linear_rows(ast, interner, pred, &var_idx)?;
                premises.extend(rows);
            }
        }
    }
    let (extra_prems, target) = peel_ast_implies(ast, interner, expr);
    for ep in extra_prems {
        let (rows, _) = ast_conj_to_linear_rows(ast, interner, ep, &var_idx)?;
        premises.extend(rows);
    }
    let target = peel_expr(ast, target);
    if matches!(ast.expr(target), Some(Expr::Bool(false))) {
        if premises.is_empty() {
            return None;
        }
    } else {
        let neg_rows = extract_negated_contradiction_rows(ast, interner, target, &var_idx)?;
        premises.extend(neg_rows);
    }
    Some(LinearProblem {
        domains: vec![VarDomain::Int; vars.len()],
        premises,
        goal: None,
    })
}

pub(crate) fn discharge_surface_obligation(
    ast: &AstArena,
    interner: &Interner,
    name: &str,
    span: Span,
    expr: ExprId,
    owner: &ObligationOwner<'_>,
    budget: OmegaWorkBudget,
) -> Result<Vec<DischargedObligation>, String> {
    if let Some(problem) = extract_contradiction_problem(
        ast,
        interner,
        owner.params.as_ref(),
        &owner.annots,
        expr,
        owner.member_bound.as_ref(),
    ) {
        return prove_farkas_contradiction(name, span, problem, budget).map(|ob| vec![ob]);
    }
    let (vars, domain_premises, _) = int_param_domains(
        ast,
        interner,
        owner.params.as_ref(),
        owner.member_bound.as_ref(),
    );
    if vars.is_empty() {
        return Err("obligation has no linear integer parameters".to_owned());
    }
    let var_set: FastHashSet<SymId> = vars.iter().copied().collect();
    let mut premises = Vec::new();
    for annot in &owner.annots {
        if interner.resolve(annot.name) == Some("require")
            && target_requirement(ast, interner, annot).is_none()
            && let Some(pred) = require_predicate(annot)
            && !matches!(ast.expr(peel_expr(ast, pred)), Some(Expr::Bool(true)))
        {
            let Some((pexpr, _)) = ast_to_proof_expr(ast, interner, pred, &var_set, None) else {
                return Err("non-linear `@require` premise".to_owned());
            };
            premises.push(pexpr);
        }
    }
    premises.extend(domain_premises);
    let (extra_prems, target) = peel_ast_implies(ast, interner, expr);
    for ep in extra_prems {
        let Some((pexpr, _)) = ast_to_proof_expr(ast, interner, ep, &var_set, None) else {
            return Err("non-linear implication premise".to_owned());
        };
        premises.push(pexpr);
    }
    let Some((goal, _)) = ast_to_proof_expr(ast, interner, target, &var_set, None) else {
        return Err("obligation is outside the linear integer fragment".to_owned());
    };
    prove_entailment_with_farkas(name, span, &vars, &premises, goal, budget)
}

fn prove_farkas_contradiction(
    name: &str,
    span: Span,
    problem: LinearProblem,
    budget: OmegaWorkBudget,
) -> Result<DischargedObligation, String> {
    match prove_omega_contradiction(&problem.premises, &problem.domains, budget) {
        OmegaVerdict::Proved { cert, .. } => {
            let witness = LinearWitness { problem, cert };
            let conclusion = match verify_linear_certificate(&witness, true) {
                Ok(c) => c,
                Err(e) => return Err(format!("Farkas contradiction verification failed: {e}")),
            };
            Ok(DischargedObligation {
                name: name.to_owned(),
                span,
                cert: DischargedCert::FarkasContradiction {
                    subject_digest: linear_witness_digest(&witness),
                    linear_witness: witness,
                    farkas_conclusion: conclusion,
                },
            })
        }
        OmegaVerdict::Counterexample { assignment } => Err(format!(
            "Farkas contradiction refuted by integer witness {assignment:?}"
        )),
        OmegaVerdict::Refused(refusal) => {
            Err(format!("Farkas contradiction solver refused: {refusal:?}"))
        }
    }
}

pub(crate) fn prove_entailment_with_farkas(
    name: &str,
    span: Span,
    vars: &[SymId],
    premises: &[ProofExpr],
    goal: ProofExpr,
    budget: OmegaWorkBudget,
) -> Result<Vec<DischargedObligation>, String> {
    let laws = LawContext::new();
    let cfg = DischargeConfig {
        omega_budget: budget,
        ..DischargeConfig::default()
    };
    let subgoals = split_linear_goals(goal);
    let mut out = Vec::with_capacity(subgoals.len());
    for subgoal in subgoals {
        let proof_term = solve_subgoal_term(&laws, name, vars, premises, &subgoal, &cfg)?;
        let proposition = premises
            .iter()
            .rev()
            .fold(subgoal, |acc, p| ProofExpr::implies(p.clone(), acc));
        let (theorem_digest, linear_witness, farkas_conclusion) =
            verify_omega_certificate(&laws, &proposition, &proof_term)?;
        out.push(DischargedObligation {
            name: name.to_owned(),
            span,
            cert: DischargedCert::ProofKernel {
                subject_digest: expr_digest(&proposition),
                theorem_digest,
                proposition,
                proof_term,
                linear_witness,
                farkas_conclusion,
            },
        });
    }
    Ok(out)
}

fn solve_subgoal_term(
    laws: &LawContext,
    name: &str,
    vars: &[SymId],
    premises: &[ProofExpr],
    subgoal: &ProofExpr,
    cfg: &DischargeConfig,
) -> Result<ProofTerm, String> {
    if !vars.is_empty() {
        let binders: Vec<_> = vars
            .iter()
            .map(|&v| ObligationBinder::new(v, BinderDomain::Int))
            .collect();
        let mut req = DischargeRequest::soundness(name, binders, subgoal.clone());
        req.premises = premises.to_vec();
        req.law_ctx = Some(laws);
        let verdict = discharge_obligation(&req, cfg);
        if let Some(ce) = verdict.refutation {
            return Err(format!(
                "counterexample found at {:?}: {}",
                ce.rung, ce.detail
            ));
        }
        if verdict.is_proved()
            && verdict.achieved_rung == Some(RungId::Rung2)
            && let Some(term) = verdict.witness_term
        {
            return Ok(term);
        }
    }
    let outcome =
        match prove_presburger_with_kernel(laws, vars, premises, subgoal, cfg.omega_budget) {
            Ok(o) => o,
            Err(e) => return Err(format!("linear solver error: {e}")),
        };
    match outcome {
        KernelOmegaOutcome::Proved { proof_term, .. } => Ok(proof_term),
        KernelOmegaOutcome::Counterexample { assignment } => Err(format!(
            "linear integer obligation refuted by witness {assignment:?}"
        )),
        KernelOmegaOutcome::Refused(refusal) => {
            Err(format!("linear solver refused obligation: {refusal:?}"))
        }
    }
}

#[cfg(test)]
#[path = "../../tests/support/proof_discharge_unit.rs"]
mod tests;
