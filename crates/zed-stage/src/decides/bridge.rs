//! Lossless strictly iterative bridge connecting `zed-check::theories`
//! (`TheoryExpr`, `ExpandedTheory`, `ChainDerivation`) directly to the sealed
//! LCF [`zed_verify::ProofKernel`] (`ProofExpr`, `LawContext`, `ProofTerm::Chain`,
//! sealed [`Theorem`]).

#![forbid(unsafe_code)]

use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ExpandedTheory, TheoryBinOp, TheoryExpr,
    TheoryPath, TheoryPathStep, TheoryRewriteDir, TheoryUnOp, TheoryVal,
};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_verify::{
    BinOp, ChainKind, Grade, LawContext, LawId, PathStep, ProofExpr, ProofKernel, ProofPath,
    ProofTerm, ProofVal, RewriteDir, Theorem, UnOp, expr_digest,
};

use super::DecidesError;

/// Losslessly lowers a [`TheoryVal`] into a [`zed_verify::ProofVal`] strictly iteratively.
#[must_use]
pub fn lower_theory_val(val: &TheoryVal) -> ProofVal {
    enum Task<'a> {
        Visit(&'a TheoryVal),
        BuildTuple(usize),
    }
    let mut tasks = vec![Task::Visit(val)];
    let mut out: Vec<ProofVal> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(TheoryVal::Bool(b)) => out.push(ProofVal::Bool(*b)),
            Task::Visit(TheoryVal::Int(n)) => out.push(ProofVal::Int(n.clone())),
            Task::Visit(TheoryVal::Atom(a)) => out.push(ProofVal::Atom(*a)),
            Task::Visit(TheoryVal::Tuple(xs)) => {
                tasks.push(Task::BuildTuple(xs.len()));
                for x in xs.iter().rev() {
                    tasks.push(Task::Visit(x));
                }
            }
            Task::BuildTuple(len) => {
                let start = out.len().saturating_sub(len);
                let elems = out.split_off(start);
                out.push(ProofVal::Tuple(elems));
            }
        }
    }
    out.pop().unwrap_or(ProofVal::Bool(false))
}

enum LowerTask<'a> {
    Visit(&'a TheoryExpr),
    Unary(UnOp),
    Binary(BinOp),
    If,
    Tuple(usize),
    Call(SymId, usize),
    Let(SymId),
}

/// Losslessly lowers a [`TheoryExpr`] into a [`zed_verify::ProofExpr`] strictly iteratively.
#[must_use]
pub fn lower_theory_expr(expr: &TheoryExpr) -> ProofExpr {
    let mut tasks = vec![LowerTask::Visit(expr)];
    let mut out: Vec<ProofExpr> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            LowerTask::Visit(node) => push_lower_visit(node, &mut tasks, &mut out),
            LowerTask::Unary(op) => {
                let arg = pop_pexpr(&mut out);
                out.push(ProofExpr::unary(op, arg));
            }
            LowerTask::Binary(op) => {
                let rhs = pop_pexpr(&mut out);
                let lhs = pop_pexpr(&mut out);
                out.push(ProofExpr::binary(op, lhs, rhs));
            }
            LowerTask::If => {
                let else_branch = pop_pexpr(&mut out);
                let then_branch = pop_pexpr(&mut out);
                let cond = pop_pexpr(&mut out);
                out.push(ProofExpr::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                });
            }
            LowerTask::Tuple(len) => {
                let start = out.len().saturating_sub(len);
                let elems = out.split_off(start);
                out.push(ProofExpr::Tuple(elems));
            }
            LowerTask::Call(func, len) => {
                let start = out.len().saturating_sub(len);
                let args = out.split_off(start);
                out.push(ProofExpr::Call { func, args });
            }
            LowerTask::Let(name) => {
                let body = pop_pexpr(&mut out);
                let value = pop_pexpr(&mut out);
                out.push(ProofExpr::Let {
                    name,
                    value: Box::new(value),
                    body: Box::new(body),
                });
            }
        }
    }
    pop_pexpr(&mut out)
}

fn push_lower_visit<'a>(
    node: &'a TheoryExpr,
    tasks: &mut Vec<LowerTask<'a>>,
    out: &mut Vec<ProofExpr>,
) {
    match node {
        TheoryExpr::Val(v) => out.push(ProofExpr::Val(lower_theory_val(v))),
        TheoryExpr::Var(s) => out.push(ProofExpr::Var(*s)),
        TheoryExpr::Unary { op, arg } => {
            tasks.push(LowerTask::Unary(lower_unop(*op)));
            tasks.push(LowerTask::Visit(arg));
        }
        TheoryExpr::Binary { op, lhs, rhs } => {
            tasks.push(LowerTask::Binary(lower_binop(*op)));
            tasks.push(LowerTask::Visit(rhs));
            tasks.push(LowerTask::Visit(lhs));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.push(LowerTask::If);
            tasks.push(LowerTask::Visit(else_branch));
            tasks.push(LowerTask::Visit(then_branch));
            tasks.push(LowerTask::Visit(cond));
        }
        TheoryExpr::Tuple(xs) => {
            tasks.push(LowerTask::Tuple(xs.len()));
            for x in xs.iter().rev() {
                tasks.push(LowerTask::Visit(x));
            }
        }
        TheoryExpr::Call { func, args } => {
            tasks.push(LowerTask::Call(*func, args.len()));
            for a in args.iter().rev() {
                tasks.push(LowerTask::Visit(a));
            }
        }
        TheoryExpr::Let { name, value, body } => {
            tasks.push(LowerTask::Let(*name));
            tasks.push(LowerTask::Visit(body));
            tasks.push(LowerTask::Visit(value));
        }
    }
}

/// Losslessly lowers a [`TheoryPath`] into a [`zed_verify::ProofPath`].
#[must_use]
pub fn lower_theory_path(path: &TheoryPath) -> ProofPath {
    ProofPath(
        path.0
            .iter()
            .map(|&s| match s {
                TheoryPathStep::UnaryArg => PathStep::UnaryArg,
                TheoryPathStep::BinaryLhs => PathStep::BinaryLhs,
                TheoryPathStep::BinaryRhs => PathStep::BinaryRhs,
                TheoryPathStep::IfCond => PathStep::IfCond,
                TheoryPathStep::IfThen => PathStep::IfThen,
                TheoryPathStep::IfElse => PathStep::IfElse,
                TheoryPathStep::TupleElem(i) => PathStep::TupleElem(i),
                TheoryPathStep::CallArg(i) => PathStep::CallArg(i),
                TheoryPathStep::LetValue => PathStep::LetValue,
                TheoryPathStep::LetBody => PathStep::LetBody,
            })
            .collect(),
    )
}

/// Losslessly lowers a [`TheoryRewriteDir`] into a [`zed_verify::RewriteDir`].
#[must_use]
pub const fn lower_rewrite_dir(dir: TheoryRewriteDir) -> RewriteDir {
    match dir {
        TheoryRewriteDir::LeftToRight => RewriteDir::LeftToRight,
        TheoryRewriteDir::RightToLeft => RewriteDir::RightToLeft,
    }
}

/// Registers every law of an [`ExpandedTheory`] inside `ctx` as an explicit
/// theory axiom (`Grade::Axiom` for abstract theory parameters, or `Grade::Checked`
/// when `as_checked_only == true`), returning the `SymId -> LawId` table.
///
/// # Errors
/// Returns [`DecidesError::KernelProof`] if any law repeats a binder symbol.
pub fn register_theory_laws_in_kernel(
    ctx: &mut LawContext,
    theory: &ExpandedTheory,
    as_checked_only: bool,
) -> Result<FastHashMap<SymId, LawId>, DecidesError> {
    let mut ids = FastHashMap::with_capacity_and_hasher(theory.laws.len(), Default::default());
    for law in &theory.laws {
        let prop = lower_theory_expr(&law.full_prop());
        let id = if as_checked_only {
            ctx.register_checked_law(law.binders.clone(), prop)?
        } else {
            ctx.register_axiom(law.binders.clone(), prop)?
        };
        ids.insert(law.name, id);
    }
    Ok(ids)
}

/// Lowers an equational (`==`) or implicational (`=>`) [`ChainDerivation`] into
/// a `(goal, ProofTerm)` pair suitable for [`zed_verify::ProofKernel::verify`].
///
/// Active hypotheses on `derivation` are wrapped via curried [`ProofTerm::Implies`]
/// so the resulting goal is self-contained (`h_0 => ... => start R end`).
///
/// # Errors
/// Returns [`DecidesError::ChainConversion`] if the chain is empty, mixes
/// relations outside `Eq`/`Implies`, or cites an unmapped law or normalizer.
pub fn lower_chain_to_proof_term(
    derivation: &ChainDerivation,
    law_ids: &FastHashMap<SymId, LawId>,
    reflect_law_ids: &FastHashMap<SymId, LawId>,
    tautology_law: Option<LawId>,
) -> Result<(ProofExpr, ProofTerm), DecidesError> {
    if derivation.steps.is_empty() || derivation.claims.len() != derivation.steps.len() + 1 {
        return Err(DecidesError::ChainConversion {
            detail: "chain must have >= 1 step and `claims.len() == steps.len() + 1`".to_owned(),
        });
    }
    let first_rel = derivation.steps[0].relation;
    let kind = match first_rel {
        ChainRelation::Eq => ChainKind::Equality,
        ChainRelation::Implies => ChainKind::Implication,
        other => {
            return Err(DecidesError::ChainConversion {
                detail: format!(
                    "`ProofKernel::Chain` supports Equality/Implication chains; got {other:?}"
                ),
            });
        }
    };
    let lowered_claims: Vec<ProofExpr> = derivation.claims.iter().map(lower_theory_expr).collect();
    let mut lowered_steps = Vec::with_capacity(derivation.steps.len());
    for (idx, step) in derivation.steps.iter().enumerate() {
        if step.relation != first_rel {
            return Err(DecidesError::ChainConversion {
                detail: format!(
                    "step {idx} relation {:?} differs from chain kind {first_rel:?}",
                    step.relation
                ),
            });
        }
        let link_goal = ProofExpr::binary(
            lower_binop(first_rel.to_bin_op()),
            lowered_claims[idx].clone(),
            lowered_claims[idx + 1].clone(),
        );
        lowered_steps.push(lower_step_term(
            idx,
            &step.justification,
            &link_goal,
            law_ids,
            reflect_law_ids,
            tautology_law,
        )?);
    }

    let mut goal = ProofExpr::binary(
        lower_binop(first_rel.to_bin_op()),
        lowered_claims[0].clone(),
        lowered_claims[derivation.steps.len()].clone(),
    );
    let mut proof = ProofTerm::Chain {
        kind,
        claims: lowered_claims,
        steps: lowered_steps,
    };
    for hyp in derivation.hypotheses.iter().rev() {
        let h_expr = lower_theory_expr(hyp);
        goal = ProofExpr::implies(h_expr.clone(), goal);
        proof = ProofTerm::Implies {
            assume: Box::new(h_expr),
            then: Box::new(proof),
        };
    }
    Ok((goal, proof))
}

/// Lowers `derivation` and independently verifies it inside the sealed
/// [`zed_verify::ProofKernel`], returning a non-forgeable [`Theorem`].
///
/// # Errors
/// Returns [`DecidesError::ChainConversion`] or [`DecidesError::KernelProof`]
/// on any structural, law, hypothesis, or soundness failure.
pub fn verify_chain_in_proof_kernel(
    ctx: &LawContext,
    derivation: &ChainDerivation,
    law_ids: &FastHashMap<SymId, LawId>,
    reflect_law_ids: &FastHashMap<SymId, LawId>,
    tautology_law: Option<LawId>,
) -> Result<Theorem, DecidesError> {
    let (goal, proof) =
        lower_chain_to_proof_term(derivation, law_ids, reflect_law_ids, tautology_law)?;
    let theorem = ProofKernel::verify(ctx, &goal, &proof)?;
    if theorem.grade() < Grade::Checked {
        return Err(DecidesError::ChainConversion {
            detail: "verified chain dropped below Checked grade (`#assume` waiver present)"
                .to_owned(),
        });
    }
    Ok(theorem)
}

fn lower_step_term(
    idx: usize,
    just: &ChainLinkKind,
    link_goal: &ProofExpr,
    law_ids: &FastHashMap<SymId, LawId>,
    reflect_law_ids: &FastHashMap<SymId, LawId>,
    tautology_law: Option<LawId>,
) -> Result<ProofTerm, DecidesError> {
    match just {
        ChainLinkKind::Reflexivity => {
            let sound = tautology_law.ok_or_else(|| DecidesError::ChainConversion {
                detail: format!("step {idx}: Reflexivity requires a bound `Tautology` law"),
            })?;
            Ok(ProofTerm::Reflect {
                sound,
                formula_digest: expr_digest(link_goal),
                formula: Box::new(link_goal.clone()),
            })
        }
        ChainLinkKind::LawRewrite {
            law_name,
            direction,
            at,
            rewrite_rhs,
            bindings,
        } => lower_rewrite_step(
            idx,
            *law_name,
            *direction,
            at,
            *rewrite_rhs,
            bindings,
            law_ids,
        ),
        ChainLinkKind::LawUse { law_name, args } => {
            let &rule = law_ids
                .get(law_name)
                .ok_or_else(|| DecidesError::ChainConversion {
                    detail: format!("step {idx}: law {law_name:?} not mapped in `LawContext`"),
                })?;
            Ok(ProofTerm::Use {
                rule,
                args: args.iter().map(lower_theory_expr).collect(),
            })
        }
        ChainLinkKind::ReflectHint { normalizer, .. } => {
            let &sound =
                reflect_law_ids
                    .get(normalizer)
                    .ok_or_else(|| DecidesError::ChainConversion {
                        detail: format!("step {idx}: reflect normalizer {normalizer:?} unmapped"),
                    })?;
            Ok(ProofTerm::Reflect {
                sound,
                formula_digest: expr_digest(link_goal),
                formula: Box::new(link_goal.clone()),
            })
        }
        ChainLinkKind::Assume { why } => Ok(ProofTerm::Assume { why: why.clone() }),
        ChainLinkKind::Hypothesis | ChainLinkKind::SymmetryHyp => {
            Err(DecidesError::ChainConversion {
                detail: format!(
                    "step {idx}: hypothesis/symmetry links require `LawRewrite`, `LawUse`, or `ReflectHint` for `ProofKernel`"
                ),
            })
        }
    }
}

fn lower_rewrite_step(
    idx: usize,
    law_name: SymId,
    direction: TheoryRewriteDir,
    at: &TheoryPath,
    rewrite_rhs: bool,
    bindings: &[(SymId, TheoryExpr)],
    law_ids: &FastHashMap<SymId, LawId>,
) -> Result<ProofTerm, DecidesError> {
    let &rule = law_ids
        .get(&law_name)
        .ok_or_else(|| DecidesError::ChainConversion {
            detail: format!("step {idx}: law {law_name:?} not mapped in `LawContext`"),
        })?;
    let mut full_path = Vec::with_capacity(at.0.len() + 1);
    full_path.push(if rewrite_rhs {
        PathStep::BinaryRhs
    } else {
        PathStep::BinaryLhs
    });
    full_path.extend(lower_theory_path(at).0);
    let k_bindings = bindings
        .iter()
        .map(|(k, v)| (*k, lower_theory_expr(v)))
        .collect();
    Ok(ProofTerm::Rewrite {
        rule,
        direction: lower_rewrite_dir(direction),
        at: ProofPath(full_path),
        bindings: k_bindings,
    })
}

const fn lower_unop(op: TheoryUnOp) -> UnOp {
    match op {
        TheoryUnOp::Neg => UnOp::Neg,
        TheoryUnOp::Not => UnOp::Not,
        TheoryUnOp::Abs => UnOp::Abs,
    }
}

const fn lower_binop(op: TheoryBinOp) -> BinOp {
    match op {
        TheoryBinOp::Add => BinOp::Add,
        TheoryBinOp::Sub => BinOp::Sub,
        TheoryBinOp::Mul => BinOp::Mul,
        TheoryBinOp::DivEuclid => BinOp::DivEuclid,
        TheoryBinOp::ModEuclid => BinOp::ModEuclid,
        TheoryBinOp::Eq => BinOp::Eq,
        TheoryBinOp::Ne => BinOp::Ne,
        TheoryBinOp::Lt => BinOp::Lt,
        TheoryBinOp::Le => BinOp::Le,
        TheoryBinOp::Gt => BinOp::Gt,
        TheoryBinOp::Ge => BinOp::Ge,
        TheoryBinOp::And => BinOp::And,
        TheoryBinOp::Or => BinOp::Or,
        TheoryBinOp::Implies => BinOp::Implies,
    }
}

fn pop_pexpr(stack: &mut Vec<ProofExpr>) -> ProofExpr {
    stack.pop().unwrap_or(ProofExpr::Val(ProofVal::Bool(false)))
}
