//! Translate checked integer and boolean propositions into sealed replay goals.
#![forbid(unsafe_code)]

use anyhow::{Context, Result, bail, ensure};
use std::{borrow::Cow, collections::BTreeMap};
use zed_check::contracts::{
    integer_domain,
    members::{field_bound, law_params},
    target_requirement,
};
use zed_check::obligations::SurfaceObligationKind;
use zed_driver::CompiledUnit;
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, BinOp as AstOp, Decl, DeclId, Expr, ExprId, Param, Type, UnaryOp,
};
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, EvalBinding, EvalDomain,
    KernelOmegaOutcome, LawContext, ObligationBinder, OmegaWorkBudget, ProofExpr, ProofTerm,
    ProofVal, UnOp, discharge_obligation, encode_proof_term, expr_digest,
    prove_presburger_with_kernel,
};

pub(super) struct Goal {
    pub proposition: ProofExpr,
    premises: Vec<ProofExpr>,
    conclusion: ProofExpr,
    vars: Vec<SymId>,
    bools: Vec<SymId>,
}

impl Goal {
    pub fn witness(&self, laws: &LawContext) -> Result<Vec<u8>> {
        let term = if self.vars.is_empty() {
            let eval = ProofTerm::Eval {
                domains: self
                    .bools
                    .iter()
                    .map(|&var| EvalBinding {
                        var,
                        domain: EvalDomain::Bool,
                    })
                    .collect(),
                max_points: zed_verify::MAX_EVAL_POINTS,
            };
            self.premises
                .iter()
                .rev()
                .fold(eval, |then, premise| ProofTerm::Implies {
                    assume: Box::new(premise.clone()),
                    then: Box::new(then),
                })
        } else {
            let outcome = prove_presburger_with_kernel(
                laws,
                &self.vars,
                &self.premises,
                &self.conclusion,
                OmegaWorkBudget::DEFAULT,
            )?;
            let KernelOmegaOutcome::Proved { proof_term, .. } = outcome else {
                bail!("integer contract has no checked certificate");
            };
            proof_term
        };
        let binders = self
            .vars
            .iter()
            .map(|&v| ObligationBinder::new(v, BinderDomain::Int))
            .chain(
                self.bools
                    .iter()
                    .map(|&v| ObligationBinder::new(v, BinderDomain::Bool)),
            )
            .collect();
        let mut request = DischargeRequest::soundness("contract", binders, self.conclusion.clone());
        request.premises.clone_from(&self.premises);
        request.rung8_proof = Some(term);
        request.law_ctx = Some(laws);
        let verdict = discharge_obligation(&request, &DischargeConfig::default());
        ensure!(
            verdict.is_proved() && matches!(verdict.rung8_verified, Some(Ok(_))),
            "contract proof failed kernel discharge"
        );
        Ok(encode_proof_term(
            verdict
                .witness_term
                .as_ref()
                .context("missing contract witness")?,
        ))
    }
}

fn translate(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    vars: &[SymId],
) -> Result<ProofExpr> {
    enum Step {
        Visit(ExprId),
        Unary(UnOp),
        Binary(BinOp),
    }
    let mut work = vec![Step::Visit(root)];
    let mut values = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(id) => match ast.expr(id).context("missing contract expression")? {
                Expr::Bool(b) => values.push(ProofExpr::bool_lit(*b)),
                Expr::Int(_) => values.push(ProofExpr::Val(ProofVal::Int(
                    zed_check::lit::eval_const_int(ast, interner, id)
                        .context("invalid integer literal")?,
                ))),
                Expr::Name(v) if vars.contains(v) => values.push(ProofExpr::var(*v)),
                Expr::Unary { op, operand } => {
                    work.push(Step::Unary(match op {
                        UnaryOp::Neg => UnOp::Neg,
                        UnaryOp::Not => UnOp::Not,
                    }));
                    work.push(Step::Visit(*operand));
                }
                Expr::Binary {
                    op: AstOp::Mul,
                    lhs,
                    rhs,
                } if !vars.is_empty()
                    && zed_check::lit::eval_const_int(ast, interner, *lhs).is_none()
                    && zed_check::lit::eval_const_int(ast, interner, *rhs).is_none() =>
                {
                    bail!("non-linear goal cannot be certified by the linear integer proof kernel")
                }
                Expr::Binary { op, lhs, rhs } => {
                    let op = match op {
                        AstOp::Ge => BinOp::Ge,
                        AstOp::Gt => BinOp::Gt,
                        AstOp::Le => BinOp::Le,
                        AstOp::Lt => BinOp::Lt,
                        AstOp::Eq => BinOp::Eq,
                        AstOp::Ne => BinOp::Ne,
                        AstOp::Add => BinOp::Add,
                        AstOp::Sub => BinOp::Sub,
                        AstOp::Mul => BinOp::Mul,
                        AstOp::And => BinOp::And,
                        AstOp::Or => BinOp::Or,
                        _ => bail!("unsupported binary contract operator"),
                    };
                    work.extend([Step::Binary(op), Step::Visit(*rhs), Step::Visit(*lhs)]);
                }
                _ => bail!("contract expression has no replayable lowering"),
            },
            Step::Unary(op) => {
                let operand = values.pop().context("missing operand")?;
                values.push(ProofExpr::unary(op, operand));
            }
            Step::Binary(op) => {
                let rhs = values.pop().context("missing right operand")?;
                let lhs = values.pop().context("missing left operand")?;
                values.push(ProofExpr::binary(op, lhs, rhs));
            }
        }
    }
    values.pop().context("missing proposition")
}

type Owner<'a> = (
    Cow<'a, [Param]>,
    &'a [Annot],
    Option<(zed_syntax::ast::TypeId, zed_domains::Interval)>,
);

fn owners<'a>(ast: &'a AstArena, interner: &Interner) -> BTreeMap<zed_span::Span, Owner<'a>> {
    let mut owners = BTreeMap::new();
    for idx in 0..ast.decl_count() {
        let id = DeclId(idx as u32);
        let empty: &[Annot] = &[];
        match ast.decl(id) {
            Some(Decl::Annotated { annots, decl }) => {
                if let Some(Decl::Function { params, .. } | Decl::Method { params, .. }) =
                    ast.decl(*decl)
                {
                    for a in annots {
                        owners.insert(
                            a.span,
                            (Cow::Borrowed(params.as_slice()), annots.as_slice(), None),
                        );
                    }
                }
            }
            Some(Decl::Law { params, .. }) => {
                if let Some(span) = ast.decl_span(id) {
                    owners.insert(span, (Cow::Borrowed(params.as_slice()), empty, None));
                }
            }
            Some(Decl::Struct { .. }) => {
                for law in ast.struct_laws(id) {
                    owners.insert(
                        law.span,
                        (
                            Cow::Owned(law_params(ast, id, &law.params, law.body)),
                            empty,
                            field_bound(ast, interner, id, &law.params, law.body),
                        ),
                    );
                }
            }
            Some(Decl::Interface { members, .. }) => {
                for member in members {
                    if let zed_syntax::ast::InterfaceMember::Law {
                        params, span, body, ..
                    } = member
                    {
                        owners.insert(
                            *span,
                            (
                                Cow::Owned(law_params(ast, id, params, *body)),
                                empty,
                                field_bound(ast, interner, id, params, *body),
                            ),
                        );
                    }
                }
            }
            _ => {}
        }
    }
    owners
}

pub(super) fn collect(unit: &CompiledUnit) -> Result<BTreeMap<Digest, Goal>> {
    let ast = &unit.staged.parsed.arena;
    let interner = &unit.interner;
    let owners = owners(ast, interner);
    let mut goals = BTreeMap::new();
    for rec in &unit.staged.typed.contracts.obligations {
        ensure!(
            matches!(
                rec.kind,
                SurfaceObligationKind::Ensure
                    | SurfaceObligationKind::LoopInvariant
                    | SurfaceObligationKind::StructInvariant
                    | SurfaceObligationKind::Law
            ),
            "no certificate lowering for {}",
            rec.name
        );
        let (params, annots, member_bound) = owners
            .get(&rec.span)
            .map_or((&[][..], &[][..], None), |(p, a, b)| {
                (p.as_ref(), *a, b.as_ref())
            });
        let expr = rec.expr_id.context("missing proposition")?;
        for goal in lower_goals(ast, interner, params, annots, expr, member_bound)
            .with_context(|| format!("lowering {}", rec.name))?
        {
            goals.insert(expr_digest(&goal.proposition), goal);
        }
    }
    Ok(goals)
}

fn binder_domains(
    ast: &AstArena,
    interner: &Interner,
    params: &[Param],
    member_bound: Option<&(zed_syntax::ast::TypeId, zed_domains::Interval)>,
) -> (Vec<SymId>, Vec<SymId>, Vec<ProofExpr>) {
    let mut vars = Vec::new();
    let mut bools = Vec::new();
    let mut domains = Vec::new();
    for p in params {
        if let Some(mut domain) = p.ty.and_then(|ty| integer_domain(ast, interner, ty)) {
            if let Some((_, restriction)) = member_bound.filter(|(ty, _)| Some(*ty) == p.ty) {
                domain = domain.meet(restriction);
            }
            vars.push(p.name);
            for (bound, op) in [(domain.lo(), BinOp::Ge), (domain.hi(), BinOp::Le)] {
                if let Some(n) = bound.and_then(|b| b.as_finite()) {
                    domains.push(ProofExpr::binary(
                        op,
                        ProofExpr::var(p.name),
                        ProofExpr::Val(ProofVal::Int(n.clone())),
                    ));
                }
            }
        } else if let Some(Type::Name(path)) = p.ty.and_then(|t| ast.ty(t))
            && let [name] = path.as_slice()
            && interner.resolve(*name) == Some("bool")
        {
            bools.push(p.name);
        }
    }
    (vars, bools, domains)
}

fn lower_goals(
    ast: &AstArena,
    interner: &Interner,
    params: &[Param],
    annots: &[Annot],
    expr: ExprId,
    member_bound: Option<&(zed_syntax::ast::TypeId, zed_domains::Interval)>,
) -> Result<Vec<Goal>> {
    let (vars, bools, domains) = binder_domains(ast, interner, params, member_bound);
    let names: Vec<_> = vars.iter().chain(&bools).copied().collect();
    let target = translate(ast, interner, expr, &names)?;
    let mut premises: Vec<_> = annots
        .iter()
        .filter(|a| {
            interner.resolve(a.name) == Some("require")
                && target_requirement(ast, interner, a).is_none()
        })
        .map(|a| {
            translate(
                ast,
                interner,
                a.args
                    .first()
                    .and_then(|arg| arg.value)
                    .context("missing precondition")?,
                &names,
            )
        })
        .collect::<Result<_>>()?;
    premises.extend(domains);
    for &name in &bools {
        let var = ProofExpr::var(name);
        premises.push(ProofExpr::or(
            ProofExpr::eq(var.clone(), ProofExpr::bool_lit(false)),
            ProofExpr::eq(var, ProofExpr::bool_lit(true)),
        ));
    }
    let conclusions = if let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = &target
        && !vars.is_empty()
        && bools.is_empty()
    {
        vec![
            ProofExpr::le((**lhs).clone(), (**rhs).clone()),
            ProofExpr::le((**rhs).clone(), (**lhs).clone()),
        ]
    } else {
        vec![target]
    };
    Ok(conclusions
        .into_iter()
        .map(|conclusion| {
            let proposition = premises
                .iter()
                .rev()
                .fold(conclusion.clone(), |g, p| ProofExpr::implies(p.clone(), g));
            Goal {
                proposition,
                conclusion,
                premises: premises.clone(),
                vars: vars.clone(),
                bools: bools.clone(),
            }
        })
        .collect())
}

#[cfg(test)]
#[path = "../../tests/support/contract_goals.rs"]
mod tests;
