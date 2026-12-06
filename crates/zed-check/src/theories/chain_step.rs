//! Step-level `#chain` link checkers (reflexivity, hypotheses, rewrite, use,
//! reflect hint, and waiver) plus canonical BLAKE3 chain hashing.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::CHAIN_DERIVATION_HASH_TAG;
use super::chain::{ChainLinkKind, ChainRelation, ChainStep};
use super::error::TheoryError;
use super::expr::{TheoryBinOp, TheoryExpr, TheoryPath, TheoryRewriteDir};
use super::expr_subst::{expr_digest, rewrite_at_path, subst_expr};
use super::model::{TheoryEvidenceGrade, TheoryLaw};
use super::registry::sym_str;

#[expect(
    clippy::too_many_arguments,
    reason = "verifies one chain step with law scope, active hypotheses, grade policy, and accumulators"
)]
pub(super) fn verify_single_link(
    idx: usize,
    step: &ChainStep,
    lhs: &TheoryExpr,
    rhs: &TheoryExpr,
    laws: &FastHashMap<SymId, (&TheoryLaw, TheoryEvidenceGrade)>,
    hyps: &FastHashSet<&TheoryExpr>,
    allow_assumed: bool,
    interner: &Interner,
    cited: &mut FastHashSet<SymId>,
    pending_reflect: &mut Vec<usize>,
) -> Result<TheoryEvidenceGrade, TheoryError> {
    match &step.justification {
        ChainLinkKind::Reflexivity => check_reflexivity(idx, step, lhs, rhs),
        ChainLinkKind::Hypothesis => check_hypothesis(idx, step, lhs, rhs, hyps),
        ChainLinkKind::SymmetryHyp => check_symmetry_hyp(idx, step, lhs, rhs, hyps),
        ChainLinkKind::LawRewrite {
            law_name,
            direction,
            at,
            rewrite_rhs,
            bindings,
        } => {
            let g = check_law_rewrite(
                idx,
                step,
                lhs,
                rhs,
                *law_name,
                *direction,
                at,
                *rewrite_rhs,
                bindings,
                laws,
                hyps,
                allow_assumed,
                interner,
            )?;
            cited.insert(*law_name);
            Ok(g)
        }
        ChainLinkKind::LawUse { law_name, args } => {
            let g = check_law_use(
                idx,
                step,
                lhs,
                rhs,
                *law_name,
                args,
                laws,
                hyps,
                allow_assumed,
                interner,
            )?;
            cited.insert(*law_name);
            Ok(g)
        }
        ChainLinkKind::ReflectHint { formula_digest, .. } => {
            let link_expr = TheoryExpr::binary(step.relation.to_bin_op(), lhs.clone(), rhs.clone());
            let actual = expr_digest(&link_expr, interner);
            if actual != *formula_digest {
                return Err(TheoryError::ChainInvalidStep {
                    step: idx,
                    detail: "reflect hint formula digest does not match chain link".to_owned(),
                    span: step.span,
                });
            }
            pending_reflect.push(idx);
            // Layer 2 never awards proof grade to an unverified `@decides` hint;
            // Layer-3 `zed-stage::decides` upgrades this via `ProofKernel::verify`.
            Ok(TheoryEvidenceGrade::Obligated)
        }
        ChainLinkKind::Assume { why } => check_assume(idx, step, why, allow_assumed),
    }
}

fn check_reflexivity(
    idx: usize,
    step: &ChainStep,
    lhs: &TheoryExpr,
    rhs: &TheoryExpr,
) -> Result<TheoryEvidenceGrade, TheoryError> {
    let reflexive_rel = matches!(
        step.relation,
        ChainRelation::Eq | ChainRelation::Le | ChainRelation::Ge | ChainRelation::Implies
    );
    if reflexive_rel && lhs == rhs {
        Ok(TheoryEvidenceGrade::Proved)
    } else {
        Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "reflexivity requires identical endpoints and a reflexive relation".to_owned(),
            span: step.span,
        })
    }
}

fn check_hypothesis(
    idx: usize,
    step: &ChainStep,
    lhs: &TheoryExpr,
    rhs: &TheoryExpr,
    hyps: &FastHashSet<&TheoryExpr>,
) -> Result<TheoryEvidenceGrade, TheoryError> {
    let target = TheoryExpr::binary(step.relation.to_bin_op(), lhs.clone(), rhs.clone());
    if hyps.contains(&target) {
        Ok(TheoryEvidenceGrade::Proved)
    } else {
        Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "link does not match any active hypothesis".to_owned(),
            span: step.span,
        })
    }
}

fn check_symmetry_hyp(
    idx: usize,
    step: &ChainStep,
    lhs: &TheoryExpr,
    rhs: &TheoryExpr,
    hyps: &FastHashSet<&TheoryExpr>,
) -> Result<TheoryEvidenceGrade, TheoryError> {
    if step.relation != ChainRelation::Eq {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "symmetry justification is valid only for `==` links".to_owned(),
            span: step.span,
        });
    }
    let flipped = TheoryExpr::eq(rhs.clone(), lhs.clone());
    if hyps.contains(&flipped) {
        Ok(TheoryEvidenceGrade::Proved)
    } else {
        Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "flipped equality is not present in active hypotheses".to_owned(),
            span: step.span,
        })
    }
}

fn check_assume(
    idx: usize,
    step: &ChainStep,
    why: &str,
    allow_assumed: bool,
) -> Result<TheoryEvidenceGrade, TheoryError> {
    if why.trim().is_empty() {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "`#assume` requires a non-empty justification string".to_owned(),
            span: step.span,
        });
    }
    if !allow_assumed {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "`#assume` waiver rejected under proof-grade chain checking".to_owned(),
            span: step.span,
        });
    }
    Ok(TheoryEvidenceGrade::Assumed)
}

fn enforce_law_grade(
    idx: usize,
    span: Span,
    law_name: SymId,
    grade: TheoryEvidenceGrade,
    allow_assumed: bool,
    interner: &Interner,
) -> Result<(), TheoryError> {
    if grade.is_proof_grade() || (allow_assumed && grade == TheoryEvidenceGrade::Assumed) {
        return Ok(());
    }
    Err(TheoryError::ChainInvalidStep {
        step: idx,
        detail: format!(
            "law `{}` has non-proof grade `{grade:?}`",
            sym_str(interner, law_name)
        ),
        span,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks one equational rewrite link against law scope and active hypotheses"
)]
fn check_law_rewrite(
    idx: usize,
    step: &ChainStep,
    lhs: &TheoryExpr,
    rhs: &TheoryExpr,
    law_name: SymId,
    direction: TheoryRewriteDir,
    at: &TheoryPath,
    rewrite_rhs: bool,
    bindings: &[(SymId, TheoryExpr)],
    laws: &FastHashMap<SymId, (&TheoryLaw, TheoryEvidenceGrade)>,
    hyps: &FastHashSet<&TheoryExpr>,
    allow_assumed: bool,
    interner: &Interner,
) -> Result<TheoryEvidenceGrade, TheoryError> {
    if step.relation != ChainRelation::Eq {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "`LawRewrite` is valid only on `==` chain links".to_owned(),
            span: step.span,
        });
    }
    let Some(&(law, grade)) = laws.get(&law_name) else {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: format!("unknown law `{}`", sym_str(interner, law_name)),
            span: step.span,
        });
    };
    enforce_law_grade(idx, step.span, law_name, grade, allow_assumed, interner)?;
    let bind_map = build_bind_map(idx, step.span, &law.binders, bindings)?;
    check_law_premises(idx, step.span, law, &bind_map, hyps)?;
    let TheoryExpr::Binary {
        op: TheoryBinOp::Eq,
        lhs: law_l,
        rhs: law_r,
    } = &law.conclusion
    else {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: format!(
                "law `{}` conclusion is not an equality",
                sym_str(interner, law_name)
            ),
            span: step.span,
        });
    };
    let inst_l = subst_expr(law_l, &bind_map, step.span)?;
    let inst_r = subst_expr(law_r, &bind_map, step.span)?;
    let (pat, repl) = match direction {
        TheoryRewriteDir::LeftToRight => (&inst_l, &inst_r),
        TheoryRewriteDir::RightToLeft => (&inst_r, &inst_l),
    };
    let (src, target) = if rewrite_rhs { (rhs, lhs) } else { (lhs, rhs) };
    let rewritten = rewrite_at_path(src, at, pat, repl, idx, step.span)?;
    if &rewritten != target {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: "rewritten claim does not match adjacent chain endpoint".to_owned(),
            span: step.span,
        });
    }
    Ok(grade)
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks direct law instantiation against chain link endpoints and premises"
)]
fn check_law_use(
    idx: usize,
    step: &ChainStep,
    lhs: &TheoryExpr,
    rhs: &TheoryExpr,
    law_name: SymId,
    args: &[TheoryExpr],
    laws: &FastHashMap<SymId, (&TheoryLaw, TheoryEvidenceGrade)>,
    hyps: &FastHashSet<&TheoryExpr>,
    allow_assumed: bool,
    interner: &Interner,
) -> Result<TheoryEvidenceGrade, TheoryError> {
    let Some(&(law, grade)) = laws.get(&law_name) else {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: format!("unknown law `{}`", sym_str(interner, law_name)),
            span: step.span,
        });
    };
    enforce_law_grade(idx, step.span, law_name, grade, allow_assumed, interner)?;
    if args.len() != law.binders.len() {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: format!(
                "law `{}` expects {} arguments, got {}",
                sym_str(interner, law_name),
                law.binders.len(),
                args.len()
            ),
            span: step.span,
        });
    }
    let mut bind_map: FastHashMap<SymId, TheoryExpr> =
        FastHashMap::with_capacity_and_hasher(args.len(), Default::default());
    for (&b, a) in law.binders.iter().zip(args.iter()) {
        if bind_map.insert(b, a.clone()).is_some() {
            return Err(TheoryError::ChainInvalidStep {
                step: idx,
                detail: format!(
                    "law `{}` declares duplicate binder `{}`",
                    sym_str(interner, law_name),
                    sym_str(interner, b)
                ),
                span: step.span,
            });
        }
    }
    check_law_premises(idx, step.span, law, &bind_map, hyps)?;
    let inst_conc = subst_expr(&law.conclusion, &bind_map, step.span)?;
    let expected = TheoryExpr::binary(step.relation.to_bin_op(), lhs.clone(), rhs.clone());
    if inst_conc != expected {
        return Err(TheoryError::ChainInvalidStep {
            step: idx,
            detail: format!(
                "instantiated law `{}` does not match chain link",
                sym_str(interner, law_name)
            ),
            span: step.span,
        });
    }
    Ok(grade)
}

fn build_bind_map(
    step_idx: usize,
    span: Span,
    binders: &[SymId],
    bindings: &[(SymId, TheoryExpr)],
) -> Result<FastHashMap<SymId, TheoryExpr>, TheoryError> {
    let mut binder_set: FastHashSet<SymId> =
        FastHashSet::with_capacity_and_hasher(binders.len(), Default::default());
    for &b in binders {
        if !binder_set.insert(b) {
            return Err(TheoryError::ChainInvalidStep {
                step: step_idx,
                detail: "law declares duplicate binder".to_owned(),
                span,
            });
        }
    }
    let mut map: FastHashMap<SymId, TheoryExpr> =
        FastHashMap::with_capacity_and_hasher(bindings.len(), Default::default());
    for (k, v) in bindings {
        if map.insert(*k, v.clone()).is_some() {
            return Err(TheoryError::ChainInvalidStep {
                step: step_idx,
                detail: "duplicate binder in rewrite instantiation".to_owned(),
                span,
            });
        }
    }
    if map.len() != binder_set.len() || !binder_set.iter().all(|b| map.contains_key(b)) {
        return Err(TheoryError::ChainInvalidStep {
            step: step_idx,
            detail: "rewrite bindings do not match law binders".to_owned(),
            span,
        });
    }
    Ok(map)
}

fn check_law_premises(
    step_idx: usize,
    span: Span,
    law: &TheoryLaw,
    bind_map: &FastHashMap<SymId, TheoryExpr>,
    hyps: &FastHashSet<&TheoryExpr>,
) -> Result<(), TheoryError> {
    for (p_idx, prem) in law.premises.iter().enumerate() {
        let inst = subst_expr(prem, bind_map, span)?;
        if !hyps.contains(&inst) {
            return Err(TheoryError::ChainInvalidStep {
                step: step_idx,
                detail: format!("unsatisfied law premise #{p_idx}"),
                span,
            });
        }
    }
    Ok(())
}

pub(super) fn compute_chain_digest(
    rel: ChainRelation,
    claims: &[TheoryExpr],
    cited_laws: &[SymId],
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(CHAIN_DERIVATION_HASH_TAG);
    h.write_tag(rel.tag());
    h.write_u64(claims.len() as u64);
    for c in claims {
        h.write_digest(expr_digest(c, interner));
    }
    h.write_u64(cited_laws.len() as u64);
    for &l in cited_laws {
        h.write_str(sym_str(interner, l));
    }
    h.finish()
}
