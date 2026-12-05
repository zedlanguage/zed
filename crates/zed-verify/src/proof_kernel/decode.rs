//! Strictly iterative anti-OOM canonical decoder for [`ProofTerm`] and embedded
//! [`LinearProblem`] / [`FarkasCert`] witnesses.

use zed_intern::SymId;

use crate::cert_error::CertError;
use crate::codec::Reader;
use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain,
};
use crate::proof_kernel::decode_expr::{
    pop_many_vals, read_case_domain, read_eval_domain, read_expr, read_flag, read_path, read_syms,
    read_tag, read_val,
};
use crate::proof_kernel::expr::{ProofExpr, ProofVal};
use crate::proof_kernel::term::{
    CaseArm, CaseDomain, ChainKind, EvalBinding, LawId, ProofTerm, RewriteDir,
};

enum TermFrame {
    ReadTerm,
    BuildChain {
        kind: ChainKind,
        claims: Vec<ProofExpr>,
        step_count: usize,
    },
    ReadCaseArmVal,
    BuildCases {
        on: ProofExpr,
        domain: CaseDomain,
        arm_count: usize,
    },
    BuildInduction {
        on: SymId,
    },
    BuildImplies {
        assume: ProofExpr,
    },
}

/// Strictly iterative canonical decoder for [`ProofTerm`].
pub(crate) fn read_proof_term(r: &mut Reader<'_>) -> Result<ProofTerm, CertError> {
    let mut frames = vec![TermFrame::ReadTerm];
    let mut terms: Vec<ProofTerm> = Vec::new();
    let mut arm_vals: Vec<ProofVal> = Vec::new();

    while let Some(frame) = frames.pop() {
        match frame {
            TermFrame::ReadTerm => read_term_head(r, &mut frames, &mut terms)?,
            TermFrame::BuildChain {
                kind,
                claims,
                step_count,
            } => {
                let steps = pop_many_terms(&mut terms, step_count, r.offset())?;
                terms.push(ProofTerm::Chain {
                    kind,
                    claims,
                    steps,
                });
            }
            TermFrame::ReadCaseArmVal => arm_vals.push(read_val(r)?),
            TermFrame::BuildCases {
                on,
                domain,
                arm_count,
            } => {
                let proofs = pop_many_terms(&mut terms, arm_count, r.offset())?;
                let vals = pop_many_vals(&mut arm_vals, arm_count);
                let arms = vals
                    .into_iter()
                    .zip(proofs)
                    .map(|(value, proof)| CaseArm { value, proof })
                    .collect();
                terms.push(ProofTerm::Cases {
                    on: Box::new(on),
                    domain,
                    arms,
                });
            }
            TermFrame::BuildInduction { on } => {
                let step = pop_term(&mut terms, r.offset())?;
                let base = pop_term(&mut terms, r.offset())?;
                terms.push(ProofTerm::Induction {
                    on,
                    base: Box::new(base),
                    step: Box::new(step),
                });
            }
            TermFrame::BuildImplies { assume } => {
                let then = pop_term(&mut terms, r.offset())?;
                terms.push(ProofTerm::Implies {
                    assume: Box::new(assume),
                    then: Box::new(then),
                });
            }
        }
    }
    pop_term(&mut terms, r.offset())
}

fn read_term_head(
    r: &mut Reader<'_>,
    frames: &mut Vec<TermFrame>,
    terms: &mut Vec<ProofTerm>,
) -> Result<(), CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => terms.push(read_eval_term(r)?),
        1 => terms.push(read_domain_term(r)?),
        2 => terms.push(read_rewrite_term(r)?),
        3 => read_chain_head(r, frames)?,
        4 => read_cases_head(r, frames)?,
        5 => {
            let on = SymId(r.u32v()?);
            frames.push(TermFrame::BuildInduction { on });
            frames.push(TermFrame::ReadTerm);
            frames.push(TermFrame::ReadTerm);
        }
        6 => {
            let rule = LawId(r.u32v()?);
            let argc = r.count_min(2)?;
            let mut args = Vec::with_capacity(argc);
            for _ in 0..argc {
                args.push(read_expr(r)?);
            }
            terms.push(ProofTerm::Use { rule, args });
        }
        7 => {
            let assume = read_expr(r)?;
            frames.push(TermFrame::BuildImplies { assume });
            frames.push(TermFrame::ReadTerm);
        }
        8 => {
            let sound = LawId(r.u32v()?);
            let formula_digest = r.digest()?;
            let formula = read_expr(r)?;
            terms.push(ProofTerm::Reflect {
                sound,
                formula: Box::new(formula),
                formula_digest,
            });
        }
        9 => terms.push(read_assume_term(r)?),
        tag => return Err(CertError::InvalidTag { offset, tag }),
    }
    Ok(())
}

fn read_chain_head(r: &mut Reader<'_>, frames: &mut Vec<TermFrame>) -> Result<(), CertError> {
    let kind = read_tag(r, |t| match t {
        0 => Some(ChainKind::Equality),
        1 => Some(ChainKind::Implication),
        _ => None,
    })?;
    let claim_count = r.count_min(2)?;
    let mut claims = Vec::with_capacity(claim_count);
    for _ in 0..claim_count {
        claims.push(read_expr(r)?);
    }
    let step_count = r.count()?;
    frames.push(TermFrame::BuildChain {
        kind,
        claims,
        step_count,
    });
    for _ in 0..step_count {
        frames.push(TermFrame::ReadTerm);
    }
    Ok(())
}

fn read_cases_head(r: &mut Reader<'_>, frames: &mut Vec<TermFrame>) -> Result<(), CertError> {
    let on = read_expr(r)?;
    let domain = read_case_domain(r)?;
    let arm_count = r.count_min(2)?;
    frames.push(TermFrame::BuildCases {
        on,
        domain,
        arm_count,
    });
    for _ in 0..arm_count {
        frames.push(TermFrame::ReadTerm);
        frames.push(TermFrame::ReadCaseArmVal);
    }
    Ok(())
}

fn read_assume_term(r: &mut Reader<'_>) -> Result<ProofTerm, CertError> {
    let len = r.count()?;
    let str_offset = r.offset();
    let raw = r.take(len)?;
    let why = std::str::from_utf8(raw)
        .map_err(|_| CertError::InvalidTag {
            offset: str_offset,
            tag: raw.first().copied().unwrap_or(0),
        })?
        .to_owned();
    Ok(ProofTerm::Assume { why })
}

fn read_eval_term(r: &mut Reader<'_>) -> Result<ProofTerm, CertError> {
    let max_points = r.u32v()?;
    let n = r.count_min(2)?;
    let mut domains = Vec::with_capacity(n);
    for _ in 0..n {
        let var = SymId(r.u32v()?);
        let domain = read_eval_domain(r)?;
        domains.push(EvalBinding { var, domain });
    }
    Ok(ProofTerm::Eval {
        domains,
        max_points,
    })
}

fn read_domain_term(r: &mut Reader<'_>) -> Result<ProofTerm, CertError> {
    let var_map = read_syms(r)?;
    let problem = read_linear_problem(r)?;
    let cert = read_farkas_cert(r)?;
    Ok(ProofTerm::Domain {
        var_map,
        problem: Box::new(problem),
        cert,
    })
}

fn read_rewrite_term(r: &mut Reader<'_>) -> Result<ProofTerm, CertError> {
    let rule = LawId(r.u32v()?);
    let direction = read_tag(r, |t| match t {
        0 => Some(RewriteDir::LeftToRight),
        1 => Some(RewriteDir::RightToLeft),
        _ => None,
    })?;
    let at = read_path(r)?;
    let n = r.count_min(3)?;
    let mut bindings = Vec::with_capacity(n);
    for _ in 0..n {
        let sym = SymId(r.u32v()?);
        let expr = read_expr(r)?;
        bindings.push((sym, expr));
    }
    Ok(ProofTerm::Rewrite {
        rule,
        direction,
        at,
        bindings,
    })
}

fn read_linear_ineq(r: &mut Reader<'_>) -> Result<LinearIneq, CertError> {
    let n = r.count_min(2)?;
    let mut terms = Vec::with_capacity(n);
    for _ in 0..n {
        let var = r.u32v()?;
        let coeff = r.int()?;
        terms.push(LinearTerm { var, coeff });
    }
    let bound = r.int()?;
    Ok(LinearIneq { terms, bound })
}

fn read_linear_problem(r: &mut Reader<'_>) -> Result<LinearProblem, CertError> {
    let n = r.count()?;
    let mut domains = Vec::with_capacity(n);
    for _ in 0..n {
        domains.push(read_tag(r, |t| match t {
            0 => Some(VarDomain::Int),
            1 => Some(VarDomain::Rat),
            _ => None,
        })?);
    }
    let m = r.count_min(2)?;
    let mut premises = Vec::with_capacity(m);
    for _ in 0..m {
        premises.push(read_linear_ineq(r)?);
    }
    let goal = if read_flag(r)? {
        Some(read_linear_ineq(r)?)
    } else {
        None
    };
    Ok(LinearProblem {
        domains,
        premises,
        goal,
    })
}

fn read_farkas_cert(r: &mut Reader<'_>) -> Result<FarkasCert, CertError> {
    let n = r.count()?;
    let mut steps = Vec::with_capacity(n);
    for _ in 0..n {
        let offset = r.offset();
        let step = match r.byte()? {
            0 => FarkasStep::Premise(r.u32v()?),
            1 => FarkasStep::NegatedGoal,
            2 => {
                let w1 = r.int()?;
                let r1 = r.u32v()?;
                let w2 = r.int()?;
                let r2 = r.u32v()?;
                let divisor = if read_flag(r)? { Some(r.int()?) } else { None };
                FarkasStep::Combine(Combine {
                    w1,
                    r1,
                    w2,
                    r2,
                    divisor,
                })
            }
            tag => return Err(CertError::InvalidTag { offset, tag }),
        };
        steps.push(step);
    }
    Ok(FarkasCert { steps })
}

fn pop_term(stack: &mut Vec<ProofTerm>, offset: usize) -> Result<ProofTerm, CertError> {
    stack.pop().ok_or(CertError::Truncated { offset })
}

fn pop_many_terms(
    stack: &mut Vec<ProofTerm>,
    n: usize,
    offset: usize,
) -> Result<Vec<ProofTerm>, CertError> {
    let start = stack
        .len()
        .checked_sub(n)
        .ok_or(CertError::Truncated { offset })?;
    Ok(stack.split_off(start))
}
