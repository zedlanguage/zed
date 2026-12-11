#![forbid(unsafe_code)]

//! Step-by-step independent equational proof replayer for [`super::EGraphCert`]
//! (`R7-02a/egraph-cert`).

use zed_hash::FastHashMap;

use crate::Grade;

use super::analysis::{EClassUnionFind, analyze_and_validate_terms, unify_sorts};
use super::codec::compute_term_dag_digest;
use super::error::{EGraphVerifyError, EGraphVerifyReport};
use super::eval::{StepVerifyCtx, verify_ac_canonicalize_step, verify_constant_fold_step};
use super::policy::{BoundSorts, VerifiedCustomRule, VerifyPolicy};
use super::rules::{RuleStepArgs, verify_rule_step};
use super::term::{CertNode, CertTermId};
use super::types::{CertJustification, CertStep, EGraphCert};
use super::{MAX_CERT_CHAIN_LEN, MAX_CERT_STEPS, MAX_CERT_TERMS, SELF_EQUAL_STEP};

/// Independently verifies `cert` under `policy` in strictly iterative `O(|cert|)` time.
pub fn verify_egraph_cert(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
) -> Result<EGraphVerifyReport, EGraphVerifyError> {
    verify_egraph_cert_bound(cert, policy, &BoundSorts::default())
}

pub(crate) fn verify_egraph_cert_bound(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
    bound: &BoundSorts<'_>,
) -> Result<EGraphVerifyReport, EGraphVerifyError> {
    check_limits_and_policy(cert, policy)?;
    if !cert.verify_digest() {
        return Err(EGraphVerifyError::DigestMismatch);
    }
    let ta = analyze_and_validate_terms(cert, policy, bound)?;
    check_term_id(cert.initial_root, cert.terms.len())?;
    check_term_id(cert.final_root, cert.terms.len())?;

    if ta.has_wipe[cert.initial_root.0 as usize] != ta.has_wipe[cert.final_root.0 as usize] {
        return Err(EGraphVerifyError::WipeElisionViolation {
            step: cert.steps.len(),
            lhs: cert.initial_root,
            rhs: cert.final_root,
        });
    }

    let mut uf = EClassUnionFind::from_analysis(&cert.terms, &ta);
    let proved = replay_cert_steps(cert, policy, &ta, &mut uf)?;

    verify_endpoints(cert, &proved)?;

    let initial_term_digest = compute_term_dag_digest(&cert.terms, cert.initial_root).ok_or(
        EGraphVerifyError::MalformedTermArena {
            term: cert.initial_root,
        },
    )?;
    let final_term_digest = compute_term_dag_digest(&cert.terms, cert.final_root).ok_or(
        EGraphVerifyError::MalformedTermArena {
            term: cert.final_root,
        },
    )?;

    let init_i = cert.initial_root.0 as usize;
    let fin_i = cert.final_root.0 as usize;
    Ok(EGraphVerifyReport {
        grade: Grade::Proved,
        cert_digest: cert.cert_digest,
        initial_term_digest,
        final_term_digest,
        verified_steps: cert.steps.len(),
        root_is_secret: uf.class_secret(cert.initial_root).is_secret()
            || uf.class_secret(cert.final_root).is_secret(),
        root_has_wipe: ta.has_wipe[init_i] && ta.has_wipe[fin_i],
        root_is_float: uf.class_float(cert.initial_root) || uf.class_float(cert.final_root),
    })
}

fn replay_cert_steps(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
    ta: &super::analysis::TermAnalysis,
    uf: &mut EClassUnionFind,
) -> Result<Vec<(CertTermId, CertTermId)>, EGraphVerifyError> {
    let mut custom_map: FastHashMap<u32, &VerifiedCustomRule> = FastHashMap::default();
    custom_map.reserve(policy.custom_rules.len());
    for spec in &policy.custom_rules {
        custom_map.entry(spec.rule_id).or_insert(spec);
    }
    let mut proved: Vec<(CertTermId, CertTermId)> = Vec::with_capacity(cert.steps.len());
    for (idx, step) in cert.steps.iter().enumerate() {
        check_term_id(step.lhs, cert.terms.len())?;
        check_term_id(step.rhs, cert.terms.len())?;
        if unify_sorts(uf.class_sort(step.lhs), uf.class_sort(step.rhs)).is_none() {
            return Err(EGraphVerifyError::SortMismatch {
                step: idx,
                lhs: step.lhs,
                rhs: step.rhs,
            });
        }
        let ctx = StepVerifyCtx {
            terms: &cert.terms,
            ta,
            uf,
            flags: cert.active_flags,
        };
        verify_single_step(ctx, &custom_map, idx, step, &proved)?;
        uf.union_checked(idx, step.lhs, step.rhs)?;
        proved.push((step.lhs, step.rhs));
    }
    Ok(proved)
}

fn check_limits_and_policy(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
) -> Result<(), EGraphVerifyError> {
    if cert.terms.len() > MAX_CERT_TERMS {
        return Err(EGraphVerifyError::LimitExceeded {
            field: "terms",
            count: cert.terms.len(),
            limit: MAX_CERT_TERMS,
        });
    }
    if cert.steps.len() > MAX_CERT_STEPS {
        return Err(EGraphVerifyError::LimitExceeded {
            field: "steps",
            count: cert.steps.len(),
            limit: MAX_CERT_STEPS,
        });
    }
    let req = cert.active_flags.bits();
    let perm = policy.permitted_flags.bits();
    if (req & !perm) != 0 {
        return Err(EGraphVerifyError::UnauthorizedLawFlags {
            requested: req,
            permitted: perm,
        });
    }
    Ok(())
}

fn verify_single_step(
    ctx: StepVerifyCtx<'_>,
    custom_rules: &FastHashMap<u32, &VerifiedCustomRule>,
    idx: usize,
    step: &CertStep,
    proved: &[(CertTermId, CertTermId)],
) -> Result<(), EGraphVerifyError> {
    check_term_id(step.lhs, ctx.terms.len())?;
    check_term_id(step.rhs, ctx.terms.len())?;
    match &step.justification {
        CertJustification::Reflexivity => {
            if step.lhs != step.rhs {
                return Err(EGraphVerifyError::InvalidReflexivity {
                    step: idx,
                    lhs: step.lhs,
                    rhs: step.rhs,
                });
            }
            Ok(())
        }
        CertJustification::Rule {
            rule_id,
            forward,
            safety,
        } => verify_rule_step(
            ctx,
            custom_rules,
            RuleStepArgs {
                step_idx: idx,
                lhs: step.lhs,
                rhs: step.rhs,
                rule_id: *rule_id,
                forward: *forward,
                claimed_safety: *safety,
            },
        ),
        CertJustification::ConstantFold { forward, safety } => {
            verify_constant_fold_step(ctx, idx, step.lhs, step.rhs, *forward, *safety)
        }
        CertJustification::AcCanonicalize { forward } => {
            verify_ac_canonicalize_step(ctx, idx, step.lhs, step.rhs, *forward)
        }
        CertJustification::Congruence { child_proofs } => {
            verify_congruence_step(ctx.terms, idx, step.lhs, step.rhs, child_proofs, proved)
        }
        CertJustification::Chain { step_ids } => {
            verify_chain_step(idx, step.lhs, step.rhs, step_ids, proved)
        }
    }
}

fn verify_congruence_step(
    terms: &[CertNode],
    idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    child_proofs: &[u32],
    proved: &[(CertTermId, CertTermId)],
) -> Result<(), EGraphVerifyError> {
    let ln = &terms[lhs.0 as usize];
    let rn = &terms[rhs.0 as usize];
    if !same_operator_head(ln, rn) || ln.arity() != child_proofs.len() {
        return Err(EGraphVerifyError::InvalidCongruence {
            step: idx,
            lhs,
            rhs,
        });
    }
    let mut l_children = Vec::with_capacity(ln.arity());
    ln.for_each_child(|c| l_children.push(c));
    let mut r_children = Vec::with_capacity(rn.arity());
    rn.for_each_child(|c| r_children.push(c));

    for ((&lc, &rc), &pid) in l_children
        .iter()
        .zip(r_children.iter())
        .zip(child_proofs.iter())
    {
        if pid == SELF_EQUAL_STEP {
            if lc != rc {
                return Err(EGraphVerifyError::InvalidCongruence {
                    step: idx,
                    lhs,
                    rhs,
                });
            }
            continue;
        }
        let pi = pid as usize;
        if pi >= idx {
            return Err(EGraphVerifyError::InvalidCongruence {
                step: idx,
                lhs,
                rhs,
            });
        }
        let (pl, pr) = proved[pi];
        if !((pl == lc && pr == rc) || (pl == rc && pr == lc)) {
            return Err(EGraphVerifyError::InvalidCongruence {
                step: idx,
                lhs,
                rhs,
            });
        }
    }
    Ok(())
}

fn verify_chain_step(
    idx: usize,
    lhs: CertTermId,
    rhs: CertTermId,
    step_ids: &[u32],
    proved: &[(CertTermId, CertTermId)],
) -> Result<(), EGraphVerifyError> {
    if step_ids.len() < 2 || step_ids.len() > MAX_CERT_CHAIN_LEN {
        return Err(EGraphVerifyError::InvalidChain {
            step: idx,
            lhs,
            rhs,
        });
    }
    let mut cur = lhs;
    for &sid in step_ids {
        let si = sid as usize;
        if si >= idx {
            return Err(EGraphVerifyError::InvalidChain {
                step: idx,
                lhs,
                rhs,
            });
        }
        let (pl, pr) = proved[si];
        if pl == cur {
            cur = pr;
        } else if pr == cur {
            cur = pl;
        } else {
            return Err(EGraphVerifyError::InvalidChain {
                step: idx,
                lhs,
                rhs,
            });
        }
    }
    if cur != rhs {
        return Err(EGraphVerifyError::InvalidChain {
            step: idx,
            lhs,
            rhs,
        });
    }
    Ok(())
}

fn verify_endpoints(
    cert: &EGraphCert,
    proved: &[(CertTermId, CertTermId)],
) -> Result<(), EGraphVerifyError> {
    match proved.last().copied() {
        None if cert.initial_root == cert.final_root => Ok(()),
        None => Err(EGraphVerifyError::EndpointMismatch {
            expected_lhs: cert.initial_root,
            expected_rhs: cert.final_root,
            got_lhs: cert.initial_root,
            got_rhs: cert.initial_root,
        }),
        Some((gl, gr))
            if (gl == cert.initial_root && gr == cert.final_root)
                || (gl == cert.final_root && gr == cert.initial_root) =>
        {
            Ok(())
        }
        Some((got_lhs, got_rhs)) => Err(EGraphVerifyError::EndpointMismatch {
            expected_lhs: cert.initial_root,
            expected_rhs: cert.final_root,
            got_lhs,
            got_rhs,
        }),
    }
}

fn same_operator_head(a: &CertNode, b: &CertNode) -> bool {
    match (a, b) {
        (CertNode::Unary(oa, _), CertNode::Unary(ob, _)) => oa == ob,
        (CertNode::Binary(oa, _, _), CertNode::Binary(ob, _, _)) => oa == ob,
        (CertNode::AcMulti(oa, xa), CertNode::AcMulti(ob, xb)) => oa == ob && xa.len() == xb.len(),
        (CertNode::CtSelect { .. }, CertNode::CtSelect { .. }) => true,
        (CertNode::Op { tag: ta, args: xa }, CertNode::Op { tag: tb, args: xb }) => {
            ta == tb && xa.len() == xb.len()
        }
        _ => false,
    }
}

fn check_term_id(term: CertTermId, term_count: usize) -> Result<(), EGraphVerifyError> {
    if (term.0 as usize) >= term_count {
        return Err(EGraphVerifyError::InvalidTermId { term, term_count });
    }
    Ok(())
}
