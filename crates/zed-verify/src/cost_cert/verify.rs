//! Independent fail-closed verifier for [`super::CostCert`] (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_hash::Digest;

use crate::Grade;

use super::codec::cost_cert_digest;
use super::dominance::{
    check_claim_dominates_zero_alloc, cost_at_most_dominates, cost_depth_within_work,
};
use super::expr::CostExpr;
use super::{
    CostCert, CostCertError, CostClaim, CostVerifyReport, MAX_REASON_BYTES, MemoryContract,
};

/// Independently verifies `cert`, confirming subject digest matches `expected_subject`.
pub fn verify_cost_cert_with_subject(
    cert: &CostCert,
    expected_subject: Digest,
) -> Result<CostVerifyReport, CostCertError> {
    if cert.subject_digest != expected_subject {
        return Err(CostCertError::SubjectDigestMismatch);
    }
    verify_cost_cert(cert)
}

/// Independently verifies every canonical, consistency, asymptotic/exact claim,
/// `@cost(#required);`, and memory-contract obligation on `cert`.
pub fn verify_cost_cert(cert: &CostCert) -> Result<CostVerifyReport, CostCertError> {
    validate_summary_canonical_and_consistent(cert)?;
    validate_reason_cap(cert)?;

    let work_exceeds = cert.summary.work_ub.exceeds_n_log_n();
    let claim_exceeds = cert
        .work_claim
        .as_ref()
        .is_some_and(|c| c.bound.exceeds_n_log_n());
    let exceeds_n_log_n = work_exceeds || claim_exceeds;

    if cert.unit_cost_required {
        if cert.summary.work_ub.is_unbounded() {
            return Err(CostCertError::UnitCostRequiredViolation {
                detail: "derived work is `#unbounded` under `@cost(#required);`",
            });
        }
        let Some(wc) = &cert.work_claim else {
            return Err(CostCertError::UnitCostRequiredViolation {
                detail: "missing explicit `@cost(...)` claim under `@cost(#required);`",
            });
        };
        if wc.bound.is_unbounded() {
            return Err(CostCertError::UnboundedClaim { axis: "work" });
        }
        if exceeds_n_log_n && !has_nonempty_reason(cert.super_linearithmic_reason.as_deref()) {
            return Err(CostCertError::MissingSuperLinearithmicReason);
        }
    }

    if let Some(wc) = &cert.work_claim {
        verify_single_claim("work", wc, &cert.summary.work_ub)?;
    }
    if let Some(dc) = &cert.depth_claim {
        verify_single_claim("depth", dc, &cert.summary.depth_ub)?;
    }

    verify_memory_contract(cert.memory_contract, cert)?;

    Ok(CostVerifyReport {
        grade: Grade::Proved,
        cert_digest: cost_cert_digest(cert),
        zir_cost_hint: cert.summary.to_zir_cost_hint(),
        exceeds_n_log_n,
    })
}

fn validate_expr_field(expr: &CostExpr, field: &'static str) -> Result<(), CostCertError> {
    expr.validate_canonical()
        .map_err(|detail| CostCertError::NonCanonicalExpr { field, detail })
}

fn validate_summary_canonical_and_consistent(cert: &CostCert) -> Result<(), CostCertError> {
    let s = &cert.summary;
    validate_expr_field(&s.work_lb, "summary.work_lb")?;
    validate_expr_field(&s.work_ub, "summary.work_ub")?;
    validate_expr_field(&s.depth_ub, "summary.depth_ub")?;
    validate_expr_field(&s.alloc_bytes_ub, "summary.alloc_bytes_ub")?;
    if !cost_at_most_dominates(&s.work_ub, &s.work_lb) {
        return Err(CostCertError::InconsistentSummary {
            detail: "work_lb exceeds work_ub",
        });
    }
    if !cost_depth_within_work(&s.work_ub, &s.depth_ub) {
        return Err(CostCertError::InconsistentSummary {
            detail: "depth_ub exceeds work_ub",
        });
    }
    Ok(())
}

fn validate_reason_cap(cert: &CostCert) -> Result<(), CostCertError> {
    if let Some(reason) = &cert.super_linearithmic_reason
        && reason.len() > MAX_REASON_BYTES
    {
        return Err(CostCertError::NonCanonicalExpr {
            field: "super_linearithmic_reason",
            detail: "reason exceeds MAX_REASON_BYTES",
        });
    }
    Ok(())
}

fn has_nonempty_reason(reason: Option<&str>) -> bool {
    reason.is_some_and(|s| !s.trim().is_empty())
}

fn verify_single_claim(
    axis: &'static str,
    claim: &CostClaim,
    derived: &super::CostExpr,
) -> Result<(), CostCertError> {
    validate_expr_field(&claim.bound, axis)?;
    if claim.bound.is_unbounded() {
        return Err(CostCertError::UnboundedClaim { axis });
    }
    if !check_claim_dominates_zero_alloc(&claim.bound, claim.kind, derived) {
        return Err(CostCertError::ClaimNotSatisfied {
            axis,
            kind: claim.kind,
        });
    }
    Ok(())
}

fn verify_memory_contract(c: MemoryContract, cert: &CostCert) -> Result<(), CostCertError> {
    let s = &cert.summary;
    if c.noalloc && !s.alloc_bytes_ub.is_zero() {
        return Err(CostCertError::MemoryContractViolated {
            contract: "noalloc",
            detail: "function may allocate heap bytes under `@noalloc`",
        });
    }
    if let Some(limit) = c.preallocated_bytes {
        let Some(pre) = s.preallocated_bytes else {
            return Err(CostCertError::MemoryContractViolated {
                contract: "preallocated",
                detail: "missing static preallocated buffer bound",
            });
        };
        let Some(alloc_const) = s.alloc_bytes_ub.eval_const_u64() else {
            return Err(CostCertError::MemoryContractViolated {
                contract: "preallocated",
                detail: "heap allocation bound is symbolic/unbounded under `@preallocated`",
            });
        };
        if pre > limit || alloc_const > limit {
            return Err(CostCertError::MemoryContractViolated {
                contract: "preallocated",
                detail: "required buffer bytes exceed declared `@preallocated` bound",
            });
        }
    }
    if c.fused && !s.fused {
        return Err(CostCertError::MemoryContractViolated {
            contract: "fused",
            detail: "pipeline materializes intermediate collection under `@fused`",
        });
    }
    if let Some(limit) = c.stack_bytes_limit
        && s.stack_bytes_ub > limit
    {
        return Err(CostCertError::MemoryContractViolated {
            contract: "stack",
            detail: "derived stack frame bound exceeds declared `@stack(bytes: ...)` limit",
        });
    }
    Ok(())
}
