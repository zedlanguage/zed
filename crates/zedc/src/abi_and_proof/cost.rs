//! Convert checked source cost claims into independent replay subjects.
#![forbid(unsafe_code)]

use zed_check::cost_check::{
    CheckedCostFn, CostClaim as CheckClaim, CostClaimKind as CheckKind, CostExpr as CheckExpr,
    CostMonomial as CheckMono, MemoryContract as CheckMem, SizeVar as CheckVar,
};
use zed_verify::{
    CostBoundsSummary, CostCert, CostClaim, CostClaimKind, CostExpr, CostMonomial, CostTerm,
    ExpFactor, MemoryContract, SizeVar,
};

fn bridge_var(v: CheckVar) -> SizeVar {
    match v {
        CheckVar::Param(i) => SizeVar::Param(i),
        CheckVar::Len(i) => SizeVar::Len(i),
        CheckVar::Card(i) => SizeVar::Card(i),
        CheckVar::ShapeDim(i, a) => SizeVar::ShapeDim(i, a),
        CheckVar::FieldSize(i, s) => SizeVar::FieldSize(i, s),
    }
}

fn bridge_mono(m: &CheckMono) -> CostMonomial {
    CostMonomial {
        poly: m.poly.iter().map(|&(v, p)| (bridge_var(v), p)).collect(),
        logs: m.logs.iter().map(|&(v, l)| (bridge_var(v), l)).collect(),
        exps: m
            .exps
            .iter()
            .map(|e| ExpFactor {
                var: bridge_var(e.var),
                var_power: e.var_power,
                base: e.base.clone(),
            })
            .collect(),
    }
}

fn bridge_expr(e: &CheckExpr) -> CostExpr {
    match e {
        CheckExpr::Unbounded => CostExpr::Unbounded,
        CheckExpr::Sum(ts) => CostExpr::Sum(
            ts.iter()
                .map(|t| CostTerm {
                    coeff: t.coeff.clone(),
                    monomial: bridge_mono(&t.monomial),
                })
                .collect(),
        ),
    }
}

fn bridge_claim(c: &CheckClaim) -> CostClaim {
    CostClaim {
        kind: match c.kind {
            CheckKind::BigO => CostClaimKind::BigO,
            CheckKind::LittleO => CostClaimKind::LittleO,
            CheckKind::AtMost => CostClaimKind::AtMost,
        },
        bound: bridge_expr(&c.bound),
    }
}

fn bridge_mem(m: CheckMem) -> MemoryContract {
    MemoryContract {
        noalloc: m.noalloc,
        preallocated_bytes: m.preallocated_bytes,
        fused: m.fused,
        stack_bytes_limit: m.stack_bytes_limit,
    }
}

pub(super) fn checked_fn_to_cert(cf: &CheckedCostFn, unit_cost_required: bool) -> CostCert {
    CostCert {
        subject_digest: cf.subject_digest,
        unit_cost_required,
        summary: CostBoundsSummary {
            work_lb: bridge_expr(&cf.facets.work_lb),
            work_ub: bridge_expr(&cf.facets.cost_with_multipliers),
            depth_ub: bridge_expr(&cf.facets.depth_with_multipliers),
            alloc_bytes_ub: bridge_expr(&cf.facets.alloc_bytes_ub),
            stack_bytes_ub: cf.facets.stack_bytes_ub,
            fused: cf.facets.fused,
            preallocated_bytes: cf.facets.preallocated_bytes,
        },
        work_claim: cf.work_claim.as_ref().map(bridge_claim),
        depth_claim: cf.depth_claim.as_ref().map(bridge_claim),
        super_linearithmic_reason: cf.super_linearithmic_reason.clone(),
        memory_contract: bridge_mem(cf.memory_contract),
    }
}

#[cfg(test)]
#[path = "../../tests/support/cost_bridge.rs"]
mod tests;
