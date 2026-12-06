//! End-to-end Layer-4 bridge & 4-way differential parity tests for
//! `R6-03/cost-plan`:
//! 1. Frontend `zed-check::cost_check::check_unit_cost_plan` bridged cleanly
//!    into independent tiny-TCB `zed-verify::cost_cert::verify_cost_cert_with_subject`
//!    (`Grade::Proved`) + canonical binary codec round-trip + ZIR `EdgeFact.cost`
//!    (`CostHint::WorkSpan`) agreement.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//!    proving `@cost`, `@noalloc`, `@stack`, `@fused`, and `@equivalent` are
//!    conservative static refinements with identical runtime results.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::cost_check::{
    CheckedCostFn, CostCheckConfig, CostClaim as CheckClaim, CostClaimKind as CheckKind,
    CostExpr as CheckExpr, CostMonomial as CheckMono, MemoryContract as CheckMem,
    SizeVar as CheckVar, check_unit_cost_plan,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_span::FileId;
use zed_verify::{
    CostBoundsSummary, CostCert, CostClaim, CostClaimKind, CostExpr, CostMonomial, CostTerm,
    ExpFactor, Grade, MemoryContract, SizeVar, decode_cost_cert, encode_cost_cert,
    verify_cost_cert_with_subject,
};
use zed_zir::CostHint;

type TestRes = Result<(), Box<dyn Error>>;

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

fn checked_fn_to_cert(cf: &CheckedCostFn, unit_cost_required: bool) -> CostCert {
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

#[test]
fn frontend_cost_plan_bridges_to_tiny_tcb_cert_and_4way_parity() -> TestRes {
    let src = r#"
@cost(#required);

@cost(O(1))
@noalloc
O(x: int) -> int = x;

@cost(O(1))
@noalloc
gen_n(k: int) -> int = k;

@cost(O(1))
@noalloc
@stack(bytes: 1 with units("KiB"))
fast_tri(n: int) -> int = (n * (n + 1)) / 2;

@cost(O(n), depth: O(n))
@noalloc
rec_tri(n: int) -> int = if n <= 0 { 0 } else { n + rec_tri(n - 1) };

@cost(O(n))
@equivalent(inputs: gen_n, cases: [4, 10])
auto_tri(n: int) -> int = if n < 8 { rec_tri(n) } else { fast_tri(n) };

@cost(O(1))
@noalloc
main() -> (int, int, int) = (
    auto_tri(5),
    auto_tri(10),
    fast_tri(10) - rec_tri(10),
);
"#;

    let src_plain = r#"
fast_tri(n: int) -> int = (n * (n + 1)) / 2;
rec_tri(n: int) -> int = if n <= 0 { 0 } else { n + rec_tri(n - 1) };
auto_tri(n: int) -> int = if n < 8 { rec_tri(n) } else { fast_tri(n) };
main() -> (int, int, int) = (
    auto_tri(5),
    auto_tri(10),
    fast_tri(10) - rec_tri(10),
);
"#;

    // 1. Frontend checking + cost_check -> tiny-TCB CostCert replay -> ZIR WorkSpan parity
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        !typed.has_errors(),
        "unexpected type errors: {:?}",
        typed.diags
    );
    let cost_report = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig { strict_mode: true },
    );
    assert!(cost_report.ran_analysis);
    assert!(cost_report.unit_cost_required);
    assert!(
        cost_report.is_ok(),
        "unexpected cost refusals: {:?}",
        cost_report.refusals
    );
    assert_eq!(cost_report.functions.len(), 6);
    assert_eq!(cost_report.equivalents.len(), 1);

    for cf in &cost_report.functions {
        let cert = checked_fn_to_cert(cf, cost_report.unit_cost_required);
        let wire = encode_cost_cert(&cert);
        let decoded = decode_cost_cert(&wire)?;
        let verified = verify_cost_cert_with_subject(&decoded, cf.subject_digest)?;
        assert_eq!(verified.grade, Grade::Proved);
        assert_eq!(verified.zir_cost_hint, cf.edge_cost_hint);
        assert!(matches!(verified.zir_cost_hint, CostHint::WorkSpan { .. }));
    }

    // 2. 4-way differential parity (Kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB)
    //    on BOTH the annotated source and plain source, proving conservative refinement erasure.
    let rep = verify_differential("r6_cost_plan_parity", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert_eq!(rep.kernel_canonical, "tuple:(int:15,int:55,int:0)");

    let rep_plain = verify_differential(
        "r6_cost_plan_parity_plain",
        src_plain,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_plain.kernel_canonical, rep.kernel_canonical);
    assert_eq!(rep_plain.aot_canonical, rep.aot_canonical);
    Ok(())
}
