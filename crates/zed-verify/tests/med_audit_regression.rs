//! Regression tests for `VER-03` (Rung-4 induction `IntRange.lo` soundness).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_verify::proof_kernel::BinOp;
use zed_verify::{
    BinderDomain, DischargeConfig, DischargeRequest, InductionHint, ObligationBinder,
    ObligationGrade, ProofExpr, ProofVal, discharge_obligation,
};

#[test]
fn ver_03_rung4_structural_does_not_skip_gap_below_int_range_lo() {
    let mut interner = Interner::new();
    let n = interner.intern("n");
    // False for n = 5! With `IntRange { lo: 5, hi: 100 }` and `base_val = 0`,
    // `P(0)` is true and `P(k) => P(k+1)` holds for `k >= 5`, but NOT for `k = 0..4`.
    let goal = ProofExpr::binary(
        BinOp::Or,
        ProofExpr::binary(BinOp::Eq, ProofExpr::var(n), ProofExpr::int_lit(0)),
        ProofExpr::binary(BinOp::Ge, ProofExpr::var(n), ProofExpr::int_lit(6)),
    );
    let mut req = DischargeRequest::soundness(
        "ver_03_gap_below_lo",
        vec![ObligationBinder::new(
            n,
            BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(100_000),
            },
        )],
        goal,
    );
    req.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::from(0)),
        step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::var(n), ProofExpr::int_lit(1)),
    });
    let verdict = discharge_obligation(&req, &DischargeConfig::default());
    assert!(
        !matches!(verdict.grade, ObligationGrade::Proved { .. }),
        "false goal (n == 0 || n >= 6) over [5, 100] must NEVER be Proved: {verdict:?}"
    );
}

#[test]
fn ver_03_rung4_structural_still_proves_valid_int_range_goals() {
    let mut interner = Interner::new();
    let n = interner.intern("n");
    let mut req_exact = DischargeRequest::soundness(
        "ver_03_valid_exact",
        vec![ObligationBinder::new(
            n,
            BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(100_000),
            },
        )],
        ProofExpr::binary(BinOp::Ge, ProofExpr::var(n), ProofExpr::int_lit(5)),
    );
    req_exact.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::from(5)),
        step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::var(n), ProofExpr::int_lit(1)),
    });
    let v_exact = discharge_obligation(&req_exact, &DischargeConfig::default());
    assert!(
        matches!(v_exact.grade, ObligationGrade::Proved { .. }),
        "v_exact={v_exact:?}"
    );

    let mut req_below = DischargeRequest::soundness(
        "ver_03_valid_below",
        vec![ObligationBinder::new(
            n,
            BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(100_000),
            },
        )],
        ProofExpr::binary(BinOp::Ge, ProofExpr::var(n), ProofExpr::int_lit(0)),
    );
    req_below.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::from(0)),
        step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::var(n), ProofExpr::int_lit(1)),
    });
    let v_below = discharge_obligation(&req_below, &DischargeConfig::default());
    assert!(
        matches!(v_below.grade, ObligationGrade::Proved { .. }),
        "v_below={v_below:?}"
    );
}

#[test]
fn ver_03_rung4_functional_does_not_vacuously_prove_base_below_int_range_lo() {
    let mut interner = Interner::new();
    let n = interner.intern("n");
    // False for n = 5! With `IntRange { lo: 5, hi: 100 }` and `base_cond = (n <= 0)`,
    // `n >= 5 && n <= 0` would be vacuously UNSAT if `IntRange.lo` were not widened.
    let mut req = DischargeRequest::soundness(
        "ver_03_func_vacuous_base",
        vec![ObligationBinder::new(
            n,
            BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(100_000),
            },
        )],
        ProofExpr::binary(BinOp::Ge, ProofExpr::var(n), ProofExpr::int_lit(6)),
    );
    req.induction_hint = Some(InductionHint::Functional {
        var: n,
        base_cond: ProofExpr::binary(BinOp::Le, ProofExpr::var(n), ProofExpr::int_lit(0)),
        rec_arg: ProofExpr::binary(BinOp::Sub, ProofExpr::var(n), ProofExpr::int_lit(1)),
    });
    let verdict = discharge_obligation(&req, &DischargeConfig::default());
    assert!(
        !matches!(verdict.grade, ObligationGrade::Proved { .. }),
        "false functional-induction goal over [5, 100] must NEVER be Proved: {verdict:?}"
    );
}
