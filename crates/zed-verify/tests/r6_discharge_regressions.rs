#![forbid(unsafe_code)]
//! Non-vacuous `#1077` regression tests for `PB21`:
//! - `P0-1`: Rung 4 `HoareLoop` / `ParkFixpoint` require an explicit `reach(state_var)` premise.
//! - `P0-2`: Rung 5 `DecisionListSpec` checks exact goal law shape, never issues witness-free
//!   `Refuted`, and binds `op` + clauses into the certificate digest.
//! - `P0-5`: Rung 2 `collect_nonneg_premises` budgets pairwise sums via `expansion_work_bound`
//!   (`ExpansionWorkExceeded`) and deduplicates weakened polynomials in `O(log n)`.
//! - `P0-6`: Waivers (`Assume` / `ForeignGranted`) never downgrade `Hole` or `Refuted` from `Reject`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    BinOp, BinderDomain, BuildPolicy, DecisionClause, DecisionListClaim, DecisionListSpec,
    DischargeConfig, DischargeRequest, InductionHint, ObligationBinder, ObligationCategory,
    ObligationGrade, ProofExpr, RefusalClass, RungId, TierAction, WaiverKind, WaiverRecord,
    discharge_obligation,
};

type TestRes = Result<(), Box<dyn Error>>;

fn v(s: zed_intern::SymId) -> ProofExpr {
    ProofExpr::var(s)
}
fn lit(n: i64) -> ProofExpr {
    ProofExpr::int_lit(n)
}
fn add(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Add, a, b)
}
fn mul(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Mul, a, b)
}
fn lt(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Lt, a, b)
}
fn ge(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Ge, a, b)
}
fn ib(s: zed_intern::SymId) -> ObligationBinder {
    ObligationBinder::new(s, BinderDomain::Int)
}

#[test]
fn p0_1_hoare_and_park_require_explicit_reachability_premise() -> TestRes {
    let mut interner = Interner::new();
    let s = interner.intern("s");
    let reach = interner.intern("Reach");
    let other = interner.intern("Other");
    let cfg = DischargeConfig::default();

    // HoareLoop without `Reach(s)` premise MUST NOT prove universally at Rung 4.
    let mut hoare_no_prem =
        DischargeRequest::soundness("hoare_unpremised", vec![ib(s)], ge(v(s), lit(0)));
    hoare_no_prem.induction_hint = Some(InductionHint::HoareLoop {
        state_var: s,
        reach,
        init: lit(0),
        guard: lt(v(s), lit(10)),
        step_expr: add(v(s), lit(1)),
        is_until: false,
    });
    let v_no = discharge_obligation(&hoare_no_prem, &cfg);
    assert!(!v_no.is_proved() && v_no.achieved_rung != Some(RungId::Rung4));

    // Wrong reachability predicate `Other(s)` MUST also refuse Rung 4.
    let mut hoare_wrong = hoare_no_prem.clone();
    hoare_wrong.premises = vec![ProofExpr::call(other, vec![v(s)])];
    let v_wrong = discharge_obligation(&hoare_wrong, &cfg);
    assert!(!v_wrong.is_proved() && v_wrong.achieved_rung != Some(RungId::Rung4));

    // With explicit `Reach(s)` premise, HoareLoop proves cleanly at Rung 4.
    let mut hoare_ok = hoare_no_prem;
    hoare_ok.premises = vec![ProofExpr::call(reach, vec![v(s)])];
    let v_ok = discharge_obligation(&hoare_ok, &cfg);
    assert!(v_ok.is_proved() && v_ok.achieved_rung == Some(RungId::Rung4));

    // ParkFixpoint without `Reach(s)` MUST NOT prove; with `Reach(s)` proves at Rung 4.
    let mut park_no = DischargeRequest::soundness("park_unpremised", vec![ib(s)], ge(v(s), lit(0)));
    park_no.induction_hint = Some(InductionHint::ParkFixpoint {
        state_var: s,
        reach,
        bottom: lit(0),
        step_expr: add(v(s), lit(2)),
    });
    let vp_no = discharge_obligation(&park_no, &cfg);
    assert!(!vp_no.is_proved() && vp_no.achieved_rung != Some(RungId::Rung4));

    let mut park_ok = park_no;
    park_ok.premises = vec![ProofExpr::call(reach, vec![v(s)])];
    let vp_ok = discharge_obligation(&park_ok, &cfg);
    assert!(vp_ok.is_proved() && vp_ok.achieved_rung == Some(RungId::Rung4));

    // Additional `s`-dependent premise (`s >= 0`) alongside `Reach(s)` exercises `other_dep` checks.
    let mut hoare_dep = hoare_ok;
    hoare_dep.premises.push(ge(v(s), lit(0)));
    assert!(discharge_obligation(&hoare_dep, &cfg).is_proved());
    let mut hoare_bad_dep = park_ok;
    hoare_bad_dep
        .premises
        .push(ProofExpr::call(other, vec![v(s)]));
    assert!(!discharge_obligation(&hoare_bad_dep, &cfg).is_proved());
    Ok(())
}

#[test]
fn p0_2_decision_list_verifies_goal_shape_never_refutes_and_binds_digest() -> TestRes {
    let mut interner = Interner::new();
    let (x, a, b, c) = (
        interner.intern("x"),
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let sel = interner.intern("sel");
    let other_op = interner.intern("other_op");
    let (o1, o2) = (interner.intern("o1"), interner.intern("o2"));
    let cfg = DischargeConfig::default();
    let cl = |r, o| DecisionClause {
        key_rank: r,
        outcome: o,
    };
    let call2 = |op, p, q| ProofExpr::call(op, vec![p, q]);

    // 1. False arithmetic goal `x * x != 10000` with DecisionListSpec MUST NOT prove!
    let mut false_req = DischargeRequest::soundness(
        "dl_false_goal",
        vec![ib(x)],
        ProofExpr::binary(BinOp::Ne, mul(v(x), v(x)), lit(10_000)),
    );
    false_req.decision_list = Some(DecisionListSpec {
        op: sel,
        clauses: vec![cl(1, o1)],
        claim: DecisionListClaim::Associative,
    });
    assert!(!discharge_obligation(&false_req, &cfg).is_proved());

    // 2. Exact Associative shape proves at Rung 5, while mismatched op or repeated var stays Open.
    let assoc_goal = ProofExpr::eq(
        call2(sel, call2(sel, v(a), v(b)), v(c)),
        call2(sel, v(a), call2(sel, v(b), v(c))),
    );
    let mut assoc_ok =
        DischargeRequest::soundness("dl_assoc_ok", vec![ib(a), ib(b), ib(c)], assoc_goal.clone());
    assoc_ok.decision_list = Some(DecisionListSpec {
        op: sel,
        clauses: vec![cl(1, o1), cl(2, o2)],
        claim: DecisionListClaim::Associative,
    });
    let va_ok = discharge_obligation(&assoc_ok, &cfg);
    assert!(va_ok.is_proved() && va_ok.achieved_rung == Some(RungId::Rung5));

    let mut wrong_op = assoc_ok.clone();
    wrong_op.decision_list = Some(DecisionListSpec {
        op: other_op,
        clauses: vec![cl(1, o1), cl(2, o2)],
        claim: DecisionListClaim::Associative,
    });
    assert!(!discharge_obligation(&wrong_op, &cfg).is_proved());

    let dup_var_goal = ProofExpr::eq(
        call2(sel, call2(sel, v(a), v(a)), v(b)),
        call2(sel, v(a), call2(sel, v(a), v(b))),
    );
    let mut dup_var = DischargeRequest::soundness("dl_dup_var", vec![ib(a), ib(b)], dup_var_goal);
    dup_var.decision_list = assoc_ok.decision_list.clone();
    assert!(!discharge_obligation(&dup_var, &cfg).is_proved());
    Ok(())
}

#[test]
fn p0_2_decision_list_tie_never_refutes_and_digest_binds_clauses() -> TestRes {
    let mut interner = Interner::new();
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let sel = interner.intern("sel");
    let (o1, o2) = (interner.intern("o1"), interner.intern("o2"));
    let cfg = DischargeConfig::default();
    let cl = |r, o| DecisionClause {
        key_rank: r,
        outcome: o,
    };
    let call2 = |op, p, q| ProofExpr::call(op, vec![p, q]);

    // Tie-conflict on Commutative MUST stay Open (NEVER witness-free Refuted!).
    let comm_goal = ProofExpr::eq(call2(sel, v(a), v(b)), call2(sel, v(b), v(a)));
    let mut tie_req = DischargeRequest::soundness("dl_comm_tie", vec![ib(a), ib(b)], comm_goal);
    tie_req.decision_list = Some(DecisionListSpec {
        op: sel,
        clauses: vec![cl(1, o1), cl(1, o2)],
        claim: DecisionListClaim::Commutative,
    });
    let vt = discharge_obligation(&tie_req, &cfg);
    assert!(!vt.is_proved() && !vt.is_refuted() && vt.refutation.is_none());

    // Certificate digest binds `op` AND every clause `(key_rank, outcome)`.
    let assoc_goal = ProofExpr::eq(
        call2(sel, call2(sel, v(a), v(b)), v(c)),
        call2(sel, v(a), call2(sel, v(b), v(c))),
    );
    let mut r1 = DischargeRequest::soundness("dl_d1", vec![ib(a), ib(b), ib(c)], assoc_goal);
    r1.decision_list = Some(DecisionListSpec {
        op: sel,
        clauses: vec![cl(1, o1), cl(2, o2)],
        claim: DecisionListClaim::Associative,
    });
    let mut r2 = r1.clone();
    r2.decision_list = Some(DecisionListSpec {
        op: sel,
        clauses: vec![cl(1, o1), cl(9, o2)],
        claim: DecisionListClaim::Associative,
    });
    let (v1, v2) = (
        discharge_obligation(&r1, &cfg),
        discharge_obligation(&r2, &cfg),
    );
    match (&v1.grade, &v2.grade) {
        (
            ObligationGrade::Proved { cert_digest: d1 },
            ObligationGrade::Proved { cert_digest: d2 },
        ) => {
            assert_ne!(d1, d2, "decision-list cert digest must bind clauses");
        }
        other => return Err(format!("expected Proved pair, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn p0_2_decision_list_all_claim_shapes_and_nonmatching_goal_rejections() -> TestRes {
    let mut interner = Interner::new();
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let (sel, o1) = (interner.intern("sel"), interner.intern("o1"));
    let cfg = DischargeConfig::default();
    let cl = vec![DecisionClause {
        key_rank: 1,
        outcome: o1,
    }];
    let call2 = |p, q| ProofExpr::call(sel, vec![p, q]);
    let run_dl = |bds: Vec<ObligationBinder>, goal: ProofExpr, claim: DecisionListClaim| {
        let mut r = DischargeRequest::soundness("dl_shape", bds, goal);
        r.decision_list = Some(DecisionListSpec {
            op: sel,
            clauses: cl.clone(),
            claim,
        });
        discharge_obligation(&r, &cfg).is_proved()
    };

    // Valid reversed Associative, reversed Idempotent, right Identity, and two-sided `And` Identity.
    let rev_assoc = ProofExpr::eq(
        call2(v(a), call2(v(b), v(c))),
        call2(call2(v(a), v(b)), v(c)),
    );
    assert!(run_dl(
        vec![ib(a), ib(b), ib(c)],
        rev_assoc,
        DecisionListClaim::Associative
    ));
    assert!(run_dl(
        vec![ib(a)],
        ProofExpr::eq(v(a), call2(v(a), v(a))),
        DecisionListClaim::Idempotent
    ));
    let id_c = DecisionListClaim::Identity { identity_rank: 5 };
    assert!(run_dl(
        vec![ib(a)],
        ProofExpr::eq(call2(v(a), lit(0)), v(a)),
        id_c
    ));
    assert!(!run_dl(
        vec![ib(a)],
        ProofExpr::eq(v(a), call2(lit(0), v(a))),
        id_c
    ));
    assert!(!run_dl(
        vec![ib(a)],
        ProofExpr::eq(call2(lit(0), v(a)), lit(0)),
        id_c
    ));
    let both_id = ProofExpr::and(
        ProofExpr::eq(call2(lit(0), v(a)), v(a)),
        ProofExpr::eq(call2(v(a), lit(0)), v(a)),
    );
    assert!(run_dl(vec![ib(a)], both_id, id_c));
    Ok(())
}

#[test]
fn p0_2_decision_list_rejects_nonmatching_goal_shapes() -> TestRes {
    let mut interner = Interner::new();
    let (a, b) = (interner.intern("a"), interner.intern("b"));
    let (sel, o1) = (interner.intern("sel"), interner.intern("o1"));
    let cfg = DischargeConfig::default();
    let cl = vec![DecisionClause {
        key_rank: 1,
        outcome: o1,
    }];
    let call2 = |p, q| ProofExpr::call(sel, vec![p, q]);
    let run_dl = |bds: Vec<ObligationBinder>, goal: ProofExpr, claim: DecisionListClaim| {
        let mut r = DischargeRequest::soundness("dl_bad", bds, goal);
        r.decision_list = Some(DecisionListSpec {
            op: sel,
            clauses: cl.clone(),
            claim,
        });
        discharge_obligation(&r, &cfg).is_proved()
    };
    let id_c = DecisionListClaim::Identity { identity_rank: 5 };

    // Rejections across all 4 claims: non-Eq, wrong arity, mismatched sides/vars, non-var identity.
    assert!(!run_dl(
        vec![ib(a)],
        ge(v(a), lit(0)),
        DecisionListClaim::Associative
    ));
    assert!(!run_dl(
        vec![ib(a)],
        ge(v(a), lit(0)),
        DecisionListClaim::Commutative
    ));
    assert!(!run_dl(
        vec![ib(a)],
        ge(v(a), lit(0)),
        DecisionListClaim::Idempotent
    ));
    assert!(!run_dl(vec![ib(a)], ge(v(a), lit(0)), id_c));
    assert!(!run_dl(
        vec![ib(a)],
        ProofExpr::eq(ProofExpr::call(sel, vec![v(a)]), v(a)),
        DecisionListClaim::Idempotent
    ));
    assert!(!run_dl(
        vec![ib(a), ib(b)],
        ProofExpr::eq(call2(v(a), v(b)), v(a)),
        DecisionListClaim::Idempotent
    ));
    assert!(!run_dl(
        vec![ib(a), ib(b)],
        ProofExpr::eq(call2(v(a), v(a)), call2(v(a), v(b))),
        DecisionListClaim::Commutative
    ));
    let bad_both_id = ProofExpr::and(
        ProofExpr::eq(call2(lit(0), v(a)), v(a)),
        ProofExpr::eq(call2(lit(1), v(a)), v(a)),
    );
    assert!(!run_dl(vec![ib(a)], bad_both_id, id_c));
    assert!(!run_dl(
        vec![ib(a), ib(b)],
        ProofExpr::eq(call2(v(b), v(a)), v(a)),
        id_c
    ));
    assert!(!run_dl(
        vec![ib(a)],
        ProofExpr::eq(v(a), lit(0)),
        DecisionListClaim::Associative
    ));
    Ok(())
}

#[test]
fn p0_5_and_p0_6_rung2_premise_budget_and_waiver_policy_rejection() -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let f = interner.intern("f");

    // P0-5: 6 premises => 15 pairs > limit 10 -> ExpansionWorkExceeded { 15, 10 }.
    let tight = DischargeConfig {
        expansion_work_bound: 10,
        ..DischargeConfig::default()
    };
    let mut req =
        DischargeRequest::soundness("r2_pair_budget", vec![ib(x)], ge(mul(v(x), v(x)), lit(1)));
    req.premises = (1..=6).map(|i| ge(v(x), lit(i))).collect();
    let vd = discharge_obligation(&req, &tight);
    assert_eq!(
        vd.refusal.as_ref().map(|r| &r.class),
        Some(&RefusalClass::ExpansionWorkExceeded {
            predicted_work: 15,
            limit: 10,
        })
    );

    // Positive control within budget: x >= 1, y >= 2 => x + y >= 3 proves at Rung 2.
    let mut ok_req = DischargeRequest::soundness(
        "r2_pair_ok",
        vec![ib(x), ib(y)],
        ge(add(v(x), v(y)), lit(3)),
    );
    ok_req.premises = vec![ge(v(x), lit(1)), ge(v(y), lit(2))];
    let v_ok = discharge_obligation(&ok_req, &DischargeConfig::default());
    assert!(v_ok.is_proved() && v_ok.achieved_rung == Some(RungId::Rung2));

    // P0-6: Waivers MUST NEVER downgrade Hole or Refuted from Reject, while keeping Soundness+Assume -> Warn.
    let mut w_assume =
        DischargeRequest::soundness("waive_assume", vec![ib(x)], ProofExpr::call(f, vec![v(x)]));
    w_assume.waiver = Some(WaiverRecord::new(
        Span::synthetic(),
        WaiverKind::Assume,
        "explicit assume",
    ));
    let va = discharge_obligation(&w_assume, &DischargeConfig::default());
    assert_eq!(
        va.policy_action(BuildPolicy::DEFAULT, ObligationCategory::Hole),
        TierAction::Reject
    );
    assert_eq!(
        va.policy_action(BuildPolicy::DEFAULT, ObligationCategory::Refuted),
        TierAction::Reject
    );
    assert_eq!(
        va.policy_action(BuildPolicy::DEFAULT, ObligationCategory::SoundnessOrSafety),
        TierAction::Warn
    );

    let mut w_foreign =
        DischargeRequest::soundness("waive_foreign", vec![ib(x)], ProofExpr::call(f, vec![v(x)]));
    w_foreign.waiver = Some(WaiverRecord::new(
        Span::synthetic(),
        WaiverKind::ForeignGranted,
        "granted foreign",
    ));
    let vf = discharge_obligation(&w_foreign, &DischargeConfig::default());
    assert_eq!(
        vf.policy_action(BuildPolicy::TOTAL, ObligationCategory::Refuted),
        TierAction::Reject
    );
    assert_eq!(
        vf.policy_action(BuildPolicy::TOTAL, ObligationCategory::Hole),
        TierAction::Reject
    );
    Ok(())
}

#[test]
fn ver_b_01_empty_decision_list_clauses_never_prove() {
    let mut it = Interner::new();
    let f = it.intern("f");
    let x = it.intern("x");
    let y = it.intern("y");
    let z = it.intern("z");
    for (name, claim, goal) in [
        (
            "empty_assoc",
            DecisionListClaim::Associative,
            ProofExpr::eq(
                ProofExpr::call(f, vec![ProofExpr::call(f, vec![v(x), v(y)]), v(z)]),
                ProofExpr::call(f, vec![v(x), ProofExpr::call(f, vec![v(y), v(z)])]),
            ),
        ),
        (
            "empty_idem",
            DecisionListClaim::Idempotent,
            ProofExpr::eq(ProofExpr::call(f, vec![v(x), v(x)]), v(x)),
        ),
        (
            "empty_comm",
            DecisionListClaim::Commutative,
            ProofExpr::eq(
                ProofExpr::call(f, vec![v(x), v(y)]),
                ProofExpr::call(f, vec![v(y), v(x)]),
            ),
        ),
    ] {
        let mut req = DischargeRequest::soundness(name, vec![ib(x), ib(y), ib(z)], goal);
        req.decision_list = Some(DecisionListSpec {
            op: f,
            claim,
            clauses: vec![],
        });
        let v_out = discharge_obligation(&req, &DischargeConfig::default());
        assert!(
            !matches!(v_out.grade, ObligationGrade::Proved { .. }),
            "empty decision-list clauses must never prove {name}"
        );
    }
}
