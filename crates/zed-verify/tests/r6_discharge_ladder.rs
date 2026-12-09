//! Unit and adversarial tests for the tiny-TCB Obligation Grade Lattice,
//! monotonic three-tier build policy (`design/04-06 §2`), and spec-fixed
//! nine-rung discharge engine (`design/04-06 §3`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    BinOp, BinderDomain, BuildPolicy, BuildTier, DecisionClause, DecisionListClaim,
    DecisionListSpec, DischargeConfig, DischargeRequest, EvalBinding, EvalDomain, InductionHint,
    LawContext, LawId, ObligationBinder, ObligationCategory, ObligationGrade, OperatorSyms,
    ProofExpr, ProofKernelReplayInput, ProofTerm, ProofVal, RefusalClass, ReplayContext,
    RewriteLawSpec, RungId, StirlingCongruenceResult, TierAction, UnOp, WaiverKind, WaiverRecord,
    build_witness_artifact, compute_obligation_digest, decide_stirling_congruence,
    discharge_obligation, evaluate_tier_policy, expr_digest, shrink_collection_halving,
    shrink_int_halving, stirling_second_kind, verify_proof_artifact_replay_only,
};

type TestRes = Result<(), Box<dyn Error>>;

fn tag_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("r6.discharge.test");
    h.write_str(tag);
    h.finish()
}

fn v(s: SymId) -> ProofExpr {
    ProofExpr::var(s)
}
fn lit(n: i64) -> ProofExpr {
    ProofExpr::int_lit(n)
}
fn add(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Add, a, b)
}
fn sub(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Sub, a, b)
}
fn mul(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Mul, a, b)
}
fn mod_e(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::ModEuclid, a, b)
}
fn lt(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Lt, a, b)
}
fn ge(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Ge, a, b)
}
fn ib(s: SymId) -> ObligationBinder {
    ObligationBinder::new(s, BinderDomain::Int)
}
fn bb(s: SymId) -> ObligationBinder {
    ObligationBinder::new(s, BinderDomain::Bool)
}
fn run(
    n: &str,
    bs: Vec<ObligationBinder>,
    g: ProofExpr,
    c: &DischargeConfig,
) -> zed_verify::DischargeVerdict {
    discharge_obligation(&DischargeRequest::soundness(n, bs, g), c)
}

fn intern_many<const N: usize>(i: &mut Interner, names: [&str; N]) -> [SymId; N] {
    names.map(|s| i.intern(s))
}

#[test]
fn obligation_grade_lattice_and_monotonic_three_tier_policy_table() -> TestRes {
    let d1 = tag_digest("d1");
    let d2 = tag_digest("d2");
    let (u, o, b, ce, pr, ax) = (
        ObligationGrade::Unknown,
        ObligationGrade::Obligated {
            test_id: d1,
            case_count: 32,
        },
        ObligationGrade::Bounded {
            bound_digest: d1,
            checked_points: 64,
        },
        ObligationGrade::CheckedExhaustive {
            domain_digest: d1,
            checked_points: 4,
        },
        ObligationGrade::Proved { cert_digest: d2 },
        ObligationGrade::Axiom,
    );
    // Exact poset: Axiom > CheckedExhaustive | Proved > Bounded > Obligated > Unknown
    for (g, ok, lbl) in [
        (&u, false, "Unknown"),
        (&o, false, "Obligated"),
        (&b, false, "Bounded"),
        (&ce, true, "CheckedExhaustive"),
        (&pr, true, "Proved"),
        (&ax, true, "Axiom"),
    ] {
        assert_eq!((g.is_proof_grade(), g.label()), (ok, lbl));
    }
    for (a, b_g, exp) in [
        (&u, &o, Some(Ordering::Less)),
        (&o, &b, Some(Ordering::Less)),
        (&b, &ce, Some(Ordering::Less)),
        (&b, &pr, Some(Ordering::Less)),
        (&ce, &pr, None),
        (&ce, &ce, Some(Ordering::Equal)),
        (&ce, &ax, Some(Ordering::Less)),
        (&pr, &ax, Some(Ordering::Less)),
        (&ax, &u, Some(Ordering::Greater)),
    ] {
        assert_eq!(a.partial_cmp_lattice(b_g), exp);
    }
    assert_eq!(
        (
            ax.to_kernel_grade(),
            pr.to_kernel_grade(),
            b.to_kernel_grade(),
            u.to_kernel_grade()
        ),
        (
            zed_verify::Grade::Axiom,
            zed_verify::Grade::Proved,
            zed_verify::Grade::Checked,
            zed_verify::Grade::Assumed
        )
    );
    assert_eq!(
        (
            BuildTier::Default.as_str(),
            BuildTier::Strict.as_str(),
            BuildTier::Total.as_str()
        ),
        ("build", "build --strict", "build --total")
    );
    use ObligationCategory as Cat;
    use TierAction as Act;
    let rows = [
        (
            Cat::SoundnessOrSafety,
            Act::Reject,
            Act::Reject,
            Act::Reject,
        ),
        (Cat::Refuted, Act::Reject, Act::Reject, Act::Reject),
        (Cat::Hole, Act::Reject, Act::Reject, Act::Reject),
        (Cat::UnprovenBugSite, Act::Warn, Act::Reject, Act::Reject),
        (Cat::WrittenTrust, Act::Warn, Act::Reject, Act::Reject),
        (
            Cat::GrantedForeignAssertion,
            Act::Note,
            Act::Note,
            Act::Note,
        ),
        (Cat::LibzedOsLayer, Act::Silent, Act::Silent, Act::Silent),
        (Cat::NonIsolatedForeign, Act::Warn, Act::Reject, Act::Reject),
        (
            Cat::UnprovedMemoryBound,
            Act::Warn,
            Act::Reject,
            Act::Reject,
        ),
        (
            Cat::EquivalentWithoutInputs,
            Act::Warn,
            Act::Reject,
            Act::Reject,
        ),
        (Cat::UnprovedTermination, Act::Warn, Act::Warn, Act::Reject),
    ];
    for (cat, exp_def, exp_strict, exp_total) in rows {
        let a_def = evaluate_tier_policy(BuildPolicy::DEFAULT, cat, false);
        let a_str = evaluate_tier_policy(BuildPolicy::STRICT, cat, false);
        let a_tot = evaluate_tier_policy(BuildPolicy::TOTAL, cat, false);
        assert_eq!((a_def, a_str, a_tot), (exp_def, exp_strict, exp_total));
        assert!(a_def <= a_str && a_str <= a_tot);
    }
    assert_eq!(
        evaluate_tier_policy(BuildPolicy::TOTAL, Cat::SoundnessOrSafety, true),
        Act::Silent
    );
    assert_eq!(
        evaluate_tier_policy(BuildPolicy::TOTAL, Cat::UnprovedTermination, true),
        Act::Silent
    );
    assert_eq!(
        evaluate_tier_policy(BuildPolicy::DEFAULT, Cat::PreallocatedMemoryBound, false),
        Act::Silent
    );
    assert!(
        evaluate_tier_policy(
            BuildPolicy::DEFAULT.with_preallocated(true),
            Cat::PreallocatedMemoryBound,
            false
        )
        .is_reject()
    );
    assert_eq!(
        evaluate_tier_policy(
            BuildPolicy::TOTAL.with_preallocated(true),
            Cat::PreallocatedMemoryBound,
            true
        ),
        Act::Silent
    );
    let _waivers = [
        WaiverKind::Assume,
        WaiverKind::CheckOff,
        WaiverKind::Fair,
        WaiverKind::ForeignUngranted,
        WaiverKind::ForeignGranted,
    ];
    Ok(())
}

#[test]
fn rung1_exhaustive_parametric_naturality_and_mixed_binders() -> TestRes {
    let mut interner = Interner::new();
    let [a, b, x, y, t_var, ok_atom, err_atom] =
        intern_many(&mut interner, ["a", "b", "x", "y", "T", "ok", "err"]);
    let cfg = DischargeConfig::default();

    // 1. Ground true & false.
    let v_true = run("ground_true", Vec::new(), ProofExpr::bool_lit(true), &cfg);
    assert!(
        v_true.is_proved()
            && v_true.achieved_rung == Some(RungId::Rung1)
            && v_true.witness_term.is_some()
    );

    let v_false = run("ground_false", Vec::new(), ProofExpr::bool_lit(false), &cfg);
    assert!(v_false.is_refuted() && v_false.rungs_attempted == vec![RungId::Rung1]);

    // 2. Finite bool + atoms + int range + tuple product.
    let bool_req = DischargeRequest::soundness(
        "demorgan",
        vec![bb(a), bb(b)],
        ProofExpr::eq(
            ProofExpr::unary(UnOp::Not, ProofExpr::and(v(a), v(b))),
            ProofExpr::or(
                ProofExpr::unary(UnOp::Not, v(a)),
                ProofExpr::unary(UnOp::Not, v(b)),
            ),
        ),
    );
    let v_bool = discharge_obligation(&bool_req, &cfg);
    assert_eq!(
        v_bool.grade,
        ObligationGrade::CheckedExhaustive {
            domain_digest: v_bool.obligation_digest,
            checked_points: 4,
        }
    );

    let atom_req = DischargeRequest::soundness(
        "atom_eq",
        vec![ObligationBinder::new(
            a,
            BinderDomain::FiniteAtoms(vec![ok_atom, err_atom]),
        )],
        ProofExpr::or(
            ProofExpr::eq(v(a), ProofExpr::atom_lit(ok_atom)),
            ProofExpr::eq(v(a), ProofExpr::atom_lit(err_atom)),
        ),
    );
    assert!(discharge_obligation(&atom_req, &cfg).is_proved());

    let tuple_req = DischargeRequest::soundness(
        "tuple_domain",
        vec![ObligationBinder::new(
            a,
            BinderDomain::Tuple(vec![
                BinderDomain::Bool,
                BinderDomain::IntRange {
                    lo: Int::zero(),
                    hi: Int::from(1),
                },
            ]),
        )],
        ProofExpr::eq(v(a), v(a)),
    );
    assert!(matches!(
        discharge_obligation(&tuple_req, &cfg).grade,
        ObligationGrade::CheckedExhaustive {
            checked_points: 4,
            ..
        }
    ));

    // Empty range is vacuously CheckedExhaustive with 0 points.
    let empty_req = DischargeRequest::soundness(
        "empty_range",
        vec![ObligationBinder::new(
            x,
            BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(2),
            },
        )],
        ProofExpr::bool_lit(false),
    );
    assert!(discharge_obligation(&empty_req, &cfg).is_proved());

    // 3. Parametric naturality index instance (`T := int` on distinct slot indices).
    let ps = |n| BinderDomain::ParametricShape {
        type_var: t_var,
        arity: n,
    };
    let mut param_ok = DischargeRequest::soundness(
        "param_id",
        vec![ObligationBinder::new(x, ps(3))],
        ProofExpr::eq(v(x), v(x)),
    );
    param_ok.parametric_naturality_safe = true;
    assert!(discharge_obligation(&param_ok, &cfg).is_proved());

    let mut param_bad = DischargeRequest::soundness(
        "param_bad",
        vec![
            ObligationBinder::new(x, ps(2)),
            ObligationBinder::new(y, ps(2)),
        ],
        ProofExpr::eq(v(x), v(y)),
    );
    param_bad.parametric_naturality_safe = true;
    let v_pbad = discharge_obligation(&param_bad, &cfg);
    assert!(v_pbad.is_refuted() && v_pbad.achieved_rung.is_none());

    param_bad.parametric_naturality_safe = false;
    assert!(
        discharge_obligation(&param_bad, &cfg)
            .rungs_attempted
            .contains(&RungId::Rung2)
    );

    // 4. Mixed finite (`Bool`) + infinite (`Int`) forwards residuals to Rung 2.
    let mixed = DischargeRequest::soundness(
        "mixed_bool_int",
        vec![bb(a), ib(x), ib(y)],
        ProofExpr::If {
            cond: Box::new(v(a)),
            then_branch: Box::new(ProofExpr::eq(add(v(x), v(y)), add(v(y), v(x)))),
            else_branch: Box::new(ProofExpr::eq(mul(v(x), v(y)), mul(v(y), v(x)))),
        },
    );
    let mixed_direct = DischargeRequest::soundness(
        "mixed_direct",
        vec![bb(a), ib(x), ib(y)],
        ProofExpr::implies(v(a), ProofExpr::eq(add(v(x), v(y)), add(v(y), v(x)))),
    );
    let _ = discharge_obligation(&mixed, &cfg);
    let v_mix = discharge_obligation(&mixed_direct, &cfg);
    assert!(v_mix.is_proved() && v_mix.achieved_rung == Some(RungId::Rung1));
    Ok(())
}

#[test]
fn rung2_factor_preserving_anti_blowup_stirling_bilinear_anf_and_lattice() -> TestRes {
    let mut interner = Interner::new();
    let [x, y, w, h, a, b, c, pow_sym, min_sym, foo_sym] = intern_many(
        &mut interner,
        ["x", "y", "w", "h", "a", "b", "c", "pow", "min", "foo"],
    );
    let cfg = DischargeConfig {
        op_syms: OperatorSyms {
            pow: Some(pow_sym),
            min: Some(min_sym),
            max: None,
        },
        ..DischargeConfig::default()
    };

    // 1. Factor-preserving check proves `(1 + x)^4096 == (1 + x)^2048 * (1 + x)^2048` WITHOUT expanding!
    let base = add(lit(1), v(x));
    let lhs = ProofExpr::call(pow_sym, vec![base.clone(), lit(4096)]);
    let half = ProofExpr::call(pow_sym, vec![base.clone(), lit(2048)]);
    let v_fp = run(
        "fp4096",
        vec![ib(x)],
        ProofExpr::eq(lhs, mul(half.clone(), half)),
        &cfg,
    );
    assert!(v_fp.is_proved() && v_fp.achieved_rung == Some(RungId::Rung2));

    // Uninterpreted 2-arg `foo(x, 2) == x * x` MUST NOT be misclassified as `pow`!
    let un_g = ProofExpr::eq(
        ProofExpr::call(foo_sym, vec![v(x), lit(2)]),
        mul(v(x), v(x)),
    );
    assert!(!run("uninterp_not_pow", vec![ib(x)], un_g, &cfg).is_proved());

    // 2. Anti-blowup bound W refuses `(1 + x + y)^32 == 0` BEFORE expanding!
    let tri = add(add(lit(1), v(x)), v(y));
    let huge_g = ProofExpr::eq(ProofExpr::call(pow_sym, vec![tri, lit(32)]), lit(0));
    let v_huge = run("anti_blowup_W", vec![ib(x), ib(y)], huge_g, &cfg);
    assert!(!v_huge.is_proved());
    assert!(matches!(
        v_huge.refusal.as_ref().map(|r| &r.class),
        Some(RefusalClass::ExpansionWorkExceeded { .. })
    ));

    // 3. Falling-factorial Stirling residue test:
    for (n, k, exp) in [(0, 0, 1), (4, 0, 0), (4, 2, 7), (5, 3, 25)] {
        assert_eq!(stirling_second_kind(n, k), Int::from(exp));
    }

    let x3 = mul(v(x), mul(v(x), v(x)));
    let v_st = run(
        "x3_m6",
        vec![ib(x)],
        ProofExpr::eq(mod_e(sub(x3, v(x)), lit(6)), lit(0)),
        &cfg,
    );
    assert!(v_st.is_proved() && v_st.achieved_rung == Some(RungId::Rung2));

    let odd_g = ProofExpr::implies(
        ProofExpr::eq(mod_e(v(x), lit(2)), lit(1)),
        ProofExpr::eq(mod_e(mul(v(x), v(x)), lit(8)), lit(1)),
    );
    assert!(run("odd_sq_mod8", vec![ib(x)], odd_g, &cfg).is_proved());

    let st_bad_g = ProofExpr::eq(mod_e(add(mul(v(x), v(x)), v(x)), lit(3)), lit(0));
    let v_st_bad = run("x2_x_m3", vec![ib(x)], st_bad_g, &cfg);
    let ce = v_st_bad.refutation.ok_or("missing Stirling refutation")?;
    assert_eq!(
        (ce.rung, ce.bindings),
        (RungId::Rung2, vec![(x, ProofVal::Int(Int::one()))])
    );

    // Direct `decide_stirling_congruence` edge checks: non-positive modulus & out-of-range `c`.
    let empty_poly = std::collections::BTreeMap::new();
    assert_eq!(
        decide_stirling_congruence(&empty_poly, &Int::zero(), &Int::zero(), &[x], 1024),
        StirlingCongruenceResult::ExceedsBound
    );
    assert!(matches!(
        decide_stirling_congruence(&empty_poly, &Int::from(3), &Int::from(5), &[x], 1024),
        StirlingCongruenceResult::Refuted { .. }
    ));

    // 4. Bilinear premise layer: `0 <= y < h, 0 <= x < w => y * w + x < h * w`!
    let mut stride_req = DischargeRequest::soundness(
        "symbolic_stride_bound",
        vec![ib(y), ib(h), ib(x), ib(w)],
        lt(add(mul(v(y), v(w)), v(x)), mul(v(h), v(w))),
    );
    stride_req.premises = vec![
        ProofExpr::le(lit(0), v(y)),
        lt(v(y), v(h)),
        ProofExpr::le(lit(0), v(x)),
        lt(v(x), v(w)),
    ];
    let v_stride = discharge_obligation(&stride_req, &cfg);
    assert!(v_stride.is_proved() && v_stride.achieved_rung == Some(RungId::Rung2));

    // 5. Boolean GF(2) ANF (bypass Rung 1 via `max_eval_points = 1`): proves tautology & refutes non-tautology!
    let anf_cfg = DischargeConfig {
        max_eval_points: 1,
        ..cfg
    };
    let anf_ok = DischargeRequest::soundness(
        "anf_taut",
        vec![bb(a), bb(b)],
        ProofExpr::eq(
            ProofExpr::binary(BinOp::Ne, v(a), v(b)),
            ProofExpr::unary(UnOp::Not, ProofExpr::eq(v(a), v(b))),
        ),
    );
    let v_anf_ok = discharge_obligation(&anf_ok, &anf_cfg);
    assert!(v_anf_ok.is_proved() && v_anf_ok.achieved_rung == Some(RungId::Rung2));

    let anf_bad = DischargeRequest::soundness(
        "anf_bad",
        vec![bb(a), bb(b)],
        ProofExpr::implies(v(a), v(b)),
    );
    let v_anf_bad = discharge_obligation(&anf_bad, &anf_cfg);
    assert!(v_anf_bad.is_refuted());
    assert_eq!(
        v_anf_bad.refutation.as_ref().map(|r| r.rung),
        Some(RungId::Rung2)
    );

    // 6. Lattice normal form: `a + min(b, c) == min(a + b, a + c)`.
    let lat_req = DischargeRequest::soundness(
        "lattice_dist",
        vec![ib(a), ib(b), ib(c)],
        ProofExpr::eq(
            add(v(a), ProofExpr::call(min_sym, vec![v(b), v(c)])),
            ProofExpr::call(min_sym, vec![add(v(a), v(b)), add(v(a), v(c))]),
        ),
    );
    let v_lat = discharge_obligation(&lat_req, &cfg);
    assert!(v_lat.is_proved() && v_lat.achieved_rung == Some(RungId::Rung2));

    // 7. Hilbert's 10th nonlinear Diophantine structural refusal (`x*x + y*y >= 0`) vs sample refutation (`x*y == x+y`).
    let nl_refuse = DischargeRequest::soundness(
        "nl_sum_squares",
        vec![ib(x), ib(y)],
        ge(add(mul(v(x), v(x)), mul(v(y), v(y))), lit(0)),
    );
    let v_nl = discharge_obligation(&nl_refuse, &cfg);
    assert_eq!(
        v_nl.refusal.as_ref().map(|r| &r.class),
        Some(&RefusalClass::NonlinearDiophantine)
    );

    let nl_bad = DischargeRequest::soundness(
        "nl_false",
        vec![ib(x), ib(y)],
        ProofExpr::eq(mul(v(x), v(y)), add(v(x), v(y))),
    );
    assert!(discharge_obligation(&nl_bad, &cfg).is_refuted());
    Ok(())
}

#[test]
fn rungs_3_to_9_rewrites_induction_splits_bmc_shrinker_mandatory_rung8_and_waivers() -> TestRes {
    let mut interner = Interner::new();
    let [x, y, s, f, g, p_fn, o1, o2] =
        intern_many(&mut interner, ["x", "y", "s", "f", "g", "p", "o1", "o2"]);
    let cfg = DischargeConfig::default();

    // Rung 3: weakly term-acyclic rewrite `f(g(x)) -> g(x)` + AC sorting discharges `f(g(x + y)) == g(y + x)`!
    let mut r3_ok = DischargeRequest::soundness(
        "rung3_idemp",
        vec![ib(x), ib(y)],
        ProofExpr::eq(
            ProofExpr::call(f, vec![ProofExpr::call(g, vec![add(v(x), v(y))])]),
            ProofExpr::call(g, vec![add(v(y), v(x))]),
        ),
    );
    r3_ok.rewrite_laws.push(RewriteLawSpec {
        id: LawId(0),
        binders: vec![x],
        lhs: ProofExpr::call(f, vec![ProofExpr::call(g, vec![ProofExpr::var(x)])]),
        rhs: ProofExpr::call(g, vec![ProofExpr::var(x)]),
    });
    let v_r3 = discharge_obligation(&r3_ok, &cfg);
    assert!(v_r3.is_proved());
    assert_eq!(v_r3.achieved_rung, Some(RungId::Rung3));

    // Rung 3 rejects cyclic rewrite systems fail-closed (`f(x) -> g(x)`, `g(x) -> f(x)`).
    let mut r3_cyc = r3_ok.clone();
    r3_cyc.rewrite_laws = vec![
        RewriteLawSpec {
            id: LawId(0),
            binders: vec![x],
            lhs: ProofExpr::call(f, vec![ProofExpr::var(x)]),
            rhs: ProofExpr::call(g, vec![ProofExpr::var(x)]),
        },
        RewriteLawSpec {
            id: LawId(1),
            binders: vec![x],
            lhs: ProofExpr::call(g, vec![ProofExpr::var(x)]),
            rhs: ProofExpr::call(f, vec![ProofExpr::var(x)]),
        },
    ];
    let v_cyc = discharge_obligation(&r3_cyc, &cfg);
    assert_eq!(
        v_cyc.refusal.as_ref().map(|r| &r.class),
        Some(&RefusalClass::CyclicRewriteSystem)
    );

    // Rung 4: Hoare loop, Park fixpoint, and Structural induction (plus base-case refutation).
    let mut r4_hoare = DischargeRequest::soundness("hoare_loop_inv", vec![ib(s)], ge(v(s), lit(0)));
    r4_hoare.premises = vec![ProofExpr::call(f, vec![v(s)])];
    r4_hoare.induction_hint = Some(InductionHint::HoareLoop {
        state_var: s,
        reach: f,
        init: lit(0),
        guard: lt(v(s), lit(10)),
        step_expr: add(v(s), lit(1)),
        is_until: false,
    });
    let v_r4 = discharge_obligation(&r4_hoare, &cfg);
    assert!(v_r4.is_proved() && v_r4.achieved_rung == Some(RungId::Rung4));

    let mut r4_park = DischargeRequest::soundness("park_inv", vec![ib(s)], ge(v(s), lit(0)));
    r4_park.premises = vec![ProofExpr::call(f, vec![v(s)])];
    r4_park.induction_hint = Some(InductionHint::ParkFixpoint {
        state_var: s,
        reach: f,
        bottom: lit(0),
        step_expr: add(v(s), lit(2)),
    });
    assert!(discharge_obligation(&r4_park, &cfg).is_proved());

    let mut r4_bad_base = DischargeRequest::soundness("bad_base", vec![ib(s)], ge(v(s), lit(0)));
    r4_bad_base.induction_hint = Some(InductionHint::Structural {
        var: s,
        base_val: ProofVal::Int(Int::from(-1)),
        step_expr: add(v(s), lit(1)),
    });
    assert!(discharge_obligation(&r4_bad_base, &cfg).is_refuted());

    // Rung 5: Ordered decision-list bypass (commutative proved vs tie-conflict stays Open).
    let dc = |r, o| DecisionClause {
        key_rank: r,
        outcome: o,
    };
    let dl_comm_goal = ProofExpr::eq(
        ProofExpr::call(p_fn, vec![v(x), v(y)]),
        ProofExpr::call(p_fn, vec![v(y), v(x)]),
    );
    let mut dl_req = DischargeRequest::soundness("dl_comm_ok", vec![ib(x), ib(y)], dl_comm_goal);
    dl_req.decision_list = Some(DecisionListSpec {
        op: p_fn,
        clauses: vec![dc(1, o1), dc(2, o2)],
        claim: DecisionListClaim::Commutative,
    });
    let v_dl = discharge_obligation(&dl_req, &cfg);
    assert!(v_dl.is_proved() && v_dl.achieved_rung == Some(RungId::Rung5));

    let mut dl_tie = dl_req.clone();
    dl_tie.decision_list = Some(DecisionListSpec {
        op: p_fn,
        clauses: vec![dc(1, o1), dc(1, o2)],
        claim: DecisionListClaim::Commutative,
    });
    let v_dl_tie = discharge_obligation(&dl_tie, &cfg);
    assert!(!v_dl_tie.is_proved() && !v_dl_tie.is_refuted());

    // Rung 5 non-explosive conditional split: proves when both halves close, HALTS when both stay open!
    let split_ok = DischargeRequest::soundness(
        "split_closes",
        vec![ib(x)],
        ProofExpr::eq(
            ProofExpr::If {
                cond: Box::new(ge(v(x), lit(0))),
                then_branch: Box::new(add(v(x), lit(0))),
                else_branch: Box::new(mul(v(x), lit(1))),
            },
            v(x),
        ),
    );
    let v_sp = discharge_obligation(&split_ok, &cfg);
    assert!(v_sp.is_proved() && v_sp.achieved_rung == Some(RungId::Rung5));

    let split_open = DischargeRequest::soundness(
        "split_both_open_halts",
        vec![ib(x)],
        ProofExpr::If {
            cond: Box::new(ProofExpr::call(p_fn, vec![v(x)])),
            then_branch: Box::new(ProofExpr::call(f, vec![v(x)])),
            else_branch: Box::new(ProofExpr::call(g, vec![v(x)])),
        },
    );
    assert!(matches!(
        discharge_obligation(&split_open, &cfg)
            .refusal
            .as_ref()
            .map(|r| &r.class),
        Some(RefusalClass::SplitBothHalvesOpen { .. })
    ));

    // Rung 6: explicit BMC bound yields `Bounded` (below proof grade!) and refutes violations.
    // Exercise bounded and sampled fallback after integer elimination exhausts its budget.
    let fallback = DischargeConfig {
        omega_budget: zed_verify::OmegaWorkBudget::strict(0, 0, 0),
        ..cfg
    };
    let bmc_req = DischargeRequest::soundness(
        "explicit_bmc",
        vec![ib(x).with_explicit_bmc_bound(Int::from(-3), Int::from(3))],
        lt(v(x), lit(100)),
    );
    let v_bmc = discharge_obligation(&bmc_req, &fallback);
    assert!(!v_bmc.is_proved() && v_bmc.achieved_rung == Some(RungId::Rung6));
    assert!(matches!(
        v_bmc.grade,
        ObligationGrade::Bounded {
            checked_points: 7,
            ..
        }
    ));
    assert!(
        v_bmc
            .policy_action(BuildPolicy::DEFAULT, ObligationCategory::SoundnessOrSafety)
            .is_reject()
    );
    let bmc_bad = DischargeRequest::soundness(
        "explicit_bmc_refuted",
        vec![ib(x).with_explicit_bmc_bound(Int::from(-3), Int::from(3))],
        lt(v(x), lit(2)),
    );
    assert!(discharge_obligation(&bmc_bad, &fallback).is_refuted());

    // Rung 7: BLAKE3 deterministic property testing + O(log |v|) / O(n log n) halving shrinker!
    let prop_req = DischargeRequest::soundness(
        "proptest_refutes_and_shrinks",
        vec![ib(x)],
        lt(v(x), lit(2)),
    );
    let (v_pt1, v_pt2) = (
        discharge_obligation(&prop_req, &fallback),
        discharge_obligation(&prop_req, &fallback),
    );
    assert_eq!(v_pt1, v_pt2, "Rung 7 must be 100% deterministic");
    let ce7 = v_pt1.refutation.as_ref().ok_or("missing Rung 7 witness")?;
    assert_eq!(
        (ce7.rung, &ce7.bindings),
        (RungId::Rung7, &vec![(x, ProofVal::Int(Int::from(2)))])
    );

    let (shrunk_i, i_steps) = shrink_int_halving(&Int::from(1_000_000), |n| *n >= Int::from(17));
    assert!(shrunk_i == Int::from(17) && i_steps <= 25);

    let big: Vec<i64> = (0..128).collect();
    let (shrunk_vec, v_steps) =
        shrink_collection_halving(&big, |xs| xs.contains(&0) && xs.contains(&127));
    assert!(shrunk_vec == vec![0, 127] && v_steps <= 64);
    for (xs, want) in [
        (&[][..], vec![]),
        (&[1i64, 2, 3, 4][..], vec![]),
        (&[9, 1, 2, 3][..], vec![9]),
        (&[1, 2, 3, 9][..], vec![9]),
        (&[7, 1, 8][..], vec![7, 8]),
    ] {
        let got = shrink_collection_halving(xs, |s| want.iter().all(|w| s.contains(w))).0;
        assert_eq!(got, want);
    }

    // Rung 8: MANDATORY validation even when Rung 1 already proved `CheckedExhaustive`!
    let law_ctx = LawContext::new();
    let cat_s = ObligationCategory::SoundnessOrSafety;
    let mut r8_stale =
        DischargeRequest::soundness("stale_rung8", vec![bb(x)], ProofExpr::eq(v(x), v(x)));
    r8_stale.law_ctx = Some(&law_ctx);
    r8_stale.rung8_proof = Some(ProofTerm::Use {
        rule: LawId(99),
        args: Vec::new(),
    });
    let v_stale = discharge_obligation(&r8_stale, &cfg);
    assert!(
        v_stale.rungs_attempted.contains(&RungId::Rung1)
            && v_stale.rungs_attempted.contains(&RungId::Rung8)
    );
    assert!(
        matches!(v_stale.rung8_verified, Some(Err(_)))
            && !v_stale.is_proved()
            && !v_stale.licenses_optimization()
    );
    assert_eq!(
        v_stale.policy_action(BuildPolicy::DEFAULT, cat_s),
        TierAction::Reject
    );

    let mut r8_valid =
        DischargeRequest::soundness("valid_rung8", Vec::new(), ProofExpr::eq(lit(7), lit(7)));
    r8_valid.law_ctx = Some(&law_ctx);
    r8_valid.rung8_proof = Some(ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    });
    let v_r8 = discharge_obligation(&r8_valid, &cfg);
    assert!(v_r8.is_proved());
    let art = v_r8
        .witness_artifact
        .as_ref()
        .ok_or("expected Rung 8 ZedProofArtifact")?;
    let replay_ctx = ReplayContext::new().with_proof_kernel_input(
        expr_digest(&r8_valid.goal),
        ProofKernelReplayInput {
            ctx: &law_ctx,
            goal: &r8_valid.goal,
        },
    );
    assert_eq!(
        verify_proof_artifact_replay_only(art, &replay_ctx)?
            .verified_subjects
            .len(),
        1
    );

    let routine = DischargeRequest::soundness("routine_r1", Vec::new(), ProofExpr::bool_lit(true));
    let v_routine = discharge_obligation(&routine, &cfg);
    assert_eq!(build_witness_artifact(&v_routine, &routine)?, None);

    // Rung 9: Waivers — NEVER override refutation, emit `unneeded_waiver` when proved, Warn/Reject by tier!
    let w = |r| Some(WaiverRecord::new(Span::synthetic(), WaiverKind::Assume, r));
    let mut rw =
        DischargeRequest::soundness("refuted_waived", Vec::new(), ProofExpr::bool_lit(false));
    rw.waiver = w("trust me");
    let v_rw = discharge_obligation(&rw, &cfg);
    assert!(
        v_rw.is_refuted()
            && !v_rw.licenses_optimization()
            && v_rw.policy_action(BuildPolicy::DEFAULT, cat_s) == TierAction::Reject
    );

    let mut pw =
        DischargeRequest::soundness("proved_waived", Vec::new(), ProofExpr::bool_lit(true));
    pw.waiver = w("redundant");
    let v_pw = discharge_obligation(&pw, &cfg);
    assert!(
        v_pw.unneeded_waiver && v_pw.policy_action(BuildPolicy::DEFAULT, cat_s) == TierAction::Note
    );
    assert_eq!(
        v_pw.policy_action(BuildPolicy::STRICT, cat_s),
        TierAction::Reject
    );

    let mut ow = DischargeRequest::soundness(
        "open_waived",
        vec![ib(x)],
        ProofExpr::call(p_fn, vec![v(x)]),
    );
    ow.waiver = w("external invariant");
    let v_ow = discharge_obligation(&ow, &cfg);
    assert!(
        v_ow.licenses_optimization()
            && v_ow.policy_action(BuildPolicy::DEFAULT, cat_s) == TierAction::Warn
    );
    assert_eq!(
        v_ow.policy_action(BuildPolicy::STRICT, cat_s),
        TierAction::Reject
    );

    assert_eq!(
        compute_obligation_digest(&routine.binders, &routine.premises, &routine.goal),
        v_routine.obligation_digest
    );
    let rnums: Vec<u8> = [
        RungId::Rung1,
        RungId::Rung2,
        RungId::Rung3,
        RungId::Rung4,
        RungId::Rung5,
        RungId::Rung6,
        RungId::Rung7,
        RungId::Rung8,
        RungId::Rung9,
    ]
    .iter()
    .map(|r| r.number())
    .collect();
    assert_eq!(rnums, vec![1, 2, 3, 4, 5, 6, 7, 8, 9]);
    let _ = EvalBinding {
        var: x,
        domain: EvalDomain::Bool,
    };
    Ok(())
}

#[test]
fn edge_paths_eval_subst_blowup_stirling_and_induction() -> TestRes {
    let mut interner = Interner::new();
    let [x, y, z, max_sym, f, o1] = intern_many(&mut interner, ["x", "y", "z", "max", "f", "o1"]);
    let cfg = DischargeConfig {
        op_syms: OperatorSyms {
            pow: None,
            min: None,
            max: Some(max_sym),
        },
        ..DischargeConfig::default()
    };

    // 1. Ground eval covering Neg, DivEuclid, ModEuclid, Gt, Let, Tuple, and div-by-zero.
    let eval_expr = ProofExpr::Let {
        name: x,
        value: Box::new(ProofExpr::unary(UnOp::Neg, lit(-10))),
        body: Box::new(ProofExpr::and(
            ProofExpr::eq(ProofExpr::binary(BinOp::DivEuclid, v(x), lit(3)), lit(3)),
            ProofExpr::and(
                ProofExpr::eq(mod_e(v(x), lit(3)), lit(1)),
                ProofExpr::and(
                    ProofExpr::binary(BinOp::Gt, v(x), lit(2)),
                    ProofExpr::eq(
                        ProofExpr::Tuple(vec![v(x), lit(1)]),
                        ProofExpr::Tuple(vec![lit(10), lit(1)]),
                    ),
                ),
            ),
        )),
    };
    assert!(run("eval_ops", Vec::new(), eval_expr, &cfg).is_proved());
    let div0 = ProofExpr::eq(ProofExpr::binary(BinOp::DivEuclid, lit(1), lit(0)), lit(0));
    assert!(!run("div0", Vec::new(), div0, &cfg).is_proved());

    // 2. FiniteVals + shadowed Let + multivariate Stirling + vacuous residue + `max` lattice + blowup.
    let fv_b = ObligationBinder::new(
        x,
        BinderDomain::FiniteVals(vec![
            ProofVal::Int(Int::from(1)),
            ProofVal::Int(Int::from(2)),
        ]),
    );
    let fv_g = ProofExpr::Let {
        name: x,
        value: Box::new(lit(5)),
        body: Box::new(ProofExpr::eq(v(x), lit(5))),
    };
    assert!(run("finite_vals", vec![fv_b], fv_g, &cfg).is_proved());

    let mv_g = ProofExpr::eq(
        mod_e(
            mul(sub(mul(v(x), v(x)), v(x)), sub(mul(v(y), v(y)), v(y))),
            lit(4),
        ),
        lit(0),
    );
    assert!(run("mv_stirling_mod4", vec![ib(x), ib(y)], mv_g, &cfg).is_proved());

    let vac_g = ProofExpr::implies(
        ProofExpr::eq(mod_e(v(x), lit(2)), lit(5)),
        ProofExpr::bool_lit(false),
    );
    assert!(run("vacuous_res", vec![ib(x)], vac_g, &cfg).is_proved());

    let max_g = ProofExpr::eq(
        add(v(x), ProofExpr::call(max_sym, vec![v(y), v(z)])),
        ProofExpr::call(max_sym, vec![add(v(x), v(y)), add(v(x), v(z))]),
    );
    assert!(run("max_lattice", vec![ib(x), ib(y), ib(z)], max_g, &cfg).is_proved());

    let tight_cfg = DischargeConfig {
        expansion_work_bound: 2,
        ..cfg
    };
    let blow_g = ProofExpr::eq(
        mul(add(v(x), v(y)), add(v(x), v(y))),
        add(mul(v(x), v(x)), v(y)),
    );
    assert!(matches!(
        run("blowup", vec![ib(x), ib(y)], blow_g, &tight_cfg)
            .refusal
            .as_ref()
            .map(|r| &r.class),
        Some(RefusalClass::ExpansionWorkExceeded { limit: 2, .. })
    ));

    let mut fn_ind = DischargeRequest::soundness("fn_ind", vec![ib(x)], ProofExpr::eq(v(x), v(x)));
    fn_ind.induction_hint = Some(InductionHint::Functional {
        var: x,
        base_cond: ProofExpr::le(v(x), lit(0)),
        rec_arg: sub(v(x), lit(1)),
    });
    assert!(discharge_obligation(&fn_ind, &cfg).is_proved());

    let fc = |a, b| ProofExpr::call(f, vec![a, b]);
    let dl_cases = [
        (
            DecisionListClaim::Idempotent,
            vec![ib(x)],
            ProofExpr::eq(fc(v(x), v(x)), v(x)),
        ),
        (
            DecisionListClaim::Associative,
            vec![ib(x), ib(y), ib(z)],
            ProofExpr::eq(fc(fc(v(x), v(y)), v(z)), fc(v(x), fc(v(y), v(z)))),
        ),
        (
            DecisionListClaim::Identity { identity_rank: 5 },
            vec![ib(x)],
            ProofExpr::eq(fc(lit(0), v(x)), v(x)),
        ),
    ];
    for (claim, bds, goal) in dl_cases {
        let mut req = DischargeRequest::soundness("dl_claim", bds, goal);
        req.decision_list = Some(DecisionListSpec {
            op: f,
            clauses: vec![DecisionClause {
                key_rank: 1,
                outcome: o1,
            }],
            claim,
        });
        assert!(discharge_obligation(&req, &cfg).is_proved());
    }
    assert!(matches!(
        run("prop_pass", vec![ib(x)], ge(mul(v(x), v(x)), lit(0)), &cfg).grade,
        ObligationGrade::Obligated { .. }
    ));
    let mut r8_no_ctx =
        DischargeRequest::soundness("r8_no_ctx", Vec::new(), ProofExpr::bool_lit(true));
    r8_no_ctx.rung8_proof = Some(ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    });
    assert!(discharge_obligation(&r8_no_ctx, &cfg).is_proved());
    r8_no_ctx.rung8_proof = Some(ProofTerm::Use {
        rule: LawId(0),
        args: Vec::new(),
    });
    assert!(!discharge_obligation(&r8_no_ctx, &cfg).is_proved());
    Ok(())
}
