//! Targeted branch-coverage tests for every rung and helper in
//! `zed_verify::discharge`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, InductionHint, LawId, ObligationBinder,
    ObligationGrade, ProofExpr, ProofVal, RefusalClass, RewriteLawSpec, RungId, UnOp,
    discharge_obligation, shrink_int_halving,
};

type TestRes = Result<(), Box<dyn Error>>;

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
fn ge(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Ge, a, b)
}
fn le(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Le, a, b)
}
fn lt(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Lt, a, b)
}
fn gt(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Gt, a, b)
}
fn ib(s: SymId) -> ObligationBinder {
    ObligationBinder::new(s, BinderDomain::Int)
}

#[test]
fn discharge_rung3_rung4_rung5_rung6_and_rung7_shrink_coverage() -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let n = interner.intern("n");
    let f = interner.intern("f");
    let g = interner.intern("g");
    let t_var = interner.intern("T");
    let a1 = interner.intern("a1");
    let a2 = interner.intern("a2");
    let cfg = DischargeConfig::default();

    // `rung3.rs`: rewrite to `true` (is_merged_true), rewrite to Rung-2 provable goal,
    // AC-normalize Tuple/If/Unary, repeated pattern var mismatch, Val/Var/Unary/Binary matching,
    // and acyclicity rejections (var duplication, non-head LHS, same-head non-shrinking, all ops).
    let mut r3_true = DischargeRequest::soundness(
        "r3_to_true",
        vec![ib(x)],
        ProofExpr::call(f, vec![ProofExpr::unary(UnOp::Neg, v(x))]),
    );
    r3_true.rewrite_laws = vec![RewriteLawSpec {
        id: LawId(1),
        binders: vec![x],
        lhs: ProofExpr::call(f, vec![ProofExpr::unary(UnOp::Neg, v(x))]),
        rhs: ProofExpr::Val(ProofVal::Bool(true)),
    }];
    let v_r3t = discharge_obligation(&r3_true, &cfg);
    assert!(v_r3t.is_proved() && v_r3t.achieved_rung == Some(RungId::Rung3));

    let mut r3_to_r2 = DischargeRequest::soundness(
        "r3_to_r2",
        vec![ib(x), ib(y)],
        ProofExpr::eq(
            ProofExpr::call(f, vec![v(x), v(x)]),
            ProofExpr::call(g, vec![v(x), v(y)]),
        ),
    );
    r3_to_r2.rewrite_laws = vec![
        RewriteLawSpec {
            id: LawId(2),
            binders: vec![x],
            lhs: ProofExpr::call(f, vec![v(x), v(x)]),
            rhs: add(v(x), lit(1)),
        },
        RewriteLawSpec {
            id: LawId(3),
            binders: vec![x, y],
            lhs: ProofExpr::call(g, vec![v(x), v(y)]),
            rhs: add(lit(1), v(x)),
        },
    ];
    assert!(discharge_obligation(&r3_to_r2, &cfg).is_proved());

    let mut r3_rich = DischargeRequest::soundness(
        "r3_rich",
        vec![ib(x), ib(y)],
        ProofExpr::eq(
            ProofExpr::Tuple(vec![
                ProofExpr::If {
                    cond: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
                    then_branch: Box::new(ProofExpr::call(f, vec![v(x), v(y)])),
                    else_branch: Box::new(ProofExpr::unary(UnOp::Abs, v(x))),
                },
                ProofExpr::Val(ProofVal::Int(Int::from(2))),
            ]),
            ProofExpr::Tuple(vec![
                ProofExpr::call(f, vec![v(x), v(y)]),
                ProofExpr::Val(ProofVal::Int(Int::from(3))),
            ]),
        ),
    );
    r3_rich.rewrite_laws = vec![
        RewriteLawSpec {
            id: LawId(10),
            binders: vec![x],
            lhs: ProofExpr::call(f, vec![v(x), v(x)]),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(11),
            binders: vec![],
            lhs: ProofExpr::binary(BinOp::Mul, v(x), lit(1)),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(12),
            binders: vec![x],
            lhs: ProofExpr::unary(UnOp::Abs, ProofExpr::unary(UnOp::Abs, v(x))),
            rhs: ProofExpr::unary(UnOp::Abs, v(x)),
        },
        RewriteLawSpec {
            id: LawId(13),
            binders: vec![x],
            lhs: ProofExpr::unary(UnOp::Not, ProofExpr::unary(UnOp::Not, v(x))),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(14),
            binders: vec![x],
            lhs: ProofExpr::binary(BinOp::DivEuclid, v(x), lit(1)),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(15),
            binders: vec![x, y],
            lhs: ProofExpr::binary(BinOp::And, ProofExpr::binary(BinOp::Or, v(x), v(y)), v(x)),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(16),
            binders: vec![x, y],
            lhs: ProofExpr::binary(
                BinOp::Implies,
                ProofExpr::binary(BinOp::Ne, v(x), v(y)),
                ProofExpr::binary(BinOp::Lt, v(x), v(y)),
            ),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
        RewriteLawSpec {
            id: LawId(17),
            binders: vec![x, y],
            lhs: ProofExpr::binary(
                BinOp::Or,
                ProofExpr::binary(BinOp::Le, v(x), v(y)),
                ProofExpr::binary(
                    BinOp::Or,
                    ProofExpr::binary(BinOp::Gt, v(x), v(y)),
                    ProofExpr::binary(BinOp::Ge, v(x), v(y)),
                ),
            ),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
        RewriteLawSpec {
            id: LawId(18),
            binders: vec![x],
            lhs: ProofExpr::binary(BinOp::ModEuclid, v(x), lit(1)),
            rhs: lit(0),
        },
    ];
    let _ = discharge_obligation(&r3_rich, &cfg);

    for bad_law in [
        RewriteLawSpec {
            id: LawId(20),
            binders: vec![x],
            lhs: ProofExpr::call(f, vec![v(x)]),
            rhs: ProofExpr::call(g, vec![v(x), v(x)]),
        },
        RewriteLawSpec {
            id: LawId(21),
            binders: vec![x],
            lhs: v(x),
            rhs: add(v(x), lit(1)),
        },
        RewriteLawSpec {
            id: LawId(22),
            binders: vec![x],
            lhs: ProofExpr::call(f, vec![v(x)]),
            rhs: ProofExpr::call(f, vec![v(y)]),
        },
        RewriteLawSpec {
            id: LawId(23),
            binders: vec![],
            lhs: lit(1),
            rhs: lit(2),
        },
    ] {
        let mut r3_cyc =
            DischargeRequest::soundness("r3_reject", vec![ib(x)], ProofExpr::call(f, vec![v(x)]));
        r3_cyc.rewrite_laws = vec![bad_law];
        assert_eq!(
            discharge_obligation(&r3_cyc, &cfg)
                .refusal
                .as_ref()
                .map(|r| &r.class),
            Some(&RefusalClass::CyclicRewriteSystem)
        );
    }

    // `rung3.rs`: AC-only merge proving `f(x + y) == f(y + x)` in 0 rewrites (`is_merged_true`),
    // `Open` when no rewrite applies, all `bin_tag` cmp heads, `collect_all_heads` on If/Let,
    // and `match_pattern` on literal Var (match & mismatch), Val mismatch, Tuple `_ => None`.
    let mut r3_ac_only = DischargeRequest::soundness(
        "r3_ac_only_merge",
        vec![ib(x), ib(y)],
        ProofExpr::eq(
            ProofExpr::call(f, vec![add(v(x), v(y))]),
            ProofExpr::call(f, vec![add(v(y), v(x))]),
        ),
    );
    r3_ac_only.rewrite_laws = vec![RewriteLawSpec {
        id: LawId(39),
        binders: vec![x],
        lhs: ProofExpr::call(g, vec![v(x)]),
        rhs: v(x),
    }];
    assert!(discharge_obligation(&r3_ac_only, &cfg).is_proved());

    let mut r3_open = DischargeRequest::soundness(
        "r3_open_all_matchers",
        vec![ib(x), ib(y)],
        ProofExpr::eq(
            ProofExpr::unary(UnOp::Neg, ProofExpr::call(f, vec![v(x)])),
            ProofExpr::call(f, vec![v(y)]),
        ),
    );
    r3_open.rewrite_laws = vec![
        RewriteLawSpec {
            id: LawId(40),
            binders: vec![x, y],
            lhs: ProofExpr::call(f, vec![v(x), v(y), v(x)]),
            rhs: ProofExpr::Let {
                name: x,
                value: Box::new(lit(1)),
                body: Box::new(v(x)),
            },
        },
        RewriteLawSpec {
            id: LawId(41),
            binders: vec![],
            lhs: ProofExpr::call(g, vec![lit(9)]),
            rhs: lit(9),
        },
        RewriteLawSpec {
            id: LawId(42),
            binders: vec![x, y],
            lhs: ProofExpr::binary(BinOp::Ne, v(x), v(y)),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
        RewriteLawSpec {
            id: LawId(43),
            binders: vec![x, y],
            lhs: lt(v(x), v(y)),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
        RewriteLawSpec {
            id: LawId(44),
            binders: vec![x, y],
            lhs: le(v(x), v(y)),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
        RewriteLawSpec {
            id: LawId(45),
            binders: vec![x, y],
            lhs: gt(v(x), v(y)),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
        RewriteLawSpec {
            id: LawId(46),
            binders: vec![x, y],
            lhs: ge(v(x), v(y)),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
        RewriteLawSpec {
            id: LawId(47),
            binders: vec![x],
            lhs: ProofExpr::call(g, vec![v(x), v(x), v(x), v(x), v(x)]),
            rhs: ProofExpr::If {
                cond: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
                then_branch: Box::new(v(x)),
                else_branch: Box::new(v(x)),
            },
        },
        RewriteLawSpec {
            id: LawId(48),
            binders: vec![x],
            lhs: ProofExpr::call(g, vec![ProofExpr::Tuple(vec![v(x)])]),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(49),
            binders: vec![],
            lhs: ProofExpr::call(f, vec![v(x)]),
            rhs: lit(0),
        },
        RewriteLawSpec {
            id: LawId(50),
            binders: vec![x],
            lhs: ProofExpr::unary(UnOp::Neg, ProofExpr::unary(UnOp::Neg, v(x))),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(51),
            binders: vec![x],
            lhs: ProofExpr::call(f, vec![v(x), v(x)]),
            rhs: v(x),
        },
        RewriteLawSpec {
            id: LawId(52),
            binders: vec![x, y],
            lhs: ProofExpr::eq(add(v(x), v(y)), lit(0)),
            rhs: ProofExpr::Val(ProofVal::Bool(true)),
        },
    ];
    assert!(discharge_obligation(&r3_open, &cfg).refusal.is_none());
    r3_open.goal = ProofExpr::eq(
        ProofExpr::call(g, vec![lit(8)]),
        ProofExpr::call(f, vec![v(x), v(y)]),
    );
    assert!(discharge_obligation(&r3_open, &cfg).refusal.is_none());
    r3_open.goal = ProofExpr::call(g, vec![ProofExpr::Tuple(vec![v(x)])]);
    assert!(discharge_obligation(&r3_open, &cfg).refusal.is_none());
    let mut r3_open_clean = DischargeRequest::soundness(
        "r3_stay_open",
        vec![ib(x), ib(y)],
        ProofExpr::eq(
            ProofExpr::call(f, vec![v(x)]),
            ProofExpr::call(f, vec![v(y)]),
        ),
    );
    r3_open_clean.rewrite_laws = vec![RewriteLawSpec {
        id: LawId(49),
        binders: vec![x],
        lhs: ProofExpr::call(g, vec![v(x)]),
        rhs: v(x),
    }];
    assert!(!discharge_obligation(&r3_open_clean, &cfg).is_proved());

    // `rung4_5.rs`: HoareLoop `is_until: true` across all `negate_cond` ops, `1 + var`,
    // ParkFixpoint init containing state_var, VALID Functional induction (`n <= 0` and `0 >= n`),
    // and invalid Functional.
    for guard in [
        le(v(n), lit(0)),
        lt(v(n), lit(0)),
        gt(v(n), lit(0)),
        ProofExpr::eq(v(n), lit(0)),
        ProofExpr::binary(BinOp::Ne, v(n), lit(0)),
        ProofExpr::unary(UnOp::Not, ge(v(n), lit(0))),
        ProofExpr::binary(BinOp::And, ge(v(n), lit(0)), ge(v(n), lit(1))),
    ] {
        let mut h = DischargeRequest::soundness("r4_until", vec![ib(n)], ge(v(n), lit(0)));
        h.premises = vec![ProofExpr::call(f, vec![v(n)])];
        h.induction_hint = Some(InductionHint::HoareLoop {
            state_var: n,
            reach: f,
            init: lit(0),
            guard,
            step_expr: add(v(n), lit(1)),
            is_until: true,
        });
        assert!(discharge_obligation(&h, &cfg).is_proved());
    }
    let mut struct_1_plus =
        DischargeRequest::soundness("r4_1_plus", vec![ib(n), ib(y)], ge(v(n), lit(0)));
    struct_1_plus.premises = vec![ge(v(n), lit(0)), ge(v(y), lit(0))];
    struct_1_plus.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::zero()),
        step_expr: add(lit(1), v(n)),
    });
    assert!(discharge_obligation(&struct_1_plus, &cfg).is_proved());

    let reach = interner.intern("reach");
    let mut park_bad_init =
        DischargeRequest::soundness("r4_park_bad", vec![ib(n)], ProofExpr::call(f, vec![v(n)]));
    park_bad_init.premises = vec![ProofExpr::call(reach, vec![v(n)])];
    park_bad_init.induction_hint = Some(InductionHint::ParkFixpoint {
        state_var: n,
        reach,
        bottom: v(n),
        step_expr: add(v(n), lit(1)),
    });
    assert!(!discharge_obligation(&park_bad_init, &cfg).is_proved());

    let mut fn_valid1 = DischargeRequest::soundness(
        "r4_fn_valid1",
        vec![ib(n)],
        ge(ProofExpr::call(f, vec![v(n)]), lit(0)),
    );
    fn_valid1.rewrite_laws = vec![RewriteLawSpec {
        id: LawId(30),
        binders: vec![n],
        lhs: ProofExpr::call(f, vec![v(n)]),
        rhs: ProofExpr::call(f, vec![sub(v(n), lit(1))]),
    }];
    fn_valid1.induction_hint = Some(InductionHint::Functional {
        var: n,
        base_cond: le(v(n), lit(0)),
        rec_arg: sub(v(n), lit(1)),
    });
    let _ = discharge_obligation(&fn_valid1, &cfg);

    let mut fn_valid2 = DischargeRequest::soundness(
        "r4_fn_valid2",
        vec![ib(n), ib(y)],
        ProofExpr::call(f, vec![v(n)]),
    );
    fn_valid2.premises = vec![ge(v(y), lit(0)), ge(v(n), lit(-5))];
    fn_valid2.induction_hint = Some(InductionHint::Functional {
        var: n,
        base_cond: ge(lit(0), v(n)),
        rec_arg: sub(v(n), lit(1)),
    });
    let _ = discharge_obligation(&fn_valid2, &cfg);

    let mut fn_bad_lb =
        DischargeRequest::soundness("r4_fn_bad_lb", vec![ib(n)], ProofExpr::call(f, vec![v(n)]));
    fn_bad_lb.induction_hint = Some(InductionHint::Functional {
        var: n,
        base_cond: ProofExpr::eq(v(n), lit(0)),
        rec_arg: sub(v(n), lit(1)),
    });
    assert!(!discharge_obligation(&fn_bad_lb, &cfg).is_proved());

    // `rung5.rs`: then refutes, else refutes, nested if (then proves / else splits & vice-versa),
    // max_split_depth = 1 Open, and `If` inside `Unary(Not)`.
    let r5_then_ref = DischargeRequest::soundness(
        "r5_then_ref",
        vec![ib(x)],
        ProofExpr::If {
            cond: Box::new(ge(v(x), lit(0))),
            then_branch: Box::new(ProofExpr::eq(add(v(x), lit(1)), v(x))),
            else_branch: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
        },
    );
    assert!(discharge_obligation(&r5_then_ref, &cfg).is_refuted());

    let r5_else_ref = DischargeRequest::soundness(
        "r5_else_ref",
        vec![ib(x)],
        ProofExpr::If {
            cond: Box::new(lt(v(x), lit(0))),
            then_branch: Box::new(lt(v(x), lit(0))),
            else_branch: Box::new(ProofExpr::eq(add(v(x), lit(1)), v(x))),
        },
    );
    assert!(discharge_obligation(&r5_else_ref, &cfg).is_refuted());

    let r5_nested_else = DischargeRequest::soundness(
        "r5_nested_else",
        vec![ib(x)],
        ProofExpr::If {
            cond: Box::new(ge(v(x), lit(10))),
            then_branch: Box::new(ge(v(x), lit(0))),
            else_branch: Box::new(ProofExpr::If {
                cond: Box::new(ge(v(x), lit(0))),
                then_branch: Box::new(ge(v(x), lit(0))),
                else_branch: Box::new(lt(v(x), lit(0))),
            }),
        },
    );
    assert!(discharge_obligation(&r5_nested_else, &cfg).is_proved());

    let r5_nested_then = DischargeRequest::soundness(
        "r5_nested_then",
        vec![ib(x)],
        ProofExpr::If {
            cond: Box::new(ge(v(x), lit(0))),
            then_branch: Box::new(ProofExpr::If {
                cond: Box::new(ge(v(x), lit(5))),
                then_branch: Box::new(ge(v(x), lit(0))),
                else_branch: Box::new(ge(v(x), lit(0))),
            }),
            else_branch: Box::new(lt(v(x), lit(0))),
        },
    );
    assert!(discharge_obligation(&r5_nested_then, &cfg).is_proved());

    let mut cfg_d1 = cfg;
    cfg_d1.max_split_depth = 1;
    let _ = discharge_obligation(&r5_nested_else, &cfg_d1);

    let r5_unary_if = DischargeRequest::soundness(
        "r5_unary_if",
        vec![ib(x)],
        ProofExpr::unary(
            UnOp::Not,
            ProofExpr::If {
                cond: Box::new(ge(v(x), lit(0))),
                then_branch: Box::new(lt(v(x), lit(0))),
                else_branch: Box::new(ge(v(x), lit(0))),
            },
        ),
    );
    let _ = discharge_obligation(&r5_unary_if, &cfg);

    // `rung6_9.rs`: empty vacuous R6 (`CheckedExhaustive { checked_points: 0 }`),
    // narrower `explicit_bmc_bound` (`covers_full = false`), `explicit_bmc_bound` on Bool (None),
    // empty intersection with `!covers_full` (None), R7 all sampler domains & shrinking.
    let r6_vac = DischargeRequest::soundness(
        "r6_vacuous",
        vec![ObligationBinder::new(
            x,
            BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(2),
            },
        )],
        ProofExpr::call(f, vec![v(x)]),
    );
    let v_r6v = discharge_obligation(&r6_vac, &cfg);
    assert!(matches!(
        v_r6v.grade,
        ObligationGrade::CheckedExhaustive {
            checked_points: 0,
            ..
        }
    ));

    let r6_narrow = DischargeRequest::soundness(
        "r6_narrow",
        vec![
            ObligationBinder::new(
                x,
                BinderDomain::IntRange {
                    lo: Int::from(0),
                    hi: Int::from(100),
                },
            )
            .with_explicit_bmc_bound(Int::from(2), Int::from(4)),
            ib(n).with_explicit_bmc_bound(Int::zero(), Int::one()),
        ],
        ge(add(mul(v(n), v(n)), v(x)), lit(0)),
    );
    assert!(matches!(
        discharge_obligation(&r6_narrow, &cfg).grade,
        ObligationGrade::Bounded { .. }
    ));

    let r6_disjoint = DischargeRequest::soundness(
        "r6_disjoint_bmc",
        vec![
            ObligationBinder::new(
                x,
                BinderDomain::IntRange {
                    lo: Int::from(0),
                    hi: Int::from(5),
                },
            )
            .with_explicit_bmc_bound(Int::from(10), Int::from(12)),
            ib(n),
        ],
        ge(add(mul(v(n), v(n)), v(x)), lit(0)),
    );
    let _ = discharge_obligation(&r6_disjoint, &cfg);

    let r6_bool_bmc = DischargeRequest::soundness(
        "r6_bool_bmc",
        vec![
            ObligationBinder::new(x, BinderDomain::Bool)
                .with_explicit_bmc_bound(Int::zero(), Int::one()),
            ib(n),
        ],
        ProofExpr::call(f, vec![v(x), v(n)]),
    );
    let _ = discharge_obligation(&r6_bool_bmc, &cfg);

    let mut r7_all_doms = DischargeRequest::soundness(
        "r7_all_domains_refute",
        vec![
            ib(x),
            ObligationBinder::new(y, BinderDomain::Bool),
            ObligationBinder::new(a1, BinderDomain::FiniteAtoms(vec![a1, a2])),
            ObligationBinder::new(
                a2,
                BinderDomain::FiniteVals(vec![
                    ProofVal::Int(Int::from(1)),
                    ProofVal::Int(Int::from(2)),
                    ProofVal::Int(Int::from(3)),
                ]),
            ),
            ObligationBinder::new(
                n,
                BinderDomain::IntRange {
                    lo: Int::from(-20),
                    hi: Int::from(-10),
                },
            ),
            ObligationBinder::new(
                t_var,
                BinderDomain::ParametricShape {
                    type_var: t_var,
                    arity: 2,
                },
            ),
            ObligationBinder::new(
                g,
                BinderDomain::Tuple(vec![
                    BinderDomain::IntRange {
                        lo: Int::from(5),
                        hi: Int::from(5),
                    },
                    BinderDomain::IntRange {
                        lo: Int::from(-10),
                        hi: Int::from(10),
                    },
                    BinderDomain::IntRange {
                        lo: Int::from(-20),
                        hi: Int::from(-5),
                    },
                    BinderDomain::Bool,
                ]),
            ),
        ],
        ProofExpr::binary(BinOp::And, ge(v(x), lit(1000)), ge(v(n), lit(0))),
    );
    r7_all_doms.parametric_naturality_safe = true;
    assert!(discharge_obligation(&r7_all_doms, &cfg).is_refuted());

    // `rung6_9.rs`: R6 `Err(_) => Open` + `b.domain.clone()`, R6 `is_unbounded => None`,
    // R6 `total_points > max_eval_points => None`, R7 vacuous empty domain via
    // `Tuple([Int, IntRange{5..=2}])`, R7 `parametric_naturality_safe == false`, and huge IntRange.
    let r6_err = DischargeRequest::soundness(
        "r6_eval_err",
        vec![
            ib(x).with_explicit_bmc_bound(Int::zero(), Int::from(2)),
            ObligationBinder::new(y, BinderDomain::Bool),
        ],
        lit(7),
    );
    assert!(!discharge_obligation(&r6_err, &cfg).is_proved());

    let r6_unb = DischargeRequest::soundness(
        "r6_unb_skip",
        vec![
            ib(x).with_explicit_bmc_bound(Int::zero(), Int::from(2)),
            ib(y),
        ],
        ProofExpr::call(f, vec![v(x), v(y)]),
    );
    assert!(!discharge_obligation(&r6_unb, &cfg).is_proved());

    let r6_too_big = DischargeRequest::soundness(
        "r6_too_big",
        vec![ib(x).with_explicit_bmc_bound(Int::zero(), Int::from(10_000))],
        ProofExpr::call(f, vec![v(x)]),
    );
    assert!(!discharge_obligation(&r6_too_big, &cfg).is_proved());

    let r7_vac = DischargeRequest::soundness(
        "r7_vacuous_tuple",
        vec![ObligationBinder::new(
            x,
            BinderDomain::Tuple(vec![
                BinderDomain::Int,
                BinderDomain::IntRange {
                    lo: Int::from(5),
                    hi: Int::from(2),
                },
            ]),
        )],
        ProofExpr::call(f, vec![v(x)]),
    );
    assert!(matches!(
        discharge_obligation(&r7_vac, &cfg).grade,
        ObligationGrade::CheckedExhaustive {
            checked_points: 0,
            ..
        }
    ));

    let r7_param_unsafe = DischargeRequest::soundness(
        "r7_param_unsafe",
        vec![
            ib(x),
            ObligationBinder::new(
                t_var,
                BinderDomain::ParametricShape {
                    type_var: t_var,
                    arity: 2,
                },
            ),
        ],
        ProofExpr::call(f, vec![v(x), v(t_var)]),
    );
    assert!(!discharge_obligation(&r7_param_unsafe, &cfg).is_proved());

    let huge_hi = Int::from(i64::MAX).mul(&Int::from(1_000_000));
    let r7_huge_range = DischargeRequest::soundness(
        "r7_huge_range_and_span0",
        vec![
            ObligationBinder::new(
                x,
                BinderDomain::IntRange {
                    lo: Int::zero(),
                    hi: huge_hi,
                },
            ),
            ObligationBinder::new(
                y,
                BinderDomain::IntRange {
                    lo: Int::from(-10),
                    hi: Int::from(10),
                },
            ),
            ObligationBinder::new(
                a2,
                BinderDomain::FiniteVals(vec![
                    ProofVal::Int(Int::from(1)),
                    ProofVal::Int(Int::from(2)),
                ]),
            ),
            ib(n),
        ],
        ProofExpr::binary(
            BinOp::And,
            ProofExpr::eq(v(a2), lit(1)),
            ge(v(n), lit(1000)),
        ),
    );
    assert!(discharge_obligation(&r7_huge_range, &cfg).is_refuted());

    assert_eq!(shrink_int_halving(&Int::zero(), |_| true).0, Int::zero());
    assert_eq!(
        shrink_int_halving(&Int::from(10), |n| *n >= Int::zero()).0,
        Int::zero()
    );
    Ok(())
}
