//! Semantic IR binding audit tests for all four [`DomainFactKind`] variants
//! (`BoundsCheck`, `DivByZeroCheck`, `OverflowCheck`, `CongruenceElision`) and
//! adversarial negative rejections in `zed-verify`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Combine, CombinedReplayContext, CombinedReplayError, DomainFactKind, FarkasCert, FarkasStep,
    LinearIneq, LinearProblem, LinearTerm, LinearWitness, RewriteStep, StepJustification,
    VarDomain, VerifyCert, verify_combined_cert,
};
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn iv_fact(lo: Option<i64>, hi: Option<i64>) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: lo.map(Int::from),
            hi: hi.map(Int::from),
        }),
        ..DomainSummary::default()
    });
    f
}

fn cong_fact(rem: i64, modulus: i64) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        congruence: Some(Congruence {
            rem: Int::from(rem),
            modulus: Int::from(modulus),
        }),
        ..DomainSummary::default()
    });
    f
}

fn single_var_ineq(var: u32, coeff: i64, bound: Int) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm {
            var,
            coeff: Int::from(coeff),
        }],
        bound,
    }
}

fn trivial_entail_cert(prem_idx: u32) -> FarkasCert {
    FarkasCert {
        steps: vec![
            FarkasStep::Premise(prem_idx),
            FarkasStep::NegatedGoal,
            FarkasStep::Combine(Combine {
                r1: 0,
                w1: Int::one(),
                r2: 1,
                w2: Int::one(),
                divisor: None,
            }),
        ],
    }
}

fn nonzero_witness(val: i64) -> LinearWitness {
    let (coeff, p_bound, g_bound) = if val > 0 {
        (-1, Int::from(-val), Int::from(-1))
    } else {
        (1, Int::from(val), Int::from(-1))
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![single_var_ineq(0, coeff, p_bound)],
            goal: Some(single_var_ineq(0, coeff, g_bound)),
        },
        cert: trivial_entail_cert(0),
    }
}

fn bounds_witness(lo: i64, hi: i64, len: i64) -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                single_var_ineq(0, 1, Int::from(hi)),
                single_var_ineq(0, -1, Int::from(-lo)),
            ],
            goal: Some(single_var_ineq(0, 1, Int::from(len - 1))),
        },
        cert: trivial_entail_cert(0),
    }
}

fn slice_witness(s_lo: i64, s_hi: i64, e_lo: i64, e_hi: i64, len: i64) -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                single_var_ineq(0, 1, Int::from(s_hi)),
                single_var_ineq(0, -1, Int::from(-s_lo)),
                single_var_ineq(1, 1, Int::from(e_hi)),
                single_var_ineq(1, -1, Int::from(-e_lo)),
            ],
            goal: Some(single_var_ineq(1, 1, Int::from(len))),
        },
        cert: trivial_entail_cert(2),
    }
}

fn overflow_witness(out_lo: i64, out_hi: i64, check_upper: bool) -> LinearWitness {
    let (goal, prem_idx) = if check_upper {
        (single_var_ineq(0, 1, Int::from(i64::MAX)), 0)
    } else {
        (single_var_ineq(0, -1, Int::from(i64::MIN).neg()), 1)
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                single_var_ineq(0, 1, Int::from(out_hi)),
                single_var_ineq(0, -1, Int::from(out_lo).neg()),
            ],
            goal: Some(goal),
        },
        cert: trivial_entail_cert(prem_idx),
    }
}

fn cong_mod_witness(rem: i64, modulus: i64) -> LinearWitness {
    let pos = vec![
        LinearTerm {
            var: 0,
            coeff: Int::one(),
        },
        LinearTerm {
            var: 1,
            coeff: Int::from(-modulus),
        },
    ];
    let neg = vec![
        LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        },
        LinearTerm {
            var: 1,
            coeff: Int::from(modulus),
        },
    ];
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                LinearIneq {
                    terms: pos.clone(),
                    bound: Int::from(rem),
                },
                LinearIneq {
                    terms: neg,
                    bound: Int::from(-rem),
                },
            ],
            goal: Some(LinearIneq {
                terms: pos,
                bound: Int::from(rem),
            }),
        },
        cert: trivial_entail_cert(0),
    }
}

fn cong_neq_witness(rem: i64, modulus: i64, c: i64) -> LinearWitness {
    let pos = vec![
        LinearTerm {
            var: 0,
            coeff: Int::one(),
        },
        LinearTerm {
            var: 1,
            coeff: Int::from(-modulus),
        },
    ];
    let neg = vec![
        LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        },
        LinearTerm {
            var: 1,
            coeff: Int::from(modulus),
        },
    ];
    // Premise 0: x - m*q <= rem; Premise 1: -x + m*q <= -rem; Premise 2: x <= c.
    // Negated goal: -x <= -c (since goal is x <= c - 1).
    // Combine(P2, NegGoal) gives 0 <= 0? Wait: P2 + NegGoal gives 0 <= 0, not contradiction!
    // Instead use Gomory-Chvatal on (x - m*q <= rem) + (-x <= -c) => -m*q <= rem - c,
    // divide by m => -q <= floor((rem - c)/m), then combine with (-x + m*q <= -rem) + (x <= c)
    // => m*q <= c - rem => q <= floor((c - rem)/m); sum gives 0 <= -1!
    let mut cert_steps = vec![
        FarkasStep::Premise(0),  // 0: x - m*q <= rem
        FarkasStep::Premise(1),  // 1: -x + m*q <= -rem
        FarkasStep::Premise(2),  // 2: x <= c
        FarkasStep::NegatedGoal, // 3: -x <= -c
    ];
    // 4: Combine(0, 3) / m => -q <= floor((rem - c) / m)
    cert_steps.push(FarkasStep::Combine(Combine {
        r1: 0,
        w1: Int::one(),
        r2: 3,
        w2: Int::one(),
        divisor: Some(Int::from(modulus)),
    }));
    // 5: Combine(1, 2) / m => q <= floor((c - rem) / m)
    cert_steps.push(FarkasStep::Combine(Combine {
        r1: 1,
        w1: Int::one(),
        r2: 2,
        w2: Int::one(),
        divisor: Some(Int::from(modulus)),
    }));
    // 6: Combine(4, 5) => 0 <= -1!
    cert_steps.push(FarkasStep::Combine(Combine {
        r1: 4,
        w1: Int::one(),
        r2: 5,
        w2: Int::one(),
        divisor: None,
    }));
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                LinearIneq {
                    terms: pos,
                    bound: Int::from(rem),
                },
                LinearIneq {
                    terms: neg,
                    bound: Int::from(-rem),
                },
                single_var_ineq(0, 1, Int::from(c)),
            ],
            goal: Some(single_var_ineq(0, 1, Int::from(c - 1))),
        },
        cert: FarkasCert { steps: cert_steps },
    }
}

fn verify_df_step(
    m: &ZirModule,
    interner: &Interner,
    matched: Vec<u32>,
    kind: DomainFactKind,
    witness: LinearWitness,
) -> Result<(), CombinedReplayError> {
    let h = alpha_hash_module(m, interner).map_err(CombinedReplayError::InvalidBeforeZir)?;
    let cert = VerifyCert {
        initial: h,
        final_addr: h,
        steps: vec![RewriteStep {
            before: h,
            after: h,
            matched,
            justification: StepJustification::DomainFact { kind, witness },
        }],
    };
    verify_combined_cert(m, m, &cert, interner, &CombinedReplayContext::strict()).map(|_| ())
}

#[test]
fn domain_fact_bounds_and_div_by_zero_binding_and_rejections() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // (a) BoundsCheck: ArrayGet, ArraySet, RangeGet (incl & excl), ArraySlice.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(iv_fact(Some(0), Some(1))),
                ParamSpec::new(iv_fact(Some(1), Some(2))),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, c30) = b.emit_const(rid, ConstVal::Int(Int::from(30)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20, c30], f_arr_int(), sp())?;
        let (get_n, v_get) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, ps[0]], f_int(), sp())?;
        let (set_n, _) =
            b.emit_prim(rid, PrimOp::ArraySet, &[arr, ps[0], c10], f_arr_int(), sp())?;
        let (sl_n, _) = b.emit_prim(
            rid,
            PrimOp::ArraySlice,
            &[arr, ps[0], ps[1]],
            f_arr_int(),
            sp(),
        )?;
        let (_, r0) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, r1) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: true },
            &[r0, r1],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (rg_n, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, ps[1]], f_int(), sp())?;
        b.set_region_results(rid, &[v_get])?;
        let m = b.finish();

        verify_df_step(
            &m,
            &interner,
            vec![get_n.0],
            DomainFactKind::BoundsCheck,
            bounds_witness(0, 1, 3),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![set_n.0],
            DomainFactKind::BoundsCheck,
            bounds_witness(0, 1, 3),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![sl_n.0],
            DomainFactKind::BoundsCheck,
            slice_witness(0, 1, 1, 2, 3),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![rg_n.0],
            DomainFactKind::BoundsCheck,
            bounds_witness(1, 2, 4),
        )?;

        // Adversarial: wrong length, wrong opcode, empty matched, unsorted, OOB, non-prim node.
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![get_n.0],
                DomainFactKind::BoundsCheck,
                bounds_witness(0, 1, 5)
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch {
                kind: DomainFactKind::BoundsCheck,
                ..
            })
        ));
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![get_n.0],
                DomainFactKind::DivByZeroCheck,
                nonzero_witness(1)
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch {
                kind: DomainFactKind::DivByZeroCheck,
                ..
            })
        ));
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![],
                DomainFactKind::BoundsCheck,
                bounds_witness(0, 1, 3)
            ),
            Err(CombinedReplayError::InvalidDomainFactMatched { .. })
        ));
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![set_n.0, get_n.0],
                DomainFactKind::BoundsCheck,
                bounds_witness(0, 1, 3)
            ),
            Err(CombinedReplayError::InvalidCert(_))
        ));
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![9999],
                DomainFactKind::BoundsCheck,
                bounds_witness(0, 1, 3)
            ),
            Err(CombinedReplayError::InvalidDomainFactMatched { .. })
        ));
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![0],
                DomainFactKind::BoundsCheck,
                bounds_witness(0, 1, 3)
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch { .. })
        ));
    }

    // (b) DivByZeroCheck: positive & negative divisor + forged [1,1] on Const(0) rejected!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(iv_fact(Some(-5), Some(-2))),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, z_forged) = b.emit_const(
            rid,
            ConstVal::Int(Int::zero()),
            iv_fact(Some(1), Some(1)),
            sp(),
        )?;
        let (bad_div, _) = b.emit_prim(rid, PrimOp::Div, &[ps[0], z_forged], f_int(), sp())?;
        let (neg_div, out) = b.emit_prim(rid, PrimOp::Div, &[ps[0], ps[1]], f_int(), sp())?;
        let (neg_mod, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], ps[1]], f_int(), sp())?;
        let (_, arr1) = b.emit_prim(rid, PrimOp::ArrayMake, &[ps[0]], f_arr_int(), sp())?;
        let (_, alen) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr1], f_int(), sp())?;
        let (len_div, _) = b.emit_prim(rid, PrimOp::Div, &[ps[0], alen], f_int(), sp())?;
        let (len_mod, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], alen], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();

        verify_df_step(
            &m,
            &interner,
            vec![neg_div.0],
            DomainFactKind::DivByZeroCheck,
            nonzero_witness(-2),
        )?;
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![neg_mod.0],
                DomainFactKind::DivByZeroCheck,
                nonzero_witness(-2),
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch {
                kind: DomainFactKind::DivByZeroCheck,
                ..
            })
        ));
        verify_df_step(
            &m,
            &interner,
            vec![len_div.0],
            DomainFactKind::DivByZeroCheck,
            nonzero_witness(1),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![len_mod.0],
            DomainFactKind::DivByZeroCheck,
            nonzero_witness(1),
        )?;
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![bad_div.0],
                DomainFactKind::DivByZeroCheck,
                nonzero_witness(1)
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch {
                kind: DomainFactKind::DivByZeroCheck,
                ..
            })
        ));
    }
    Ok(())
}

#[test]
fn domain_fact_overflow_and_congruence_binding_and_rejections() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // (a) OverflowCheck across Add, Sub, Mul, Neg, Abs (pos/neg/mixed), Div, Mod + upper/lower + OOB reject.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(iv_fact(Some(-10), Some(20))),
                ParamSpec::new(iv_fact(Some(2), Some(5))),
                ParamSpec::new(iv_fact(Some(-8), Some(-3))),
                ParamSpec::new(iv_fact(Some(0), Some(i64::MAX))),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (add_n, v) = b.emit_prim(rid, PrimOp::Add, &[ps[0], ps[1]], f_int(), sp())?;
        let (sub_n, _) = b.emit_prim(rid, PrimOp::Sub, &[ps[0], ps[1]], f_int(), sp())?;
        let (mul_n, _) = b.emit_prim(rid, PrimOp::Mul, &[ps[0], ps[1]], f_int(), sp())?;
        let (neg_n, _) = b.emit_prim(rid, PrimOp::Neg, &[ps[0]], f_int(), sp())?;
        let (abs_mix, _) = b.emit_prim(rid, PrimOp::Abs, &[ps[0]], f_int(), sp())?;
        let (abs_pos, _) = b.emit_prim(rid, PrimOp::Abs, &[ps[1]], f_int(), sp())?;
        let (abs_neg, _) = b.emit_prim(rid, PrimOp::Abs, &[ps[2]], f_int(), sp())?;
        let (div_n, _) = b.emit_prim(rid, PrimOp::Div, &[ps[0], ps[1]], f_int(), sp())?;
        let (mod_n, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], ps[1]], f_int(), sp())?;
        let (ovf_n, _) = b.emit_prim(rid, PrimOp::Add, &[ps[3], ps[1]], f_int(), sp())?;
        b.set_region_results(rid, &[v])?;
        let m = b.finish();

        verify_df_step(
            &m,
            &interner,
            vec![add_n.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(-8, 25, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![add_n.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(-8, 25, false),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![sub_n.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(-15, 18, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![mul_n.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(-50, 100, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![neg_n.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(-20, 10, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![abs_mix.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(0, 20, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![abs_pos.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(2, 5, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![abs_neg.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(3, 8, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![div_n.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(-10, 10, true),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![mod_n.0],
            DomainFactKind::OverflowCheck,
            overflow_witness(-4, 4, true),
        )?;
        // Overflowing Add(i64::MAX, [2, 5]) must be rejected!
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![ovf_n.0],
                DomainFactKind::OverflowCheck,
                overflow_witness(0, 10, true)
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch {
                kind: DomainFactKind::OverflowCheck,
                ..
            })
        ));
    }

    // (b) CongruenceElision across Mod, Div, BitAnd, Eq, Ne + literal LHS + negative controls.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(cong_fact(2, 8))], true, sp())?;
        b.set_entry(fid);
        let (_, c4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (mod_n, v) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], c4], f_int(), sp())?;
        let (div_n, _) = b.emit_prim(rid, PrimOp::Div, &[ps[0], c4], f_int(), sp())?;
        let (and_n, _) = b.emit_prim(rid, PrimOp::BitAnd, &[ps[0], c3], f_int(), sp())?;
        let (eq_n, _) = b.emit_prim(rid, PrimOp::Eq, &[ps[0], c5], f_bool(), sp())?;
        let (ne_n, _) = b.emit_prim(rid, PrimOp::Ne, &[ps[0], c5], f_bool(), sp())?;
        let (lit_mod, _) = b.emit_prim(rid, PrimOp::Mod, &[c10, c4], f_int(), sp())?;
        let (bad_and, _) = b.emit_prim(rid, PrimOp::BitAnd, &[ps[0], c5], f_int(), sp())?;
        let (bad_eq, _) = b.emit_prim(rid, PrimOp::Eq, &[ps[0], c10], f_bool(), sp())?;
        b.set_region_results(rid, &[v])?;
        let m = b.finish();

        verify_df_step(
            &m,
            &interner,
            vec![mod_n.0],
            DomainFactKind::CongruenceElision,
            cong_mod_witness(2, 8),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![div_n.0],
            DomainFactKind::CongruenceElision,
            cong_mod_witness(2, 8),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![and_n.0],
            DomainFactKind::CongruenceElision,
            cong_mod_witness(2, 8),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![eq_n.0],
            DomainFactKind::CongruenceElision,
            cong_neq_witness(2, 8, 5),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![ne_n.0],
            DomainFactKind::CongruenceElision,
            cong_neq_witness(2, 8, 5),
        )?;
        verify_df_step(
            &m,
            &interner,
            vec![lit_mod.0],
            DomainFactKind::CongruenceElision,
            cong_mod_witness(2, 4),
        )?;
        // Non-pow2 mask (c5 + 1 = 6) and matching residue (10 ≡ 2 mod 8) MUST be rejected!
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![bad_and.0],
                DomainFactKind::CongruenceElision,
                cong_mod_witness(2, 8)
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch {
                kind: DomainFactKind::CongruenceElision,
                ..
            })
        ));
        assert!(matches!(
            verify_df_step(
                &m,
                &interner,
                vec![bad_eq.0],
                DomainFactKind::CongruenceElision,
                cong_neq_witness(2, 8, 5)
            ),
            Err(CombinedReplayError::DomainFactBindingMismatch {
                kind: DomainFactKind::CongruenceElision,
                ..
            })
        ));
    }
    Ok(())
}

// ============================================================================
// 2. Surplus Linear Witness Rejection & Forged-Interval Rejection in Law Replay
// ============================================================================
