//! Adversarial soundness and regression tests for `zed-verify` audit findings.

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::fptaylor::{FpTaylorError, RatInterval};
use zed_verify::{
    FarkasCert, FarkasStep, LinearIneq, LinearObligationWitness, LinearProblem, NumericEdgeWitness,
    SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, VarDomain,
    VerifiedCalleeContext, ZirTerminationContext,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn fptaylor_inflate_negative_radius_preserves_enclosure_invariant() -> TestRes {
    let iv = RatInterval::from_i64_range(2, 5).ok_or("valid interval")?;
    let neg_rad = Rat::from_int(Int::from(-10));
    let widened = iv.inflate(&neg_rad);
    assert!(
        widened.lo <= widened.hi,
        "inflate must never invert [lo, hi] on negative radius"
    );
    assert!(widened.lo <= iv.lo, "widened.lo must enclose iv.lo");
    assert!(widened.hi >= iv.hi, "widened.hi must enclose iv.hi");
    assert_eq!(widened.lo, Rat::from_int(Int::from(-8)));
    assert_eq!(widened.hi, Rat::from_int(Int::from(15)));

    let zero_widened = iv.inflate(&Rat::zero());
    assert_eq!(zero_widened, iv);

    let pos_rad = Rat::new(Int::from(1), Int::from(3))?;
    let pos_widened = iv.inflate(&pos_rad);
    assert!(pos_widened.lo < iv.lo && pos_widened.hi > iv.hi);
    Ok(())
}

#[test]
fn fptaylor_interval_domain_violations_fail_closed() -> TestRes {
    let neg_iv = RatInterval::from_i64_range(-2, 1).ok_or("valid interval")?;
    assert!(matches!(
        neg_iv.sqrt(0),
        Err(FpTaylorError::DomainViolation { op: "sqrt", .. })
    ));
    assert!(matches!(
        neg_iv.log(1),
        Err(FpTaylorError::DomainViolation { op: "log", .. })
    ));
    assert!(matches!(
        neg_iv.recip(2),
        Err(FpTaylorError::DivisionByZero { .. })
    ));
    let huge_iv = RatInterval::from_i64_range(0, 250).ok_or("valid interval")?;
    assert!(matches!(
        huge_iv.exp(3),
        Err(FpTaylorError::DomainViolation { op: "exp", .. })
    ));
    let zero_iv = RatInterval::from_i64_range(0, 4).ok_or("valid interval")?;
    assert!(matches!(
        zero_iv.log(4),
        Err(FpTaylorError::DomainViolation { op: "log", .. })
    ));
    let s = zero_iv.sqrt(5)?;
    assert_eq!(s.lo, Rat::zero());
    assert!(s.hi >= Rat::from_int(Int::from(2)));
    Ok(())
}

#[test]
fn fptaylor_inflate_wide_rational_preserves_sound_outward_rounding() -> TestRes {
    let lo = Rat::new(Int::from(1), Int::from(7))?;
    let hi = Rat::new(Int::from(2), Int::from(7))?;
    let iv = RatInterval::new(lo.clone(), hi.clone()).ok_or("valid interval")?;
    let big_den = Int::pow2(120).add(&Int::from(3));
    let wide_neg = Rat::new(Int::from(-1), big_den)?;
    let out = iv.inflate(&wide_neg);
    assert!(out.lo <= lo);
    assert!(out.hi >= hi);
    assert!(out.lo <= out.hi);
    Ok(())
}

#[test]
fn lean_proof_conformance_farkas_boundary_rejects_forged_divisor() {
    let _interner = Interner::new();
    let p = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![LinearIneq {
            terms: vec![zed_verify::LinearTerm {
                var: 0,
                coeff: Int::from(2),
            }],
            bound: Int::from(1),
        }],
        goal: Some(LinearIneq {
            terms: vec![zed_verify::LinearTerm {
                var: 0,
                coeff: Int::from(1),
            }],
            bound: Int::from(0),
        }),
    };
    let cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Combine(zed_verify::Combine {
                w1: Int::from(1),
                r1: 0,
                w2: Int::from(0),
                r2: 0,
                divisor: Some(Int::from(2)),
            }),
        ],
    };
    assert!(
        zed_verify::verify_farkas(&p, &cert).is_err(),
        "Gomory-Chvatal floor division must fail closed on Rat variables"
    );
}

fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

fn nat_fact() -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::at_least(
        Int::zero(),
    )));
    f
}

/// Multi-parameter uncertified acyclic wrapper with both lower and upper bounds
/// (`x: [0..10], y: [0..10]`) forwarding to certified `helper(x)` must propagate
/// all parameter requirements and reject out-of-domain callers (`main() -> wrap(-1, 5)`).
#[test]
fn termination_bounds_propagates_multi_param_upper_and_lower_uncertified_wrapper() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let helper_sym = interner.intern("helper");
    let wrap_sym = interner.intern("wrap");
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    // helper(n: int[0..]) = if n == 0 { 0 } else { helper(n - 1) }
    let (fh, bh, hp) = b.begin_function(helper_sym, &[ParamSpec::new(nat_fact())], false, sp)?;
    let (_, z0) = b.emit_const(bh, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, done) = b.emit_prim(bh, PrimOp::Eq, &[hp[0], z0], bool_f.clone(), sp)?;
    let (br_then, _) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, tz) = b.emit_const(br_then, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br_then, &[tz])?;
    let (br_else, ep) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, one) = b.emit_const(br_else, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, dec) = b.emit_prim(br_else, PrimOp::Sub, &[ep[0], one], int_f.clone(), sp)?;
    let (_, rec) = b.emit_apply(
        br_else,
        ApplyTarget::Direct(fh),
        &[dec],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_else, &rec)?;
    let (_, go) = b.emit_gamma(
        bh,
        done,
        &[hp[0]],
        &[br_else, br_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bh, &go)?;

    // Internal uncertified wrapper: wrap(x: [0..10], y: [0..10]) = helper(x)
    let (fw, bw, wp) = b.begin_function(
        wrap_sym,
        &[
            ParamSpec::new(bounded_int_fact(0, 10)),
            ParamSpec::new(bounded_int_fact(0, 10)),
        ],
        false,
        sp,
    )?;
    let (_, cw) = b.emit_apply(
        bw,
        ApplyTarget::Direct(fh),
        &[wp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bw, &cw)?;

    // Entry caller passing -1 violates wrap's propagated requirement on param 0.
    let (fm, bm, _) = b.begin_function(main_sym, &[], true, sp)?;
    let (_, neg1) = b.emit_const(bm, ConstVal::Int(Int::from(-1)), int_f.clone(), sp)?;
    let (_, five) = b.emit_const(bm, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, cm) = b.emit_apply(
        bm,
        ApplyTarget::Direct(fw),
        &[neg1, five],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bm, &cm)?;
    b.set_entry(fm);
    let m = b.finish();

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "helper".to_string(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: vec![],
        }],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: true,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: NumericEdgeWitness::LinearDecrease {
                    lower_bound: Int::zero(),
                    floor: LinearObligationWitness {
                        problem: LinearProblem {
                            domains: vec![VarDomain::Int],
                            premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
                        },
                        cert: FarkasCert {
                            steps: vec![
                                FarkasStep::Premise(0),
                                FarkasStep::NegatedGoal,
                                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                            ],
                        },
                    },
                    decrease: LinearObligationWitness {
                        problem: LinearProblem {
                            domains: vec![VarDomain::Int, VarDomain::Int],
                            premises: vec![
                                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                                LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
                            ],
                            goal: Some(LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1)),
                        },
                        cert: FarkasCert {
                            steps: vec![
                                FarkasStep::Premise(0),
                                FarkasStep::NegatedGoal,
                                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                            ],
                        },
                    },
                },
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });

    let ctx = ZirTerminationContext::new(&m, &interner)?;
    let mut callees = VerifiedCalleeContext::new();
    let known: FastHashSet<FuncId> = [fh, fw, fm].into_iter().collect();
    ctx.verify_cert_for_funcs_and_record(&cert, &[fh], &mut callees, &known)?;
    let certified: FastHashSet<FuncId> = [fh].into_iter().collect();
    let violated = ctx.find_uncertified_caller_bound_violations(&certified, &callees);
    assert!(
        violated.contains(&fh),
        "out-of-domain call through multi-param bounded wrapper must flag helper"
    );
    Ok(())
}
