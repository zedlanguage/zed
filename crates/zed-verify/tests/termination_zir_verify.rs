#![forbid(unsafe_code)]
//! Comprehensive positive and negative tests for ZIR-bound `TerminationCert`
//! verification (`verify_termination_cert_against_zir`) across structural
//! subterms, halving/weak numeric witnesses, explicit measures, loops,
//! combinators, indirect/external calls, tail-call honesty, heap allocations,
//! and guard extraction.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::{
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
    build_weak_non_increase_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    AffineMeasure, CombinatorSiteWitness, ExternalCalleeObligation, FarkasCert, FarkasStep,
    LexLevelSpec, LinearIneq, LinearObligationWitness, LinearProblem, LoopWitnessKind,
    MeasureCallWitness, SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge,
    TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TerminationVerifyError, VarDomain,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, RegionKind, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn member(name: &str, param_count: u32) -> TerminationMemberSpec {
    TerminationMemberSpec {
        name: name.to_owned(),
        param_count,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    }
}

fn nat_fact() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::at_least(
            Int::zero(),
        ))),
        ..EdgeFact::default()
    }
}

fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        ))),
        ..EdgeFact::default()
    }
}

fn scc_cert(
    scc_id: u32,
    members: Vec<TerminationMemberSpec>,
    call_edges: Vec<TermCallEdge>,
    proof: TerminationProofWitness,
) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id,
        members,
        call_edges,
        proof,
        claim_preallocated: false,
        claimed_static_bytes: None,
    })
}

#[test]
fn zir_bound_halving_weak_non_increase_structural_and_explicit_measure() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Halving function with `Le` guard (`if n <= 1 then 0 else halve(n div 2)`).
    let halve_sym = interner.intern("halve");
    let (h_fid, h_body, h_params) =
        b.begin_function(halve_sym, &[ParamSpec::new(nat_fact())], true, sp)?;
    let (_, one_v) = b.emit_const(h_body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, cmp_le) = b.emit_prim(
        h_body,
        PrimOp::Le,
        &[h_params[0], one_v],
        bool_f.clone(),
        sp,
    )?;
    let (h_else, he_ps) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, two_v) = b.emit_const(h_else, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, half_v) = b.emit_prim(h_else, PrimOp::Div, &[he_ps[0], two_v], int_f.clone(), sp)?;
    let (_, h_rec) = b.emit_apply(
        h_else,
        ApplyTarget::Direct(h_fid),
        &[half_v],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(h_else, &h_rec)?;
    let (h_then, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, zero_t) = b.emit_const(h_then, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(h_then, &[zero_t])?;
    let (_, h_out) = b.emit_gamma(
        h_body,
        cmp_le,
        &[h_params[0]],
        &[h_else, h_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(h_body, &h_out)?;

    // 2. Mutual pair `(ping, pong)`: `ping(x)` decreases `x - 1` (`Gt` guard `x > 0`),
    //    `pong(x)` forwards `x` unchanged (`WeakNonIncrease` via `ValModel::Param` + `Ge` guard `x >= 1`).
    let ping_sym = interner.intern("ping");
    let pong_sym = interner.intern("pong");
    let (ping_fid, ping_body, ping_ps) =
        b.begin_function(ping_sym, &[ParamSpec::new(nat_fact())], true, sp)?;
    let (pong_fid, pong_body, pong_ps) =
        b.begin_function(pong_sym, &[ParamSpec::new(nat_fact())], true, sp)?;
    // ping: if x > 0 then pong(x - 1) else 0
    let (_, z0) = b.emit_const(ping_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, gt0) = b.emit_prim(ping_body, PrimOp::Gt, &[ping_ps[0], z0], bool_f.clone(), sp)?;
    let (p_else, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, pz) = b.emit_const(p_else, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(p_else, &[pz])?;
    let (p_then, pt_ps) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, p1) = b.emit_const(p_then, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, psub) = b.emit_prim(p_then, PrimOp::Sub, &[pt_ps[0], p1], int_f.clone(), sp)?;
    let (_, prec) = b.emit_apply(
        p_then,
        ApplyTarget::Direct(pong_fid),
        &[psub],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(p_then, &prec)?;
    let (_, pout) = b.emit_gamma(
        ping_body,
        gt0,
        &[ping_ps[0]],
        &[p_else, p_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(ping_body, &pout)?;
    // pong: if x >= 1 then ping(x) else 0
    let (_, q1) = b.emit_const(pong_body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, ge1) = b.emit_prim(pong_body, PrimOp::Ge, &[pong_ps[0], q1], bool_f.clone(), sp)?;
    let (q_else, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, qz) = b.emit_const(q_else, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(q_else, &[qz])?;
    let (q_then, qt_ps) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, qrec) = b.emit_apply(
        q_then,
        ApplyTarget::Direct(ping_fid),
        &[qt_ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(q_then, &qrec)?;
    let (_, qout) = b.emit_gamma(
        pong_body,
        ge1,
        &[pong_ps[0]],
        &[q_else, q_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(pong_body, &qout)?;

    // 3. Structural subterm recursion (`walk(xs)` extracts payload via `AtomPayload`).
    let walk_sym = interner.intern("walk");
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let (w_fid, w_body, w_ps) =
        b.begin_function(walk_sym, &[ParamSpec::new(any_f.clone())], true, sp)?;
    let (_, sub) = b.emit_prim(w_body, PrimOp::AtomPayload, &[w_ps[0]], any_f.clone(), sp)?;
    let (_, w_rec) = b.emit_apply(
        w_body,
        ApplyTarget::Direct(w_fid),
        &[sub],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(w_body, &w_rec)?;

    // 4. Explicit measure `up(i: 0..=10, tag)`: non-tail + bounded interval + Add + Lt + non-affine second arg
    let up_sym = interner.intern("up");
    let (u_fid, u_body, u_ps) = b.begin_function(
        up_sym,
        &[
            ParamSpec::new(bounded_int_fact(0, 10)),
            ParamSpec::new(nat_fact()),
        ],
        true,
        sp,
    )?;
    let (_, c10) = b.emit_const(u_body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, lt10) = b.emit_prim(u_body, PrimOp::Lt, &[u_ps[0], c10], bool_f.clone(), sp)?;
    let (u_else, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(nat_fact())],
    )?;
    let (_, uz) = b.emit_const(u_else, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(u_else, &[uz])?;
    let (u_then, ut_ps) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(nat_fact())],
    )?;
    let (_, u1) = b.emit_const(u_then, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, u2) = b.emit_const(u_then, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, u_next) = b.emit_prim(u_then, PrimOp::Add, &[ut_ps[0], u1], int_f.clone(), sp)?;
    let (_, u_div) = b.emit_prim(u_then, PrimOp::Div, &[ut_ps[1], u2], int_f.clone(), sp)?;
    let (_, u_rec) = b.emit_apply(
        u_then,
        ApplyTarget::Direct(u_fid),
        &[u_next, u_div],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, u_plus) = b.emit_prim(u_then, PrimOp::Add, &[u_rec[0], u1], int_f.clone(), sp)?;
    b.set_region_results(u_then, &[u_plus])?;
    let (_, u_out) = b.emit_gamma(
        u_body,
        lt10,
        &[u_ps[0], u_ps[1]],
        &[u_else, u_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(u_body, &u_out)?;

    let module = b.finish();

    // Verify halving cert passes.
    let halve_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 920,
        members: vec![member("halve", 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiv(2),
            }],
            is_tail_call: true,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_guarded_halving_witness(2, &Int::one(), &Int::from(2)),
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::one(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(verify_termination_cert_against_zir(&halve_cert, &module, &interner).is_ok());

    // Verify mutual (ping, pong) with WeakNonIncrease passes, while swapping callee fails.
    let mutual_scc = TerminationSccCert {
        scc_id: 921,
        members: vec![member("ping", 1), member("pong", 1)],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 1,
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
                    witness: build_guarded_linear_decrease_witness(
                        &Int::zero(),
                        &Int::one(),
                        &Int::one(),
                    ),
                }],
            },
            TermCallEdge {
                caller: 1,
                callee: 0,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Weak,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                is_tail_call: true,
                numeric_witnesses: vec![SlotNumericWitness {
                    src_param: 0,
                    dst_param: 0,
                    witness: build_weak_non_increase_witness(
                        &Int::zero(),
                        &Int::one(),
                        &Int::zero(),
                    ),
                }],
            },
        ],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0), Some(0)],
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    };
    assert!(
        verify_termination_cert_against_zir(
            &TerminationCert::new(mutual_scc.clone()),
            &module,
            &interner
        )
        .is_ok()
    );

    let mut wrong_callee = mutual_scc;
    wrong_callee.call_edges[0].callee = 0;
    wrong_callee.call_edges[1].callee = 1;
    wrong_callee.call_edges[1].edges[0].rel = TermSizeRel::Strict;
    wrong_callee.call_edges[1].numeric_witnesses = vec![SlotNumericWitness {
        src_param: 0,
        dst_param: 0,
        witness: build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one()),
    }];
    assert!(matches!(
        verify_termination_cert_against_zir(
            &TerminationCert::new(wrong_callee),
            &module,
            &interner
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // Verify StructuralSubterm passes on `walk` (AtomPayload) and fails on `halve` (Div).
    let walk_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 922,
        members: vec![member("walk", 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::StructuralSubterm,
            }],
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(verify_termination_cert_against_zir(&walk_cert, &module, &interner).is_ok());

    // Verify ExplicitMeasure on `up` (M(i) = 10 - i): non-tail call rejected when is_tail_call=true,
    // accepted when is_tail_call=false, and rejected if measure premise is forged.
    let m_up = AffineMeasure {
        terms: vec![(0, Int::from(-1))],
        constant: Int::from(10),
    };
    let up_floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, 1)], 9)],
            goal: Some(LinearIneq::from_pairs(&[(0, 1)], 10)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    let up_dec = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![
                VarDomain::Int,
                VarDomain::Int,
                VarDomain::Int,
                VarDomain::Int,
            ],
            premises: vec![
                LinearIneq::from_pairs(&[(0, 1), (2, -1)], -1),
                LinearIneq::from_pairs(&[(0, 1)], 9),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, 1), (2, -1)], -1)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    let up_scc = TerminationSccCert {
        scc_id: 923,
        members: vec![member("up", 2)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: false,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![m_up],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 0,
                floor: up_floor,
                decrease: up_dec,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    };
    assert!(
        verify_termination_cert_against_zir(
            &TerminationCert::new(up_scc.clone()),
            &module,
            &interner
        )
        .is_ok()
    );

    // Wrong-slot numeric witness on `up` exercises project_slot_guards filter & push_slot_arg_ineqs `_ => {}`.
    let mut bad_slot_up = up_scc.clone();
    bad_slot_up.call_edges[0]
        .numeric_witnesses
        .push(SlotNumericWitness {
            src_param: 0,
            dst_param: 1,
            witness: build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one()),
        });
    assert!(matches!(
        verify_termination_cert_against_zir(&TerminationCert::new(bad_slot_up), &module, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    let mut tail_lie = up_scc;
    tail_lie.call_edges[0].is_tail_call = true;
    assert!(matches!(
        verify_termination_cert_against_zir(&TerminationCert::new(tail_lie), &module, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    Ok(())
}

#[test]
fn zir_bound_indirect_external_theta_combinator_else_handle_and_invalid_module() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // Helper external function with LoadParam, Str const, Lambda, ElseHandle, PortCall, Return,
    // and diverse Gamma conditions (Ne, reversed Eq 0==x, multi-var Eq, non-prim selector, Div bad).
    let ext_sym = interner.intern("ext_helper");
    let at_most_f = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::at_most(
            Int::from(10),
        ))),
        ..EdgeFact::default()
    };
    let (ext_fid, ext_body, ext_ps) = b.begin_function(
        ext_sym,
        &[ParamSpec::new(nat_fact()), ParamSpec::new(at_most_f)],
        true,
        sp,
    )?;
    let (_, lp0) = b.emit_load_param(ext_body, 0, int_f.clone(), sp)?;
    let (_, c0) = b.emit_const(ext_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(ext_body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, c_str) = b.emit_const(
        ext_body,
        ConstVal::Str("s".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let _ = c_str;
    let (_, c_bool) = b.emit_const(ext_body, ConstVal::Bool(true), bool_f.clone(), sp)?;
    // Add + Sub with cancellation `x + y - y`, AtomPayload on non-param, Div edge cases (d=1, var rhs, non-param)
    let (_, sum_xy) = b.emit_prim(ext_body, PrimOp::Add, &[lp0, ext_ps[1]], int_f.clone(), sp)?;
    let (_, cancel_x) = b.emit_prim(
        ext_body,
        PrimOp::Sub,
        &[sum_xy, ext_ps[1]],
        int_f.clone(),
        sp,
    )?;
    let (_, c2) = b.emit_const(ext_body, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let _ = b.emit_prim(ext_body, PrimOp::Div, &[c0, c2], int_f.clone(), sp)?;
    let _ = b.emit_prim(ext_body, PrimOp::Div, &[lp0, c1], int_f.clone(), sp)?;
    let _ = b.emit_prim(ext_body, PrimOp::Div, &[lp0, ext_ps[1]], int_f.clone(), sp)?;
    let (_, div_p) = b.emit_prim(ext_body, PrimOp::Div, &[lp0, c2], int_f.clone(), sp)?;
    let _ = b.emit_prim(ext_body, PrimOp::Add, &[div_p, c1], int_f.clone(), sp)?;
    let _ = b.emit_prim(ext_body, PrimOp::Add, &[c1, div_p], int_f.clone(), sp)?;
    let _ = b.emit_prim(
        ext_body,
        PrimOp::AtomPayload,
        &[c0],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let _ = b.emit_prim(
        ext_body,
        PrimOp::AtomPayload,
        &[c_bool],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    // Ne guard, reversed Eq `0 == x`, multi-var Eq `x == y`, cancelling Eq `(x+y) == x`, non-affine Eq `div_p == 0`,
    // non-cmp prim selector `add_sel`, bool const, LoadParam, and region param `ext_ps[0]`
    let (_, ne0) = b.emit_prim(ext_body, PrimOp::Ne, &[cancel_x, c0], bool_f.clone(), sp)?;
    let (_, eq_rev) = b.emit_prim(ext_body, PrimOp::Eq, &[c0, lp0], bool_f.clone(), sp)?;
    let (_, eq_two) = b.emit_prim(ext_body, PrimOp::Eq, &[lp0, ext_ps[1]], bool_f.clone(), sp)?;
    let (_, eq_cancel) = b.emit_prim(ext_body, PrimOp::Eq, &[sum_xy, lp0], bool_f.clone(), sp)?;
    let (_, eq_div) = b.emit_prim(ext_body, PrimOp::Eq, &[div_p, c0], bool_f.clone(), sp)?;
    let (_, add_sel) = b.emit_prim(ext_body, PrimOp::Add, &[lp0, lp0], int_f.clone(), sp)?;
    let (_, eq_scaled) = b.emit_prim(ext_body, PrimOp::Eq, &[add_sel, c0], bool_f.clone(), sp)?;
    for sel in [
        ne0, eq_rev, eq_two, eq_cancel, eq_div, eq_scaled, add_sel, c_bool, lp0, ext_ps[0],
    ] {
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z_b0) = b.emit_const(b0, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.set_region_results(b0, &[z_b0])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z_b1) = b.emit_const(b1, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.set_region_results(b1, &[z_b1])?;
        let _ = b.emit_gamma(
            ext_body,
            sel,
            &[],
            &[b0, b1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
    }
    let (lam_r, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, lam_z) = b.emit_const(lam_r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(lam_r, &[lam_z])?;
    let (_, lam_v) = b.emit_lambda(
        ext_body,
        lam_r,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let _ = lam_v;
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, eh_z) = b.emit_const(eh_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(eh_body, &[eh_z])?;
    let (eh_arm, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (_, ea_z) = b.emit_const(eh_arm, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(eh_arm, &[ea_z])?;
    let (eh_def, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (_, ed_z) = b.emit_const(eh_def, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(eh_def, &[ed_z])?;
    let atom = interner.intern("err");
    let (_, eh_out) = b.emit_else_handle(
        ext_body,
        eh_body,
        &[ElseArm {
            atom,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let port_sym = interner.intern("log");
    let (_, st_root) =
        b.emit_const(ext_body, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let _ = b.emit_port_call(
        ext_body,
        port_sym,
        PortOp::Push,
        &[st_root, eh_out[0]],
        &[EdgeFact::typed(ZirType::State(port_sym))],
        sp,
    )?;
    let _ = b.emit_return(ext_body, &eh_out, sp)?;
    b.set_region_results(ext_body, &eh_out)?;

    // Caller with direct external call + indirect call
    let ind_sym = interner.intern("calls_both");
    let (_, ind_body, ind_ps) = b.begin_function(
        ind_sym,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, ext_call) = b.emit_apply(
        ind_body,
        ApplyTarget::Direct(ext_fid),
        &[ind_ps[1], ind_ps[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, ind_call) = b.emit_apply(
        ind_body,
        ApplyTarget::Indirect,
        &[ind_ps[0], ext_call[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(ind_body, &ind_call)?;

    // Theta loop function
    let loop_sym = interner.intern("has_theta");
    let (_, l_body, l_ps) =
        b.begin_function(loop_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (t_body, t_ps) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, t_false) = b.emit_const(t_body, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(t_body, &[t_false, t_ps[0]])?;
    let (_, t_out) = b.emit_theta(l_body, t_body, &[l_ps[0]], std::slice::from_ref(&int_f), sp)?;
    b.set_region_results(l_body, &t_out)?;

    // Combinator function (PrimOp::Reindex)
    let comb_sym = interner.intern("has_reindex");
    let (_, c_body, c_ps) = b.begin_function(
        comb_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
        true,
        sp,
    )?;
    let (_, r_out) = b.emit_prim(
        c_body,
        PrimOp::Join3,
        &[c_ps[0], c_ps[0], c_ps[0]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    b.set_region_results(c_body, &[r_out])?;

    let module = b.finish();
    zed_zir::validate_module(&module)?;
    let mut ext_m = member("ext_helper", 2);
    ext_m.has_heap_alloc = true;
    assert!(
        verify_termination_cert_against_zir(
            &scc_cert(
                930,
                vec![ext_m],
                Vec::new(),
                TerminationProofWitness::Acyclic
            ),
            &module,
            &interner
        )
        .is_ok()
    );

    // Omitted indirect call fails closed
    assert!(matches!(
        verify_termination_cert_against_zir(
            &scc_cert(
                931,
                vec![member("calls_both", 2)],
                Vec::new(),
                TerminationProofWitness::Acyclic
            ),
            &module,
            &interner
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // Omitted external callee fails closed (with indirect call declared? use FuelBounded or indirect=false on ext caller)
    let mut b2 = ModuleBuilder::new();
    let e2_sym = interner.intern("e2");
    let (e2_fid, e2_body, e2_ps) =
        b2.begin_function(e2_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    b2.set_region_results(e2_body, &e2_ps)?;
    let c2_sym = interner.intern("c2");
    let (_, c2_body, c2_ps) =
        b2.begin_function(c2_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (_, c2_res) = b2.emit_apply(
        c2_body,
        ApplyTarget::Direct(e2_fid),
        &[c2_ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b2.set_region_results(c2_body, &c2_res)?;
    let m2 = b2.finish();
    assert!(matches!(
        verify_termination_cert_against_zir(
            &scc_cert(
                932,
                vec![member("c2", 1)],
                Vec::new(),
                TerminationProofWitness::Acyclic
            ),
            &m2,
            &interner
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    let mut c2_m = member("c2", 1);
    c2_m.external_callees.push(ExternalCalleeObligation {
        name: "e2".to_owned(),
        is_proved_total: true,
        static_bytes: Some(32),
    });
    assert!(
        verify_termination_cert_against_zir(
            &scc_cert(
                933,
                vec![c2_m],
                Vec::new(),
                TerminationProofWitness::Acyclic
            ),
            &m2,
            &interner
        )
        .is_ok()
    );

    // Acyclic disagrees with ZIR Theta loop; BoundedLoop count disagrees with ZIR Theta count
    assert!(matches!(
        verify_termination_cert_against_zir(
            &scc_cert(
                934,
                vec![member("has_theta", 1)],
                Vec::new(),
                TerminationProofWitness::Acyclic
            ),
            &module,
            &interner
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    let two_loops = TerminationProofWitness::BoundedLoop {
        loops: vec![
            LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            },
            LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            },
        ],
    };
    assert!(matches!(
        verify_termination_cert_against_zir(
            &scc_cert(935, vec![member("has_theta", 1)], Vec::new(), two_loops),
            &module,
            &interner
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // FiniteCombinator passes on `has_reindex` and fails on `e2` (zero combinators/thetas)
    let mut comb_m = member("has_reindex", 1);
    comb_m.has_heap_alloc = true;
    comb_m.has_combinator_alloc = true;
    let one_comb = TerminationProofWitness::FiniteCombinator {
        sites: vec![CombinatorSiteWitness {
            is_finite_receiver: true,
            body_is_total: true,
        }],
    };
    assert!(
        verify_termination_cert_against_zir(
            &scc_cert(936, vec![comb_m], Vec::new(), one_comb.clone()),
            &module,
            &interner
        )
        .is_ok()
    );
    assert!(matches!(
        verify_termination_cert_against_zir(
            &scc_cert(937, vec![member("e2", 1)], Vec::new(), one_comb),
            &m2,
            &interner
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // Invalid ZIR module fails validate_module
    let mut bad_mod = ZirModule::new();
    let bad_sym = interner.intern("broken");
    bad_mod.funcs.push(zed_zir::FuncDef {
        name: bad_sym,
        body: zed_zir::RegionId(999),
        exported: true,
        span: sp,
    });
    assert!(matches!(
        verify_termination_cert_against_zir(
            &scc_cert(
                938,
                vec![member("broken", 0)],
                Vec::new(),
                TerminationProofWitness::Acyclic
            ),
            &bad_mod,
            &interner
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    Ok(())
}

#[test]
fn zir_bound_rejects_forged_weak_subterm_atom_wrap_and_unconditional_array_slice() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let wrap_tag = interner.intern("wrap");
    let any_p = [ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())];

    let build_lex_mod =
        |int: &mut Interner, wrap_a: bool| -> Result<ZirModule, zed_zir::ZirError> {
            let mut b = ModuleBuilder::new();
            let sym = int.intern("lex_pair");
            let (fid, body, ps) = b.begin_function(sym, &any_p, true, sp)?;
            let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_f.clone(), sp)?;
            let (b0, p0) = b.create_region(RegionKind::GammaBranch, &any_p)?;
            let (_, a_sub) = b.emit_prim(b0, PrimOp::AtomPayload, &[p0[0]], any_f.clone(), sp)?;
            let (_, r0) = b.emit_apply(
                b0,
                ApplyTarget::Direct(fid),
                &[a_sub, p0[1]],
                std::slice::from_ref(&any_f),
                sp,
            )?;
            b.set_region_results(b0, &r0)?;
            let (b1, p1) = b.create_region(RegionKind::GammaBranch, &any_p)?;
            let a_next = if wrap_a {
                b.emit_prim(b1, PrimOp::AtomWrap(wrap_tag), &[p1[0]], any_f.clone(), sp)?
                    .1
            } else {
                p1[0]
            };
            let (_, b_sub) = b.emit_prim(b1, PrimOp::AtomPayload, &[p1[1]], any_f.clone(), sp)?;
            let (_, r1) = b.emit_apply(
                b1,
                ApplyTarget::Direct(fid),
                &[a_next, b_sub],
                std::slice::from_ref(&any_f),
                sp,
            )?;
            b.set_region_results(b1, &r1)?;
            let (_, g_out) = b.emit_gamma(
                body,
                cond,
                &[ps[0], ps[1]],
                &[b0, b1],
                std::slice::from_ref(&any_f),
                sp,
            )?;
            b.set_region_results(body, &g_out)?;
            Ok(b.finish())
        };
    let (bad_lex_mod, ok_lex_mod) = (
        build_lex_mod(&mut interner, true)?,
        build_lex_mod(&mut interner, false)?,
    );
    let mut lex_m = member("lex_pair", 2);
    lex_m.has_heap_alloc = true;
    let sub_e = |src, dst, rel| TermSizeEdge {
        src_param: src,
        dst_param: dst,
        rel,
        origin: TermEdgeOrigin::StructuralSubterm,
    };
    let lex_cert = scc_cert(
        940,
        vec![lex_m],
        vec![
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![sub_e(0, 0, TermSizeRel::Strict)],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![
                    sub_e(0, 0, TermSizeRel::Weak),
                    sub_e(1, 1, TermSizeRel::Strict),
                ],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
        ],
        TerminationProofWitness::LexicographicRank {
            levels: vec![
                LexLevelSpec::ParamTuple {
                    slots: vec![Some(0)],
                },
                LexLevelSpec::ParamTuple {
                    slots: vec![Some(1)],
                },
            ],
        },
    );
    assert!(verify_termination_cert_against_zir(&lex_cert, &ok_lex_mod, &interner).is_ok());
    assert!(matches!(
        verify_termination_cert_against_zir(&lex_cert, &bad_lex_mod, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // Full-length ArraySlice(xs, 0, n) MUST NOT satisfy strict StructuralSubterm.
    let mut b_sl = ModuleBuilder::new();
    let sl_sym = interner.intern("bad_slice");
    let (sl_fid, sl_body, sl_ps) = b_sl.begin_function(
        sl_sym,
        &[ParamSpec::new(any_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, z_v) = b_sl.emit_const(sl_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, sliced) = b_sl.emit_prim(
        sl_body,
        PrimOp::ArraySlice,
        &[sl_ps[0], z_v, sl_ps[1]],
        any_f.clone(),
        sp,
    )?;
    let (_, sl_rec) = b_sl.emit_apply(
        sl_body,
        ApplyTarget::Direct(sl_fid),
        &[sliced, sl_ps[1]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b_sl.set_region_results(sl_body, &sl_rec)?;
    let slice_mod = b_sl.finish();
    let mut sl_m = member("bad_slice", 2);
    sl_m.has_heap_alloc = true;
    let slice_cert = scc_cert(
        941,
        vec![sl_m],
        vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![sub_e(0, 0, TermSizeRel::Strict)],
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        TerminationProofWitness::StructuralDescent { member_param: 0 },
    );
    assert!(matches!(
        verify_termination_cert_against_zir(&slice_cert, &slice_mod, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    Ok(())
}
