#![forbid(unsafe_code)]
//! `#1077` ZIR-bound termination verifier regressions covering Items 2, 3, 4, 5, and 7:
//! region-local `LoadParam`, inductive `EdgeFact` GFP preservation, nested `Theta` progress
//! grounding, complete `@preallocated` allocation classification, duplicate-name/unresolved-symbol
//! rejection, and cross-SCC `VerifiedCalleeContext` checks.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::{
    AffineMeasure, CombinatorSiteWitness, FarkasCert, FarkasStep, FixHeightWitness, LexLevelSpec,
    LinearIneq, LinearObligationWitness, LinearProblem, LoopWitnessKind, MeasureCallWitness,
    NumericEdgeWitness, SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge,
    TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TerminationVerifyError, VarDomain, verify_termination_cert_against_zir,
};
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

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

fn closed_fact(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        ))),
        ..EdgeFact::default()
    }
}

fn farkas_single(
    domains: Vec<VarDomain>,
    premises: Vec<LinearIneq>,
    goal: LinearIneq,
) -> LinearObligationWitness {
    LinearObligationWitness {
        problem: LinearProblem {
            domains,
            premises,
            goal: Some(goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    }
}

fn guarded_dec_witness(floor_lb: i64, guard_lb: i64, step: i64) -> NumericEdgeWitness {
    NumericEdgeWitness::LinearDecrease {
        lower_bound: Int::from(floor_lb),
        floor: farkas_single(
            vec![VarDomain::Int],
            vec![LinearIneq::from_pairs(&[(0, -1)], -guard_lb)],
            LinearIneq::from_pairs(&[(0, -1)], -floor_lb),
        ),
        decrease: farkas_single(
            vec![VarDomain::Int, VarDomain::Int],
            vec![
                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -step),
                LinearIneq::from_pairs(&[(0, 1), (1, -1)], step),
            ],
            LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
        ),
    }
}

fn scc_cert(
    scc_id: u32,
    members: Vec<TerminationMemberSpec>,
    call_edges: Vec<TermCallEdge>,
    proof: TerminationProofWitness,
    claim_preallocated: bool,
) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id,
        members,
        call_edges,
        proof,
        claim_preallocated,
        claimed_static_bytes: claim_preallocated.then_some(32),
    })
}

fn struct_self_cert(
    scc_id: u32,
    name: &str,
    arity: u32,
    is_tail: bool,
    alloc: bool,
) -> TerminationCert {
    let mut m = member(name, arity);
    m.has_heap_alloc = alloc;
    scc_cert(
        scc_id,
        vec![m],
        vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::StructuralSubterm,
            }],
            is_tail_call: is_tail,
            numeric_witnesses: Vec::new(),
        }],
        TerminationProofWitness::StructuralDescent { member_param: 0 },
        false,
    )
}

fn num_self_cert(
    scc_id: u32,
    name: &str,
    floor_lb: i64,
    guard_lb: i64,
    step: i64,
) -> TerminationCert {
    scc_cert(
        scc_id,
        vec![member(name, 1)],
        vec![TermCallEdge {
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
                witness: guarded_dec_witness(floor_lb, guard_lb, step),
            }],
        }],
        TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::from(floor_lb),
        },
        false,
    )
}

fn assert_zir_mismatch(cert: &TerminationCert, module: &ZirModule, interner: &Interner) {
    assert!(
        zed_verify::verify_termination_cert(cert).is_ok(),
        "test cert itself must pass cert-only verification before ZIR binding check"
    );
    assert!(matches!(
        verify_termination_cert_against_zir(cert, module, interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
}

#[test]
fn load_param_resolves_enclosing_region_not_root_function_params() -> TestRes {
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let any2 = [ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())];
    let mut interner = Interner::new();

    // 1. Gamma branch swaps forwarded args [p1, p0]; LoadParam { index: 0 } loads p1, NOT p0.
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(interner.intern("swap_gamma"), &any2, true, sp)?;
    let (_, c_true) = b.emit_const(body, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &any2)?;
    let (_, lp_y) = b.emit_load_param(br0, 0, any_f.clone(), sp)?;
    let (_, sub_y) = b.emit_prim(br0, PrimOp::AtomPayload, &[lp_y], any_f.clone(), sp)?;
    let (_, rec0) = b.emit_apply(
        br0,
        ApplyTarget::Direct(fid),
        &[sub_y, ps[1]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(br0, &rec0)?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &any2)?;
    b.set_region_results(br1, &[ps[0]])?;
    let (_, gout) = b.emit_gamma(
        body,
        c_true,
        &[ps[1], ps[0]],
        &[br0, br1],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(body, &gout)?;
    assert_zir_mismatch(
        &struct_self_cert(1, "swap_gamma", 2, true, false),
        &b.finish(),
        &interner,
    );

    // 2. Theta body LoadParam { index: 0 } MUST NOT alias root param 0.
    let mut b2 = ModuleBuilder::new();
    let (fid2, body2, ps2) = b2.begin_function(
        interner.intern("theta_lp"),
        &[ParamSpec::new(any_f.clone())],
        true,
        sp,
    )?;
    let (tb, _) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(any_f.clone())])?;
    let (_, t_lp) = b2.emit_load_param(tb, 0, any_f.clone(), sp)?;
    let (_, t_sub) = b2.emit_prim(tb, PrimOp::AtomPayload, &[t_lp], any_f.clone(), sp)?;
    let (_, t_rec) = b2.emit_apply(
        tb,
        ApplyTarget::Direct(fid2),
        &[t_sub],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, t_false) = b2.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    b2.set_region_results(tb, &[t_false, t_rec[0]])?;
    let (_, tout) = b2.emit_theta(body2, tb, &[ps2[0]], std::slice::from_ref(&any_f), sp)?;
    b2.set_region_results(body2, &tout)?;
    assert_zir_mismatch(
        &struct_self_cert(2, "theta_lp", 1, false, false),
        &b2.finish(),
        &interner,
    );

    // 3. Lambda body LoadParam { index: 0 } MUST NOT alias root param 0.
    let mut b3 = ModuleBuilder::new();
    let (fid3, body3, _) = b3.begin_function(
        interner.intern("lam_lp"),
        &[ParamSpec::new(any_f.clone())],
        true,
        sp,
    )?;
    let (lb, _) = b3.create_region(RegionKind::Lambda, &[ParamSpec::new(any_f.clone())])?;
    let (_, l_lp) = b3.emit_load_param(lb, 0, any_f.clone(), sp)?;
    let (_, l_sub) = b3.emit_prim(lb, PrimOp::AtomPayload, &[l_lp], any_f.clone(), sp)?;
    let (_, l_rec) = b3.emit_apply(
        lb,
        ApplyTarget::Direct(fid3),
        &[l_sub],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b3.set_region_results(lb, &l_rec)?;
    let (_, lam_v) = b3.emit_lambda(body3, lb, 1, 1, &[], any_f.clone(), sp)?;
    b3.set_region_results(body3, &[lam_v])?;
    assert_zir_mismatch(
        &struct_self_cert(3, "lam_lp", 1, false, true),
        &b3.finish(),
        &interner,
    );

    // 4. Positive control: root function LoadParam { index: 0 } resolves cleanly.
    let mut b4 = ModuleBuilder::new();
    let (fid4, body4, _) = b4.begin_function(
        interner.intern("root_lp"),
        &[ParamSpec::new(any_f.clone())],
        true,
        sp,
    )?;
    let (_, r_lp) = b4.emit_load_param(body4, 0, any_f.clone(), sp)?;
    let (_, r_sub) = b4.emit_prim(body4, PrimOp::AtomPayload, &[r_lp], any_f.clone(), sp)?;
    let (_, r_rec) = b4.emit_apply(
        body4,
        ApplyTarget::Direct(fid4),
        &[r_sub],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b4.set_region_results(body4, &r_rec)?;
    assert!(
        verify_termination_cert_against_zir(
            &struct_self_cert(4, "root_lp", 1, true, false),
            &b4.finish(),
            &interner
        )
        .is_ok()
    );
    Ok(())
}

#[test]
fn untrusted_edge_fact_bounds_require_inductive_preservation_across_scc() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();

    // 1. Unguarded `g(n: int[0..]) = g(n - 1)` MUST NOT trust EdgeFact `n >= 0`.
    let mut b1 = ModuleBuilder::new();
    let (g_fid, g_body, g_ps) = b1.begin_function(
        interner.intern("g_unguarded"),
        &[ParamSpec::new(nat_fact())],
        true,
        sp,
    )?;
    let (_, one) = b1.emit_const(g_body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, dec) = b1.emit_prim(g_body, PrimOp::Sub, &[g_ps[0], one], int_f.clone(), sp)?;
    let (_, rec) = b1.emit_apply(
        g_body,
        ApplyTarget::Direct(g_fid),
        &[dec],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b1.set_region_results(g_body, &rec)?;
    assert_zir_mismatch(
        &num_self_cert(10, "g_unguarded", -1, 0, 1),
        &b1.finish(),
        &interner,
    );

    // 2. `h(n: int[0..]) = if n == 0 { 0 } else { h(n - 2) }`: violates `n >= 0` at n = 1.
    let mut b2 = ModuleBuilder::new();
    let (h_fid, h_body, h_ps) = b2.begin_function(
        interner.intern("h_step2"),
        &[ParamSpec::new(nat_fact())],
        true,
        sp,
    )?;
    let (_, z0) = b2.emit_const(h_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, is_z) = b2.emit_prim(h_body, PrimOp::Eq, &[h_ps[0], z0], bool_f.clone(), sp)?;
    let (br_then, _) = b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, z_ret) = b2.emit_const(br_then, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b2.set_region_results(br_then, &[z_ret])?;
    let (br_else, ep) = b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, two) = b2.emit_const(br_else, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, next_h) = b2.emit_prim(br_else, PrimOp::Sub, &[ep[0], two], int_f.clone(), sp)?;
    let (_, h_rec) = b2.emit_apply(
        br_else,
        ApplyTarget::Direct(h_fid),
        &[next_h],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b2.set_region_results(br_else, &h_rec)?;
    let (_, hout) = b2.emit_gamma(
        h_body,
        is_z,
        &[h_ps[0]],
        &[br_else, br_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b2.set_region_results(h_body, &hout)?;
    assert_zir_mismatch(
        &num_self_cert(11, "h_step2", 0, 1, 2),
        &b2.finish(),
        &interner,
    );

    // 3. Non-inductive upper bound `int[0..=10]` violated by `i + 2` without `i < 10` guard.
    let mut b3 = ModuleBuilder::new();
    let (u_fid, u_body, u_ps) = b3.begin_function(
        interner.intern("bad_up"),
        &[ParamSpec::new(closed_fact(0, 10))],
        true,
        sp,
    )?;
    let (_, u2) = b3.emit_const(u_body, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, unext) = b3.emit_prim(u_body, PrimOp::Add, &[u_ps[0], u2], int_f.clone(), sp)?;
    let (_, urec) = b3.emit_apply(
        u_body,
        ApplyTarget::Direct(u_fid),
        &[unext],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b3.set_region_results(u_body, &urec)?;
    let meas = AffineMeasure {
        terms: vec![(0, Int::from(-1))],
        constant: Int::from(11),
    };
    let cert_u = scc_cert(
        12,
        vec![member("bad_up", 1)],
        vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![meas],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 0,
                floor: farkas_single(
                    vec![VarDomain::Int],
                    vec![LinearIneq::from_pairs(&[(0, 1)], 10)],
                    LinearIneq::from_pairs(&[(0, 1)], 11),
                ),
                decrease: farkas_single(
                    vec![VarDomain::Int, VarDomain::Int],
                    vec![
                        LinearIneq::from_pairs(&[(0, 1), (1, -1)], -2),
                        LinearIneq::from_pairs(&[(0, -1), (1, 1)], 2),
                    ],
                    LinearIneq::from_pairs(&[(0, 1), (1, -1)], -1),
                ),
            }],
        },
        false,
    );
    assert_zir_mismatch(&cert_u, &b3.finish(), &interner);

    // 4. Positive control: nested Ackermann-style return `int[0..]` inductively preserved.
    let (mod_ack, ack_cert) = build_ack_fixture(&mut interner, sp)?;
    assert!(verify_termination_cert_against_zir(&ack_cert, &mod_ack, &interner).is_ok());
    Ok(())
}

fn build_ack_fixture(
    interner: &mut Interner,
    sp: Span,
) -> Result<(ZirModule, TerminationCert), Box<dyn Error>> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let nat2 = [ParamSpec::new(nat_fact()), ParamSpec::new(nat_fact())];
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(interner.intern("ack_mini"), &nat2, true, sp)?;
    let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, m_eq_0) = b.emit_prim(body, PrimOp::Eq, &[ps[0], z0], bool_f.clone(), sp)?;

    let (br_base, bp) = b.create_region(RegionKind::GammaBranch, &nat2)?;
    let (_, one_b) = b.emit_const(br_base, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, n_plus_1) = b.emit_prim(br_base, PrimOp::Add, &[bp[1], one_b], nat_fact(), sp)?;
    b.set_region_results(br_base, &[n_plus_1])?;

    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &nat2)?;
    let (_, rz) = b.emit_const(br_rec, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, n_eq_0) = b.emit_prim(br_rec, PrimOp::Eq, &[rp[1], rz], bool_f, sp)?;

    let (br_n0, np) = b.create_region(RegionKind::GammaBranch, &nat2)?;
    let (_, one_n) = b.emit_const(br_n0, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, m_sub1) = b.emit_prim(br_n0, PrimOp::Sub, &[np[0], one_n], nat_fact(), sp)?;
    let (_, r_n0) = b.emit_apply(
        br_n0,
        ApplyTarget::Direct(fid),
        &[m_sub1, one_n],
        &[nat_fact()],
        sp,
    )?;
    b.set_region_results(br_n0, &r_n0)?;

    let (br_nn, nnp) = b.create_region(RegionKind::GammaBranch, &nat2)?;
    let (_, one_nn) = b.emit_const(br_nn, ConstVal::Int(Int::one()), int_f, sp)?;
    let (_, n_sub1) = b.emit_prim(br_nn, PrimOp::Sub, &[nnp[1], one_nn], nat_fact(), sp)?;
    let (_, inner_r) = b.emit_apply(
        br_nn,
        ApplyTarget::Direct(fid),
        &[nnp[0], n_sub1],
        &[nat_fact()],
        sp,
    )?;
    let (_, m_sub1_b) = b.emit_prim(br_nn, PrimOp::Sub, &[nnp[0], one_nn], nat_fact(), sp)?;
    let (_, outer_r) = b.emit_apply(
        br_nn,
        ApplyTarget::Direct(fid),
        &[m_sub1_b, inner_r[0]],
        &[nat_fact()],
        sp,
    )?;
    b.set_region_results(br_nn, &outer_r)?;
    let (_, gi) = b.emit_gamma(
        br_rec,
        n_eq_0,
        &[rp[0], rp[1]],
        &[br_nn, br_n0],
        &[nat_fact()],
        sp,
    )?;
    b.set_region_results(br_rec, &gi)?;
    let (_, go) = b.emit_gamma(
        body,
        m_eq_0,
        &[ps[0], ps[1]],
        &[br_rec, br_base],
        &[nat_fact()],
        sp,
    )?;
    b.set_region_results(body, &go)?;

    let dec = |p| SlotNumericWitness {
        src_param: p,
        dst_param: p,
        witness: guarded_dec_witness(0, 1, 1),
    };
    let weak_m = SlotNumericWitness {
        src_param: 0,
        dst_param: 0,
        witness: zed_verify::termination::build_weak_non_increase_witness(
            &Int::zero(),
            &Int::one(),
            &Int::zero(),
        ),
    };
    let se = |p, rel| TermSizeEdge {
        src_param: p,
        dst_param: p,
        rel,
        origin: TermEdgeOrigin::NumericDiff,
    };
    let cert = scc_cert(
        13,
        vec![member("ack_mini", 2)],
        vec![
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![se(0, TermSizeRel::Strict)],
                is_tail_call: true,
                numeric_witnesses: vec![dec(0)],
            },
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![se(0, TermSizeRel::Weak), se(1, TermSizeRel::Strict)],
                is_tail_call: false,
                numeric_witnesses: vec![weak_m, dec(1)],
            },
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![se(0, TermSizeRel::Strict)],
                is_tail_call: true,
                numeric_witnesses: vec![dec(0)],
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
        false,
    );
    Ok((b.finish(), cert))
}

#[test]
fn nested_theta_progress_grounding_across_all_proof_families() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let mut interner = Interner::new();

    // 1. Recursive NumericDescent function hiding an infinite Theta (`cont = true`) -> REJECTED.
    let mut b1 = ModuleBuilder::new();
    let (f1, body1, ps1) = b1.begin_function(
        interner.intern("rec_with_inf_theta"),
        &[ParamSpec::new(nat_fact())],
        true,
        sp,
    )?;
    let (tb1, tps1) = b1.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, t_true) = b1.emit_const(tb1, ConstVal::Bool(true), bool_f.clone(), sp)?;
    b1.set_region_results(tb1, &[t_true, tps1[0]])?;
    let _ = b1.emit_theta(body1, tb1, &[ps1[0]], std::slice::from_ref(&int_f), sp)?;
    let (_, z1) = b1.emit_const(body1, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, gt0) = b1.emit_prim(body1, PrimOp::Gt, &[ps1[0], z1], bool_f.clone(), sp)?;
    let (br_t, tp) = b1.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, one1) = b1.emit_const(br_t, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, sub1) = b1.emit_prim(br_t, PrimOp::Sub, &[tp[0], one1], int_f.clone(), sp)?;
    let (_, rec1) = b1.emit_apply(
        br_t,
        ApplyTarget::Direct(f1),
        &[sub1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b1.set_region_results(br_t, &rec1)?;
    let (br_f, _) = b1.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, zf) = b1.emit_const(br_f, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b1.set_region_results(br_f, &[zf])?;
    let (_, g1) = b1.emit_gamma(
        body1,
        gt0,
        &[ps1[0]],
        &[br_f, br_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b1.set_region_results(body1, &g1)?;
    assert_zir_mismatch(
        &num_self_cert(20, "rec_with_inf_theta", 0, 1, 1),
        &b1.finish(),
        &interner,
    );

    // 2. BoundedLoop (FiniteFor/NumericVariant/FiniteFix) & FiniteCombinator with SAME Theta
    //    count (1) but `cont = true` -> ALL REJECTED.
    let int2 = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
    let mut b_inf = ModuleBuilder::new();
    let (_, ibody, ips) = b_inf.begin_function(interner.intern("inf_theta"), &int2, true, sp)?;
    let (itb, itps) = b_inf.create_region(RegionKind::ThetaBody, &int2)?;
    let (_, itrue) = b_inf.emit_const(itb, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, ione) = b_inf.emit_const(itb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, inc) = b_inf.emit_prim(itb, PrimOp::Add, &[itps[0], ione], int_f.clone(), sp)?;
    b_inf.set_region_results(itb, &[itrue, inc, itps[1]])?;
    let (_, itout) = b_inf.emit_theta(ibody, itb, &ips, &[int_f.clone(), int_f.clone()], sp)?;
    b_inf.set_region_results(ibody, &[itout[0]])?;
    let mod_inf = b_inf.finish();
    for proof in [
        TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
        TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::NumericVariant {
                initialized: true,
                not_shadowed: true,
                floor_bound: Int::zero(),
                witness: Box::new(guarded_dec_witness(0, 1, 1)),
            }],
        },
        TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::FiniteFix {
                height: FixHeightWitness::InvariantJoin {
                    invariant_operands: 1,
                },
            }],
        },
        TerminationProofWitness::FiniteCombinator {
            sites: vec![CombinatorSiteWitness {
                is_finite_receiver: true,
                body_is_total: true,
            }],
        },
    ] {
        assert_zir_mismatch(
            &scc_cert(21, vec![member("inf_theta", 2)], Vec::new(), proof, false),
            &mod_inf,
            &interner,
        );
    }

    // 3. Positive grounded FiniteFor + FiniteCombinator (`i' = i + 1`, `cont = i' < len`).
    let mut b_for = ModuleBuilder::new();
    let (_, fbody, fps) = b_for.begin_function(interner.intern("good_for"), &int2, true, sp)?;
    let (ftb, ftps) = b_for.create_region(RegionKind::ThetaBody, &int2)?;
    let (_, fone) = b_for.emit_const(ftb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, fnext) = b_for.emit_prim(ftb, PrimOp::Add, &[ftps[0], fone], int_f.clone(), sp)?;
    let (_, fcont) = b_for.emit_prim(ftb, PrimOp::Lt, &[fnext, ftps[1]], bool_f.clone(), sp)?;
    b_for.set_region_results(ftb, &[fcont, fnext, ftps[1]])?;
    let (_, ftout) = b_for.emit_theta(fbody, ftb, &fps, &[int_f.clone(), int_f.clone()], sp)?;
    b_for.set_region_results(fbody, &[ftout[0]])?;
    let mod_for = b_for.finish();
    for proof in [
        TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
        TerminationProofWitness::FiniteCombinator {
            sites: vec![CombinatorSiteWitness {
                is_finite_receiver: true,
                body_is_total: true,
            }],
        },
    ] {
        assert!(
            verify_termination_cert_against_zir(
                &scc_cert(22, vec![member("good_for", 2)], Vec::new(), proof, false),
                &mod_for,
                &interner
            )
            .is_ok()
        );
    }

    // 3b. Non-invariant upper bound `i + 1 < 2 * i` MUST NOT pass FiniteFor!
    let mut b_dyn = ModuleBuilder::new();
    let (_, dbody, dps) = b_dyn.begin_function(
        interner.intern("dyn_bound"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (dtb, dtps) =
        b_dyn.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, d1) = b_dyn.emit_const(dtb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, d2) = b_dyn.emit_const(dtb, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, dnext) = b_dyn.emit_prim(dtb, PrimOp::Add, &[dtps[0], d1], int_f.clone(), sp)?;
    let (_, dbl) = b_dyn.emit_prim(dtb, PrimOp::Mul, &[dtps[0], d2], int_f.clone(), sp)?;
    let (_, dcont) = b_dyn.emit_prim(dtb, PrimOp::Lt, &[dnext, dbl], bool_f.clone(), sp)?;
    b_dyn.set_region_results(dtb, &[dcont, dnext])?;
    let (_, dtout) = b_dyn.emit_theta(dbody, dtb, &dps, std::slice::from_ref(&int_f), sp)?;
    b_dyn.set_region_results(dbody, &dtout)?;
    assert_zir_mismatch(
        &scc_cert(
            23,
            vec![member("dyn_bound", 1)],
            Vec::new(),
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                }],
            },
            false,
        ),
        &b_dyn.finish(),
        &interner,
    );

    // 4. Positive grounded NumericVariant (`while k > 0; k' = k - 1`) vs mutated `k' = k + 1`.
    let build_num_loop = |int: &mut Interner, delta: i64| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (_, body, ps) = b.begin_function(
            int.intern("num_loop"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
        let (_, z) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, gt) = b.emit_prim(tb, PrimOp::Gt, &[tps[0], z], bool_f.clone(), sp)?;
        let (_, brk) = b.emit_prim(tb, PrimOp::Not, &[gt], bool_f.clone(), sp)?;
        let (br_c, cp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, dv) = b.emit_const(br_c, ConstVal::Int(Int::from(delta)), int_f.clone(), sp)?;
        let (_, nk) = b.emit_prim(br_c, PrimOp::Sub, &[cp[0], dv], int_f.clone(), sp)?;
        let (_, ct) = b.emit_const(br_c, ConstVal::Bool(true), bool_f.clone(), sp)?;
        b.set_region_results(br_c, &[ct, nk])?;
        let (br_s, spp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, cf) = b.emit_const(br_s, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(br_s, &[cf, spp[0]])?;
        let (_, gout) = b.emit_gamma(
            tb,
            brk,
            &[tps[0]],
            &[br_c, br_s],
            &[bool_f.clone(), int_f.clone()],
            sp,
        )?;
        b.set_region_results(tb, &gout)?;
        let (_, tout) = b.emit_theta(body, tb, &[ps[0]], std::slice::from_ref(&int_f), sp)?;
        b.set_region_results(body, &tout)?;
        Ok(b.finish())
    };
    let num_cert = scc_cert(
        24,
        vec![member("num_loop", 1)],
        Vec::new(),
        TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::NumericVariant {
                initialized: true,
                not_shadowed: true,
                floor_bound: Int::zero(),
                witness: Box::new(guarded_dec_witness(0, 1, 1)),
            }],
        },
        false,
    );
    assert!(
        verify_termination_cert_against_zir(
            &num_cert,
            &build_num_loop(&mut interner, 1)?,
            &interner
        )
        .is_ok()
    );
    assert_zir_mismatch(&num_cert, &build_num_loop(&mut interner, -1)?, &interner);

    // 5. Positive grounded FiniteFix (`s' = SetUnion(s, extra); until s' == s`).
    let any2 = [ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())];
    let mut b_fix = ModuleBuilder::new();
    let (_, xbody, xps) = b_fix.begin_function(interner.intern("good_fix"), &any2, true, sp)?;
    let (xtb, xtps) = b_fix.create_region(RegionKind::ThetaBody, &any2)?;
    let (_, su) = b_fix.emit_prim(
        xtb,
        PrimOp::SetUnion,
        &[xtps[0], xtps[1]],
        any_f.clone(),
        sp,
    )?;
    let (_, eq_s) = b_fix.emit_prim(xtb, PrimOp::Eq, &[su, xtps[0]], bool_f.clone(), sp)?;
    let (_, neq_s) = b_fix.emit_prim(xtb, PrimOp::Not, &[eq_s], bool_f, sp)?;
    b_fix.set_region_results(xtb, &[neq_s, su, xtps[1]])?;
    let (_, xtout) = b_fix.emit_theta(xbody, xtb, &xps, &[any_f.clone(), any_f], sp)?;
    b_fix.set_region_results(xbody, &[xtout[0]])?;
    let mut fix_m = member("good_fix", 2);
    fix_m.has_heap_alloc = true;
    assert!(
        verify_termination_cert_against_zir(
            &scc_cert(
                25,
                vec![fix_m],
                Vec::new(),
                TerminationProofWitness::BoundedLoop {
                    loops: vec![LoopWitnessKind::FiniteFix {
                        height: FixHeightWitness::InvariantJoin {
                            invariant_operands: 1,
                        },
                    }],
                },
                false,
            ),
            &b_fix.finish(),
            &interner
        )
        .is_ok()
    );
    Ok(())
}

#[test]
fn preallocated_allocation_classification_box_rat_bigint_and_i64_bounded_arith() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let mut interner = Interner::new();

    // 1. BoxAllocZeroed, ConstVal::Rat, and non-i64 ConstVal::Int all rejected under @preallocated.
    let assert_prealloc_rej = |id, name, m: &ZirModule, arity, int: &Interner| {
        assert_zir_mismatch(
            &scc_cert(
                id,
                vec![member(name, arity)],
                Vec::new(),
                TerminationProofWitness::Acyclic,
                true,
            ),
            m,
            int,
        );
    };
    let mut b_box = ModuleBuilder::new();
    let (_, body, ps) = b_box.begin_function(
        interner.intern("trmc_alloc"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, desc) = b_box.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, cell) = b_box.emit_prim(body, PrimOp::BoxAllocZeroed, &[desc, ps[0]], any_f, sp)?;
    b_box.set_region_results(body, &[cell])?;
    assert_prealloc_rej(30, "trmc_alloc", &b_box.finish(), 1, &interner);

    let mut b_rat = ModuleBuilder::new();
    let (_, rbody, _) = b_rat.begin_function(interner.intern("rat_const"), &[], true, sp)?;
    let (_, rv) = b_rat.emit_const(
        rbody,
        ConstVal::Rat(Rat::from_f64(0.75)?),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    b_rat.set_region_results(rbody, &[rv])?;
    assert_prealloc_rej(31, "rat_const", &b_rat.finish(), 0, &interner);

    let mut b_big = ModuleBuilder::new();
    let (_, ibody, _) = b_big.begin_function(interner.intern("big_int"), &[], true, sp)?;
    let huge = Int::from(1_000_000_000_000i64).mul(&Int::from(1_000_000_000_000i64));
    let (_, bv) = b_big.emit_const(ibody, ConstVal::Int(huge), int_f.clone(), sp)?;
    b_big.set_region_results(ibody, &[bv])?;
    assert_prealloc_rej(32, "big_int", &b_big.finish(), 0, &interner);

    // 2. Unconstrained `int * int` (even with forged output EdgeFact) rejected vs bounded/f64 accepted.
    let build_sq = |int: &mut Interner,
                    name: &str,
                    in_f: EdgeFact,
                    out_f: EdgeFact|
     -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (_, bd, ps) = b.begin_function(int.intern(name), &[ParamSpec::new(in_f)], true, sp)?;
        let (_, prod) = b.emit_prim(bd, PrimOp::Mul, &[ps[0], ps[0]], out_f, sp)?;
        b.set_region_results(bd, &[prod])?;
        Ok(b.finish())
    };
    for (name, in_f, out_f, expect_ok) in [
        ("sq_bad", int_f.clone(), int_f.clone(), false),
        ("sq_forged", int_f.clone(), closed_fact(0, 10_000), false),
        ("sq_ok", closed_fact(0, 100), int_f.clone(), true),
        ("sq_f64", f64_f.clone(), f64_f, true),
    ] {
        let m = build_sq(&mut interner, name, in_f, out_f)?;
        let cert = scc_cert(
            33,
            vec![member(name, 1)],
            Vec::new(),
            TerminationProofWitness::Acyclic,
            true,
        );
        if expect_ok {
            assert!(
                verify_termination_cert_against_zir(&cert, &m, &interner)?.verified_preallocated
            );
        } else {
            assert_zir_mismatch(&cert, &m, &interner);
        }
    }

    // 3. Bounded Neg/Abs/Div/Mod/Pow with singleton congruence & finite-set pass; Div by 0 fails.
    let cong_f = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            congruence: Some(Congruence {
                rem: Int::from(3),
                modulus: Int::zero(),
            }),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let fin_f = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            finite_set: Some(vec![Int::from(-4), Int::from(2), Int::from(5)]),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let mut b_ops = ModuleBuilder::new();
    let (_, obody, ops) = b_ops.begin_function(
        interner.intern("bounded_ops"),
        &[ParamSpec::new(cong_f), ParamSpec::new(fin_f)],
        true,
        sp,
    )?;
    let (_, n1) = b_ops.emit_prim(obody, PrimOp::Neg, &[ops[1]], int_f.clone(), sp)?;
    let (_, a1) = b_ops.emit_prim(obody, PrimOp::Abs, &[n1], int_f.clone(), sp)?;
    let (_, d1) = b_ops.emit_prim(obody, PrimOp::Div, &[a1, ops[0]], int_f.clone(), sp)?;
    let (_, m1) = b_ops.emit_prim(obody, PrimOp::Mod, &[d1, ops[0]], int_f.clone(), sp)?;
    let (_, neg_c) = b_ops.emit_const(obody, ConstVal::Int(Int::from(-3)), int_f.clone(), sp)?;
    let (_, a_neg) = b_ops.emit_prim(obody, PrimOp::Abs, &[neg_c], int_f.clone(), sp)?;
    let (_, d_neg) = b_ops.emit_prim(obody, PrimOp::Div, &[a_neg, neg_c], int_f.clone(), sp)?;
    let (_, m_neg) = b_ops.emit_prim(obody, PrimOp::Mod, &[d_neg, neg_c], int_f.clone(), sp)?;
    let (_, p1) = b_ops.emit_prim(obody, PrimOp::Pow, &[m1, ops[0]], int_f.clone(), sp)?;
    let (_, sum_p) = b_ops.emit_prim(obody, PrimOp::Add, &[p1, m_neg], int_f.clone(), sp)?;
    b_ops.set_region_results(obody, &[sum_p])?;
    let ops_cert = scc_cert(
        35,
        vec![member("bounded_ops", 2)],
        Vec::new(),
        TerminationProofWitness::Acyclic,
        true,
    );
    assert!(verify_termination_cert_against_zir(&ops_cert, &b_ops.finish(), &interner).is_ok());

    for bad_op in [PrimOp::Div, PrimOp::Mod] {
        let mut bd = ModuleBuilder::new();
        let ps = [
            ParamSpec::new(closed_fact(0, 10)),
            ParamSpec::new(closed_fact(-1, 1)),
        ];
        let (_, db, dp) = bd.begin_function(interner.intern("div0"), &ps, true, sp)?;
        let (_, dz) = bd.emit_prim(db, bad_op, &[dp[0], dp[1]], int_f.clone(), sp)?;
        bd.set_region_results(db, &[dz])?;
        assert_prealloc_rej(36, "div0", &bd.finish(), 2, &interner);
    }
    Ok(())
}
