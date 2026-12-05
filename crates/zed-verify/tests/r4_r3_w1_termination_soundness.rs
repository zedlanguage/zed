//! `#1077` Tiny-TCB Soundness Regressions for `R4-R3-U2a` & `R4-R3-U2b`:
//! - `R4-R3-U2a`: Multi-path `PrimOp::MapSet` overwrite oscillation (`{0->1} <-> {0->2}`)
//!   across `Gamma` branches on BOTH `Param(0)` and `ArraySlot(0, 0)` MUST be rejected by
//!   `verify_termination_cert_against_zir`, while single-path `MapSet` and multi-path
//!   `SetInsert` join-semilattice loops remain `Grade::Proved`;
//! - `R4-R3-U2b`: Proof-used parameter bounds (`EdgeFact` floors/ceilings) are recorded on
//!   `VerifiedCalleeContext` and enforced at every external call site (`caller() = g(-1)`,
//!   unbounded `caller(m: int) = g(m)`, and 2-hop transitive `main() = wrap(-1)` rejected;
//!   `g(5)`, guarded `if m >= 0`, and explicit-guard `h(-1)` accepted).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ExternalCalleeObligation, FarkasCert, FarkasStep, FixHeightWitness, Grade, LexLevelSpec,
    LinearIneq, LinearObligationWitness, LinearProblem, LoopWitnessKind, NumericEdgeWitness,
    SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, TerminationVerifyError,
    VarDomain, VerifiedCalleeContext, ZirTerminationContext, verify_termination_cert_against_zir,
    verify_termination_certs_against_zir,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType,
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

fn fix_cert(name: &str, arity: u32) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id: 999,
        members: vec![member(name, arity)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::FiniteFix {
                height: FixHeightWitness::InvariantJoin {
                    invariant_operands: 1,
                },
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })
}

fn build_oscillating_mapset_param(
    int: &mut Interner,
    use_set_insert_control: bool,
    branch1_invariant_control: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::unknown();
    let ps = [
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(bool_f.clone()),
    ];
    let mut b = ModuleBuilder::new();
    let (_, bd, p) = b.begin_function(int.intern("osc_param"), &ps, true, sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let out_f = [bool_f.clone(), any_f.clone(), bool_f.clone()];

    let (b0, p0) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(b0, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, m0) = if use_set_insert_control {
        b.emit_prim(b0, PrimOp::SetInsert, &[p0[0], c1], any_f.clone(), sp)?
    } else {
        b.emit_prim(b0, PrimOp::MapSet, &[p0[0], c0, c1], any_f.clone(), sp)?
    };
    let (_, nb0) = b.emit_prim(b0, PrimOp::Not, &[p0[1]], bool_f.clone(), sp)?;
    let (_, ne0) = b.emit_prim(b0, PrimOp::Ne, &[m0, p0[0]], bool_f.clone(), sp)?;
    b.set_region_results(b0, &[ne0, m0, nb0])?;

    let (b1, p1) = b.create_region(RegionKind::GammaBranch, &ps)?;
    if branch1_invariant_control {
        let (_, cf) = b.emit_const(b1, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(b1, &[cf, p1[0], p1[1]])?;
    } else {
        let (_, c0b) = b.emit_const(b1, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, c2) = b.emit_const(b1, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
        let (_, m1) = if use_set_insert_control {
            b.emit_prim(b1, PrimOp::SetInsert, &[p1[0], c2], any_f.clone(), sp)?
        } else {
            b.emit_prim(b1, PrimOp::MapSet, &[p1[0], c0b, c2], any_f.clone(), sp)?
        };
        let (_, nb1) = b.emit_prim(b1, PrimOp::Not, &[p1[1]], bool_f.clone(), sp)?;
        let (_, ne1) = b.emit_prim(b1, PrimOp::Ne, &[m1, p1[0]], bool_f.clone(), sp)?;
        b.set_region_results(b1, &[ne1, m1, nb1])?;
    }

    let (_, go) = b.emit_gamma(tb, tp[1], &tp, &[b0, b1], &out_f, sp)?;
    b.set_region_results(tb, &go)?;
    let (_, to) = b.emit_theta(bd, tb, &p, &[any_f, bool_f], sp)?;
    b.set_region_results(bd, &[to[0]])?;
    Ok(b.finish())
}

fn build_oscillating_mapset_array_slot(int: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::unknown();
    let ps = [
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(bool_f.clone()),
    ];
    let mut b = ModuleBuilder::new();
    let (_, bd, p) = b.begin_function(int.intern("osc_arr"), &ps, true, sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let out_f = [bool_f.clone(), any_f.clone(), bool_f.clone()];

    let mut mk_br = |val_i: i64| -> Result<zed_zir::RegionId, Box<dyn Error>> {
        let (br, bp) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, c0) = b.emit_const(br, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, cv) = b.emit_const(br, ConstVal::Int(Int::from(val_i)), int_f.clone(), sp)?;
        let (_, old_m) = b.emit_prim(br, PrimOp::ArrayGet, &[bp[0], c0], any_f.clone(), sp)?;
        let (_, new_m) = b.emit_prim(br, PrimOp::MapSet, &[old_m, c0, cv], any_f.clone(), sp)?;
        let (_, new_a) =
            b.emit_prim(br, PrimOp::ArraySet, &[bp[0], c0, new_m], any_f.clone(), sp)?;
        let (_, nb) = b.emit_prim(br, PrimOp::Not, &[bp[1]], bool_f.clone(), sp)?;
        let (_, ne) = b.emit_prim(br, PrimOp::Ne, &[new_m, old_m], bool_f.clone(), sp)?;
        b.set_region_results(br, &[ne, new_a, nb])?;
        Ok(br)
    };
    let b0 = mk_br(1)?;
    let b1 = mk_br(2)?;
    let (_, go) = b.emit_gamma(tb, tp[1], &tp, &[b0, b1], &out_f, sp)?;
    b.set_region_results(tb, &go)?;
    let (_, to) = b.emit_theta(bd, tb, &p, &[any_f, bool_f], sp)?;
    b.set_region_results(bd, &[to[0]])?;
    Ok(b.finish())
}

#[test]
fn r4_r3_u2a_oscillating_mapset_rejected_and_controls_accepted() -> TestRes {
    let mut int = Interner::new();
    // 1. Oscillating 2-branch `MapSet` on `Param(0)` -> MUST be rejected!
    let m_param = build_oscillating_mapset_param(&mut int, false, false)?;
    assert!(matches!(
        verify_termination_cert_against_zir(&fix_cert("osc_param", 2), &m_param, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 2. Oscillating 2-branch `MapSet` on `ArraySlot(0, 0)` -> MUST be rejected!
    let m_arr = build_oscillating_mapset_array_slot(&mut int)?;
    assert!(matches!(
        verify_termination_cert_against_zir(&fix_cert("osc_arr", 2), &m_arr, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 3. Control: 2-branch true join-semilattice `SetInsert` -> MUST stay `Grade::Proved`!
    let m_set = build_oscillating_mapset_param(&mut int, true, false)?;
    let rep_set = verify_termination_cert_against_zir(&fix_cert("osc_param", 2), &m_set, &int)?;
    assert_eq!(rep_set.grade, Grade::Proved);
    assert!(rep_set.verified_always_ends);

    // 4. Control: 2-branch `Gamma` where only 1 continuation path mutates via `MapSet` -> `Proved`!
    let m_one = build_oscillating_mapset_param(&mut int, false, true)?;
    let rep_one = verify_termination_cert_against_zir(&fix_cert("osc_param", 2), &m_one, &int)?;
    assert_eq!(rep_one.grade, Grade::Proved);
    assert!(rep_one.verified_always_ends);
    Ok(())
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

fn num_self_cert(scc_id: u32, name: &str) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id,
        members: vec![member(name, 1)],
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
                    floor: farkas_single(
                        vec![VarDomain::Int],
                        vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                        LinearIneq::from_pairs(&[(0, -1)], 0),
                    ),
                    decrease: farkas_single(
                        vec![VarDomain::Int, VarDomain::Int],
                        vec![
                            LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                            LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
                        ],
                        LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                    ),
                },
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })
}

fn acyclic_caller_cert(scc_id: u32, name: &str, arity: u32, callee: &str) -> TerminationCert {
    let mut cm = member(name, arity);
    cm.external_callees = vec![ExternalCalleeObligation {
        name: callee.to_owned(),
        is_proved_total: true,
        static_bytes: None,
    }];
    TerminationCert::new(TerminationSccCert {
        scc_id,
        members: vec![cm],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    })
}

fn emit_countdown_fn(
    b: &mut ModuleBuilder,
    int: &mut Interner,
    name: &str,
    use_explicit_le_guard: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, body, ps) =
        b.begin_function(int.intern(name), &[ParamSpec::new(nat_fact())], true, sp)?;
    let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let cmp_op = if use_explicit_le_guard {
        PrimOp::Le
    } else {
        PrimOp::Eq
    };
    let (_, done) = b.emit_prim(body, cmp_op, &[ps[0], z0], bool_f, sp)?;
    let (br_then, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, z_ret) = b.emit_const(br_then, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br_then, &[z_ret])?;
    let (br_else, ep) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_fact())])?;
    let (_, one) = b.emit_const(br_else, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, next) = b.emit_prim(br_else, PrimOp::Sub, &[ep[0], one], int_f.clone(), sp)?;
    let (_, rec) = b.emit_apply(
        br_else,
        ApplyTarget::Direct(fid),
        &[next],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_else, &rec)?;
    let (_, go) = b.emit_gamma(
        body,
        done,
        &[ps[0]],
        &[br_else, br_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(body, &go)?;
    Ok(fid)
}

#[test]
fn r4_r3_u2b_external_caller_parameter_bounds_enforced_and_transitive() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. `caller() = g(-1)` violates `g(n: int[0..])` floor -> REJECTED!
    let mut int = Interner::new();
    let mut b1 = ModuleBuilder::new();
    let g1 = emit_countdown_fn(&mut b1, &mut int, "g", false)?;
    let (c1, c1_body, _) = b1.begin_function(int.intern("caller"), &[], true, sp)?;
    let (_, neg1) = b1.emit_const(c1_body, ConstVal::Int(Int::from(-1)), int_f.clone(), sp)?;
    let (_, r1) = b1.emit_apply(
        c1_body,
        ApplyTarget::Direct(g1),
        &[neg1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b1.set_region_results(c1_body, &r1)?;
    let m1 = b1.finish();
    let g_cert = num_self_cert(1, "g");
    let c_cert = acyclic_caller_cert(2, "caller", 0, "g");
    assert!(matches!(
        verify_termination_certs_against_zir(&[g_cert.clone(), c_cert.clone()], &m1, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    // Also verify `ZirTerminationContext::verify_cert_for_funcs_and_record` (`zed-stage` path).
    let ctx1 = ZirTerminationContext::new(&m1, &int)?;
    let mut callees1 = VerifiedCalleeContext::new();
    let user_fids1: FastHashSet<FuncId> = [g1, c1].into_iter().collect();
    ctx1.verify_cert_for_funcs_and_record(&g_cert, &[g1], &mut callees1, &user_fids1)?;
    assert!(matches!(
        ctx1.verify_cert_for_funcs_and_record(&c_cert, &[c1], &mut callees1, &user_fids1),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 2. Unbounded `caller(m: int) = g(m)` -> REJECTED!
    let mut b2 = ModuleBuilder::new();
    let g2 = emit_countdown_fn(&mut b2, &mut int, "g", false)?;
    let (_, c2_body, c2_ps) = b2.begin_function(
        int.intern("caller"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, r2) = b2.emit_apply(
        c2_body,
        ApplyTarget::Direct(g2),
        &[c2_ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b2.set_region_results(c2_body, &r2)?;
    let m2 = b2.finish();
    assert!(matches!(
        verify_termination_certs_against_zir(
            &[
                num_self_cert(1, "g"),
                acyclic_caller_cert(2, "caller", 1, "g")
            ],
            &m2,
            &int,
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 3. 2-hop transitive propagation: `wrap(m: int[0..]) = g(m)` + `main() = wrap(-1)` -> REJECTED!
    let mut b3 = ModuleBuilder::new();
    let g3 = emit_countdown_fn(&mut b3, &mut int, "g", false)?;
    let (w3, w3_body, w3_ps) =
        b3.begin_function(int.intern("wrap"), &[ParamSpec::new(nat_fact())], true, sp)?;
    let (_, rw3) = b3.emit_apply(
        w3_body,
        ApplyTarget::Direct(g3),
        &[w3_ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b3.set_region_results(w3_body, &rw3)?;
    let (_, m3_body, _) = b3.begin_function(int.intern("main"), &[], true, sp)?;
    let (_, neg3) = b3.emit_const(m3_body, ConstVal::Int(Int::from(-1)), int_f.clone(), sp)?;
    let (_, rm3) = b3.emit_apply(
        m3_body,
        ApplyTarget::Direct(w3),
        &[neg3],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b3.set_region_results(m3_body, &rm3)?;
    let m3 = b3.finish();
    assert!(matches!(
        verify_termination_certs_against_zir(
            &[
                num_self_cert(1, "g"),
                acyclic_caller_cert(2, "wrap", 1, "g"),
                acyclic_caller_cert(3, "main", 0, "wrap"),
            ],
            &m3,
            &int,
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 4. Positive controls: `caller() = g(5)`, guarded `if m >= 0 { g(m) } else { 0 }`, and
    //    explicit-guard `h(n: int[0..]) = if n <= 0 { 0 } else { h(n - 1) }; caller() = h(-1)`!
    let mut b4 = ModuleBuilder::new();
    let g4 = emit_countdown_fn(&mut b4, &mut int, "g", false)?;
    let h4 = emit_countdown_fn(&mut b4, &mut int, "h", true)?;
    let (_, c4_body, _) = b4.begin_function(int.intern("ok_const"), &[], true, sp)?;
    let (_, c5) = b4.emit_const(c4_body, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, r4) = b4.emit_apply(
        c4_body,
        ApplyTarget::Direct(g4),
        &[c5],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b4.set_region_results(c4_body, &r4)?;

    let (_, cg_body, cg_ps) = b4.begin_function(
        int.intern("ok_guarded"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, z0) = b4.emit_const(cg_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, ge0) = b4.emit_prim(cg_body, PrimOp::Ge, &[cg_ps[0], z0], bool_f, sp)?;
    let (br_f, _) = b4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, zf) = b4.emit_const(br_f, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b4.set_region_results(br_f, &[zf])?;
    let (br_t, tp) = b4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, rt) = b4.emit_apply(
        br_t,
        ApplyTarget::Direct(g4),
        &[tp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b4.set_region_results(br_t, &rt)?;
    let (_, ggo) = b4.emit_gamma(
        cg_body,
        ge0,
        &[cg_ps[0]],
        &[br_f, br_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b4.set_region_results(cg_body, &ggo)?;

    let (_, ch_body, _) = b4.begin_function(int.intern("ok_explicit"), &[], true, sp)?;
    let (_, neg4) = b4.emit_const(ch_body, ConstVal::Int(Int::from(-1)), int_f.clone(), sp)?;
    let (_, rh) = b4.emit_apply(ch_body, ApplyTarget::Direct(h4), &[neg4], &[int_f], sp)?;
    b4.set_region_results(ch_body, &rh)?;

    let m4 = b4.finish();
    let reps = verify_termination_certs_against_zir(
        &[
            num_self_cert(1, "g"),
            num_self_cert(2, "h"),
            acyclic_caller_cert(3, "ok_const", 0, "g"),
            acyclic_caller_cert(4, "ok_guarded", 1, "g"),
            acyclic_caller_cert(5, "ok_explicit", 0, "h"),
        ],
        &m4,
        &int,
    )?;
    assert!(
        reps.iter()
            .all(|r| r.verified_always_ends && r.grade == Grade::Proved)
    );
    Ok(())
}

#[test]
fn r4_r3_w1_bounds_ext_and_theta_edge_coverage() -> TestRes {
    let sp = Span::synthetic();
    let mut int = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let bounded_0_10 = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::zero(),
            Int::from(10),
        ))),
        ..EdgeFact::default()
    };

    // 1. Upper-bounded callee parameter (`[0..=10]`) used in `@preallocated` i64 arithmetic:
    //    caller passing `20` (violates ceiling `10`) or non-affine `x * x` MUST be rejected,
    //    while caller passing `5` MUST succeed!
    let mk_prealloc_upper = |int: &mut Interner, mode: u8| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (gf, gbody, gps) = b.begin_function(
            int.intern("pre_g"),
            &[ParamSpec::new(bounded_0_10.clone())],
            true,
            sp,
        )?;
        let (_, c1) = b.emit_const(gbody, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, sum) = b.emit_prim(gbody, PrimOp::Add, &[gps[0], c1], int_f.clone(), sp)?;
        b.set_region_results(gbody, &[sum])?;

        let (_, cbody, cps) = b.begin_function(
            int.intern("call_pre"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        let arg = match mode {
            0 => {
                b.emit_const(cbody, ConstVal::Int(Int::from(20)), int_f.clone(), sp)?
                    .1
            }
            1 => {
                b.emit_prim(cbody, PrimOp::Mul, &[cps[0], cps[0]], int_f.clone(), sp)?
                    .1
            }
            _ => {
                b.emit_const(cbody, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?
                    .1
            }
        };
        let (_, r) = b.emit_apply(
            cbody,
            ApplyTarget::Direct(gf),
            &[arg],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(cbody, &r)?;
        Ok(b.finish())
    };
    let g_pre_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![member("pre_g", 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(64),
    });
    let mut cm = member("call_pre", 1);
    cm.external_callees.push(ExternalCalleeObligation {
        name: "pre_g".to_owned(),
        is_proved_total: true,
        static_bytes: Some(64),
    });
    let c_pre_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![cm],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(128),
    });
    for bad_mode in [0u8, 1u8] {
        let m = mk_prealloc_upper(&mut int, bad_mode)?;
        assert!(matches!(
            verify_termination_certs_against_zir(
                &[g_pre_cert.clone(), c_pre_cert.clone()],
                &m,
                &int
            ),
            Err(TerminationVerifyError::ZirBindingMismatch { .. })
        ));
    }
    let m_ok = mk_prealloc_upper(&mut int, 2)?;
    assert_eq!(
        verify_termination_certs_against_zir(&[g_pre_cert, c_pre_cert], &m_ok, &int)?.len(),
        2
    );

    // 2. Duplicate external callee name rejected AND unproved external callee absent from context allowed.
    let mut bd = ModuleBuilder::new();
    let (df1, db1, _) = bd.begin_function(int.intern("dup_ext"), &[], true, sp)?;
    let (_, z1) = bd.emit_const(db1, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    bd.set_region_results(db1, &[z1])?;
    let (_, db2, _) = bd.begin_function(int.intern("dup_ext"), &[], true, sp)?;
    let (_, z2) = bd.emit_const(db2, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    bd.set_region_results(db2, &[z2])?;
    let (_, cb, _) = bd.begin_function(int.intern("call_dup"), &[], true, sp)?;
    let (_, cr) = bd.emit_apply(
        cb,
        ApplyTarget::Direct(df1),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bd.set_region_results(cb, &cr)?;
    let md = bd.finish();
    let dup_cert = acyclic_caller_cert(1, "call_dup", 0, "dup_ext");
    assert!(matches!(
        verify_termination_certs_against_zir(&[dup_cert], &md, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 3. MonotoneJoin (`SetUnion`, `BitOr`, `Or`) inside Theta for full `termination_zir_theta.rs` coverage.
    for op in [PrimOp::SetUnion, PrimOp::BitOr, PrimOp::Or] {
        let mut bt = ModuleBuilder::new();
        let (_, fbody, fps) = bt.begin_function(
            int.intern("mono_join_op"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        let (tb, tp) = bt.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let (_, joined) = bt.emit_prim(tb, op, &[tp[0], tp[1]], int_f.clone(), sp)?;
        let (_, ne) = bt.emit_prim(tb, PrimOp::Ne, &[joined, tp[0]], bool_f.clone(), sp)?;
        bt.set_region_results(tb, &[ne, joined, tp[1]])?;
        let (_, to) = bt.emit_theta(
            fbody,
            tb,
            &[fps[0], fps[1]],
            &[int_f.clone(), int_f.clone()],
            sp,
        )?;
        bt.set_region_results(fbody, &[to[0]])?;
        let mt = bt.finish();
        let cert = fix_cert("mono_join_op", 2);
        assert_eq!(
            verify_termination_certs_against_zir(&[cert], &mt, &int)?.len(),
            1
        );
    }
    Ok(())
}

fn explicit_k_edge(caller: u32, callee: u32) -> TermCallEdge {
    TermCallEdge {
        caller,
        callee,
        is_tail_call: false,
        edges: vec![TermSizeEdge {
            src_param: 1,
            dst_param: 1,
            rel: TermSizeRel::Strict,
            origin: TermEdgeOrigin::NumericDiff,
        }],
        numeric_witnesses: vec![SlotNumericWitness {
            src_param: 1,
            dst_param: 1,
            witness: NumericEdgeWitness::LinearDecrease {
                lower_bound: Int::zero(),
                floor: farkas_single(
                    vec![VarDomain::Int],
                    vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                    LinearIneq::from_pairs(&[(0, -1)], 0),
                ),
                decrease: farkas_single(
                    vec![VarDomain::Int, VarDomain::Int],
                    vec![
                        LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                        LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
                    ],
                    LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                ),
            },
        }],
    }
}

#[test]
fn r4_r3_u2b_mutual_scc_coupled_gfp_and_cand_ret_lo_reject_negative_callers() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut int = Interner::new();
    let g_cert = num_self_cert(1, "g");

    // 2a. Mutual SCC `{f(x: int[0..], k: int), h(y: int[0..], k: int)}` where `f` calls `g(x)`
    //     unconditionally (`used_ext_bounds[0]=true`) and `h` forwards `y` to `f(y, k - 1)`
    //     under explicit `k > 0` (`used_ext_bounds[1]=false`, `used_edge_bounds=false`):
    //     `main() = h(-1, 1)` MUST be rejected; `main() = h(0, 1)` MUST pass.
    let build_mutual = |int: &mut Interner, arg_y: i64| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let gf = emit_countdown_fn(&mut b, int, "g", false)?;
        let ps = [ParamSpec::new(nat_fact()), ParamSpec::new(int_f.clone())];
        let (ff, fb, fp) = b.begin_function(int.intern("f"), &ps, true, sp)?;
        let (hf, hb, hp) = b.begin_function(int.intern("h"), &ps, true, sp)?;
        // f(x, k): `_ = g(x); if k <= 0 { 0 } else { h(x, k - 1) }`
        let _ = b.emit_apply(
            fb,
            ApplyTarget::Direct(gf),
            &[fp[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, zf) = b.emit_const(fb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, df) = b.emit_prim(fb, PrimOp::Le, &[fp[1], zf], bool_f.clone(), sp)?;
        let (ft, _) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, fzr) = b.emit_const(ft, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.set_region_results(ft, &[fzr])?;
        let (fe, fep) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, f1) = b.emit_const(fe, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, fk1) = b.emit_prim(fe, PrimOp::Sub, &[fep[1], f1], int_f.clone(), sp)?;
        let (_, fcall) = b.emit_apply(
            fe,
            ApplyTarget::Direct(hf),
            &[fep[0], fk1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(fe, &fcall)?;
        let (_, fg) = b.emit_gamma(
            fb,
            df,
            &[fp[0], fp[1]],
            &[fe, ft],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(fb, &fg)?;
        // h(y, k): `if k <= 0 { 0 } else { f(y, k - 1) }`
        let (_, zh) = b.emit_const(hb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, dh) = b.emit_prim(hb, PrimOp::Le, &[hp[1], zh], bool_f.clone(), sp)?;
        let (ht, _) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, hzr) = b.emit_const(ht, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.set_region_results(ht, &[hzr])?;
        let (he, hep) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, h1) = b.emit_const(he, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, hk1) = b.emit_prim(he, PrimOp::Sub, &[hep[1], h1], int_f.clone(), sp)?;
        let (_, hcall) = b.emit_apply(
            he,
            ApplyTarget::Direct(ff),
            &[hep[0], hk1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(he, &hcall)?;
        let (_, hg) = b.emit_gamma(
            hb,
            dh,
            &[hp[0], hp[1]],
            &[he, ht],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(hb, &hg)?;
        // main() = h(arg_y, 1)
        let (_, mb, _) = b.begin_function(int.intern("main"), &[], true, sp)?;
        let (_, ay) = b.emit_const(mb, ConstVal::Int(Int::from(arg_y)), int_f.clone(), sp)?;
        let (_, a1) = b.emit_const(mb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, mr) = b.emit_apply(
            mb,
            ApplyTarget::Direct(hf),
            &[ay, a1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(mb, &mr)?;
        Ok(b.finish())
    };
    let mut fm = member("f", 2);
    fm.external_callees.push(ExternalCalleeObligation {
        name: "g".to_owned(),
        is_proved_total: true,
        static_bytes: None,
    });
    let fh_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![fm, member("h", 2)],
        call_edges: vec![explicit_k_edge(0, 1), explicit_k_edge(1, 0)],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(1), Some(1)],
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let main_h_cert = acyclic_caller_cert(3, "main", 0, "h");
    let m_bad_2a = build_mutual(&mut int, -1)?;
    assert!(matches!(
        verify_termination_certs_against_zir(
            &[g_cert.clone(), fh_cert.clone(), main_h_cert.clone()],
            &m_bad_2a,
            &int
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    let m_ok_2a = build_mutual(&mut int, 0)?;
    assert_eq!(
        verify_termination_certs_against_zir(
            &[g_cert.clone(), fh_cert, main_h_cert],
            &m_ok_2a,
            &int
        )?
        .len(),
        3
    );

    // 2b. `f(x: int[0..], k: int) -> int[0..]` where `g(r)` relies on `cand_ret_lo[f] = 0`
    //     (derived solely from `cand_lo[(f, 0)] = 0`): `main() = f(-1, 1)` MUST be rejected;
    //     `main() = f(0, 1)` MUST pass.
    let build_ret_lo = |int: &mut Interner, arg_x: i64| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let gf = emit_countdown_fn(&mut b, int, "g", false)?;
        let ps = [ParamSpec::new(nat_fact()), ParamSpec::new(int_f.clone())];
        let (ff, fb, fp) = b.begin_function(int.intern("f"), &ps, true, sp)?;
        let (_, zf) = b.emit_const(fb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, df) = b.emit_prim(fb, PrimOp::Le, &[fp[1], zf], bool_f.clone(), sp)?;
        let (ft, ftp) = b.create_region(RegionKind::GammaBranch, &ps)?;
        b.set_region_results(ft, &[ftp[0]])?;
        let (fe, fep) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, f1) = b.emit_const(fe, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, fk1) = b.emit_prim(fe, PrimOp::Sub, &[fep[1], f1], int_f.clone(), sp)?;
        let (_, r) = b.emit_apply(
            fe,
            ApplyTarget::Direct(ff),
            &[fep[0], fk1],
            std::slice::from_ref(&nat_fact()),
            sp,
        )?;
        let _ = b.emit_apply(
            fe,
            ApplyTarget::Direct(gf),
            &[r[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(fe, &[r[0]])?;
        let (_, fg) = b.emit_gamma(
            fb,
            df,
            &[fp[0], fp[1]],
            &[fe, ft],
            std::slice::from_ref(&nat_fact()),
            sp,
        )?;
        b.set_region_results(fb, &fg)?;
        let (_, mb, _) = b.begin_function(int.intern("main"), &[], true, sp)?;
        let (_, ax) = b.emit_const(mb, ConstVal::Int(Int::from(arg_x)), int_f.clone(), sp)?;
        let (_, a1) = b.emit_const(mb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, mr) = b.emit_apply(
            mb,
            ApplyTarget::Direct(ff),
            &[ax, a1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(mb, &mr)?;
        Ok(b.finish())
    };
    let mut fm2 = member("f", 2);
    fm2.external_callees.push(ExternalCalleeObligation {
        name: "g".to_owned(),
        is_proved_total: true,
        static_bytes: None,
    });
    let f_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![fm2],
        call_edges: vec![explicit_k_edge(0, 0)],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 1,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let main_f_cert = acyclic_caller_cert(3, "main", 0, "f");
    let m_bad_2b = build_ret_lo(&mut int, -1)?;
    assert!(matches!(
        verify_termination_certs_against_zir(
            &[g_cert.clone(), f_cert.clone(), main_f_cert.clone()],
            &m_bad_2b,
            &int
        ),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    let m_ok_2b = build_ret_lo(&mut int, 0)?;
    assert_eq!(
        verify_termination_certs_against_zir(&[g_cert, f_cert, main_f_cert], &m_ok_2b, &int)?.len(),
        3
    );
    Ok(())
}

#[test]
fn r4_r4_u4_uncertified_direct_and_lambda_callers_violating_bounds_rejected() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let build = |int: &mut Interner,
                 in_lambda: bool,
                 arg_val: i64|
     -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let g = emit_countdown_fn(&mut b, int, "g", false)?;
        let (c, cb, _) = b.begin_function(int.intern("caller"), &[], true, sp)?;
        if in_lambda {
            let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
            let (_, av) = b.emit_const(lb, ConstVal::Int(Int::from(arg_val)), int_f.clone(), sp)?;
            let (_, r) = b.emit_apply(
                lb,
                ApplyTarget::Direct(g),
                &[av],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            b.set_region_results(lb, &r)?;
            let (_, clo) = b.emit_lambda(cb, lb, 0, 1, &[], EdgeFact::unknown(), sp)?;
            let (_, r2) = b.emit_apply(
                cb,
                ApplyTarget::Indirect,
                &[clo],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            b.set_region_results(cb, &r2)?;
        } else {
            let (_, av) = b.emit_const(cb, ConstVal::Int(Int::from(arg_val)), int_f.clone(), sp)?;
            let (_, r) = b.emit_apply(
                cb,
                ApplyTarget::Direct(g),
                &[av],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            b.set_region_results(cb, &r)?;
        }
        Ok((b.finish(), g, c))
    };
    let g_cert = num_self_cert(1, "g");
    for in_lambda in [false, true] {
        let mut int = Interner::new();
        let (m_bad, g_bad, _) = build(&mut int, in_lambda, -1)?;
        assert!(matches!(
            verify_termination_certs_against_zir(std::slice::from_ref(&g_cert), &m_bad, &int),
            Err(TerminationVerifyError::ZirBindingMismatch { .. })
        ));
        let ctx_bad = ZirTerminationContext::new(&m_bad, &int)?;
        let mut callees_bad = VerifiedCalleeContext::new();
        let mut cert_fids = FastHashSet::default();
        cert_fids.insert(g_bad);
        ctx_bad.verify_cert_for_funcs_and_record(
            &g_cert,
            &[g_bad],
            &mut callees_bad,
            &cert_fids,
        )?;
        let violated = ctx_bad.find_uncertified_caller_bound_violations(&cert_fids, &callees_bad);
        assert!(
            violated.contains(&g_bad),
            "lambda={in_lambda}: expected g violated"
        );

        // Positive control: uncertified caller passing `g(5)` satisfies `n >= 0` -> PASSES!
        let (m_ok, g_ok, _) = build(&mut int, in_lambda, 5)?;
        assert_eq!(
            verify_termination_certs_against_zir(std::slice::from_ref(&g_cert), &m_ok, &int)?.len(),
            1
        );
        let ctx_ok = ZirTerminationContext::new(&m_ok, &int)?;
        let mut callees_ok = VerifiedCalleeContext::new();
        let mut ok_fids = FastHashSet::default();
        ok_fids.insert(g_ok);
        ctx_ok.verify_cert_for_funcs_and_record(&g_cert, &[g_ok], &mut callees_ok, &ok_fids)?;
        assert!(
            ctx_ok
                .find_uncertified_caller_bound_violations(&ok_fids, &callees_ok)
                .is_empty()
        );
    }
    Ok(())
}
