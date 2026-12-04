#![forbid(unsafe_code)]
//! Joint recursive-SCC + embedded-`Theta` / Euler-tour certification tests
//! (`RecursiveWithLoops`, `R5-03/ddg-trace-cert`).

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    AffineMeasure, CertError, FarkasCert, FarkasStep, FixHeightWitness, Grade, LexLevelSpec,
    LinearIneq, LinearObligationWitness, LinearProblem, LoopWitnessKind, MeasureCallWitness,
    SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, TerminationVerifyError,
    VarDomain, VerifiedCalleeContext, VerifiedCalleeInfo, ZirTerminationContext,
    decode_termination_cert, encode_termination_cert, verify_termination_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType,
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

fn nat_fact() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::at_least(
            Int::zero(),
        ))),
        ..EdgeFact::default()
    }
}

fn emit_finite_for_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    init: ValueId,
    limit: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[tp[0], tp[1]], bool_f, sp)?;
    b.set_region_results(tb, &[cont, next_i, tp[1]])?;
    let (_, outs) = b.emit_theta(region, tb, &[init, limit], &[int_f.clone(), int_f], sp)?;
    Ok(outs[0])
}

fn emit_countdown_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    init: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, zero) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, next_v) = b.emit_prim(tb, PrimOp::Sub, &[tp[0], one], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[tp[0], zero], bool_f, sp)?;
    b.set_region_results(tb, &[cont, next_v])?;
    let (_, outs) = b.emit_theta(region, tb, &[init], &[int_f], sp)?;
    Ok(outs[0])
}

fn emit_fix_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    init: ValueId,
    inv_elem: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())],
    )?;
    let (_, joined) = b.emit_prim(tb, PrimOp::SetUnion, &[tp[0], tp[1]], any_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Ne, &[joined, tp[0]], bool_f, sp)?;
    b.set_region_results(tb, &[cont, joined, tp[1]])?;
    let (_, outs) = b.emit_theta(region, tb, &[init, inv_elem], &[any_f.clone(), any_f], sp)?;
    Ok(outs[0])
}

fn emit_divergent_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    init: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, c_true) = b.emit_const(tb, ConstVal::Bool(true), bool_f, sp)?;
    b.set_region_results(tb, &[c_true, tp[0]])?;
    let (_, outs) = b.emit_theta(region, tb, &[init], &[int_f], sp)?;
    Ok(outs[0])
}

/// Builds a recursive function `name(x)` with 1 recursive call on `x - 1` (or `AtomPayload(x)` when
/// `structural == true`) plus optional embedded `Theta` loops.
fn build_rec_module_with_thetas(
    interner: &mut Interner,
    name: &str,
    structural: bool,
    embed_kind: &str,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let param_f = if structural {
        any_f.clone()
    } else {
        nat_fact()
    };

    let mut b = ModuleBuilder::new();
    let (fid, body, params) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(param_f.clone())],
        true,
        sp,
    )?;
    let (_, zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, ten) = b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    match embed_kind {
        "for" => {
            let _ = emit_finite_for_theta(&mut b, body, zero, ten)?;
        }
        "two_for" => {
            let _ = emit_finite_for_theta(&mut b, body, zero, ten)?;
            let _ = emit_finite_for_theta(&mut b, body, zero, ten)?;
        }
        "countdown" => {
            let _ = emit_countdown_theta(&mut b, body, ten)?;
        }
        "fix" => {
            let _ = emit_fix_theta(&mut b, body, params[0], zero)?;
        }
        "divergent" => {
            let _ = emit_divergent_theta(&mut b, body, zero)?;
        }
        "for_open_range" => {
            let _ = b.emit_prim(body, PrimOp::RangeMakeOpen, &[zero], any_f.clone(), sp)?;
            let _ = emit_finite_for_theta(&mut b, body, zero, ten)?;
        }
        _ => {}
    }

    let (_, cond) = if structural {
        b.emit_const(body, ConstVal::Bool(false), bool_f, sp)?
    } else {
        b.emit_prim(body, PrimOp::Le, &[params[0], zero], bool_f, sp)?
    };

    let (br_else, ep) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(param_f.clone())])?;
    let rec_arg = if structural {
        b.emit_prim(br_else, PrimOp::AtomPayload, &[ep[0]], any_f.clone(), sp)?
            .1
    } else {
        let (_, one) = b.emit_const(br_else, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        b.emit_prim(br_else, PrimOp::Sub, &[ep[0], one], int_f.clone(), sp)?
            .1
    };
    let (_, rec_out) = b.emit_apply(
        br_else,
        ApplyTarget::Direct(fid),
        &[rec_arg],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_else, &rec_out)?;

    let (br_then, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(param_f)])?;
    let (_, z_ret) = b.emit_const(br_then, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br_then, &[z_ret])?;

    let (_, g_out) = b.emit_gamma(
        body,
        cond,
        &[params[0]],
        &[br_else, br_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(body, &g_out)?;
    Ok(b.finish())
}

fn num_edge_dec() -> TermCallEdge {
    TermCallEdge {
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
            witness: build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one()),
        }],
    }
}

fn struct_edge() -> TermCallEdge {
    TermCallEdge {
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
    }
}

fn emit_euler_driver(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let ep_s = vec![ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())];
    let (enter_fid, eb, ep) = b.begin_function(interner.intern("fold"), &ep_s, false, sp)?;
    let (exit_fid, xb, xp) = b.begin_function(interner.intern("fold"), &ep_s, false, sp)?;
    let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(eb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, pay) = b.emit_prim(eb, PrimOp::AtomPayload, &[ep[1]], any_f.clone(), sp)?;
    let (_, fr) = b.emit_prim(eb, PrimOp::TupleMake, &[c1, c0, pay, c0], any_f.clone(), sp)?;
    let (_, w1) = b.emit_prim(eb, PrimOp::ArrayPush, &[ep[0], fr], any_f.clone(), sp)?;
    b.set_region_results(eb, &[w1])?;
    let (_, ind) = b.emit_apply(
        xb,
        ApplyTarget::Indirect,
        &[xp[1], xp[0]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(xb, &ind)?;

    let (drv_fid, db, dp) = b.begin_function(interner.intern("fold"), &ep_s, false, sp)?;
    let t_ps = vec![
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
    ];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_ps)?;
    let (_, z0) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, popped) = b.emit_prim(tb, PrimOp::ArrayPop, &[tp[0]], any_f.clone(), sp)?;
    let (_, wrest) = b.emit_prim(tb, PrimOp::TupleGet(0), &[popped], any_f.clone(), sp)?;
    let (_, frame) = b.emit_prim(tb, PrimOp::TupleGet(1), &[popped], any_f.clone(), sp)?;
    let (_, phase) = b.emit_prim(tb, PrimOp::TupleGet(0), &[frame], int_f.clone(), sp)?;
    let (_, node) = b.emit_prim(tb, PrimOp::TupleGet(2), &[frame], any_f.clone(), sp)?;
    let (_, is_exit) = b.emit_prim(tb, PrimOp::Ne, &[phase, z0], bool_f.clone(), sp)?;

    let g_ps = vec![
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
    ];
    let (br_ent, gp0) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
    let (_, nw0) = b.emit_apply(
        br_ent,
        ApplyTarget::Direct(enter_fid),
        &[gp0[0], gp0[2]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(br_ent, &[nw0[0], gp0[1]])?;

    let (br_ex, gp1) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
    let (_, acc1) = b.emit_apply(
        br_ex,
        ApplyTarget::Direct(exit_fid),
        &[gp1[1], gp1[2]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(br_ex, &[gp1[0], acc1[0]])?;

    let (_, gout) = b.emit_gamma(
        tb,
        is_exit,
        &[wrest, tp[1], node],
        &[br_ent, br_ex],
        &[any_f.clone(), any_f.clone()],
        sp,
    )?;
    let (_, len) = b.emit_prim(tb, PrimOp::ArrayLen, &[gout[0]], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[len, z0], bool_f, sp)?;
    b.set_region_results(tb, &[cont, gout[0], gout[1], tp[2], tp[3]])?;
    let (_, tout) = b.emit_theta(
        db,
        tb,
        &[dp[0], dp[1], dp[0], dp[1]],
        &[any_f.clone(), any_f.clone(), any_f.clone(), any_f],
        sp,
    )?;
    b.set_region_results(db, &[tout[1]])?;
    Ok(drv_fid)
}

#[test]
fn recursive_with_loops_covers_all_four_base_proofs_codec_and_zir() -> TestRes {
    let mut int = Interner::new();

    // 1. StructuralDescent + embedded FiniteFor Theta
    let m_struct = build_rec_module_with_thetas(&mut int, "walk_for", true, "for")?;
    let c_struct = scc_cert(
        1,
        vec![member("walk_for", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
    );
    let enc = encode_termination_cert(&c_struct);
    let dec = decode_termination_cert(&enc)?;
    assert_eq!(dec, c_struct);
    for cut in 0..enc.len() {
        assert!(decode_termination_cert(&enc[..cut]).is_err());
    }
    assert_eq!(
        verify_termination_cert_against_zir(&dec, &m_struct, &int)?.grade,
        Grade::Proved
    );

    // 2. NumericDescent + embedded NumericVariant countdown Theta
    let m_num = build_rec_module_with_thetas(&mut int, "rec_cnt", false, "countdown")?;
    let c_num = scc_cert(
        2,
        vec![member("rec_cnt", 1)],
        vec![num_edge_dec()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            }),
            embedded_loops: vec![LoopWitnessKind::NumericVariant {
                initialized: true,
                not_shadowed: true,
                floor_bound: Int::zero(),
                witness: Box::new(build_guarded_linear_decrease_witness(
                    &Int::zero(),
                    &Int::one(),
                    &Int::one(),
                )),
            }],
        },
    );
    let dec_num = decode_termination_cert(&encode_termination_cert(&c_num))?;
    assert_eq!(
        verify_termination_cert_against_zir(&dec_num, &m_num, &int)?.grade,
        Grade::Proved
    );

    // 3. LexicographicRank + embedded FiniteFix Theta
    let m_lex = build_rec_module_with_thetas(&mut int, "rec_fix", true, "fix")?;
    let c_lex = scc_cert(
        3,
        vec![member("rec_fix", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::LexicographicRank {
                levels: vec![LexLevelSpec::ParamTuple {
                    slots: vec![Some(0)],
                }],
            }),
            embedded_loops: vec![LoopWitnessKind::FiniteFix {
                height: FixHeightWitness::InvariantJoin {
                    invariant_operands: 1,
                },
            }],
        },
    );
    let dec_lex = decode_termination_cert(&encode_termination_cert(&c_lex))?;
    assert_eq!(
        verify_termination_cert_against_zir(&dec_lex, &m_lex, &int)?.grade,
        Grade::Proved
    );

    // 4. ExplicitMeasure + embedded FiniteFor Theta
    let m_meas = build_rec_module_with_thetas(&mut int, "rec_meas", false, "for")?;
    let aff = AffineMeasure {
        terms: vec![(0, Int::one())],
        constant: Int::zero(),
    };
    let meas_floor = LinearObligationWitness {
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
    };
    let meas_dec = LinearObligationWitness {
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
    };
    let c_meas = scc_cert(
        4,
        vec![member("rec_meas", 1)],
        vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::ExplicitMeasure {
                member_measures: vec![aff],
                call_witnesses: vec![MeasureCallWitness {
                    call_edge_idx: 0,
                    floor: meas_floor,
                    decrease: meas_dec,
                }],
            }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
    );
    let dec_meas = decode_termination_cert(&encode_termination_cert(&c_meas))?;
    assert_eq!(
        verify_termination_cert_against_zir(&dec_meas, &m_meas, &int)?.grade,
        Grade::Proved
    );

    // 5. StructuralDescent + verified compiler-synthesized Euler-tour driver via verify_cert_for_funcs
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let drv_fid = emit_euler_driver(&mut b, &mut int)?;
    let (ufid, ubody, up) = b.begin_function(
        int.intern("rec_euler"),
        &[ParamSpec::new(any_f.clone())],
        true,
        sp,
    )?;
    let _ = b.emit_apply(
        ubody,
        ApplyTarget::Direct(drv_fid),
        &[up[0], up[0]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, cf) = b.emit_const(ubody, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (be, ep) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, sub) = b.emit_prim(be, PrimOp::AtomPayload, &[ep[0]], any_f.clone(), sp)?;
    let (_, ro) = b.emit_apply(
        be,
        ApplyTarget::Direct(ufid),
        &[sub],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(be, &ro)?;
    let (bt, tp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    b.set_region_results(bt, &[tp[0]])?;
    let (_, go) = b.emit_gamma(
        ubody,
        cf,
        &[up[0]],
        &[be, bt],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(ubody, &go)?;
    let m_euler = b.finish();
    let c_euler = scc_cert(
        5,
        vec![member("rec_euler", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
    );
    let ctx = ZirTerminationContext::new(&m_euler, &int)?;
    let user_fids: FastHashSet<_> = [ufid].into_iter().collect();
    let mut callee_ctx = VerifiedCalleeContext::new();
    callee_ctx.insert_func(
        drv_fid,
        VerifiedCalleeInfo {
            is_proved_total: true,
            static_bytes: None,
        },
    );
    let rep = ctx.verify_cert_for_funcs(&c_euler, &[ufid], &callee_ctx, &user_fids)?;
    assert_eq!(rep.grade, Grade::Proved);

    // Explicit FuncId binding negative paths in ZirTerminationContext::verify_cert_for_funcs
    assert!(matches!(
        ctx.verify_cert_for_funcs(&c_euler, &[], &callee_ctx, &user_fids),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    assert!(matches!(
        ctx.verify_cert_for_funcs(&c_euler, &[zed_zir::FuncId(99)], &callee_ctx, &user_fids),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    assert!(matches!(
        ctx.verify_cert_for_funcs(&c_euler, &[drv_fid], &callee_ctx, &user_fids),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    let two_m_cert = scc_cert(
        6,
        vec![member("rec_euler", 1), member("rec_euler_b", 1)],
        Vec::new(),
        TerminationProofWitness::Acyclic,
    );
    assert!(matches!(
        ctx.verify_cert_for_funcs(&two_m_cert, &[ufid, ufid], &callee_ctx, &user_fids),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // Embedded Theta with compound And continuation guard + zero-iteration (const false) Theta
    let mut b_and = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (afid, abody, ap) = b_and.begin_function(
        int.intern("rec_and_zero"),
        &[ParamSpec::new(any_f.clone())],
        true,
        sp,
    )?;
    let (_, z0) = b_and.emit_const(abody, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, t10) = b_and.emit_const(abody, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (tb_and, tp_and) = b_and.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c1) = b_and.emit_const(tb_and, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, z_in) = b_and.emit_const(tb_and, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, nxt) = b_and.emit_prim(tb_and, PrimOp::Add, &[tp_and[0], c1], int_f.clone(), sp)?;
    let (_, g1) = b_and.emit_prim(
        tb_and,
        PrimOp::Lt,
        &[tp_and[0], tp_and[1]],
        bool_f.clone(),
        sp,
    )?;
    let (_, g2) = b_and.emit_prim(tb_and, PrimOp::Ge, &[tp_and[0], z_in], bool_f.clone(), sp)?;
    let (_, cand) = b_and.emit_prim(tb_and, PrimOp::And, &[g1, g2], bool_f.clone(), sp)?;
    b_and.set_region_results(tb_and, &[cand, nxt, tp_and[1]])?;
    let _ = b_and.emit_theta(
        abody,
        tb_and,
        &[z0, t10],
        &[int_f.clone(), int_f.clone()],
        sp,
    )?;
    let (tb_z, tp_z) =
        b_and.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, cf_z) = b_and.emit_const(tb_z, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b_and.set_region_results(tb_z, &[cf_z, tp_z[0]])?;
    let _ = b_and.emit_theta(abody, tb_z, &[z0], &[int_f], sp)?;
    let (_, cf_g) = b_and.emit_const(abody, ConstVal::Bool(false), bool_f, sp)?;
    let (be2, ep2) =
        b_and.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, sub2) = b_and.emit_prim(be2, PrimOp::AtomPayload, &[ep2[0]], any_f.clone(), sp)?;
    let (_, ro2) = b_and.emit_apply(
        be2,
        ApplyTarget::Direct(afid),
        &[sub2],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b_and.set_region_results(be2, &ro2)?;
    let (bt2, tp2) =
        b_and.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    b_and.set_region_results(bt2, &[tp2[0]])?;
    let (_, go2) = b_and.emit_gamma(abody, cf_g, &[ap[0]], &[be2, bt2], &[any_f], sp)?;
    b_and.set_region_results(abody, &go2)?;
    let m_and = b_and.finish();
    let c_and = scc_cert(
        7,
        vec![member("rec_and_zero", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![
                LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                },
                LoopWitnessKind::FiniteFix {
                    height: FixHeightWitness::FiniteDomain { max_height: 1 },
                },
            ],
        },
    );
    assert_eq!(
        verify_termination_cert_against_zir(&c_and, &m_and, &int)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn recursive_with_loops_rejects_uncertified_extra_ungrounded_and_bad_base() -> TestRes {
    let mut int = Interner::new();
    let m_one = build_rec_module_with_thetas(&mut int, "r_one", true, "for")?;
    let m_two = build_rec_module_with_thetas(&mut int, "r_two", true, "two_for")?;
    let m_div = build_rec_module_with_thetas(&mut int, "r_div", true, "divergent")?;
    let m_open = build_rec_module_with_thetas(&mut int, "r_open", true, "for_open_range")?;

    // 1. Plain StructuralDescent STILL fails closed when ZIR contains an embedded Theta.
    let plain = scc_cert(
        10,
        vec![member("r_one", 1)],
        vec![struct_edge()],
        TerminationProofWitness::StructuralDescent { member_param: 0 },
    );
    assert!(matches!(
        verify_termination_cert_against_zir(&plain, &m_one, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 2. RecursiveWithLoops rejects non-recursive base proofs (Acyclic, BoundedLoop, nested).
    for bad_base in [
        TerminationProofWitness::Acyclic,
        TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
    ] {
        let bad = scc_cert(
            11,
            vec![member("r_one", 1)],
            vec![struct_edge()],
            TerminationProofWitness::RecursiveWithLoops {
                recursion: Box::new(bad_base),
                embedded_loops: vec![LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                }],
            },
        );
        assert_eq!(
            verify_termination_cert(&bad),
            Err(TerminationVerifyError::InvalidRecursiveWithLoopsBase)
        );
        // Binary decoder MUST also reject non-recursive inner tag under tag 8!
        let bytes = encode_termination_cert(&bad);
        assert!(matches!(
            decode_termination_cert(&bytes),
            Err(CertError::InvalidTag { .. })
        ));
    }

    // 3. Empty embedded_loops rejected.
    let empty_loops = scc_cert(
        12,
        vec![member("r_one", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: Vec::new(),
        },
    );
    assert_eq!(
        verify_termination_cert(&empty_loops),
        Err(TerminationVerifyError::EmptyLoopObligations)
    );

    // 4. Extra uncertified Theta in ZIR rejected (1 witness for 2 Thetas).
    let one_w_for_two = scc_cert(
        13,
        vec![member("r_two", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
    );
    assert!(matches!(
        verify_termination_cert_against_zir(&one_w_for_two, &m_two, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 5. Extra unused witness rejected (2 witnesses for 1 Theta).
    let two_w_for_one = scc_cert(
        14,
        vec![member("r_one", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![
                LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                },
                LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                },
            ],
        },
    );
    assert!(matches!(
        verify_termination_cert_against_zir(&two_w_for_one, &m_one, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 6. Ungrounded divergent Theta rejected (both FiniteFor and FiniteFix witnesses).
    for lw in [
        LoopWitnessKind::FiniteFor {
            domain_is_finite: true,
        },
        LoopWitnessKind::FiniteFix {
            height: FixHeightWitness::FiniteDomain { max_height: 4 },
        },
    ] {
        let bad_div = scc_cert(
            15,
            vec![member("r_div", 1)],
            vec![struct_edge()],
            TerminationProofWitness::RecursiveWithLoops {
                recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
                embedded_loops: vec![lw],
            },
        );
        assert!(matches!(
            verify_termination_cert_against_zir(&bad_div, &m_div, &int),
            Err(TerminationVerifyError::ZirBindingMismatch { .. })
        ));
    }

    // 7. Open range in module invalidates FiniteFor embedded loop witness.
    let bad_open = scc_cert(
        16,
        vec![member("r_open", 1)],
        vec![struct_edge()],
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
    );
    assert!(matches!(
        verify_termination_cert_against_zir(&bad_open, &m_open, &int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    Ok(())
}
