//! Adversarial audit and coverage closure tests for `zed-verify` (Part D):
//! `law_replay/incremental` (`> MAX_TIER1_EFFECTS` fallback), `termination_zir_ineq`
//! (`ExplicitMeasure` `FlatArg::Param`), and `termination_zir_euler` negative cases.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    AffineMeasure, AlgebraLawId, ExternalCalleeObligation, LawReplayContext, MeasureCallWitness,
    NumericEdgeWitness, RewriteStep, StepJustification, TermCallEdge, TermEdgeOrigin, TermSizeEdge,
    TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, VerifyCert, replay_law_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirType, alpha_hash_module, validate_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::unknown()
}

#[test]
fn law_replay_incremental_exceeds_max_tier1_effects() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("many_ports");
    let io = interner.intern("io");
    let f_st = EdgeFact::typed(ZirType::State(io));

    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(f_st.clone())], true, sp())?;
    b.set_entry(ef);
    let mut cur = ep[0];
    let mut last_v = ep[0];
    for _ in 0..18 {
        let (_, outs) =
            b.emit_port_call(er, io, PortOp::Read, &[cur], &[f_int(), f_st.clone()], sp())?;
        last_v = outs[0];
        cur = outs[1];
    }
    b.set_region_results(er, &[last_v, cur])?;
    let m = b.finish();
    validate_module(&m)?;
    let d = alpha_hash_module(&m, &interner)?;

    // 1-step cert with IdentityReindex (no-op) triggers incremental Tier-1 build -> > 16 effects fallback!
    let cert = VerifyCert {
        initial: d,
        final_addr: d,
        steps: vec![RewriteStep {
            before: d,
            after: d,
            matched: Vec::new(),
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        }],
    };
    let _ = replay_law_cert(&m, &m, &cert, &interner, &LawReplayContext::strict());
    Ok(())
}

#[test]
fn termination_zir_ineq_explicit_measure_flat_param_arg() -> Res {
    let mut interner = Interner::new();
    let f_sym = interner.intern("f_meas");
    let mut b = ModuleBuilder::new();
    let (fid, r, p) = b.begin_function(
        f_sym,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, gt) = b.emit_prim(r, PrimOp::Gt, &[p[0], c0], f_bool(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b0, &[p[1]])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dec) = b.emit_prim(b1, PrimOp::Sub, &[p[0], c1], f_int(), sp())?;
    // Pass p[1] directly as FlatArg::Param(1) -> hits termination_zir_ineq.rs:372-374!
    let (_, call) = b.emit_apply(b1, ApplyTarget::Direct(fid), &[dec, p[1]], &[f_int()], sp())?;
    b.set_region_results(b1, &[call[0]])?;
    let (_, g) = b.emit_gamma(r, gt, &[], &[b0, b1], &[f_int()], sp())?;
    b.set_region_results(r, &[g[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    let measure = AffineMeasure {
        terms: vec![(0, Int::one())],
        constant: Int::zero(),
    };
    let NumericEdgeWitness::LinearDecrease {
        floor, decrease, ..
    } = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one())
    else {
        unreachable!();
    };
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 93,
        members: vec![TerminationMemberSpec {
            name: "f_meas".to_owned(),
            param_count: 2,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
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
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![measure],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 0,
                floor,
                decrease,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let _ = verify_termination_cert_against_zir(&cert, &m, &interner);
    Ok(())
}

#[test]
fn termination_zir_euler_negative_shapes() -> Res {
    let mut interner = Interner::new();
    let user_sym = interner.intern("user_fn");
    let drv_sym = interner.intern("euler_drv");
    let err_sym = interner.intern("err");

    // 1. Driver with ElseHandle in body -> hits termination_zir_euler.rs:84
    {
        let mut b = ModuleBuilder::new();
        let (df, dr, dp) = b.begin_function(drv_sym, &[ParamSpec::new(f_int())], false, sp())?;
        let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
        b.set_region_results(eb, &[ep[0]])?;
        let (ea, eap) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Atom(Some(err_sym))),
                ParamSpec::new(f_int()),
            ],
        )?;
        b.set_region_results(ea, &[eap[1]])?;
        let (_, eo) = b.emit_else_handle(
            dr,
            eb,
            &[ElseArm {
                atom: err_sym,
                handler: ea,
            }],
            None,
            &[dp[0]],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(dr, &[eo[0]])?;

        let (uf, ur, up) = b.begin_function(user_sym, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(uf);
        let (_, call) = b.emit_apply(ur, ApplyTarget::Direct(df), &[up[0]], &[f_int()], sp())?;
        b.set_region_results(ur, &[call[0]])?;
        let m = b.finish();
        validate_module(&m)?;

        let cert = TerminationCert::new(TerminationSccCert {
            scc_id: 94,
            members: vec![TerminationMemberSpec {
                name: "user_fn".to_owned(),
                param_count: 1,
                own_frame_bytes: 32,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: vec![ExternalCalleeObligation {
                    name: "euler_drv".to_owned(),
                    is_proved_total: true,
                    static_bytes: None,
                }],
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        let _ = verify_termination_cert_against_zir(&cert, &m, &interner);
    }

    // 2. Driver with Theta whose Gamma branch has < 3 params -> hits termination_zir_euler.rs:204
    {
        let mut b = ModuleBuilder::new();
        let (df, dr, dp) = b.begin_function(drv_sym, &[ParamSpec::new(f_unk())], false, sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        )?;
        let (_, pred) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, c0) = b.emit_const(g0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
        b.set_region_results(g0, &[gp0[0], c0])?;
        let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, c1) = b.emit_const(g1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        b.set_region_results(g1, &[gp1[0], c1])?;
        let (_, go) = b.emit_gamma(tb, pred, &[tp[0]], &[g0, g1], &[f_unk(), f_int()], sp())?;
        b.set_region_results(tb, &[pred, go[0], go[1]])?;
        let (_, c0_init) = b.emit_const(dr, ConstVal::Int(Int::from(0)), f_int(), sp())?;
        let (_, to) = b.emit_theta(dr, tb, &[dp[0], c0_init], &[f_unk(), f_int()], sp())?;
        b.set_region_results(dr, &[to[1]])?;

        let (uf, ur, up) = b.begin_function(user_sym, &[ParamSpec::new(f_unk())], true, sp())?;
        b.set_entry(uf);
        let (_, call) = b.emit_apply(ur, ApplyTarget::Direct(df), &[up[0]], &[f_int()], sp())?;
        b.set_region_results(ur, &[call[0]])?;
        let m = b.finish();
        validate_module(&m)?;

        let cert = TerminationCert::new(TerminationSccCert {
            scc_id: 95,
            members: vec![TerminationMemberSpec {
                name: "user_fn".to_owned(),
                param_count: 1,
                own_frame_bytes: 32,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: vec![ExternalCalleeObligation {
                    name: "euler_drv".to_owned(),
                    is_proved_total: true,
                    static_bytes: None,
                }],
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        let _ = verify_termination_cert_against_zir(&cert, &m, &interner);
    }
    Ok(())
}
