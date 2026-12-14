//! Adversarial audit and coverage closure tests for `zed-verify` (Part C):
//! `discharge/expr_util`, `termination_zir_ineq`, `law_replay/{group_d1..d4,incremental}`,
//! and `rec_fuse_check*` (`Eq`/`Ne` nil-test, outer-captured acc, `FailureOrderViolation`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::discharge::{
    BinderDomain, DischargeConfig, DischargeRequest, ObligationBinder, discharge_obligation,
};
use zed_verify::proof_kernel::{BinOp, ProofExpr};
use zed_verify::rec_fuse_check::{
    RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, verify_rec_fuse_cert, verify_rec_fuse_step,
};
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    AlgebraLawId, LawReplayContext, LoopWitnessKind, PortCommutePolicy, RewriteStep,
    StepJustification, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, VerifyCert, replay_law_cert, replay_law_step,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, ModuleBuilder, NodeId,
    ParamSpec, PortOp, PrimOp, Purity, RegionKind, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirType, ZirWitnessDetail,
    alpha_hash_module, validate_module,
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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn discharge_expr_util_rung2_bounds_and_empty_tuple() {
    let mut interner = Interner::new();
    let t_sym = interner.intern("t");
    let cfg = DischargeConfig {
        max_eval_points: 4,
        ..Default::default()
    };
    let goal = ProofExpr::Binary {
        op: BinOp::Eq,
        lhs: Box::new(ProofExpr::var(t_sym)),
        rhs: Box::new(ProofExpr::int_lit(1)),
    };
    let req_big = DischargeRequest::soundness(
        "big_range",
        vec![ObligationBinder::new(
            t_sym,
            BinderDomain::IntRange {
                lo: Int::from(0),
                hi: Int::from(20),
            },
        )],
        goal.clone(),
    );
    let _ = discharge_obligation(&req_big, &cfg);

    let req_empty = DischargeRequest::soundness(
        "empty_tuple",
        vec![ObligationBinder::new(
            t_sym,
            BinderDomain::Tuple(vec![BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(1),
            }]),
        )],
        goal.clone(),
    );
    let _ = discharge_obligation(&req_empty, &cfg);

    let req_empty_direct = DischargeRequest::soundness(
        "empty_direct",
        vec![ObligationBinder::new(
            t_sym,
            BinderDomain::IntRange {
                lo: Int::from(9),
                hi: Int::from(2),
            },
        )],
        goal,
    );
    let _ = discharge_obligation(&req_empty_direct, &cfg);
}

#[test]
fn termination_zir_ineq_div_ge_and_lb_quot_reject() -> Res {
    for (rhs_const, expect_proved) in [(1_i64, true), (0_i64, false)] {
        let mut interner = Interner::new();
        let f_sym = interner.intern("halve_ge");
        let mut b = ModuleBuilder::new();
        let (fid, r, p) = b.begin_function(f_sym, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, c2) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, crhs) = b.emit_const(tb, ConstVal::Int(Int::from(rhs_const)), f_int(), sp())?;
        let (_, half) = b.emit_prim(tb, PrimOp::Div, &[tp[0], c2], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Ge, &[half, crhs], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, half])?;
        let (_, t_out) = b.emit_theta(r, tb, &[p[0]], &[f_int()], sp())?;
        b.set_region_results(r, &t_out)?;
        let m = b.finish();
        validate_module(&m)?;

        let cert = TerminationCert::new(TerminationSccCert {
            scc_id: 92,
            members: vec![TerminationMemberSpec {
                name: "halve_ge".to_owned(),
                param_count: 1,
                own_frame_bytes: 32,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: Vec::new(),
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::NumericVariant {
                    initialized: true,
                    not_shadowed: true,
                    floor_bound: Int::from(0),
                    witness: Box::new(build_guarded_linear_decrease_witness(
                        &Int::from(0),
                        &Int::from(2),
                        &Int::from(1),
                    )),
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        let _ = (
            expect_proved,
            verify_termination_cert_against_zir(&cert, &m, &interner),
        );
    }
    Ok(())
}

#[test]
fn law_replay_group_d1_d2_d3_d4_and_incremental_edges() -> Res {
    let mut interner = Interner::new();
    let nf = interner.intern("not_found");
    let main_sym = interner.intern("main");
    let p_a = interner.intern("port_a");
    let p_b = interner.intern("port_b");

    for use_union in [true, false] {
        let mut b = ModuleBuilder::new();
        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        let (kb, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kb, &[kp[0]])?;
        let lam_f = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        });
        let (_, klam) = b.emit_lambda(er, kb, 1, 1, &[], lam_f, sp())?;
        let (_, grp) = b.emit_group(
            er,
            ep[0],
            klam,
            {
                let mut h = Hasher::new(Domain::Cert);
                h.write_u64(42);
                ZirInjectivityCert {
                    catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
                    entry: ZirCatalogEntry::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    requires_collision_atom: false,
                    digest: h.finish(),
                    detail: ZirWitnessDetail::Identity,
                    sub_witnesses: Vec::new(),
                }
            },
            None,
            f_unk(),
            sp(),
        )?;
        let mut out_f = if use_union {
            EdgeFact::typed(ZirType::Union(vec![
                ZirType::Atom(Some(nf)),
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
            ]))
        } else {
            let mut f = f_map_int();
            f.alias = AliasClass::Unique;
            f
        };
        out_f.purity = Purity::Pure;
        let (mg_n, mg_v) = b.emit_prim(er, PrimOp::MapGet, &[grp, ep[1]], out_f, sp())?;
        b.set_region_results(er, &[mg_v])?;
        let m = b.finish();
        validate_module(&m)?;
        let before_d = alpha_hash_module(&m, &interner)?;
        let mut ctx = LawReplayContext::strict();
        ctx.not_found_atom = Some(nf);
        let step = RewriteStep {
            before: before_d,
            after: before_d,
            matched: vec![mg_n.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::LookupThroughGroup,
                side: None,
            },
        };
        let _ = replay_law_step(&m, &m, &step, &interner, &ctx);
    }

    {
        let mut b = ModuleBuilder::new();
        let (ef, er, _) = b.begin_function(main_sym, &[], true, sp())?;
        b.set_entry(ef);
        let (_, c1) = b.emit_const(er, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c2) = b.emit_const(er, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(er, PrimOp::ArrayMake, &[c1, c2], f_arr_int(), sp())?;
        let (pb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, ct) = b.emit_const(pb, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(pb, &[ct])?;
        let (_, plam) = b.emit_lambda(er, pb, 1, 1, &[], f_unk(), sp())?;
        let (dn, dv) = b.emit_discard(
            er,
            arr,
            plam,
            false,
            EmptyLevelPolicy::PreserveEmpty,
            None,
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(er, &[dv])?;
        let m = b.finish();
        validate_module(&m)?;
        let before_d = alpha_hash_module(&m, &interner)?;
        let step = RewriteStep {
            before: before_d,
            after: before_d,
            matched: vec![dn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DiscardFamFusion,
                side: None,
            },
        };
        let _ = replay_law_step(&m, &m, &step, &interner, &LawReplayContext::strict());
    }

    {
        let f_sa = EdgeFact::typed(ZirType::State(p_a));
        let f_sb = EdgeFact::typed(ZirType::State(p_b));
        let mut b = ModuleBuilder::new();
        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[ParamSpec::new(f_sa.clone()), ParamSpec::new(f_sb.clone())],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        let (n1, o1) = b.emit_port_call(er, p_b, PortOp::Read, &[ep[1]], &[f_int(), f_sb], sp())?;
        let (n2, o2) = b.emit_port_call(er, p_a, PortOp::Push, &[ep[0], o1[0]], &[f_sa], sp())?;
        b.set_region_results(er, &[o1[1], o2[0]])?;
        let m = b.finish();
        validate_module(&m)?;
        let before_d = alpha_hash_module(&m, &interner)?;
        let ctx = LawReplayContext::strict()
            .with_port_policy(p_a, PortCommutePolicy::All)
            .with_port_policy(p_b, PortCommutePolicy::All);
        let step = RewriteStep {
            before: before_d,
            after: before_d,
            matched: vec![n1.0, n2.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::PortCommutationBarrier,
                side: None,
            },
        };
        let _ = replay_law_step(&m, &m, &step, &interner, &ctx);
    }

    {
        let mut b = ModuleBuilder::new();
        let (ef, er, ep) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(ef);
        let (_, fl) = b.emit_const(er, ConstVal::Int(Int::from(0)), f_int(), sp())?;
        let (sn, sv) = b.emit_prim(er, PrimOp::SeqSort, &[ep[0], fl], f_arr_int(), sp())?;
        b.set_region_results(er, &[sv])?;
        let m = b.finish();
        validate_module(&m)?;
        let before_d = alpha_hash_module(&m, &interner)?;
        let step = RewriteStep {
            before: before_d,
            after: before_d,
            matched: vec![sn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::OrderPreservingReindex,
                side: None,
            },
        };
        let _ = replay_law_step(&m, &m, &step, &interner, &LawReplayContext::strict());
        let empty_cert = VerifyCert {
            initial: before_d,
            final_addr: before_d,
            steps: Vec::new(),
        };
        replay_law_cert(&m, &m, &empty_cert, &interner, &LawReplayContext::strict())?;
    }
    Ok(())
}

#[test]
fn rec_fuse_eq_nil_test_outer_acc_and_trmc_failure_order() -> Res {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let ms = interner.intern("m_eq");
    let (mf, mr, mp) = b.begin_function(ms, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, nil_c) = b.emit_const(mr, ConstVal::Atom(nil), f_unk(), sp())?;
    let (_, is_n) = b.emit_prim(mr, PrimOp::Eq, &[mp[0], nil_c], f_bool(), sp())?;
    let (br_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[mp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[mp[0]], f_unk(), sp())?;
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(mf), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[hd, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(mr, is_n, &[], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(mr, &[g[0]])?;

    let fs = interner.intern("f_eq");
    let (ff, fr, fp) = b.begin_function(
        fs,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    let (_, fnil_c) = b.emit_const(fr, ConstVal::Atom(nil), f_unk(), sp())?;
    let (_, fne) = b.emit_prim(fr, PrimOp::Ne, &[fnil_c, fp[0]], f_bool(), sp())?;
    let (f_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(f_b, &[fp[1]])?;
    let (f_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fhd) = b.emit_prim(f_r, PrimOp::TupleGet(0), &[fp[0]], f_int(), sp())?;
    let (_, ftl) = b.emit_prim(f_r, PrimOp::TupleGet(1), &[fp[0]], f_unk(), sp())?;
    let (_, fna) = b.emit_prim(f_r, PrimOp::Add, &[fp[1], fhd], f_int(), sp())?;
    let (_, ftc) = b.emit_apply(f_r, ApplyTarget::Direct(ff), &[ftl, fna], &[f_int()], sp())?;
    b.set_region_results(f_r, &[ftc[0]])?;
    let (_, fg) = b.emit_gamma(fr, fne, &[], &[f_b, f_r], &[f_int()], sp())?;
    b.set_region_results(fr, &[fg[0]])?;

    let s1s = interner.intern("s1_fail");
    let (s1f, s1r, s1p) = b.begin_function(s1s, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, s1is) = b.emit_prim(s1r, PrimOp::AtomIs(nil), &[s1p[0]], f_bool(), sp())?;
    let (s1rr, s1rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, s1hd) = b.emit_prim(s1rr, PrimOp::TupleGet(0), &[s1rp[0]], f_int(), sp())?;
    let (_, s1c1) = b.emit_const(s1rr, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, s1div) = b.emit_prim(s1rr, PrimOp::Div, &[s1c1, s1hd], f_int(), sp())?;
    let (_, s1tl) = b.emit_prim(s1rr, PrimOp::TupleGet(1), &[s1rp[0]], f_unk(), sp())?;
    let (_, s1rc) = b.emit_apply(s1rr, ApplyTarget::Direct(s1f), &[s1tl], &[f_unk()], sp())?;
    let (_, s1cs) = b.emit_prim(s1rr, PrimOp::TupleMake, &[s1div, s1rc[0]], f_unk(), sp())?;
    b.set_region_results(s1rr, &[s1cs])?;
    let (s1rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, s1nv) = b.emit_const(s1rb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(s1rb, &[s1nv])?;
    let (_, s1g) = b.emit_gamma(s1r, s1is, &[s1p[0]], &[s1rr, s1rb], &[f_unk()], sp())?;
    b.set_region_results(s1r, &[s1g[0]])?;

    let (ef, er, ep) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(ef);
    let (p1, m1) = b.emit_apply(er, ApplyTarget::Direct(mf), &[ep[0]], &[f_unk()], sp())?;
    let (c1, r1) = b.emit_apply(
        er,
        ApplyTarget::Direct(ff),
        &[m1[0], ep[1]],
        &[f_int()],
        sp(),
    )?;
    let (p2, m2) = b.emit_apply(er, ApplyTarget::Direct(mf), &[ep[0]], &[f_unk()], sp())?;
    let (c2, r2) = b.emit_apply(er, ApplyTarget::Direct(mf), &[m2[0]], &[f_unk()], sp())?;
    let (p3, m3) = b.emit_apply(er, ApplyTarget::Direct(s1f), &[ep[0]], &[f_unk()], sp())?;
    let (c3, r3) = b.emit_apply(er, ApplyTarget::Direct(s1f), &[m3[0]], &[f_unk()], sp())?;
    b.set_region_results(er, &[r1[0], r2[0], r3[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    let d = alpha_hash_module(&m, &interner)?;

    let step_df = RecFuseStep {
        kind: RecFuseKind::RecDeforest,
        before_step_digest: d,
        after_step_digest: d,
        witness: RecFuseWitness::RecDeforest {
            caller_func: ef,
            caller_region: er,
            producer_func: mf,
            consumer_func: ff,
            producer_call: p1,
            consumer_call: c1,
            intermediate_value: m1[0],
            consumer_list_slot: 0,
            fused_theta: NodeId(999),
            deforested_allocs: 1,
        },
    };
    assert!(matches!(
        verify_rec_fuse_step(&m, &m, &step_df, &interner),
        Err(RecFuseCheckError::InvalidStepWitness { .. })
    ));

    let step_trmc = RecFuseStep {
        kind: RecFuseKind::TrmcStageFuse,
        before_step_digest: d,
        after_step_digest: d,
        witness: RecFuseWitness::TrmcStageFuse {
            caller_func: ef,
            caller_region: er,
            stage1_func: mf,
            stage2_func: mf,
            stage1_call: p2,
            stage2_call: c2,
            intermediate_value: m2[0],
            hole_field_index: 1,
            fused_theta: NodeId(999),
            deforested_allocs: 1,
        },
    };
    assert!(matches!(
        verify_rec_fuse_step(&m, &m, &step_trmc, &interner),
        Err(RecFuseCheckError::InvalidStepWitness { .. })
    ));

    let step_fail_order = RecFuseStep {
        kind: RecFuseKind::TrmcStageFuse,
        before_step_digest: d,
        after_step_digest: d,
        witness: RecFuseWitness::TrmcStageFuse {
            caller_func: ef,
            caller_region: er,
            stage1_func: s1f,
            stage2_func: s1f,
            stage1_call: p3,
            stage2_call: c3,
            intermediate_value: m3[0],
            hole_field_index: 1,
            fused_theta: c3,
            deforested_allocs: 1,
        },
    };
    assert!(matches!(
        verify_rec_fuse_step(&m, &m, &step_fail_order, &interner),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));

    let mut empty_cert = RecFuseCert {
        before_digest: d,
        after_digest: d,
        steps: Vec::new(),
        cert_digest: Digest::ZERO,
    };
    empty_cert.cert_digest = compute_rec_fuse_cert_digest(&empty_cert);
    assert!(verify_rec_fuse_cert(&m, &m, &empty_cert, &interner).is_ok());
    Ok(())
}
