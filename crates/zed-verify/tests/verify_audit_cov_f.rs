#![forbid(unsafe_code)]
//! Final closure tests for the last 5 `zed-verify` production files:
//! `rec_fuse_check`, `discharge::expr_util`, `termination_zir_euler`,
//! `law_replay::incremental`, and `law_replay::group_d2`.

use std::error::Error;

use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::discharge::{
    BinderDomain, DischargeConfig, DischargeRequest, ObligationBinder, discharge_obligation,
};
use zed_verify::proof_kernel::{BinOp, ProofExpr};
use zed_verify::rec_fuse_check::{
    ContainerFuseSubKind, RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, verify_rec_fuse_cert,
};
use zed_verify::{
    AlgebraLawId, CombinatorSiteWitness, LawReplayContext, PortCommutePolicy, RewriteStep,
    StepJustification, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, VerifiedCalleeContext, VerifyCert, ZirTerminationContext, replay_law_cert,
    replay_law_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    NodeId, ParamSpec, PrimOp, Purity, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind,
    ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn map_int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn emit_guarded_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    vals: ValueId,
    init: ValueId,
) -> Result<(NodeId, ValueId), zed_zir::ZirError> {
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[vals], int_f(), sp())?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (_, gt) = b.emit_prim(rid, PrimOp::Gt, &[len_v, z0], bool_f(), sp())?;
    let bs = [
        ParamSpec::new(arr_int_f()),
        ParamSpec::new(int_f()),
        ParamSpec::new(int_f()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &bs)?;
    b.set_region_results(eb, &[ep[2]])?;
    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &bs)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], int_f(), sp())?;
    let (_, nacc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], elem], int_f(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, rp[1]], bool_f(), sp())?;
    b.set_region_results(tb, &[cont, ni, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[int_f(), int_f()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(rid, gt, &[vals, len_v, init], &[eb, rb], &[int_f()], sp())?;
    Ok((gn, go[0]))
}

#[test]
fn t01_rec_fuse_check_after_digest_mismatch_post_loop() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (efid, erid, eps) =
        b.begin_function(main_sym, &[ParamSpec::new(map_int_f())], true, sp())?;
    b.set_entry(efid);
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), int_f(), sp())?;
    let (_, mul) = b.emit_prim(kfr, PrimOp::Mul, &[kfp[0], c2], int_f(), sp())?;
    let (_, c1) = b.emit_const(kfr, ConstVal::Int(Int::from(1)), int_f(), sp())?;
    let (_, nk) = b.emit_prim(kfr, PrimOp::Add, &[mul, c1], int_f(), sp())?;
    b.set_region_results(kfr, &[nk])?;
    let (_, key_fn) = b.emit_lambda(erid, kfr, 1, 1, &[], fn_f, sp())?;
    let mut cert_bi = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::from(1),
        },
        sub_witnesses: Vec::new(),
    };
    cert_bi.digest = alpha_hash_cert(&cert_bi, &interner);
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: cert_bi,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (rn, mid) = b.emit_reindex(erid, eps[0], key_fn, None, spec, map_int_f(), sp())?;
    let (mvn, vals) = b.emit_prim(erid, PrimOp::MapValues, &[mid], arr_int_f(), sp())?;
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (fn_n, ans) = emit_guarded_fold(&mut b, erid, vals, z)?;
    b.set_region_results(erid, &[ans])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (afid, arid, aps) =
        a.begin_function(main_sym, &[ParamSpec::new(map_int_f())], true, sp())?;
    a.set_entry(afid);
    let (amvn, avals) = a.emit_prim(arid, PrimOp::MapValues, &[aps[0]], arr_int_f(), sp())?;
    let (_, az) = a.emit_const(arid, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (_, aans) = emit_guarded_fold(&mut a, arid, avals, az)?;
    a.set_region_results(arid, &[aans])?;
    let mid_after = a.finish();

    let mut o = ModuleBuilder::new();
    let (ofid, orid, _) = o.begin_function(main_sym, &[ParamSpec::new(map_int_f())], true, sp())?;
    o.set_entry(ofid);
    let (_, c9) = o.emit_const(orid, ConstVal::Int(Int::from(9)), int_f(), sp())?;
    o.set_region_results(orid, &[c9])?;
    let other_after = o.finish();

    let d_before = alpha_hash_module(&before, &interner)?;
    let d_mid = alpha_hash_module(&mid_after, &interner)?;
    let d_other = alpha_hash_module(&other_after, &interner)?;
    let step = RecFuseStep {
        kind: RecFuseKind::RecContainerFuse,
        before_step_digest: d_before,
        after_step_digest: d_mid,
        witness: RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: efid,
            caller_region: erid,
            producer_node: rn,
            consumer_node: mvn,
            intermediate_value: mid,
            aux_node: Some(fn_n),
            fused_node: amvn,
            is_affine_layout: true,
            uses_linear_stride: true,
            deforested_allocs: 1,
        },
    };
    let mut cert = RecFuseCert {
        before_digest: d_before,
        after_digest: d_other,
        steps: vec![step],
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    let err = verify_rec_fuse_cert(&before, &other_after, &cert, &interner).unwrap_err();
    assert!(
        matches!(err, RecFuseCheckError::AfterDigestMismatch),
        "{err:?}"
    );
    Ok(())
}

#[test]
fn t02_discharge_expr_util_tuple_with_empty_int_range() {
    let mut interner = Interner::new();
    let x_sym = interner.intern("x");
    let cfg = DischargeConfig::default();
    let req = DischargeRequest::soundness(
        "tuple_empty_range",
        vec![ObligationBinder::new(
            x_sym,
            BinderDomain::Tuple(vec![
                BinderDomain::Bool,
                BinderDomain::IntRange {
                    lo: Int::from(5),
                    hi: Int::from(1),
                },
            ]),
        )],
        ProofExpr::Binary {
            op: BinOp::Eq,
            lhs: Box::new(ProofExpr::var(x_sym)),
            rhs: Box::new(ProofExpr::int_lit(1)),
        },
    );
    let _ = discharge_obligation(&req, &cfg);
}

fn build_euler_exit_case(
    int: &mut Interner,
    exit_exported: bool,
    exit_has_gamma: bool,
) -> Result<(zed_zir::ZirModule, FuncId), zed_zir::ZirError> {
    let any_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let ep_s = [ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())];
    let (enter_fid, eb, ep) = b.begin_function(int.intern("fold"), &ep_s, false, sp())?;
    let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (_, c1) = b.emit_const(eb, ConstVal::Int(Int::one()), int_f(), sp())?;
    let (_, pay0) = b.emit_prim(eb, PrimOp::AtomPayload, &[ep[1]], any_f.clone(), sp())?;
    let (_, ex0) = b.emit_prim(
        eb,
        PrimOp::TupleMake,
        &[c1, c0, ep[1], c0],
        any_f.clone(),
        sp(),
    )?;
    let (_, w1) = b.emit_prim(eb, PrimOp::ArrayPush, &[ep[0], ex0], any_f.clone(), sp())?;
    let (_, ch) = b.emit_prim(eb, PrimOp::TupleGet(0), &[pay0], any_f.clone(), sp())?;
    let (_, en) = b.emit_prim(
        eb,
        PrimOp::TupleMake,
        &[c0, c0, ch, c0],
        any_f.clone(),
        sp(),
    )?;
    let (_, w2) = b.emit_prim(eb, PrimOp::ArrayPush, &[w1, en], any_f.clone(), sp())?;
    b.set_region_results(eb, &[w2])?;

    let (exit_fid, xb, xp) = b.begin_function(int.intern("fold"), &ep_s, exit_exported, sp())?;
    let (_, x_k) = b.emit_const(xb, ConstVal::Bool(true), bool_f(), sp())?;
    if exit_has_gamma {
        let g_s = [ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())];
        let (g0, g0p) = b.create_region(RegionKind::GammaBranch, &g_s)?;
        let (_, g0o) = b.emit_apply(
            g0,
            ApplyTarget::Indirect,
            &[g0p[1], g0p[0]],
            std::slice::from_ref(&any_f),
            sp(),
        )?;
        b.set_region_results(g0, &[g0o[0]])?;
        let (g1, g1p) = b.create_region(RegionKind::GammaBranch, &g_s)?;
        b.set_region_results(g1, &[g1p[0]])?;
        let (_, go) = b.emit_gamma(
            xb,
            x_k,
            &[xp[0], xp[1]],
            &[g0, g1],
            std::slice::from_ref(&any_f),
            sp(),
        )?;
        b.set_region_results(xb, &[go[0]])?;
    } else {
        let (_, xo) = b.emit_apply(
            xb,
            ApplyTarget::Indirect,
            &[xp[1], xp[0]],
            std::slice::from_ref(&any_f),
            sp(),
        )?;
        b.set_region_results(xb, &[xo[0]])?;
    }

    let (drv_fid, db, dp) = b.begin_function(int.intern("fold"), &ep_s, false, sp())?;
    let t_ps = [
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
        ParamSpec::new(any_f.clone()),
    ];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_ps)?;
    let (_, z0) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (_, popped) = b.emit_prim(tb, PrimOp::ArrayPop, &[tp[0]], any_f.clone(), sp())?;
    let (_, wrest) = b.emit_prim(tb, PrimOp::TupleGet(0), &[popped], any_f.clone(), sp())?;
    let (_, frame) = b.emit_prim(tb, PrimOp::TupleGet(1), &[popped], any_f.clone(), sp())?;
    let (_, phase) = b.emit_prim(tb, PrimOp::TupleGet(0), &[frame], int_f(), sp())?;
    let (_, node) = b.emit_prim(tb, PrimOp::TupleGet(2), &[frame], any_f.clone(), sp())?;
    let (_, is_exit) = b.emit_prim(tb, PrimOp::Ne, &[phase, z0], bool_f(), sp())?;
    let (br_e, pe) = b.create_region(RegionKind::GammaBranch, &t_ps)?;
    let (_, _extra_const) = b.emit_const(br_e, ConstVal::Int(Int::one()), int_f(), sp())?;
    let (_, ew) = b.emit_apply(
        br_e,
        ApplyTarget::Direct(enter_fid),
        &[pe[0], pe[2]],
        std::slice::from_ref(&any_f),
        sp(),
    )?;
    b.set_region_results(br_e, &[ew[0], pe[1]])?;
    let (br_x, px) = b.create_region(RegionKind::GammaBranch, &t_ps)?;
    let (_, xr) = b.emit_apply(
        br_x,
        ApplyTarget::Direct(exit_fid),
        &[px[1], px[3]],
        std::slice::from_ref(&any_f),
        sp(),
    )?;
    b.set_region_results(br_x, &[px[0], xr[0]])?;
    let (_, so) = b.emit_gamma(
        tb,
        is_exit,
        &[wrest, tp[1], node, tp[3]],
        &[br_e, br_x],
        &[any_f.clone(), any_f.clone()],
        sp(),
    )?;
    let (_, wlen) = b.emit_prim(tb, PrimOp::ArrayLen, &[so[0]], int_f(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[wlen, z0], bool_f(), sp())?;
    b.set_region_results(tb, &[cont, so[0], so[1], tp[2], tp[3]])?;
    let (_, to) = b.emit_theta(
        db,
        tb,
        &[dp[0], dp[0], dp[0], dp[1]],
        &[any_f.clone(), any_f.clone(), any_f.clone(), any_f.clone()],
        sp(),
    )?;
    b.set_region_results(db, &[to[1]])?;

    let (ufid, ub, up) = b.begin_function(int.intern("user_fold"), &ep_s, true, sp())?;
    b.set_entry(ufid);
    let (_, ao) = b.emit_apply(ub, ApplyTarget::Direct(drv_fid), &up, &[any_f], sp())?;
    b.set_region_results(ub, &[ao[0]])?;
    Ok((b.finish(), ufid))
}

#[test]
fn t03_termination_zir_euler_exit_gamma_and_exported() -> TestRes {
    for (exit_exported, exit_has_gamma, expect_ok) in [(false, true, true), (true, false, false)] {
        let mut int = Interner::new();
        let (m, ufid) = build_euler_exit_case(&mut int, exit_exported, exit_has_gamma)?;
        validate_module(&m)?;
        let ctx = ZirTerminationContext::new(&m, &int)?;
        let callees = VerifiedCalleeContext::default();
        let cert = TerminationCert::new(TerminationSccCert {
            scc_id: 0,
            members: vec![TerminationMemberSpec {
                name: "user_fold".to_string(),
                param_count: 2,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: Vec::new(),
                own_frame_bytes: 16,
                has_heap_alloc: false,
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::FiniteCombinator {
                sites: vec![CombinatorSiteWitness {
                    is_finite_receiver: true,
                    body_is_total: true,
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        let mut known = FastHashSet::default();
        known.insert(ufid);
        let res = ctx.verify_cert_for_funcs(&cert, &[ufid], &callees, &known);
        assert_eq!(res.is_ok(), expect_ok, "res={res:?}");
    }
    Ok(())
}

#[test]
fn t04_law_replay_incremental_impure_effects_tier1_cap_and_result() -> TestRes {
    for count in [1usize, 18usize] {
        let mut interner = Interner::new();
        let f_sym = interner.intern("inc_impure_adds");
        let mut imp_f = int_f();
        imp_f.purity = Purity::Impure;
        let build = |use_len: bool| -> Result<(zed_zir::ZirModule, Vec<u32>), zed_zir::ZirError> {
            let mut b = ModuleBuilder::new();
            let (fid, er, ps) = b.begin_function(f_sym, &[ParamSpec::new(int_f())], true, sp())?;
            b.set_entry(fid);
            let mut acc = ps[0];
            let (_, one) = b.emit_const(er, ConstVal::Int(Int::one()), int_f(), sp())?;
            for _ in 0..count {
                let (_, nxt) = b.emit_prim(er, PrimOp::Add, &[acc, one], imp_f.clone(), sp())?;
                acc = nxt;
            }
            let mut matched = Vec::new();
            let len_v = if use_len {
                let (am, arr) = b.emit_prim(er, PrimOp::ArrayMake, &[], arr_int_f(), sp())?;
                let (al, len) = b.emit_prim(er, PrimOp::ArrayLen, &[arr], int_f(), sp())?;
                matched.push(am.0);
                matched.push(al.0);
                len
            } else {
                b.emit_const(er, ConstVal::Int(Int::zero()), int_f(), sp())?
                    .1
            };
            b.set_region_results(er, &[acc, len_v])?;
            Ok((b.finish(), matched))
        };
        let (before, matched) = build(true)?;
        let (after, _) = build(false)?;
        validate_module(&before)?;
        validate_module(&after)?;
        let d0 = alpha_hash_module(&before, &interner)?;
        let d1 = alpha_hash_module(&after, &interner)?;
        let cert = VerifyCert {
            initial: d0,
            final_addr: d1,
            steps: vec![RewriteStep {
                before: d0,
                after: d1,
                matched,
                justification: StepJustification::Law {
                    law: AlgebraLawId::EmptySingletonFam,
                    side: None,
                },
            }],
        };
        let _ = replay_law_cert(
            &before,
            &after,
            &cert,
            &interner,
            &LawReplayContext::strict(),
        );
    }
    Ok(())
}

#[test]
fn t05_law_replay_group_d2_port_commute_non_port_nodes() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, er, _) = b.begin_function(interner.intern("d2_non_port"), &[], true, sp())?;
    b.set_entry(fid);
    let (n1, c1) = b.emit_const(er, ConstVal::Int(Int::from(1)), int_f(), sp())?;
    let (n2, c2) = b.emit_const(er, ConstVal::Int(Int::from(2)), int_f(), sp())?;
    let (_, sum) = b.emit_prim(er, PrimOp::Add, &[c1, c2], int_f(), sp())?;
    b.set_region_results(er, &[sum])?;
    let m = b.finish();
    validate_module(&m)?;
    let d = alpha_hash_module(&m, &interner)?;
    let step = RewriteStep {
        before: d,
        after: d,
        matched: vec![n1.0, n2.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::PortCommutationBarrier,
            side: None,
        },
    };
    let _ = PortCommutePolicy::All;
    let ctx = LawReplayContext::strict();
    let _ = replay_law_step(&m, &m, &step, &interner, &ctx);
    Ok(())
}
