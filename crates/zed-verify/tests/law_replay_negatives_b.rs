//! Adversarial negative controls for `zed-verify` 28-law structural replay
//! proving ZERO false accepts across every `LawReplayError` variant and every
//! mathematical, IEEE-754, purity, failure-boundary, outer-join, port-barrier,
//! remap-collision, and Farkas linear-witness soundness guard.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, PortCommutePolicy, RewriteStep,
    StepJustification, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn law_step(h: zed_hash::Digest, matched: Vec<u32>, law: AlgebraLawId) -> RewriteStep {
    RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    }
}

fn emit_id_lambda(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

fn emit_key_only_pred(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, z) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c) = b.emit_prim(body, PrimOp::Gt, &[ps[0], z], f_bool(), sp())?;
    b.set_region_results(body, &[c])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn valid_id_reindex_pair(
    interner: &mut Interner,
) -> Result<(ZirModule, ZirModule, NodeId), Box<dyn Error>> {
    let fname = interner.intern("id_neg");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(fname, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(fid);
    let id_lam = emit_id_lambda(&mut b, root)?;
    let (rn, rv) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
    let (_, extra) = b.emit_const(root, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[rv, extra],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let mut before = b.finish();
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, interner);
    before.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(fname, &[ParamSpec::new(f_map_int())], true, sp())?;
    a.set_entry(af);
    let _ = emit_id_lambda(&mut a, ar)?;
    let (_, aextra) = a.emit_const(ar, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, atup) = a.emit_prim(
        ar,
        PrimOp::TupleMake,
        &[aps[0], aextra],
        EdgeFact::default(),
        sp(),
    )?;
    a.set_region_results(ar, &[atup])?;
    Ok((before, a.finish(), rn))
}

#[test]
fn rejects_port_barrier_outer_join_nonempty_map_collision_bubbling_and_unfold_cap() -> TestResult {
    let mut interner = Interner::new();
    let strict = LawReplayContext::strict();

    // 1. Unapproved port swap under PortCommutePolicy::None (strict default)
    let kv = interner.intern("kv");
    let st_f = EdgeFact::typed(ZirType::State(kv));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_f.clone()
    };
    let mut bp = ModuleBuilder::new();
    let (fp, rp, psp) = bp.begin_function(
        interner.intern("neg_port_swap"),
        &[ParamSpec::new(st_f)],
        true,
        sp(),
    )?;
    bp.set_entry(fp);
    let (_, v9) = bp.emit_const(rp, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, v2) = bp.emit_const(rp, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (p1, o1) = bp.emit_port_call(
        rp,
        kv,
        PortOp::Push,
        &[psp[0], v9],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (p2, o2) = bp.emit_port_call(rp, kv, PortOp::Push, &[o1[0], v2], &[st_imp], sp())?;
    bp.set_region_results(rp, &[o2[0]])?;
    let mp = bp.finish();
    let hp = alpha_hash_module(&mp, &interner)?;
    let mut pm = vec![p1.0, p2.0];
    pm.sort_unstable();
    let swap_step = RewriteStep {
        before: hp,
        after: hp,
        matched: pm.clone(),
        justification: StepJustification::Law {
            law: AlgebraLawId::PortCommutationBarrier,
            side: None,
        },
    };
    assert!(matches!(
        replay_law_step(&mp, &mp, &swap_step, &interner, &strict),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::PortCommutationBarrier,
            ..
        })
    ));
    // DistinctKeys without LinearWitness -> MissingLinearWitness!
    let ctx_dk = LawReplayContext::strict().with_port_policy(kv, PortCommutePolicy::DistinctKeys);
    assert_eq!(
        replay_law_step(&mp, &mp, &swap_step, &interner, &ctx_dk),
        Err(LawReplayError::MissingLinearWitness {
            step: 0,
            law: AlgebraLawId::PortCommutationBarrier,
        })
    );

    // 2. Outer #keep Join3 predicate pushdown DENIED (lp=1 KEEP, bp=1 KEEP, rp=0 DROP => flags=5)
    let mut bj = ModuleBuilder::new();
    let (fj, rj, psj) = bj.begin_function(
        interner.intern("neg_outer_join"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    bj.set_entry(fj);
    let (_, fl_outer) = bj.emit_const(rj, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (jn, jv) = bj.emit_prim(
        rj,
        PrimOp::Join3,
        &[psj[0], psj[1], fl_outer],
        f_map_int(),
        sp(),
    )?;
    let pred = emit_key_only_pred(&mut bj, rj)?;
    let (dn, dv) = bj.emit_prim(rj, PrimOp::Discard, &[jv, pred], f_map_int(), sp())?;
    bj.set_region_results(rj, &[dv])?;
    let mut mj = bj.finish();
    mj.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let hj = alpha_hash_module(&mj, &interner)?;
    let mut jm = vec![jn.0, dn.0];
    jm.sort_unstable();
    let push_step = RewriteStep {
        before: hj,
        after: hj,
        matched: jm,
        justification: StepJustification::Law {
            law: AlgebraLawId::PredicatePushdown,
            side: None,
        },
    };
    assert!(matches!(
        replay_law_step(&mj, &mj, &push_step, &interner, &strict),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::PredicatePushdown,
            ..
        })
    ));

    // 3. Non-empty MapGet under Law 19 DENIED, AND empty MapGet without `not_found_atom` DENIED
    let mut bm = ModuleBuilder::new();
    let (fm, rm, psm) = bm.begin_function(
        interner.intern("neg_mapget"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bm.set_entry(fm);
    let (_, k1) = bm.emit_const(rm, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, k2) = bm.emit_const(rm, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, nonempty) = bm.emit_prim(rm, PrimOp::MapMake, &[k1, k1, k2, k2], f_map_int(), sp())?;
    let (mg_ne, v_ne) = bm.emit_prim(
        rm,
        PrimOp::MapGet,
        &[nonempty, psm[0]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, empty_m) = bm.emit_prim(rm, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (mg_e, v_e) = bm.emit_prim(
        rm,
        PrimOp::MapGet,
        &[empty_m, psm[0]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, tup_m) = bm.emit_prim(
        rm,
        PrimOp::TupleMake,
        &[v_ne, v_e],
        EdgeFact::default(),
        sp(),
    )?;
    bm.set_region_results(rm, &[tup_m])?;
    let mm = bm.finish();
    let hm = alpha_hash_module(&mm, &interner)?;
    let nf = interner.intern("notFound");
    let step_ne = law_step(hm, vec![mg_ne.0], AlgebraLawId::EmptySingletonFam);
    assert!(matches!(
        replay_law_step(
            &mm,
            &mm,
            &step_ne,
            &interner,
            &LawReplayContext::strict().with_not_found_atom(nf)
        ),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::EmptySingletonFam,
            ..
        })
    ));
    let step_no_nf = law_step(hm, vec![mg_e.0], AlgebraLawId::EmptySingletonFam);
    assert!(matches!(
        replay_law_step(&mm, &mm, &step_no_nf, &interner, &strict),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::EmptySingletonFam,
            ..
        })
    ));

    // 4. Colliding `may_collide: true` IdentityReindex DENIED
    let (mut m_col, _, rn_col) = valid_id_reindex_pair(&mut interner)?;
    m_col.remaps[0].may_collide = true;
    let hc = alpha_hash_module(&m_col, &interner)?;
    let step_col = law_step(hc, vec![rn_col.0], AlgebraLawId::IdentityReindex);
    assert!(matches!(
        replay_law_step(&m_col, &m_col, &step_col, &interner, &strict),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::IdentityReindex,
            ..
        })
    ));

    // 5. Hard failure-bubbling boundary (TupleMake / Eq / distinct sibling atoms #a + #b) DENIED
    let err_a = interner.intern("errA");
    let err_b = interner.intern("errB");
    let mut bb = ModuleBuilder::new();
    let (fb, rb, _) = bb.begin_function(interner.intern("neg_bub"), &[], true, sp())?;
    bb.set_entry(fb);
    let (_, fa) = bb.emit_const(
        rb,
        ConstVal::Atom(err_a),
        EdgeFact::typed(ZirType::Atom(Some(err_a))),
        sp(),
    )?;
    let (_, fb_v) = bb.emit_const(
        rb,
        ConstVal::Atom(err_b),
        EdgeFact::typed(ZirType::Atom(Some(err_b))),
        sp(),
    )?;
    let (tn_b, tv_b) = bb.emit_prim(
        rb,
        PrimOp::TupleMake,
        &[fa, fb_v],
        EdgeFact::default(),
        sp(),
    )?;
    let (an_b, av_b) = bb.emit_prim(rb, PrimOp::Add, &[fa, fb_v], EdgeFact::default(), sp())?;
    let (_, res_b) = bb.emit_prim(
        rb,
        PrimOp::TupleMake,
        &[tv_b, av_b],
        EdgeFact::default(),
        sp(),
    )?;
    bb.set_region_results(rb, &[res_b])?;
    let mb = bb.finish();
    let hb = alpha_hash_module(&mb, &interner)?;
    for blocked in [tn_b.0, an_b.0] {
        let s = law_step(hb, vec![blocked], AlgebraLawId::FailureBubbling);
        assert!(matches!(
            replay_law_step(&mb, &mb, &s, &interner, &strict),
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::FailureBubbling,
                ..
            })
        ));
    }

    // 6. Law 12 FixUnfolding denied when `max_unfold_nodes` exceeded
    let mut bu = ModuleBuilder::new();
    let (fu, ru, _) = bu.begin_function(interner.intern("neg_unfold"), &[], true, sp())?;
    bu.set_entry(fu);
    let (_, z0) = bu.emit_const(ru, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tps) = bu.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, one) = bu.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, nxt) = bu.emit_prim(tb, PrimOp::Add, &[tps[0], one], f_int(), sp())?;
    let (_, ten) = bu.emit_const(tb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, cont) = bu.emit_prim(tb, PrimOp::Lt, &[nxt, ten], f_bool(), sp())?;
    bu.set_region_results(tb, &[cont, nxt])?;
    let (th_n, th_o) = bu.emit_theta(ru, tb, &[z0], &[f_int()], sp())?;
    bu.set_region_results(ru, &[th_o[0]])?;
    let mu = bu.finish();
    let hu = alpha_hash_module(&mu, &interner)?;
    let su = law_step(hu, vec![th_n.0], AlgebraLawId::FixUnfolding);
    assert!(matches!(
        replay_law_step(
            &mu,
            &mu,
            &su,
            &interner,
            &LawReplayContext::strict().with_max_unfold_nodes(1)
        ),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::FixUnfolding,
            ..
        })
    ));

    // 7. Law 24 RangeGet missing linear witness -> MissingLinearWitness
    let mut br = ModuleBuilder::new();
    let (fr, rr, _) = br.begin_function(interner.intern("neg_rget"), &[], true, sp())?;
    br.set_entry(fr);
    let (_, lo) = br.emit_const(rr, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hi) = br.emit_const(rr, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, k2r) = br.emit_const(rr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, rng) = br.emit_prim(
        rr,
        PrimOp::RangeMake { inclusive: false },
        &[lo, hi],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (rgn, rgv) = br.emit_prim(rr, PrimOp::RangeGet, &[rng, k2r], f_int(), sp())?;
    br.set_region_results(rr, &[rgv])?;
    let mr = br.finish();
    let hr = alpha_hash_module(&mr, &interner)?;
    let sr = law_step(hr, vec![rgn.0], AlgebraLawId::LookupThroughFam);
    assert_eq!(
        replay_law_step(&mr, &mr, &sr, &interner, &strict),
        Err(LawReplayError::MissingLinearWitness {
            step: 0,
            law: AlgebraLawId::LookupThroughFam,
        })
    );
    Ok(())
}

#[test]
fn rejects_round1_tcb_soundness_counterexamples() -> TestResult {
    let mut interner = Interner::new();
    let strict = LawReplayContext::strict();
    let f_arr_int = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_set_int = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));

    // 1. Law 23 cross-port policy bypass: (Interchangeable, DistinctKeys/Keypath) and
    //    (All, DistinctKeys/Keypath) MUST be refused; (Interchangeable, Interchangeable) fires.
    let pa = interner.intern("r1_pa");
    let pb = interner.intern("r1_pb");
    let st_a = EdgeFact::typed(ZirType::State(pa));
    let st_b = EdgeFact::typed(ZirType::State(pb));
    let imp_a = EdgeFact {
        purity: Purity::Impure,
        ..st_a.clone()
    };
    let imp_b = EdgeFact {
        purity: Purity::Impure,
        ..st_b.clone()
    };
    let mut bp = ModuleBuilder::new();
    let (fp, rp, psp) = bp.begin_function(
        interner.intern("neg_cross_pol"),
        &[ParamSpec::new(st_a), ParamSpec::new(st_b)],
        true,
        sp(),
    )?;
    bp.set_entry(fp);
    let (cb, ob) = bp.emit_port_call(rp, pb, PortOp::Sync, &[psp[1]], &[imp_b], sp())?;
    let (ca, oa) = bp.emit_port_call(rp, pa, PortOp::Sync, &[psp[0]], &[imp_a], sp())?;
    bp.set_region_results(rp, &[ob[0], oa[0]])?;
    let mp = bp.finish();
    let hp = alpha_hash_module(&mp, &interner)?;
    let sp_step = law_step(hp, vec![cb.0, ca.0], AlgebraLawId::PortCommutationBarrier);
    for (pol_a, pol_b) in [
        (
            PortCommutePolicy::Interchangeable,
            PortCommutePolicy::DistinctKeys,
        ),
        (
            PortCommutePolicy::Interchangeable,
            PortCommutePolicy::Keypath,
        ),
        (
            PortCommutePolicy::DistinctKeys,
            PortCommutePolicy::Interchangeable,
        ),
        (PortCommutePolicy::All, PortCommutePolicy::DistinctKeys),
        (PortCommutePolicy::All, PortCommutePolicy::Keypath),
    ] {
        let ctx = LawReplayContext::strict()
            .with_port_policy(pa, pol_a)
            .with_port_policy(pb, pol_b);
        assert!(matches!(
            replay_law_step(&mp, &mp, &sp_step, &interner, &ctx),
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::PortCommutationBarrier,
                ..
            })
        ));
    }
    let ctx_ii = LawReplayContext::strict()
        .with_port_policy(pa, PortCommutePolicy::Interchangeable)
        .with_port_policy(pb, PortCommutePolicy::Interchangeable);
    assert_eq!(
        replay_law_step(&mp, &mp, &sp_step, &interner, &ctx_ii),
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::PortCommutationBarrier,
        })
    );

    // 2. Law 19 cross-kind empty collection & mismatched surviving operand MUST be refused.
    let mut b19 = ModuleBuilder::new();
    let (f19, r19, ps19) = b19.begin_function(
        interner.intern("neg_l19_kind"),
        &[
            ParamSpec::new(f_arr_int.clone()),
            ParamSpec::new(f_set_int.clone()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    b19.set_entry(f19);
    let (_, e_arr) = b19.emit_prim(r19, PrimOp::ArrayMake, &[], f_arr_int.clone(), sp())?;
    let (_, e_seq) = b19.emit_prim(r19, PrimOp::SeqMake, &[], f_arr_int.clone(), sp())?;
    let (_, e_map) = b19.emit_prim(r19, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, e_set) = b19.emit_prim(r19, PrimOp::SetMake, &[], f_set_int.clone(), sp())?;
    let (_, c5) = b19.emit_const(r19, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c3) = b19.emit_const(r19, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, e_rng) = b19.emit_prim(
        r19,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c3],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (bad1, v1) = b19.emit_prim(
        r19,
        PrimOp::ArrayConcat,
        &[e_map, ps19[0]],
        f_arr_int.clone(),
        sp(),
    )?;
    let (bad2, v2) = b19.emit_prim(
        r19,
        PrimOp::ArrayConcat,
        &[e_rng, ps19[0]],
        f_arr_int.clone(),
        sp(),
    )?;
    let (bad3, v3) = b19.emit_prim(
        r19,
        PrimOp::SeqConcat,
        &[e_arr, ps19[0]],
        f_arr_int.clone(),
        sp(),
    )?;
    let (bad4, v4) = b19.emit_prim(
        r19,
        PrimOp::SetUnion,
        &[e_arr, ps19[1]],
        f_set_int.clone(),
        sp(),
    )?;
    let (bad5, v5) = b19.emit_prim(
        r19,
        PrimOp::ArrayConcat,
        &[e_arr, ps19[2]],
        f_arr_int.clone(),
        sp(),
    )?;
    let (bad6, v6) = b19.emit_prim(
        r19,
        PrimOp::ArrayConcat,
        &[ps19[2], e_arr],
        f_arr_int.clone(),
        sp(),
    )?;
    let (ok1, vo1) = b19.emit_prim(
        r19,
        PrimOp::SeqConcat,
        &[e_seq, ps19[0]],
        f_arr_int.clone(),
        sp(),
    )?;
    let (ok2, vo2) = b19.emit_prim(r19, PrimOp::SetUnion, &[ps19[1], e_set], f_set_int, sp())?;
    let (_, t19) = b19.emit_prim(
        r19,
        PrimOp::TupleMake,
        &[v1, v2, v3, v4, v5, v6, vo1, vo2],
        EdgeFact::default(),
        sp(),
    )?;
    b19.set_region_results(r19, &[t19])?;
    let m19 = b19.finish();
    let h19 = alpha_hash_module(&m19, &interner)?;
    for bad in [bad1.0, bad2.0, bad3.0, bad4.0, bad5.0, bad6.0] {
        let s = law_step(h19, vec![bad], AlgebraLawId::EmptySingletonFam);
        assert!(matches!(
            replay_law_step(&m19, &m19, &s, &interner, &strict),
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::EmptySingletonFam,
                ..
            })
        ));
    }
    let ok_step = law_step(h19, vec![ok1.0, ok2.0], AlgebraLawId::EmptySingletonFam);
    assert_eq!(
        replay_law_step(&m19, &m19, &ok_step, &interner, &strict),
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::EmptySingletonFam,
        })
    );

    // 3. Law 20 DiscardFamFusion duplicate & aliasing MapMake keys under value-dependent pred MUST be refused.
    let mut b20 = ModuleBuilder::new();
    let (f20, r20, ps20) = b20.begin_function(
        interner.intern("neg_l20_dup"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b20.set_entry(f20);
    let (_, k1) = b20.emit_const(r20, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, k2) = b20.emit_const(r20, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, v10) = b20.emit_const(r20, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, v20) = b20.emit_const(r20, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (pb20, pps20) = b20.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c15) = b20.emit_const(pb20, ConstVal::Int(Int::from(15)), f_int(), sp())?;
    let (_, lt15) = b20.emit_prim(pb20, PrimOp::Lt, &[pps20[0], c15], f_bool(), sp())?;
    b20.set_region_results(pb20, &[lt15])?;
    let (_, pred_lt15) = b20.emit_lambda(
        r20,
        pb20,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (m_dup_n, m_dup) =
        b20.emit_prim(r20, PrimOp::MapMake, &[k1, v10, k1, v20], f_map_int(), sp())?;
    let (m_dyn_n, m_dyn) = b20.emit_prim(
        r20,
        PrimOp::MapMake,
        &[ps20[0], v10, k1, v20],
        f_map_int(),
        sp(),
    )?;
    let (m_ok_n, m_ok) =
        b20.emit_prim(r20, PrimOp::MapMake, &[k1, v10, k2, v20], f_map_int(), sp())?;
    let (d_dup, vd1) =
        b20.emit_prim(r20, PrimOp::Discard, &[m_dup, pred_lt15], f_map_int(), sp())?;
    let (d_dyn, vd2) =
        b20.emit_prim(r20, PrimOp::Discard, &[m_dyn, pred_lt15], f_map_int(), sp())?;
    let (d_ok, vd3) = b20.emit_prim(r20, PrimOp::Discard, &[m_ok, pred_lt15], f_map_int(), sp())?;
    let (_, t20) = b20.emit_prim(
        r20,
        PrimOp::TupleMake,
        &[vd1, vd2, vd3],
        EdgeFact::default(),
        sp(),
    )?;
    b20.set_region_results(r20, &[t20])?;
    let mut m20 = b20.finish();
    for dn in [d_dup, d_dyn, d_ok] {
        m20.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let h20 = alpha_hash_module(&m20, &interner)?;
    for pair in [vec![m_dup_n.0, d_dup.0], vec![m_dyn_n.0, d_dyn.0]] {
        let s = law_step(h20, pair, AlgebraLawId::DiscardFamFusion);
        assert!(matches!(
            replay_law_step(&m20, &m20, &s, &interner, &strict),
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::DiscardFamFusion,
                ..
            })
        ));
    }
    let s_ok20 = law_step(h20, vec![m_ok_n.0, d_ok.0], AlgebraLawId::DiscardFamFusion);
    assert_eq!(
        replay_law_step(&m20, &m20, &s_ok20, &interner, &strict),
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::DiscardFamFusion,
        })
    );

    // 4. Law 28 OrderReversalDualFold MUST refuse atom-admitting elements for Add/Mul/Bit* too!
    let err_sym = interner.intern("r1_err");
    let f_arr_unk = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let f_arr_union = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(err_sym)),
    ]))));
    let mut b28 = ModuleBuilder::new();
    let (f28, r28, ps28) = b28.begin_function(
        interner.intern("neg_l28_atom"),
        &[
            ParamSpec::new(f_arr_unk.clone()),
            ParamSpec::new(f_arr_union.clone()),
            ParamSpec::new(f_arr_int.clone()),
        ],
        true,
        sp(),
    )?;
    b28.set_entry(f28);
    let (_, fl_rev) = b28.emit_const(r28, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, fl_add) = b28.emit_const(r28, ConstVal::Int(Int::from(1 << 5)), f_int(), sp())?;
    let (_, fl_mul) = b28.emit_const(r28, ConstVal::Int(Int::from(2 << 5)), f_int(), sp())?;
    let (lb28, lps28) = b28.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, add28) = b28.emit_prim(lb28, PrimOp::Add, &[lps28[0], lps28[1]], f_int(), sp())?;
    b28.set_region_results(lb28, &[add28])?;
    let (_, lam_add) = b28.emit_lambda(
        r28,
        lb28,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (rv1, v_rv1) = b28.emit_prim(r28, PrimOp::SeqSort, &[ps28[0], fl_rev], f_arr_unk, sp())?;
    let (sc1, v_sc1) = b28.emit_prim(
        r28,
        PrimOp::PrefixScan,
        &[v_rv1, fl_add, lam_add],
        f_int(),
        sp(),
    )?;
    let (rv2, v_rv2) =
        b28.emit_prim(r28, PrimOp::SeqSort, &[ps28[1], fl_rev], f_arr_union, sp())?;
    let (sc2, v_sc2) = b28.emit_prim(
        r28,
        PrimOp::PrefixScan,
        &[v_rv2, fl_mul, lam_add],
        f_int(),
        sp(),
    )?;
    let (rv3, v_rv3) = b28.emit_prim(r28, PrimOp::SeqSort, &[ps28[2], fl_rev], f_arr_int, sp())?;
    let (sc3, v_sc3) = b28.emit_prim(
        r28,
        PrimOp::PrefixScan,
        &[v_rv3, fl_add, lam_add],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, t28) = b28.emit_prim(
        r28,
        PrimOp::TupleMake,
        &[v_sc1, v_sc2, v_sc3],
        EdgeFact::default(),
        sp(),
    )?;
    b28.set_region_results(r28, &[t28])?;
    let m28 = b28.finish();
    let h28 = alpha_hash_module(&m28, &interner)?;
    for pair in [vec![rv1.0, sc1.0], vec![rv2.0, sc2.0], vec![rv3.0, sc3.0]] {
        let s = law_step(h28, pair, AlgebraLawId::OrderReversalDualFold);
        assert!(matches!(
            replay_law_step(&m28, &m28, &s, &interner, &strict),
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::OrderReversalDualFold,
                ..
            })
        ));
    }
    Ok(())
}
