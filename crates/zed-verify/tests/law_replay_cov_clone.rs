//! Core edge-branch, purity-classification, monoid, cloning, compaction, and
//! port-barrier tests for `zed-verify` 28-law structural replay.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, PortCommutePolicy, RewriteStep,
    StepJustification, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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
fn f_arr(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ty)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn id_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_id_lam(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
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

fn assert_fires(
    m: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    assert_eq!(
        replay_law_step(m, m, &step, interner, ctx),
        Err(LawReplayError::ReplayHashMismatch { step: 0, law })
    );
    Ok(())
}

fn assert_refused(
    m: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    assert!(matches!(
        replay_law_step(m, m, &step, interner, ctx),
        Err(LawReplayError::SideConditionFailed { law: l, .. }) if l == law
    ));
    Ok(())
}

#[test]
fn cov_clone_compact_and_ports_edges() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    let tag = interner.intern("e1");

    // 1. Real 2-hop substitution chain in ONE batch (flatten_subst L75/84-93):
    //    Law 27 runs sort_bijection_cancel FIRST (`s_out -> r2_out`) THEN inverse_reindex_cancel
    //    (`r2_out -> psc[0]`), plus a second alias `s2_out -> r2_out` hitting `done[ci]`!
    //    AND DeadPruning with dead keypath source & dead DynamicKey (remap_metadata L419/430-431)!
    let mut bc = ModuleBuilder::new();
    let (fc, rc, psc) = bc.begin_function(
        interner.intern("comp_chain"),
        &[ParamSpec::new(f_arr(ZirType::Int)), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bc.set_entry(fc);
    let (_, fl_elide) = bc.emit_const(rc, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let id_c = emit_id_lam(&mut bc, rc)?;
    let (r1, rv1) = bc.emit_prim(
        rc,
        PrimOp::Reindex,
        &[psc[0], id_c],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r2, rv2) = bc.emit_prim(rc, PrimOp::Reindex, &[rv1, id_c], f_arr(ZirType::Int), sp())?;
    let (s1, v1) = bc.emit_prim(
        rc,
        PrimOp::SeqSort,
        &[rv2, fl_elide],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (s2, v2) = bc.emit_prim(
        rc,
        PrimOp::SeqSort,
        &[rv2, fl_elide],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (dead_n, dead_v) = bc.emit_prim(rc, PrimOp::Add, &[psc[1], fl_elide], f_int(), sp())?;
    let (_, lv1) = bc.emit_prim(rc, PrimOp::Add, &[psc[1], fl_elide], f_int(), sp())?;
    let (_, lv2) = bc.emit_prim(rc, PrimOp::Add, &[lv1, fl_elide], f_int(), sp())?;
    let (_, lv3) = bc.emit_prim(rc, PrimOp::Add, &[lv2, fl_elide], f_int(), sp())?;
    let (_, tc_out) = bc.emit_prim(
        rc,
        PrimOp::TupleMake,
        &[v1, v2, lv3],
        EdgeFact::default(),
        sp(),
    )?;
    bc.set_region_results(rc, &[tc_out])?;
    let mut mc = bc.finish();
    let make_aff = |slope: i64, offset: i64| {
        let mut c = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(slope),
                offset: Int::from(offset),
            },
            sub_witnesses: Vec::new(),
        };
        c.digest = alpha_hash_cert(&c, &interner);
        c
    };
    for (node, cert) in [(r1, make_aff(1, 3)), (r2, make_aff(1, -3))] {
        mc.remaps.push(NodeRemapInfo {
            node,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    mc.keypaths.push(ValueKeyPath {
        value: lv1,
        source: Some(psc[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(tag)]),
        origin: OriginDescriptor::synthetic(),
    });
    mc.keypaths.push(ValueKeyPath {
        value: lv2,
        source: Some(dead_v),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(tag)]),
        origin: OriginDescriptor::synthetic(),
    });
    mc.keypaths.push(ValueKeyPath::root(
        lv3,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(dead_v)]),
        OriginDescriptor::synthetic(),
    ));
    assert_fires(
        &mc,
        AlgebraLawId::RankPassBijection,
        vec![r1.0, r2.0, s1.0, s2.0],
        &interner,
        &ctx,
    )?;
    let _ = dead_n;

    // 2. Clone edges: inline_region_into with LoadParam + Return + Theta + Reindex(NodeRemapInfo)
    //    + ElseHandle with default_arm
    let mut bcl = ModuleBuilder::new();
    let (fcl, rcl, pscl) = bcl.begin_function(
        interner.intern("clone_edges"),
        &[ParamSpec::new(f_arr(ZirType::Int)), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bcl.set_entry(fcl);
    let (lb, lps) = bcl.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_arr(ZirType::Int)), ParamSpec::new(f_int())],
    )?;
    let (_, lp0) = bcl.emit_load_param(lb, 0, f_arr(ZirType::Int), sp())?;
    let id_in = emit_id_lam(&mut bcl, lb)?;
    let (re_in, _) = bcl.emit_prim(
        lb,
        PrimOp::Reindex,
        &[lp0, id_in],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (tb, tps) = bcl.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, bf) = bcl.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    bcl.set_region_results(tb, &[bf, tps[0]])?;
    let (_, tho) = bcl.emit_theta(lb, tb, &[lps[1]], &[f_int()], sp())?;
    let (eb, _) = bcl.create_region(RegionKind::ElseBody, &[])?;
    bcl.set_region_results(eb, &[tho[0]])?;
    let (edef, _) = bcl.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    bcl.set_region_results(edef, &[tho[0]])?;
    let (_, eho) = bcl.emit_else_handle(lb, eb, &[], Some(edef), &[], &[f_int()], sp())?;
    let (_, bf_th) = bcl.emit_const(lb, ConstVal::Bool(false), f_bool(), sp())?;
    bcl.emit_return(lb, &[bf_th, lps[0], eho[0]], sp())?;
    bcl.set_region_results(lb, &[bf_th, lps[0], eho[0]])?;
    let (th_outer, th_o) = bcl.emit_theta(
        rcl,
        lb,
        &[pscl[0], pscl[1]],
        &[f_arr(ZirType::Int), f_int()],
        sp(),
    )?;
    bcl.set_region_results(rcl, &[th_o[1]])?;
    let mut mcl = bcl.finish();
    mcl.remaps.push(NodeRemapInfo {
        node: re_in,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert(&interner)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert_fires(
        &mcl,
        AlgebraLawId::SingletonFold,
        vec![th_outer.0],
        &interner,
        &ctx,
    )?;

    // 3. region_tree_uses_any (Gamma + ElseHandle w/ arm & default_arm + direct results use)
    let mut bp2 = ModuleBuilder::new();
    let (fp2, rp2, psp2) = bp2.begin_function(
        interner.intern("uses_any"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    bp2.set_entry(fp2);
    let (_, jfl) = bp2.emit_const(rp2, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (jn, jv) = bp2.emit_prim(
        rp2,
        PrimOp::Join3,
        &[psp2[0], psp2[1], jfl],
        f_map_int(),
        sp(),
    )?;
    let (pb, pps) = bp2.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, bt_p) = bp2.emit_const(pb, ConstVal::Bool(true), f_bool(), sp())?;
    let (gb0, _) = bp2.create_region(RegionKind::GammaBranch, &[])?;
    bp2.set_region_results(gb0, &[bt_p])?;
    let (gb1, _) = bp2.create_region(RegionKind::GammaBranch, &[])?;
    bp2.set_region_results(gb1, &[bt_p])?;
    let (_, go) = bp2.emit_gamma(pb, bt_p, &[], &[gb0, gb1], &[f_bool()], sp())?;
    let (eb2, _) = bp2.create_region(RegionKind::ElseBody, &[])?;
    bp2.set_region_results(eb2, &[go[0]])?;
    let (eh_a, _) = bp2.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    bp2.set_region_results(eh_a, &[bt_p])?;
    let (eh_d, _) = bp2.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    bp2.set_region_results(eh_d, &[bt_p])?;
    let (_, eo2) = bp2.emit_else_handle(
        pb,
        eb2,
        &[ElseArm {
            atom: tag,
            handler: eh_a,
        }],
        Some(eh_d),
        &[],
        &[f_bool()],
        sp(),
    )?;
    let _ = pps[0];
    bp2.set_region_results(pb, &[eo2[0]])?;
    let (_, pred_ok) = bp2.emit_lambda(
        rp2,
        pb,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (pb_bad, pps_b) = bp2.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
    )?;
    bp2.set_region_results(pb_bad, &[pps_b[1]])?;
    let (_, pred_bad) = bp2.emit_lambda(
        rp2,
        pb_bad,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Bool],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let pred_1arg = emit_id_lam(&mut bp2, rp2)?;
    let (dn_ok, v_ok) = bp2.emit_prim(rp2, PrimOp::Discard, &[jv, pred_ok], f_map_int(), sp())?;
    let (dn_bad, v_bad) =
        bp2.emit_prim(rp2, PrimOp::Discard, &[jv, pred_bad], f_map_int(), sp())?;
    let (dn_1, v_1) = bp2.emit_prim(rp2, PrimOp::Discard, &[jv, pred_1arg], f_map_int(), sp())?;
    let (_, t22) = bp2.emit_prim(
        rp2,
        PrimOp::TupleMake,
        &[v_ok, v_bad, v_1],
        EdgeFact::default(),
        sp(),
    )?;
    bp2.set_region_results(rp2, &[t22])?;
    let mut mp2 = bp2.finish();
    for dn in [dn_ok, dn_bad, dn_1] {
        mp2.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    assert_fires(
        &mp2,
        AlgebraLawId::PredicatePushdown,
        vec![jn.0, dn_ok.0],
        &interner,
        &ctx,
    )?;
    assert_refused(
        &mp2,
        AlgebraLawId::PredicatePushdown,
        vec![jn.0, dn_bad.0],
        &interner,
        &ctx,
    )?;
    assert_refused(
        &mp2,
        AlgebraLawId::PredicatePushdown,
        vec![jn.0, dn_1.0],
        &interner,
        &ctx,
    )?;

    // 4. Port commutation edges (Law 23 & monoid.rs port/linear helpers)
    let pa = interner.intern("pa");
    let pb_s = interner.intern("pb");
    let st_a = EdgeFact::typed(ZirType::State(pa));
    let st_b = EdgeFact::typed(ZirType::State(pb_s));
    let imp_a = EdgeFact {
        purity: Purity::Impure,
        ..st_a.clone()
    };
    let imp_b = EdgeFact {
        purity: Purity::Impure,
        ..st_b.clone()
    };
    let mut bpt = ModuleBuilder::new();
    let (fpt, rpt, pspt) = bpt.begin_function(
        interner.intern("ports_edges"),
        &[
            ParamSpec::new(st_a.clone()),
            ParamSpec::new(st_b),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    bpt.set_entry(fpt);
    let (_, k3) = bpt.emit_const(rpt, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, k8) = bpt.emit_const(rpt, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, k5) = bpt.emit_const(rpt, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, kp_dyn) = bpt.emit_const(rpt, ConstVal::Int(Int::from(11)), f_int(), sp())?;
    let (_, kp_fld) = bpt.emit_const(rpt, ConstVal::Int(Int::from(12)), f_int(), sp())?;
    let (_, kp_emp) = bpt.emit_const(rpt, ConstVal::Int(Int::from(13)), f_int(), sp())?;
    let (_, tup_nc) = bpt.emit_prim(
        rpt,
        PrimOp::TupleMake,
        &[pspt[2]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, tup_e) = bpt.emit_prim(rpt, PrimOp::TupleMake, &[], EdgeFact::default(), sp())?;
    let (x1, xo1) = bpt.emit_port_call(rpt, pb_s, PortOp::Sync, &[pspt[1]], &[imp_b], sp())?;
    let (x2, xo2) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Sync,
        &[pspt[0]],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (sr1, sro1) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Sync,
        &[xo2[0]],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (sr2, sro2) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Read,
        &[sro1[0]],
        &[f_int(), imp_a.clone()],
        sp(),
    )?;
    let (dk_a, dko1) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[sro2[1], k3],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (dk_b, dko2) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[dko1[0], k8],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (eq_a, eqo1) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[dko2[0], k5],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (eq_b, eqo2) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[eqo1[0], k5],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (nc_a, nco1) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[eqo2[0], k3],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (nc_b, nco2) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[nco1[0], tup_nc],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (nc_c, nco3) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[nco2[0], pspt[2]],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (nc_e, nco4) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[nco3[0], tup_e],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (km_a, kmo1) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[nco4[0], kp_dyn],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (km_b, kmo2) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[kmo1[0], kp_fld],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (ke_a, keo1) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[kmo2[0], kp_emp],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (ke_b, keo2) = bpt.emit_port_call(
        rpt,
        pa,
        PortOp::Push,
        &[keo1[0], kp_fld],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (nl_b, nl_ps) = bpt.create_region(RegionKind::Lambda, &[ParamSpec::new(st_a)])?;
    let (nl1, nlo1) = bpt.emit_port_call(
        nl_b,
        pa,
        PortOp::Sync,
        &[nl_ps[0]],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (nl2, nlo2) =
        bpt.emit_port_call(nl_b, pa, PortOp::Read, &[nlo1[0]], &[f_int(), imp_a], sp())?;
    bpt.set_region_results(nl_b, &[nlo2[1]])?;
    let (_, _) = bpt.emit_lambda(rpt, nl_b, 1, 1, &[], EdgeFact::default(), sp())?;
    bpt.set_region_results(rpt, &[xo1[0], keo2[0]])?;
    let mut mpt = bpt.finish();
    mpt.keypaths.push(ValueKeyPath::root(
        kp_dyn,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(k3)]),
        OriginDescriptor::synthetic(),
    ));
    mpt.keypaths.push(ValueKeyPath::root(
        kp_fld,
        KeyPath::from_steps(vec![KeyStep::Field(tag)]),
        OriginDescriptor::synthetic(),
    ));
    mpt.keypaths.push(ValueKeyPath::root(
        kp_emp,
        KeyPath::from_steps(Vec::new()),
        OriginDescriptor::synthetic(),
    ));
    assert_fires(
        &mpt,
        AlgebraLawId::PortCommutationBarrier,
        vec![sr1.0, sr2.0, nl1.0, nl2.0],
        &interner,
        &LawReplayContext::strict().with_port_policy(pa, PortCommutePolicy::All),
    )?;
    assert_refused(
        &mpt,
        AlgebraLawId::PortCommutationBarrier,
        vec![x1.0, x2.0],
        &interner,
        &LawReplayContext::strict().with_port_policy(pa, PortCommutePolicy::All),
    )?;
    let ctx_dk = LawReplayContext::strict().with_port_policy(pa, PortCommutePolicy::DistinctKeys);
    for pair in [
        vec![sr1.0, sr2.0],
        vec![dk_a.0, dk_b.0],
        vec![eq_a.0, eq_b.0],
        vec![nc_a.0, nc_b.0],
        vec![nc_b.0, nc_c.0],
        vec![nc_c.0, nc_e.0],
        vec![nc_e.0, km_a.0],
    ] {
        assert_refused(
            &mpt,
            AlgebraLawId::PortCommutationBarrier,
            pair,
            &interner,
            &ctx_dk,
        )?;
    }
    let ctx_kp = LawReplayContext::strict().with_port_policy(pa, PortCommutePolicy::Keypath);
    for pair in [
        vec![sr1.0, sr2.0],
        vec![nc_a.0, nc_b.0],
        vec![km_a.0, km_b.0],
        vec![ke_a.0, ke_b.0],
    ] {
        assert_refused(
            &mpt,
            AlgebraLawId::PortCommutationBarrier,
            pair,
            &interner,
            &ctx_kp,
        )?;
    }
    Ok(())
}
