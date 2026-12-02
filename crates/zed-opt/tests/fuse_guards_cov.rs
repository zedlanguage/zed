//! Targeted soundness-guard, role-rejection, multi-sweep `final_fused`
//! tracking, orphan-pruning, and High-ZIR edge-case tests for `R3-03a2/weld-fuse`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{FuseConfig, fuse_module};
use zed_span::Span;
use zed_verify::{BuilderKind, validate_verify_cert};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, ck], f_int(), sp())?;
    let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, p])?;
    let (_, t) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[t[1]])?;
    let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(g[0])
}

fn emit_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    init_n: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, iv) = b.emit_const(rid, ConstVal::Int(Int::from(init_n)), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[iv])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, t) = b.emit_theta(lb, tb, &[z, iv], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[t[1]])?;
    let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok(g[0])
}

#[test]
fn multi_sweep_superseded_final_fused_and_prune_impure_edge() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 3-sweep fusion:
    //   Sweep 1 (Horizontal): fuses s1 + s2 over mid -> H
    //   Sweep 2 (Merger vertical): deforests mid + H -> H's final_fused becomes None!
    //   Sweep 3 (Appender vertical): fuses m2 -> m3, iterating plans where H.final_fused is None!
    // Also attach an Impure constant + ConstKey keypath to exercise prune.rs pure_outs=false + ConstKey!
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let mid = emit_map(&mut b, rid, ps[0], 1)?;
    let s1 = emit_sum(&mut b, rid, mid, 0)?;
    let s2 = emit_sum(&mut b, rid, mid, 7)?; // non-identity init=7 covers analyze_roles:402!
    let m2 = emit_map(&mut b, rid, ps[1], 2)?;
    let m3 = emit_map(&mut b, rid, m2, 3)?;
    let (_, tup) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[s1, s2, m3],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(rid, &[tup])?;
    let mut m = b.finish();
    m.keypaths.push(ValueKeyPath::root(
        tup,
        KeyPath::from_steps(vec![KeyStep::ConstKey(ConstVal::Int(Int::zero()))]),
        OriginDescriptor::synthetic(),
    ));
    let res = fuse_module(&m, &interner, &FuseConfig::release())?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(res.plans.iter().any(|p| p.final_fused.is_none()));
    assert!(res.plans.iter().any(|p| p.builder == BuilderKind::Appender));
    assert!(res.plans.iter().any(|p| p.builder == BuilderKind::Merger));
    Ok(())
}

#[test]
fn guard_rejections_high_zir_and_float_src_scan_controls() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_f64()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (sr, sps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, sa) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
    b.set_region_results(sr, &[sa])?;
    let (_, slam) = b.emit_lambda(
        rid,
        sr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    // Dynamic flags PrefixScan + non-sequential PrefixScan
    let m1 = emit_map(&mut b, rid, ps[0], 1)?;
    let (_, sc1) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[m1, ps[1], slam, z],
        f_arr_int(),
        sp(),
    )?;
    let m2 = emit_map(&mut b, rid, ps[0], 1)?;
    let (_, sc2) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[m2, z, slam, z],
        f_arr_int(),
        sp(),
    )?;
    // Non-sequential (#canonicalTree, flags=4) PrefixScan with Int out, Array(F64) src -> hits guards::src_float!
    let (_, c_tree) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (fr, fps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_f64())],
    )?;
    b.set_region_results(fr, &[fps[0]])?;
    let (_, flam) = b.emit_lambda(
        rid,
        fr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::F64],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, sc_fsrc) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[2], c_tree, flam, z],
        f_int(),
        sp(),
    )?;
    // Non-sequential (#canonicalTree, flags=4) PrefixScan with Int out, Array(Int) src, F64 init -> hits guards::init_float!
    let (_, f0) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
    let (fr2, fps2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_f64()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(fr2, &[fps2[0]])?;
    let (_, flam2) = b.emit_lambda(
        rid,
        fr2,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::F64, ZirType::Int],
            results: vec![ZirType::F64],
        }),
        sp(),
    )?;
    let (_, sc_finit) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[0], c_tree, flam2, f0],
        f_int(),
        sp(),
    )?;

    // 3-arg Group, failing Reindex key_fn/val_fn, may_collide Discard
    let (gr3, gp3) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(gr3, &[gp3[0]])?;
    let (_, glam3) = b.emit_lambda(
        rid,
        gr3,
        3,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let m3 = emit_map(&mut b, rid, ps[0], 1)?;
    let (gn3, g3) = b.emit_prim(rid, PrimOp::Group, &[m3, glam3], f_map_int(), sp())?;
    let (dr, dp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, dq) = b.emit_prim(dr, PrimOp::Div, &[dp[0], ps[1]], f_int(), sp())?;
    b.set_region_results(dr, &[dq])?;
    let (_, bad_fn) = b.emit_lambda(
        rid,
        dr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(kr, &[kp[0]])?;
    let (_, ok_fn) = b.emit_lambda(
        rid,
        kr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let m4 = emit_map(&mut b, rid, ps[0], 1)?;
    let (rn4, r4) = b.emit_prim(rid, PrimOp::Reindex, &[m4, bad_fn], f_map_int(), sp())?;
    let m5 = emit_map(&mut b, rid, ps[0], 1)?;
    let (rn5, r5) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[m5, ok_fn, bad_fn],
        f_map_int(),
        sp(),
    )?;
    let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], z], f_bool(), sp())?;
    b.set_region_results(pr, &[gt])?;
    let (_, ok_pred) = b.emit_lambda(
        rid,
        pr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let m6 = emit_map(&mut b, rid, ps[0], 1)?;
    let (dn6, d6) = b.emit_prim(rid, PrimOp::Discard, &[m6, ok_pred], f_map_int(), sp())?;
    let (_, tup) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[sc1, sc2, sc_fsrc, sc_finit, g3, r4, r5, d6],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(rid, &[tup])?;
    let mut m = b.finish();
    let id_cert = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::Identity,
    );
    m.remaps.push(NodeRemapInfo {
        node: gn3,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    for (nid, has_val) in [(rn4, false), (rn5, true)] {
        m.remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: has_val,
            },
            cert: Some(id_cert.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    m.remaps.push(NodeRemapInfo {
        node: dn6,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: true,
    });
    let res = fuse_module(&m, &interner, &FuseConfig::release())?;
    assert_eq!(res.stats.fusions_applied, 0);
    Ok(())
}

#[test]
fn theta_body_guard_loop_and_role_rejections() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let log_port = interner.intern("log");
    let err_sym = interner.intern("bad");
    let nf = interner.intern("notFound");

    // 1. Theta body guards: PortCall, impure Const, atom Const, non-FlatMap inner Theta,
    //    duplicate ArrayGet, Mul step, 2-Theta loop_br, Const+Theta loop_br, idx in Gamma result.
    {
        let mut f_state = EdgeFact::typed(ZirType::State(log_port));
        f_state.purity = Purity::Impure;
        let mut f_imp_int = f_int();
        f_imp_int.purity = Purity::Impure;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_state.clone())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;

        // 1a. PortCall in ThetaBody
        let (tbp, tpp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_state.clone())],
        )?;
        let (_, xp) = b.emit_prim(tbp, PrimOp::ArrayGet, &[ps[0], tpp[0]], f_int(), sp())?;
        let (_, po) = b.emit_port_call(
            tbp,
            log_port,
            PortOp::Push,
            &[tpp[1], xp],
            &[f_state.clone()],
            sp(),
        )?;
        let (_, nip) = b.emit_prim(tbp, PrimOp::Add, &[tpp[0], c1], f_int(), sp())?;
        let (_, cp) = b.emit_prim(tbp, PrimOp::Lt, &[nip, len], f_bool(), sp())?;
        b.set_region_results(tbp, &[cp, nip, po[0]])?;
        let (_, tp_out) = b.emit_theta(rid, tbp, &[z, ps[1]], &[f_int(), f_state], sp())?;

        // 1b. Impure Const + Atom Const + non-FlatMap inner Theta + duplicate ArrayGet + Mul step
        let (tbi, tpi) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, xi) = b.emit_prim(tbi, PrimOp::ArrayGet, &[ps[0], tpi[0]], f_int(), sp())?;
        let (_, ic) = b.emit_const(tbi, ConstVal::Int(Int::one()), f_imp_int, sp())?;
        let (_, si) = b.emit_prim(tbi, PrimOp::Add, &[tpi[1], xi], f_int(), sp())?;
        let (_, si2) = b.emit_prim(tbi, PrimOp::Add, &[si, ic], f_int(), sp())?;
        let (_, nii) = b.emit_prim(tbi, PrimOp::Add, &[tpi[0], c1], f_int(), sp())?;
        let (_, ci) = b.emit_prim(tbi, PrimOp::Lt, &[nii, len], f_bool(), sp())?;
        b.set_region_results(tbi, &[ci, nii, si2])?;
        let (_, ti_out) = b.emit_theta(rid, tbi, &[z, z], &[f_int(), f_int()], sp())?;

        let (tba, tpa) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, xa) = b.emit_prim(tba, PrimOp::ArrayGet, &[ps[0], tpa[0]], f_int(), sp())?;
        let (_, _) = b.emit_const(
            tba,
            ConstVal::Atom(err_sym),
            EdgeFact::typed(ZirType::Atom(Some(err_sym))),
            sp(),
        )?;
        let (_, sa) = b.emit_prim(tba, PrimOp::Add, &[tpa[1], xa], f_int(), sp())?;
        let (_, nia) = b.emit_prim(tba, PrimOp::Add, &[tpa[0], c1], f_int(), sp())?;
        let (_, ca) = b.emit_prim(tba, PrimOp::Lt, &[nia, len], f_bool(), sp())?;
        b.set_region_results(tba, &[ca, nia, sa])?;
        let (_, ta_out) = b.emit_theta(rid, tba, &[z, z], &[f_int(), f_int()], sp())?;

        let (tbn, tpn) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, xn) = b.emit_prim(tbn, PrimOp::ArrayGet, &[ps[0], tpn[0]], f_int(), sp())?;
        let (itb, itp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, itf) = b.emit_const(itb, ConstVal::Bool(false), f_bool(), sp())?;
        let (_, itn) = b.emit_prim(itb, PrimOp::Add, &[itp[0], xn], f_int(), sp())?;
        b.set_region_results(itb, &[itf, itn])?;
        let (_, it_out) = b.emit_theta(tbn, itb, &[tpn[1]], &[f_int()], sp())?;
        let (_, nin) = b.emit_prim(tbn, PrimOp::Add, &[tpn[0], c1], f_int(), sp())?;
        let (_, cn) = b.emit_prim(tbn, PrimOp::Lt, &[nin, len], f_bool(), sp())?;
        b.set_region_results(tbn, &[cn, nin, it_out[0]])?;
        let (_, tn_out) = b.emit_theta(rid, tbn, &[z, z], &[f_int(), f_int()], sp())?;

        let (tbd, tpd) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, xd1) = b.emit_prim(tbd, PrimOp::ArrayGet, &[ps[0], tpd[0]], f_int(), sp())?;
        let (_, xd2) = b.emit_prim(tbd, PrimOp::ArrayGet, &[ps[0], tpd[0]], f_int(), sp())?;
        let (_, sd) = b.emit_prim(tbd, PrimOp::Add, &[xd1, xd2], f_int(), sp())?;
        let (_, nid) = b.emit_prim(tbd, PrimOp::Add, &[tpd[0], c1], f_int(), sp())?;
        let (_, cd) = b.emit_prim(tbd, PrimOp::Lt, &[nid, len], f_bool(), sp())?;
        b.set_region_results(tbd, &[cd, nid, sd])?;
        let (_, td_out) = b.emit_theta(rid, tbd, &[z, z], &[f_int(), f_int()], sp())?;

        let (tbm, tpm) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, xm) = b.emit_prim(tbm, PrimOp::ArrayGet, &[ps[0], tpm[0]], f_int(), sp())?;
        let (_, nim) = b.emit_prim(tbm, PrimOp::Mul, &[tpm[0], c1], f_int(), sp())?;
        let (_, cm) = b.emit_prim(tbm, PrimOp::Lt, &[nim, len], f_bool(), sp())?;
        b.set_region_results(tbm, &[cm, nim, xm])?;
        let (_, tm_out) = b.emit_theta(rid, tbm, &[z, z], &[f_int(), f_int()], sp())?;

        // 1c. Gamma with 2 Thetas in loop_br (analyze_loop.rs:32) + Const in loop_br (line 36)!
        let (eb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb2, &[z])?;
        let (lb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, lz) = b.emit_const(lb2, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (it1, it1p) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, ff1) = b.emit_const(it1, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(it1, &[ff1, it1p[0]])?;
        let (_, o1) = b.emit_theta(lb2, it1, &[lz], &[f_int()], sp())?;
        let (it2, it2p) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, ff2) = b.emit_const(it2, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(it2, &[ff2, it2p[0]])?;
        let (_, o2) = b.emit_theta(lb2, it2, &[o1[0]], &[f_int()], sp())?;
        b.set_region_results(lb2, &[o2[0]])?;
        let (_, g2t) = b.emit_gamma(rid, has, &[], &[eb2, lb2], &[f_int()], sp())?;

        // 1d. Loop whose nested Gamma returns idx_param directly in reg.results (analyze_loop:179)!
        let (tbi2, tpi2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, xi2) = b.emit_prim(tbi2, PrimOp::ArrayGet, &[ps[0], tpi2[0]], f_int(), sp())?;
        let (_, p2) = b.emit_prim(tbi2, PrimOp::Gt, &[xi2, z], f_bool(), sp())?;
        let (ga, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ga, &[tpi2[0]])?;
        let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb, &[tpi2[1]])?;
        let (_, go) = b.emit_gamma(tbi2, p2, &[], &[ga, gb], &[f_int()], sp())?;
        let (_, ni2) = b.emit_prim(tbi2, PrimOp::Add, &[tpi2[0], c1], f_int(), sp())?;
        let (_, c2) = b.emit_prim(tbi2, PrimOp::Lt, &[ni2, len], f_bool(), sp())?;
        b.set_region_results(tbi2, &[c2, ni2, go[0]])?;
        let (_, ti2_out) = b.emit_theta(rid, tbi2, &[z, z], &[f_int(), f_int()], sp())?;

        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[
                ti_out[1], ta_out[1], tn_out[1], td_out[1], tm_out[1], g2t[0], ti2_out[1],
            ],
            EdgeFact::default(),
            sp(),
        )?;
        b.set_region_results(rid, &[tp_out[1], tup])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.fusions_applied, 0);
    }

    // 2. Role classifier rejections (analyze_roles.rs):
    //    acc_next outside body, ArrayPush wrong acc, ArrayConcat acc, FilterMap non-push branch,
    //    FlatMap non-0 inner init / mismatched inner len / non-push inner result,
    //    DictMerger MapSet with ElseHandle on wrong map, VecMerger AliasClass::Unknown on Array & Map,
    //    and non-monoid Add(acc, acc) fold!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_map_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, empty_a) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, empty_m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;

        // 2a. acc_next defined OUTSIDE body (empty_a) -> hits analyze_roles:80, 329, 374!
        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, _) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ps[0], tp1[0]], f_int(), sp())?;
        let (_, n1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], c1], f_int(), sp())?;
        let (_, k1) = b.emit_prim(tb1, PrimOp::Lt, &[n1, len], f_bool(), sp())?;
        b.set_region_results(tb1, &[k1, n1, empty_a])?;
        let (_, o1) = b.emit_theta(rid, tb1, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        // 2b. ArrayPush on WRONG array (ps[1], not tp2[1]) -> hits analyze_roles:94-95!
        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x2) = b.emit_prim(tb2, PrimOp::ArrayGet, &[ps[0], tp2[0]], f_int(), sp())?;
        let (_, wp) = b.emit_prim(tb2, PrimOp::ArrayPush, &[ps[1], x2], f_arr_int(), sp())?;
        let (_, n2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], c1], f_int(), sp())?;
        let (_, k2) = b.emit_prim(tb2, PrimOp::Lt, &[n2, len], f_bool(), sp())?;
        b.set_region_results(tb2, &[k2, n2, wp])?;
        let (_, o2) = b.emit_theta(rid, tb2, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        // 2c. ArrayConcat on acc -> hits analyze_roles:114 & 358!
        let (tb3, tp3) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, _) = b.emit_prim(tb3, PrimOp::ArrayGet, &[ps[0], tp3[0]], f_int(), sp())?;
        let (_, cat) = b.emit_prim(
            tb3,
            PrimOp::ArrayConcat,
            &[tp3[1], ps[1]],
            f_arr_int(),
            sp(),
        )?;
        let (_, n3) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], c1], f_int(), sp())?;
        let (_, k3) = b.emit_prim(tb3, PrimOp::Lt, &[n3, len], f_bool(), sp())?;
        b.set_region_results(tb3, &[k3, n3, cat])?;
        let (_, o3) = b.emit_theta(rid, tb3, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        // 2d. FilterMap where keep branch does ArrayConcat (not ArrayPush) -> hits analyze_roles:177!
        let (tb4, tp4) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x4) = b.emit_prim(tb4, PrimOp::ArrayGet, &[ps[0], tp4[0]], f_int(), sp())?;
        let (_, p4) = b.emit_prim(tb4, PrimOp::Gt, &[x4, z], f_bool(), sp())?;
        let (s4, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(s4, &[tp4[1]])?;
        let (k4b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c4) = b.emit_prim(
            k4b,
            PrimOp::ArrayConcat,
            &[tp4[1], ps[1]],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(k4b, &[c4])?;
        let (_, g4) = b.emit_gamma(tb4, p4, &[], &[s4, k4b], &[f_arr_int()], sp())?;
        let (_, n4) = b.emit_prim(tb4, PrimOp::Add, &[tp4[0], c1], f_int(), sp())?;
        let (_, k4) = b.emit_prim(tb4, PrimOp::Lt, &[n4, len], f_bool(), sp())?;
        b.set_region_results(tb4, &[k4, n4, g4[0]])?;
        let (_, o4) = b.emit_theta(rid, tb4, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        // 2e. FlatMap with non-0 inner init (c1 instead of z) -> hits analyze_roles:207!
        let (tb5, tp5) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x5) = b.emit_prim(tb5, PrimOp::ArrayGet, &[ps[0], tp5[0]], f_int(), sp())?;
        let (_, sub5) = b.emit_prim(tb5, PrimOp::ArrayMake, &[x5], f_arr_int(), sp())?;
        let (_, sl5) = b.emit_prim(tb5, PrimOp::ArrayLen, &[sub5], f_int(), sp())?;
        let (_, sh5) = b.emit_prim(tb5, PrimOp::Lt, &[z, sl5], f_bool(), sp())?;
        let (se5, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(se5, &[tp5[1]])?;
        let (slb5, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (it5, itp5) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, iz5) = b.emit_prim(it5, PrimOp::ArrayGet, &[sub5, itp5[0]], f_int(), sp())?;
        let (_, ip5) = b.emit_prim(it5, PrimOp::ArrayPush, &[itp5[1], iz5], f_arr_int(), sp())?;
        let (_, nj5) = b.emit_prim(it5, PrimOp::Add, &[itp5[0], c1], f_int(), sp())?;
        let (_, ic5) = b.emit_prim(it5, PrimOp::Lt, &[nj5, sl5], f_bool(), sp())?;
        b.set_region_results(it5, &[ic5, nj5, ip5])?;
        let (_, ito5) = b.emit_theta(slb5, it5, &[c1, tp5[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(slb5, &[ito5[1]])?;
        let (_, g5) = b.emit_gamma(tb5, sh5, &[], &[se5, slb5], &[f_arr_int()], sp())?;
        let (_, n5) = b.emit_prim(tb5, PrimOp::Add, &[tp5[0], c1], f_int(), sp())?;
        let (_, k5) = b.emit_prim(tb5, PrimOp::Lt, &[n5, len], f_bool(), sp())?;
        b.set_region_results(tb5, &[k5, n5, g5[0]])?;
        let (_, o5) = b.emit_theta(rid, tb5, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        // 2f. DictMerger with ElseHandle calling MapGet on WRONG map (ps[2]) -> hits analyze_roles:309-311!
        //     + AliasClass::Unknown on empty_m -> hits analyze_roles:354 RHS!
        let (tb6, tp6) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
        )?;
        let (_, x6) = b.emit_prim(tb6, PrimOp::ArrayGet, &[ps[0], tp6[0]], f_int(), sp())?;
        let (eb6, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, mg6) = b.emit_prim(eb6, PrimOp::MapGet, &[ps[2], x6], f_int(), sp())?;
        b.set_region_results(eb6, &[mg6])?;
        let (eh6, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))],
        )?;
        b.set_region_results(eh6, &[z])?;
        let (_, pv6) = b.emit_else_handle(
            tb6,
            eb6,
            &[ElseArm {
                atom: nf,
                handler: eh6,
            }],
            None,
            &[],
            &[f_int()],
            sp(),
        )?;
        let (_, ms6) = b.emit_prim(
            tb6,
            PrimOp::MapSet,
            &[tp6[1], x6, pv6[0]],
            f_map_int(),
            sp(),
        )?;
        let (_, n6) = b.emit_prim(tb6, PrimOp::Add, &[tp6[0], c1], f_int(), sp())?;
        let (_, k6) = b.emit_prim(tb6, PrimOp::Lt, &[n6, len], f_bool(), sp())?;
        b.set_region_results(tb6, &[k6, n6, ms6])?;
        let (_, o6) = b.emit_theta(rid, tb6, &[z, empty_m], &[f_int(), f_map_int()], sp())?;

        // 2g. VecMerger with AliasClass::Unknown on Array (ps[1]) + Add(acc, acc) non-monoid fold -> hits 348, 383!
        let (tb7, tp7) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x7) = b.emit_prim(tb7, PrimOp::ArrayGet, &[ps[0], tp7[0]], f_int(), sp())?;
        let (_, as7) = b.emit_prim(tb7, PrimOp::ArraySet, &[tp7[1], z, x7], f_arr_int(), sp())?;
        let (_, n7) = b.emit_prim(tb7, PrimOp::Add, &[tp7[0], c1], f_int(), sp())?;
        let (_, k7) = b.emit_prim(tb7, PrimOp::Lt, &[n7, len], f_bool(), sp())?;
        b.set_region_results(tb7, &[k7, n7, as7])?;
        let (_, o7) = b.emit_theta(rid, tb7, &[z, ps[1]], &[f_int(), f_arr_int()], sp())?;

        let (tb8, tp8) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, _) = b.emit_prim(tb8, PrimOp::ArrayGet, &[ps[0], tp8[0]], f_int(), sp())?;
        let (_, dbl) = b.emit_prim(tb8, PrimOp::Add, &[tp8[1], tp8[1]], f_int(), sp())?;
        let (_, n8) = b.emit_prim(tb8, PrimOp::Add, &[tp8[0], c1], f_int(), sp())?;
        let (_, k8) = b.emit_prim(tb8, PrimOp::Lt, &[n8, len], f_bool(), sp())?;
        b.set_region_results(tb8, &[k8, n8, dbl])?;
        let (_, o8) = b.emit_theta(rid, tb8, &[z, c1], &[f_int(), f_int()], sp())?;

        // 2h. FlatMap inner mismatched len (215), non-ArrayPush inner (224), wrong-acc inner push (228),
        //     and MapSet wrong-acc (264)!
        let (tb9, tp9) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x9) = b.emit_prim(tb9, PrimOp::ArrayGet, &[ps[0], tp9[0]], f_int(), sp())?;
        let (_, sub9) = b.emit_prim(tb9, PrimOp::ArrayMake, &[x9], f_arr_int(), sp())?;
        let (_, sl9) = b.emit_prim(tb9, PrimOp::ArrayLen, &[sub9], f_int(), sp())?;
        let (_, sh9) = b.emit_prim(tb9, PrimOp::Lt, &[z, sl9], f_bool(), sp())?;
        let (se9, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(se9, &[tp9[1]])?;
        let (slb9, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (it9, itp9) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, iz9) = b.emit_prim(it9, PrimOp::ArrayGet, &[sub9, itp9[0]], f_int(), sp())?;
        let (_, ip9) = b.emit_prim(it9, PrimOp::ArrayPush, &[ps[1], iz9], f_arr_int(), sp())?;
        let (_, nj9) = b.emit_prim(it9, PrimOp::Add, &[itp9[0], c1], f_int(), sp())?;
        let (_, ic9) = b.emit_prim(it9, PrimOp::Lt, &[nj9, sl9], f_bool(), sp())?;
        b.set_region_results(it9, &[ic9, nj9, ip9])?;
        let (_, ito9) = b.emit_theta(slb9, it9, &[z, tp9[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(slb9, &[ito9[1]])?;
        let (_, g9) = b.emit_gamma(tb9, sh9, &[], &[se9, slb9], &[f_arr_int()], sp())?;
        let (_, n9) = b.emit_prim(tb9, PrimOp::Add, &[tp9[0], c1], f_int(), sp())?;
        let (_, k9) = b.emit_prim(tb9, PrimOp::Lt, &[n9, len], f_bool(), sp())?;
        b.set_region_results(tb9, &[k9, n9, g9[0]])?;
        let (_, o9) = b.emit_theta(rid, tb9, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        let (tb10, tp10) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x10) = b.emit_prim(tb10, PrimOp::ArrayGet, &[ps[0], tp10[0]], f_int(), sp())?;
        let (_, sub10) = b.emit_prim(tb10, PrimOp::ArrayMake, &[x10], f_arr_int(), sp())?;
        let (_, sl10) = b.emit_prim(tb10, PrimOp::ArrayLen, &[sub10], f_int(), sp())?;
        let (_, sh10) = b.emit_prim(tb10, PrimOp::Lt, &[z, sl10], f_bool(), sp())?;
        let (se10, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(se10, &[tp10[1]])?;
        let (slb10, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (it10, itp10) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, _) = b.emit_prim(it10, PrimOp::ArrayGet, &[sub10, itp10[0]], f_int(), sp())?;
        let (_, icat10) = b.emit_prim(
            it10,
            PrimOp::ArrayConcat,
            &[itp10[1], ps[1]],
            f_arr_int(),
            sp(),
        )?;
        let (_, nj10) = b.emit_prim(it10, PrimOp::Add, &[itp10[0], c1], f_int(), sp())?;
        let (_, ic10) = b.emit_prim(it10, PrimOp::Lt, &[nj10, sl10], f_bool(), sp())?;
        b.set_region_results(it10, &[ic10, nj10, icat10])?;
        let (_, ito10) = b.emit_theta(slb10, it10, &[z, tp10[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(slb10, &[ito10[1]])?;
        let (_, g10) = b.emit_gamma(tb10, sh10, &[], &[se10, slb10], &[f_arr_int()], sp())?;
        let (_, n10) = b.emit_prim(tb10, PrimOp::Add, &[tp10[0], c1], f_int(), sp())?;
        let (_, k10) = b.emit_prim(tb10, PrimOp::Lt, &[n10, len], f_bool(), sp())?;
        b.set_region_results(tb10, &[k10, n10, g10[0]])?;
        let (_, o10) = b.emit_theta(rid, tb10, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        let (tb11, tp11) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
        )?;
        let (_, x11) = b.emit_prim(tb11, PrimOp::ArrayGet, &[ps[0], tp11[0]], f_int(), sp())?;
        let (_, ms11) = b.emit_prim(tb11, PrimOp::MapSet, &[ps[2], x11, x11], f_map_int(), sp())?;
        let (_, n11) = b.emit_prim(tb11, PrimOp::Add, &[tp11[0], c1], f_int(), sp())?;
        let (_, k11) = b.emit_prim(tb11, PrimOp::Lt, &[n11, len], f_bool(), sp())?;
        b.set_region_results(tb11, &[k11, n11, ms11])?;
        let (_, o11) = b.emit_theta(rid, tb11, &[z, empty_m], &[f_int(), f_map_int()], sp())?;

        // 2i. FlatMap inner mismatched len_v (len instead of sl12) + inner non-2-param Theta
        //     + FilterMap 2-result Gamma + non-binary fold (Not on Bool)!
        let (tb12, tp12) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x12) = b.emit_prim(tb12, PrimOp::ArrayGet, &[ps[0], tp12[0]], f_int(), sp())?;
        let (_, sub12) = b.emit_prim(tb12, PrimOp::ArrayMake, &[x12], f_arr_int(), sp())?;
        let (_, sl12) = b.emit_prim(tb12, PrimOp::ArrayLen, &[sub12], f_int(), sp())?;
        let (_, sh12) = b.emit_prim(tb12, PrimOp::Lt, &[z, sl12], f_bool(), sp())?;
        let (se12, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(se12, &[tp12[1]])?;
        let (slb12, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (it12, itp12) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, iz12) = b.emit_prim(it12, PrimOp::ArrayGet, &[sub12, itp12[0]], f_int(), sp())?;
        let (_, ip12) = b.emit_prim(
            it12,
            PrimOp::ArrayPush,
            &[itp12[1], iz12],
            f_arr_int(),
            sp(),
        )?;
        let (_, nj12) = b.emit_prim(it12, PrimOp::Add, &[itp12[0], c1], f_int(), sp())?;
        let (_, ic12) = b.emit_prim(it12, PrimOp::Lt, &[nj12, len], f_bool(), sp())?;
        b.set_region_results(it12, &[ic12, nj12, ip12])?;
        let (_, ito12) = b.emit_theta(slb12, it12, &[z, tp12[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(slb12, &[ito12[1]])?;
        let (_, g12) = b.emit_gamma(tb12, sh12, &[], &[se12, slb12], &[f_arr_int()], sp())?;
        let (_, n12) = b.emit_prim(tb12, PrimOp::Add, &[tp12[0], c1], f_int(), sp())?;
        let (_, k12) = b.emit_prim(tb12, PrimOp::Lt, &[n12, len], f_bool(), sp())?;
        b.set_region_results(tb12, &[k12, n12, g12[0]])?;
        let (_, o12) = b.emit_theta(rid, tb12, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        // 2j. FlatMap inner 3-param Theta + FilterMap 2-result Gamma + unary Not fold!
        let (tb13, tp13) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x13) = b.emit_prim(tb13, PrimOp::ArrayGet, &[ps[0], tp13[0]], f_int(), sp())?;
        let (_, p13) = b.emit_prim(tb13, PrimOp::Gt, &[x13, z], f_bool(), sp())?;
        let (ga13, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ga13, &[tp13[1], z])?;
        let (gb13, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, gp13) = b.emit_prim(gb13, PrimOp::ArrayPush, &[tp13[1], x13], f_arr_int(), sp())?;
        b.set_region_results(gb13, &[gp13, c1])?;
        let (_, g13) =
            b.emit_gamma(tb13, p13, &[], &[ga13, gb13], &[f_arr_int(), f_int()], sp())?;
        let (_, n13) = b.emit_prim(tb13, PrimOp::Add, &[tp13[0], c1], f_int(), sp())?;
        let (_, k13) = b.emit_prim(tb13, PrimOp::Lt, &[n13, len], f_bool(), sp())?;
        b.set_region_results(tb13, &[k13, n13, g13[0]])?;
        let (_, o13) = b.emit_theta(rid, tb13, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        let (_, bf) = b.emit_const(rid, ConstVal::Bool(false), f_bool(), sp())?;
        let (tb14, tp14) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
        )?;
        let (_, _) = b.emit_prim(tb14, PrimOp::ArrayGet, &[ps[0], tp14[0]], f_int(), sp())?;
        let (_, nb14) = b.emit_prim(tb14, PrimOp::Not, &[tp14[1]], f_bool(), sp())?;
        let (_, n14) = b.emit_prim(tb14, PrimOp::Add, &[tp14[0], c1], f_int(), sp())?;
        let (_, k14) = b.emit_prim(tb14, PrimOp::Lt, &[n14, len], f_bool(), sp())?;
        b.set_region_results(tb14, &[k14, n14, nb14])?;
        let (_, o14) = b.emit_theta(rid, tb14, &[z, bf], &[f_int(), f_bool()], sp())?;

        // 2k. FlatMap where inner loop uses a non-const 1 (c1 captured from outer -> one_j is None!)
        //     + 3-branch Gamma in Appender -> hits analyze_roles:101!
        let (tb15, tp15) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x15) = b.emit_prim(tb15, PrimOp::ArrayGet, &[ps[0], tp15[0]], f_int(), sp())?;
        let (gb15a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb15a, &[tp15[1]])?;
        let (gb15b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb15b, &[tp15[1]])?;
        let (gb15c, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb15c, &[tp15[1]])?;
        let (_, g15) =
            b.emit_gamma(tb15, x15, &[], &[gb15a, gb15b, gb15c], &[f_arr_int()], sp())?;
        let (_, n15) = b.emit_prim(tb15, PrimOp::Add, &[tp15[0], c1], f_int(), sp())?;
        let (_, k15) = b.emit_prim(tb15, PrimOp::Lt, &[n15, len], f_bool(), sp())?;
        b.set_region_results(tb15, &[k15, n15, g15[0]])?;
        let (_, o15) = b.emit_theta(rid, tb15, &[z, empty_a], &[f_int(), f_arr_int()], sp())?;

        // 2l. Unchanged accumulator (acc_next == acc_param, no producer -> hits analyze_roles:374!)
        let (tb16, tp16) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, _) = b.emit_prim(tb16, PrimOp::ArrayGet, &[ps[0], tp16[0]], f_int(), sp())?;
        let (_, n16) = b.emit_prim(tb16, PrimOp::Add, &[tp16[0], c1], f_int(), sp())?;
        let (_, k16) = b.emit_prim(tb16, PrimOp::Lt, &[n16, len], f_bool(), sp())?;
        b.set_region_results(tb16, &[k16, n16, tp16[1]])?;
        let (_, o16) = b.emit_theta(rid, tb16, &[z, z], &[f_int(), f_int()], sp())?;

        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[
                o1[1], o2[1], o3[1], o4[1], o5[1], o6[1], o7[1], o8[1], o9[1], o10[1], o11[1],
                o12[1], o13[1], o14[1], o15[1], o16[1],
            ],
            EdgeFact::default(),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        // Disable horizontal fusion so we test ONLY role classification without collapsing unrelated loops!
        let mut cfg = FuseConfig::release();
        cfg.enable_horizontal = false;
        let res = fuse_module(&b.finish(), &interner, &cfg)?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.fusions_applied, 0);
    }
    Ok(())
}
