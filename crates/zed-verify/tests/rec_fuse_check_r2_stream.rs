//! Round-2 Group-4 (`ThetaStreamToFold` & `ReindexMapFold`) dangling-use,
//! hoisted-constant, strictness, and region-ownership TCB regression tests.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    verify_rec_fuse_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ReindexEmitSpec, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirType, ZirWitnessDetail, alpha_hash_cert,
    alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn zdig() -> Digest {
    Digest::from_bytes([0u8; 32])
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn aff_spec(interner: &Interner) -> ReindexEmitSpec {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zdig(),
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(1),
            offset: Int::from(1),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    }
}

#[test]
fn r2_group4_stream_and_reindex_dangling_uses_and_region_ownership_rejections() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(
        main_sym,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_map_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(ef);
    let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1_outer) = b.emit_const(er, ConstVal::Int(Int::one()), f_int(), sp())?;
    let bsp = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];

    // 0: (4a) sibling po[0] used by caller
    // 1: (4b) direct ArrayPush output read by ArrayLen inside prod_body
    // 2: (4b) filtered Gamma push output read by ArrayLen inside Gamma branch
    // 3: (4c) cons_body reuses Const(1)
    // 4: (4c) run_br hoists Const(0) from `er`, hiding an extra Div inside run_br
    // 5: (4c) cons_body captures rreg.params[2]
    // 6: (2a) MayFailPure (Div) stream producer with length-fold consumer ignoring elem
    let mut acc = z;
    let mut cases = Vec::new();
    for mode in 0u8..7 {
        let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (pb, pp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], o1], f_int(), sp())?;
        let elem = if mode == 6 {
            b.emit_prim(pb, PrimOp::Div, &[ni, ep[0]], f_int(), sp())?.1
        } else {
            ni
        };
        let (ares, ct_extra) = match mode {
            1 => {
                let (_, psh) =
                    b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], elem], f_arr_int(), sp())?;
                let (_, pl) = b.emit_prim(pb, PrimOp::ArrayLen, &[psh], f_int(), sp())?;
                (psh, pl)
            }
            2 => {
                let (g0, g0p) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr_int())])?;
                b.set_region_results(g0, &[g0p[0]])?;
                let (g1, g1p) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr_int())])?;
                let (_, psh) =
                    b.emit_prim(g1, PrimOp::ArrayPush, &[g1p[0], elem], f_arr_int(), sp())?;
                let _ = b.emit_prim(g1, PrimOp::ArrayLen, &[psh], f_int(), sp())?;
                b.set_region_results(g1, &[psh])?;
                let (_, ga) = b.emit_gamma(pb, ep[1], &[pp[1]], &[g0, g1], &[f_arr_int()], sp())?;
                (ga[0], ni)
            }
            _ => (
                b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], elem], f_arr_int(), sp())?
                    .1,
                ni,
            ),
        };
        let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[ct_extra, ep[0]], f_bool(), sp())?;
        b.set_region_results(pb, &[ct, ni, ares])?;
        let (pth, po) = b.emit_theta(er, pb, &[z, a0], &[f_int(), f_arr_int()], sp())?;
        if mode == 0 {
            acc = b
                .emit_prim(er, PrimOp::Add, &[acc, po[0]], f_int(), sp())?
                .1;
        }
        let (ln, lv) = b.emit_prim(er, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
        let (_, gt) = b.emit_prim(er, PrimOp::Gt, &[lv, z], f_bool(), sp())?;
        let (eb, ebp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        b.set_region_results(eb, &[ebp[2]])?;
        let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        let i0 = if mode == 4 {
            let _ = b.emit_prim(rb, PrimOp::Div, &[rbp[1], ep[0]], f_int(), sp())?;
            z
        } else {
            b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?
                .1
        };
        let (tb, tbp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[rbp[0], tbp[0]], f_int(), sp())?;
        let (_, o2) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let na = match mode {
            3 => {
                let (_, s) = b.emit_prim(tb, PrimOp::Add, &[tbp[1], el], f_int(), sp())?;
                b.emit_prim(tb, PrimOp::Add, &[s, o2], f_int(), sp())?.1
            }
            5 => {
                let (_, s) = b.emit_prim(tb, PrimOp::Add, &[tbp[1], el], f_int(), sp())?;
                b.emit_prim(tb, PrimOp::Add, &[s, rbp[2]], f_int(), sp())?.1
            }
            6 => {
                let (_, c2) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
                b.emit_prim(tb, PrimOp::Add, &[tbp[1], c2], f_int(), sp())?
                    .1
            }
            _ => {
                b.emit_prim(tb, PrimOp::Add, &[tbp[1], el], f_int(), sp())?
                    .1
            }
        };
        let (_, ni2) = b.emit_prim(tb, PrimOp::Add, &[tbp[0], o2], f_int(), sp())?;
        let (_, ct2) = b.emit_prim(tb, PrimOp::Lt, &[ni2, rbp[1]], f_bool(), sp())?;
        b.set_region_results(tb, &[ct2, ni2, na])?;
        let (_, to) = b.emit_theta(rb, tb, &[i0, rbp[2]], &[f_int(), f_int()], sp())?;
        b.set_region_results(rb, &[to[1]])?;
        let (gn, go) = b.emit_gamma(er, gt, &[po[1], lv, z], &[eb, rb], &[f_int()], sp())?;
        acc = b
            .emit_prim(er, PrimOp::Add, &[acc, go[0]], f_int(), sp())?
            .1;
        cases.push((mode, pth, gn, po[1], ln));
    }

    // (4c) ReindexMapFold with hoisted Const(1) hiding extra node in cons_body (5 nodes total!)
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, ko1) = b.emit_const(kfr, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, kr) = b.emit_prim(kfr, PrimOp::Add, &[kfp[0], ko1], f_int(), sp())?;
    b.set_region_results(kfr, &[kr])?;
    let (_, good_kf) = b.emit_lambda(er, kfr, 1, 1, &[], f_fn_int(), sp())?;
    let (rn_h, rm_h) = b.emit_reindex(
        er,
        ep[2],
        good_kf,
        None,
        aff_spec(&interner),
        f_map_int(),
        sp(),
    )?;
    let (mvn_h, mv_h) = b.emit_prim(er, PrimOp::MapValues, &[rm_h], f_arr_int(), sp())?;
    let (_, lv_h) = b.emit_prim(er, PrimOp::ArrayLen, &[mv_h], f_int(), sp())?;
    let (_, gt_h) = b.emit_prim(er, PrimOp::Gt, &[lv_h, z], f_bool(), sp())?;
    let (eb_h, ebp_h) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    b.set_region_results(eb_h, &[ebp_h[2]])?;
    let (rb_h, rbp_h) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    let (_, i0_h) = b.emit_const(rb_h, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb_h, tbp_h) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let _ = b.emit_prim(tb_h, PrimOp::Div, &[ep[0], ep[0]], f_int(), sp())?;
    let (_, el_h) = b.emit_prim(tb_h, PrimOp::ArrayGet, &[rbp_h[0], tbp_h[0]], f_int(), sp())?;
    let (_, na_h) = b.emit_prim(tb_h, PrimOp::Add, &[tbp_h[1], el_h], f_int(), sp())?;
    let (_, ni_h) = b.emit_prim(tb_h, PrimOp::Add, &[tbp_h[0], c1_outer], f_int(), sp())?;
    let (_, ct_h) = b.emit_prim(tb_h, PrimOp::Lt, &[ni_h, rbp_h[1]], f_bool(), sp())?;
    b.set_region_results(tb_h, &[ct_h, ni_h, na_h])?;
    let (_, to_h) = b.emit_theta(rb_h, tb_h, &[i0_h, rbp_h[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb_h, &[to_h[1]])?;
    let (gn_h, go_h) = b.emit_gamma(er, gt_h, &[mv_h, lv_h, z], &[eb_h, rb_h], &[f_int()], sp())?;
    acc = b
        .emit_prim(er, PrimOp::Add, &[acc, go_h[0]], f_int(), sp())?
        .1;

    // (4d) ReindexMapFold where fold_gamma sits inside a child GammaBranch (region != caller_region)
    let (rn_c, rm_c) = b.emit_reindex(
        er,
        ep[2],
        good_kf,
        None,
        aff_spec(&interner),
        f_map_int(),
        sp(),
    )?;
    let (mvn_c, mv_c) = b.emit_prim(er, PrimOp::MapValues, &[rm_c], f_arr_int(), sp())?;
    let (child0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, lvc) = b.emit_prim(child0, PrimOp::ArrayLen, &[mv_c], f_int(), sp())?;
    let (_, gtc) = b.emit_prim(child0, PrimOp::Gt, &[lvc, z], f_bool(), sp())?;
    let (ebc, ebpc) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    b.set_region_results(ebc, &[ebpc[2]])?;
    let (rbc, rbpc) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    let (_, i0c) = b.emit_const(rbc, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tbc, tbpc) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elc) = b.emit_prim(tbc, PrimOp::ArrayGet, &[rbpc[0], tbpc[0]], f_int(), sp())?;
    let (_, nac) = b.emit_prim(tbc, PrimOp::Add, &[tbpc[1], elc], f_int(), sp())?;
    let (_, o1c) = b.emit_const(tbc, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, nic) = b.emit_prim(tbc, PrimOp::Add, &[tbpc[0], o1c], f_int(), sp())?;
    let (_, ctc) = b.emit_prim(tbc, PrimOp::Lt, &[nic, rbpc[1]], f_bool(), sp())?;
    b.set_region_results(tbc, &[ctc, nic, nac])?;
    let (_, toc) = b.emit_theta(rbc, tbc, &[i0c, rbpc[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rbc, &[toc[1]])?;
    let (gn_child, goc) =
        b.emit_gamma(child0, gtc, &[mv_c, lvc, z], &[ebc, rbc], &[f_int()], sp())?;
    b.set_region_results(child0, &[goc[0]])?;
    let (child1, cp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(child1, &[cp1[0]])?;
    let (_, outer_go) = b.emit_gamma(er, ep[1], &[z], &[child0, child1], &[f_int()], sp())?;
    acc = b
        .emit_prim(er, PrimOp::Add, &[acc, outer_go[0]], f_int(), sp())?
        .1;
    b.set_region_results(er, &[acc])?;

    let m = b.finish();
    let d = alpha_hash_module(&m, &interner)?;

    for (mode, pth, gn, mv, ln) in cases {
        let st = RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                caller_func: ef,
                caller_region: er,
                producer_node: pth,
                consumer_node: gn,
                intermediate_value: mv,
                aux_node: Some(ln),
                fused_node: gn,
                is_affine_layout: false,
                uses_linear_stride: false,
                deforested_allocs: 1,
            },
        };
        let r = verify_rec_fuse_step(&m, &m, &st, &interner);
        if mode == 6 {
            assert!(matches!(
                r,
                Err(RecFuseCheckError::FailureOrderViolation { .. })
            ));
        } else {
            assert!(matches!(
                r,
                Err(RecFuseCheckError::InvalidStepWitness { .. })
            ));
        }
    }
    for (rn, mvn, rm, gn) in [(rn_h, mvn_h, rm_h, gn_h), (rn_c, mvn_c, rm_c, gn_child)] {
        let st = RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: ef,
                caller_region: er,
                producer_node: rn,
                consumer_node: mvn,
                intermediate_value: rm,
                aux_node: Some(gn),
                fused_node: mvn,
                is_affine_layout: true,
                uses_linear_stride: true,
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&m, &m, &st, &interner),
            Err(RecFuseCheckError::FailureOrderViolation { .. })
        ));
    }
    Ok(())
}
