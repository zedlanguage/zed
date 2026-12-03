//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `zed-opt`
//! `fuse/guards.rs` and `laws/{group_d1, group_d2, group_d3}.rs`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionKind, ZirRemapOp, ZirType,
};

use crate::fuse::guards::prefix_scan_sound_to_sequentialize;
use crate::laws::index::ModuleIndex;
use crate::{FuseConfig, LawConfig, apply_law};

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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn cov_opt_fuse_guards_scan_and_laws_d1_d2_d3_edge_branches() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt5_d");
    let cfg = LawConfig::release();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, cneg) = b.emit_const(rid, ConstVal::Int(Int::from(-1)), f_int(), sp())?;
    let (_, cbig) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(i128::from(i64::MAX) + 10)),
        f_int(),
        sp(),
    )?;
    let (_, cb) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, fl_dyn) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;

    // fuse/guards.rs: step_fn = param (172), λ(a,b).a (177), λ(a,b).Add(a,a) (188), init=Bool (192).
    let (lr_p, lp_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(lr_p, &[lp_p[0]])?;
    let (_, lam_p) = b.emit_lambda(
        rid,
        lr_p,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (lr_aa, lp_aa) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, aa) = b.emit_prim(lr_aa, PrimOp::Add, &[lp_aa[0], lp_aa[0]], f_int(), sp())?;
    b.set_region_results(lr_aa, &[aa])?;
    let (_, lam_aa) = b.emit_lambda(
        rid,
        lr_aa,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (lr_ab, lp_ab) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, ab) = b.emit_prim(lr_ab, PrimOp::Add, &[lp_ab[0], lp_ab[1]], f_int(), sp())?;
    b.set_region_results(lr_ab, &[ab])?;
    let (_, lam_ab) = b.emit_lambda(
        rid,
        lr_ab,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (ps_par, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, ps[0], c0],
        f_int(),
        sp(),
    )?;
    let (ps_retp, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_p, c0],
        f_int(),
        sp(),
    )?;
    let (ps_aa, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_aa, c0],
        f_int(),
        sp(),
    )?;
    let (ps_bi, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_ab, cb],
        f_int(),
        sp(),
    )?;
    // Additional fuse/guards.rs cases: 1-param lam (175), non-Prim result (178), Add(b,a) + c0 (188, true!), Add(a,b) + c0 (true!).
    let (lr_1p, lp_1p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr_1p, &[lp_1p[0]])?;
    let (_, lam_1p) = b.emit_lambda(
        rid,
        lr_1p,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (lr_np, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (lr_inner, lp_inner) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr_inner, &[lp_inner[0]])?;
    let (_, inner_lam) = b.emit_lambda(
        lr_np,
        lr_inner,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    b.set_region_results(lr_np, &[inner_lam])?;
    let (_, lam_np) = b.emit_lambda(
        rid,
        lr_np,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }],
        }),
        sp(),
    )?;
    let (lr_ba, lp_ba) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, ba) = b.emit_prim(lr_ba, PrimOp::Add, &[lp_ba[1], lp_ba[0]], f_int(), sp())?;
    b.set_region_results(lr_ba, &[ba])?;
    let (_, lam_ba) = b.emit_lambda(
        rid,
        lr_ba,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (ps_1p, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_1p, c0],
        f_int(),
        sp(),
    )?;
    let (ps_np, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_np, c0],
        f_int(),
        sp(),
    )?;
    let (ps_ba, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_ba, c0],
        f_int(),
        sp(),
    )?;
    let (lr_sub, lp_sub) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, sub_v) = b.emit_prim(lr_sub, PrimOp::Sub, &[lp_sub[0], lp_sub[1]], f_int(), sp())?;
    b.set_region_results(lr_sub, &[sub_v])?;
    let (_, lam_sub) = b.emit_lambda(
        rid,
        lr_sub,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (ps_sub, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_sub, c0],
        f_int(),
        sp(),
    )?;
    let (ps_ab, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_dyn, lam_ab, c0],
        f_int(),
        sp(),
    )?;

    // group_d1 + group_d2 + group_d3 edge cases
    let (_, a2) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0, c1], f_arr_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArrayConcat, &[a2, a2], f_arr_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::MapGet, &[a2, c0], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[a2, c10], f_int(), sp())?;
    let (_, r05) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rbl) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[cbig, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rbh) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, cbig],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r05, cneg], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rbl, c0], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rbh, c0], f_int(), sp())?;
    let (lr2, lp2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, cz2) = b.emit_const(lr2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt2) = b.emit_prim(lr2, PrimOp::Gt, &[lp2[0], cz2], f_bool(), sp())?;
    b.set_region_results(lr2, &[gt2])?;
    let (_, pred2) = b.emit_lambda(
        rid,
        lr2,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (lr1, lp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cz1) = b.emit_const(lr1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt1) = b.emit_prim(lr1, PrimOp::Gt, &[lp1[0], cz1], f_bool(), sp())?;
    b.set_region_results(lr1, &[gt1])?;
    let (_, pred1) = b.emit_lambda(
        rid,
        lr1,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (d_a2k, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, pred2], f_arr_int(), sp())?;
    let (d_a2n, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, ps[0]], f_arr_int(), sp())?;
    let (_, jv) = b.emit_prim(rid, PrimOp::Join3, &[ps[1], ps[1], fl4], f_arr_int(), sp())?;
    let (dj_nl, _) = b.emit_prim(rid, PrimOp::Discard, &[jv, ps[0]], f_arr_int(), sp())?;
    let (dj_1p, _) = b.emit_prim(rid, PrimOp::Discard, &[jv, pred1], f_arr_int(), sp())?;
    let (dj_pa, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred2], f_arr_int(), sp())?;
    b.set_region_results(rid, &[c0])?;
    let mut m = b.finish();
    for n in [d_a2k, d_a2n, dj_nl, dj_1p, dj_pa] {
        m.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let idx = ModuleIndex::build(&m);
    for psn in [ps_par, ps_retp, ps_aa, ps_bi, ps_1p, ps_np, ps_sub] {
        assert!(!prefix_scan_sound_to_sequentialize(
            &m,
            &idx,
            psn,
            &FuseConfig::default()
        ));
    }
    for psn in [ps_ba, ps_ab] {
        assert!(prefix_scan_sound_to_sequentialize(
            &m,
            &idx,
            psn,
            &FuseConfig::default()
        ));
    }
    for law in [
        AlgebraLawId::EmptySingletonFam,
        AlgebraLawId::DiscardFamFusion,
        AlgebraLawId::PredicatePushdown,
        AlgebraLawId::LookupThroughFam,
    ] {
        let _ = apply_law(&m, &interner, law, &cfg)?;
    }
    Ok(())
}
