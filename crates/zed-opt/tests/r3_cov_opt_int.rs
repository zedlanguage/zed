//! Integration-level coverage tests sealing `>= 95.0%` R/F/L in `zed-opt`
//! library instantiations (`fuse/{guards, prune}` and `laws/{group_d1, group_d2, group_d3}`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{FuseConfig, LawConfig, apply_law, fuse_module};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionKind, ValueKeyPath,
    ZirRemapOp, ZirType,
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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn int_cov_opt_fuse_guards_and_prune_unique_conflicts() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt_int_fuse");
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    // 1. fuse/guards.rs (`step_lambda_monoid_ok`: param, 1-param, return-param, Add(b,a), Bool init)
    //    + `proved_positive_int` on Const(Int(5)) inside a strided Theta loop!
    {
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
        let (_, cb) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
        let (_, fl_par) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (lrt, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, cbt) = b.emit_const(lrt, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(lrt, &[cbt])?;
        let (_, pred_t) = b.emit_lambda(
            rid,
            lrt,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (d1, dv1) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred_t], f_arr_int(), sp())?;
        let (d2, dv2) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred_t], f_arr_int(), sp())?;
        let (d3, dv3) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred_t], f_arr_int(), sp())?;
        let (d4, dv4) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred_t], f_arr_int(), sp())?;
        let (d5, dv5) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred_t], f_arr_int(), sp())?;

        // 1-param lambda (175)
        let (lr1, lp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(lr1, &[lp1[0]])?;
        let (_, lam1) = b.emit_lambda(
            rid,
            lr1,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        // 2-param returning param (177)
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
        // 2-param returning Add(b, a) (188 second branch of ||!)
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
        let (_, o1) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[dv1, fl_par, ps[0], c0],
            f_int(),
            sp(),
        )?;
        let (_, o2) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[dv2, fl_par, lam1, c0],
            f_int(),
            sp(),
        )?;
        let (_, o3) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[dv3, fl_par, lam_p, c0],
            f_int(),
            sp(),
        )?;
        let (_, o4) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[dv4, fl_par, lam_ba, c0],
            f_int(),
            sp(),
        )?;
        let (_, o5) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[dv5, fl_par, lam_ba, cb],
            f_int(),
            sp(),
        )?;
        // Counted Theta bound by c5 (proved_positive_int(Const(5)) = true -> guards.rs:219!)
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, nxt) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
        let (_, acc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[0]], f_int(), sp())?;
        let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[nxt, c5], f_bool(), sp())?;
        b.set_region_results(tb, &[cond, nxt, acc])?;
        let (_, th) = b.emit_theta(rid, tb, &[c0, c0], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[o1, o2, o3, o4, o5, th[1]])?;
        let mut m = b.finish();
        for dn in [d1, d2, d3, d4, d5] {
            m.remaps.push(NodeRemapInfo {
                node: dn,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let _ = fuse_module(&m, &interner, &FuseConfig::default())?;
    }

    // 2. fuse/prune.rs (`unique_use_sites_conflict`: 414 borrowed-only, 434 keypaths-only,
    //    437 2x ArrayPush in Theta, 443 nested Gamma, 447 2 Gammas) via `optimize_module`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, u_bor) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::ArrayLen, &[u_bor], f_int(), sp())?;
        let (_, u_kp) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_th) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_2g) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_nest) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr, sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayPush, &[u_th, tp[0]], f_arr_int(), sp())?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayPush, &[u_th, tp[0]], f_arr_int(), sp())?;
        let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(tb, &[fls, tp[0]])?;
        let (_, th_o) = b.emit_theta(rid, tb, &[c0], &[f_int()], sp())?;
        let mut g_outs = vec![th_o[0]];
        for _ in 0..2 {
            let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, p0) = b.emit_prim(b0, PrimOp::ArrayPush, &[u_2g, c0], f_arr_int(), sp())?;
            b.set_region_results(b0, &[p0])?;
            let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (nb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, np0) = b.emit_prim(nb0, PrimOp::ArrayPush, &[u_nest, c0], f_arr_int(), sp())?;
            b.set_region_results(nb0, &[np0])?;
            let (nb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, np1) = b.emit_prim(nb1, PrimOp::ArrayPush, &[u_nest, c0], f_arr_int(), sp())?;
            b.set_region_results(nb1, &[np1])?;
            let (_, ng) = b.emit_gamma(b1, ps[0], &[], &[nb0, nb1], &[f_arr_int()], sp())?;
            b.set_region_results(b1, &[ng[0]])?;
            let (_, gv) = b.emit_gamma(rid, ps[0], &[], &[b0, b1], &[f_arr_int()], sp())?;
            g_outs.push(gv[0]);
        }
        b.set_region_results(rid, &g_outs)?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: u_bor,
            source: Some(u_kp),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(u_kp)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let _ = fuse_module(&m, &interner, &FuseConfig::default())?;
    }
    Ok(())
}

#[test]
fn int_cov_opt_laws_d1_d2_d3_edge_branches() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt_int_d");
    let cfg = LawConfig::release();
    let mut umap = f_map_int();
    umap.alias = AliasClass::Unique;

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(umap),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
        ],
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
    let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, a2) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0, c1], f_arr_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArrayConcat, &[a2, a2], f_arr_int(), sp())?;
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
    let (_, cb_k) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r05, cneg], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r05, c10], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r05, cb_k], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r05, ps[3]], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rbl, c0], f_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rbh, c0], f_int(), sp())?;

    // 2-arg key-only pred + 1-param pred + const-true pred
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
    let (lrt, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cbt) = b.emit_const(lrt, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(lrt, &[cbt])?;
    let (_, pred_t) = b.emit_lambda(
        rid,
        lrt,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (d_a2k, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, pred2], f_map_int(), sp())?;
    let (d_a2t, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, pred_t], f_map_int(), sp())?;
    let j_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Tuple(vec![ZirType::Unknown, ZirType::Int])),
    );
    let (_, jv) = b.emit_prim(
        rid,
        PrimOp::Join3,
        &[ps[0], ps[1], fl4],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_ok, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred2],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_ok2, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred2],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_1p, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred1],
        EdgeFact::typed(j_ty),
        sp(),
    )?;
    let (dj_pa, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[2], pred2], f_arr_int(), sp())?;
    b.set_region_results(rid, &[c0])?;
    let mut m = b.finish();
    for n in [d_a2k, d_a2t, dj_ok, dj_ok2, dj_1p, dj_pa] {
        m.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    for law in [
        AlgebraLawId::EmptySingletonFam,
        AlgebraLawId::DiscardFamFusion,
        AlgebraLawId::PredicatePushdown,
        AlgebraLawId::LookupThroughFam,
    ] {
        let _ = apply_law(&m, &interner, law, &cfg)?;
    }
    let cfg_one = LawConfig {
        max_rewrites: 1,
        ..LawConfig::release()
    };
    let _ = apply_law(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg_one)?;
    Ok(())
}
