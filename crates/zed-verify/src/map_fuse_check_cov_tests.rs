//! Targeted coverage tests for [`super`] and `map_fuse_check_replay` ensuring
//! `>= 95.00%` unrounded Region, Function, and Line coverage.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::builder::{ModuleBuilder, ParamSpec};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, NodeId, ParForkPlan, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType,
};

use super::*;

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_rng() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn pspec(s: u32, fact: EdgeFact) -> ParamSpec {
    ParamSpec {
        name: Some(SymId(s)),
        fact,
    }
}
fn c_int(b: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(n)), f_int(), sp())?
        .1)
}

fn simple_after() -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(SymId(1), &[pspec(1, f_int())], false, sp())?;
    b.set_region_results(body, &[ps[0]])?;
    Ok((b.finish(), fid))
}

fn simple_map_before(
    step_sub: bool,
    gamma_step: bool,
    range_key: bool,
    gamma_map_alias: bool,
    else_wrap: bool,
    no_inserts: bool,
) -> Result<(ZirModule, FuncId, NodeId, NodeId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        SymId(1),
        &[pspec(1, f_int()), pspec(2, f_rng())],
        false,
        sp(),
    )?;
    let (make_nid, make_val) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let i0 = c_int(&mut b, body, 0)?;
    let (th_body, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            pspec(10, f_int()),
            pspec(11, f_int()),
            pspec(12, f_rng()),
            pspec(13, f_map()),
        ],
    )?;
    let (pi, pn, pr, pm) = (tp[0], tp[1], tp[2], tp[3]);
    let cond = b
        .emit_prim(th_body, PrimOp::Lt, &[pi, pn], f_bool(), sp())?
        .1;
    let one = c_int(&mut b, th_body, 1)?;
    let next_i = if gamma_step {
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &[pspec(20, f_int())])?;
        let o0 = c_int(&mut b, b0, 1)?;
        let n0 = b.emit_prim(b0, PrimOp::Add, &[o0, p0[0]], f_int(), sp())?.1;
        b.set_region_results(b0, &[n0])?;
        let (b1, p1) = b.create_region(RegionKind::GammaBranch, &[pspec(21, f_int())])?;
        let o1 = c_int(&mut b, b1, 1)?;
        let n1 = b.emit_prim(b1, PrimOp::Add, &[p1[0], o1], f_int(), sp())?.1;
        b.set_region_results(b1, &[n1])?;
        b.emit_gamma(th_body, cond, &[pi], &[b0, b1], &[f_int()], sp())?
            .1[0]
    } else if step_sub {
        b.emit_prim(th_body, PrimOp::Sub, &[pi, one], f_int(), sp())?
            .1
    } else {
        b.emit_prim(th_body, PrimOp::Add, &[one, pi], f_int(), sp())?
            .1
    };
    let next_m = if no_inserts {
        pm
    } else {
        let key = if range_key {
            b.emit_prim(th_body, PrimOp::RangeGet, &[pr, pi], f_int(), sp())?
                .1
        } else {
            pi
        };
        let m1 = b
            .emit_prim(th_body, PrimOp::MapSet, &[pm, key, pi], f_map(), sp())?
            .1;
        if gamma_map_alias {
            let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[pspec(30, f_map())])?;
            b.set_region_results(g0, &[gp0[0]])?;
            let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[pspec(31, f_map())])?;
            b.set_region_results(g1, &[gp1[0]])?;
            b.emit_gamma(th_body, cond, &[m1], &[g0, g1], &[f_map()], sp())?
                .1[0]
        } else {
            m1
        }
    };
    b.set_region_results(th_body, &[cond, next_i, pn, pr, next_m])?;
    let (th_nid, th_outs) = b.emit_theta(
        body,
        th_body,
        &[i0, ps[0], ps[1], make_val],
        &[f_int(), f_int(), f_rng(), f_map()],
        sp(),
    )?;
    let res_val = if else_wrap {
        let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[pspec(40, f_map())])?;
        let l = b.emit_prim(eb, PrimOp::MapLen, &[ebp[0]], f_int(), sp())?.1;
        b.set_region_results(eb, &[l])?;
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[])?;
        let z = c_int(&mut b, eh, 0)?;
        b.set_region_results(eh, &[z])?;
        let (ed, _) = b.create_region(RegionKind::ElseHandler, &[])?;
        let z2 = c_int(&mut b, ed, -1)?;
        b.set_region_results(ed, &[z2])?;
        b.emit_else_handle(
            body,
            eb,
            &[ElseArm {
                atom: SymId(9),
                handler: eh,
            }],
            Some(ed),
            &[th_outs[3]],
            &[f_int()],
            sp(),
        )?
        .1[0]
    } else {
        b.emit_prim(body, PrimOp::MapLen, &[th_outs[3]], f_int(), sp())?
            .1
    };
    b.set_region_results(body, &[res_val])?;
    Ok((b.finish(), fid, make_nid, th_nid))
}

#[test]
fn cov_invalid_modules_func_ids_isolation_and_make_node_guards() -> TestRes {
    let interner = Interner::new();
    let (before, fid, make_nid, th_nid) =
        simple_map_before(false, false, false, true, false, false)?;
    let (b_else, fid_else, _, _) = simple_map_before(false, false, false, false, true, false)?;
    let _ = replay::collect_regions(&b_else, b_else.funcs.get(fid_else).ok_or("f")?.body);
    let (after, _) = simple_after()?;

    let mut broken = before.clone();
    if let Some(f) = broken.funcs.get_mut(fid) {
        f.body = RegionId(999);
    }
    assert!(matches!(
        build_map_fuse_cert(
            &broken,
            &after,
            &interner,
            fid,
            MapFuseLaw::PointQueryInversion,
            (make_nid, th_nid),
            KeyInjectivityCert::NotRequired
        ),
        Err(MapFuseCertError::InvalidBeforeModule(_))
    ));
    assert!(matches!(
        build_map_fuse_cert(
            &before,
            &broken,
            &interner,
            fid,
            MapFuseLaw::PointQueryInversion,
            (make_nid, th_nid),
            KeyInjectivityCert::NotRequired
        ),
        Err(MapFuseCertError::InvalidAfterModule(_))
    ));

    let valid_cert = build_map_fuse_cert(
        &before,
        &after,
        &interner,
        fid,
        MapFuseLaw::PointQueryInversion,
        (make_nid, th_nid),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(verify_map_fuse_cert(&before, &after, &interner, &valid_cert).is_ok());
    assert!(matches!(
        verify_map_fuse_cert(&broken, &after, &interner, &valid_cert),
        Err(MapFuseCertError::InvalidBeforeModule(_))
    ));
    assert!(matches!(
        verify_map_fuse_cert(&before, &broken, &interner, &valid_cert),
        Err(MapFuseCertError::InvalidAfterModule(_))
    ));

    let bad_f = build_map_fuse_cert(
        &before,
        &after,
        &interner,
        FuncId(999),
        MapFuseLaw::PointQueryInversion,
        (make_nid, th_nid),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&before, &after, &interner, &bad_f),
        Err(MapFuseCertError::InvalidFuncId(FuncId(999)))
    ));
    let empty_after = ZirModule::default();
    let bad_af = build_map_fuse_cert(
        &before,
        &empty_after,
        &interner,
        fid,
        MapFuseLaw::PointQueryInversion,
        (make_nid, th_nid),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&before, &empty_after, &interner, &bad_af),
        Err(MapFuseCertError::InvalidFuncId(_))
    ));

    let mut memo_before = before.clone();
    memo_before.memoized_funcs.push(fid);
    let memo_cert = build_map_fuse_cert(
        &memo_before,
        &after,
        &interner,
        fid,
        MapFuseLaw::PointQueryInversion,
        (make_nid, th_nid),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&memo_before, &after, &interner, &memo_cert),
        Err(MapFuseCertError::ForbiddenIsolationBoundary { .. })
    ));

    let mut pf_before = before.clone();
    pf_before.par_fork_plans.push(ParForkPlan {
        node: make_nid,
        branch_quanta: Vec::new(),
        guard: None,
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    });
    let pf_regs = replay::collect_regions(&pf_before, pf_before.funcs.get(fid).ok_or("f")?.body);
    assert!(matches!(
        replay::check_isolation_boundaries(&pf_before, fid, &pf_regs),
        Err(MapFuseCertError::ForbiddenIsolationBoundary { .. })
    ));

    for bad_make in [NodeId(9999), th_nid] {
        let c = build_map_fuse_cert(
            &before,
            &after,
            &interner,
            fid,
            MapFuseLaw::PointQueryInversion,
            (bad_make, th_nid),
            KeyInjectivityCert::NotRequired,
        )?;
        assert!(matches!(
            verify_map_fuse_cert(&before, &after, &interner, &c),
            Err(MapFuseCertError::InvalidMakeNode(_))
        ));
    }
    for (bad_th, inj) in [
        (NodeId(9999), KeyInjectivityCert::NotRequired),
        (make_nid, KeyInjectivityCert::NotRequired),
        (th_nid, KeyInjectivityCert::NotRequired),
    ] {
        let c = build_map_fuse_cert(
            &before,
            &after,
            &interner,
            fid,
            MapFuseLaw::InjectiveKeyStream,
            (make_nid, bad_th),
            inj,
        )?;
        assert!(matches!(
            verify_map_fuse_cert(&before, &after, &interner, &c),
            Err(MapFuseCertError::InvalidKeyInjectivity { .. })
        ));
    }
    Ok(())
}
