//! Targeted coverage tests for [`super`] and `map_fuse_check_replay` ensuring
//! `>= 95.00%` unrounded Region, Function, and Line coverage.

#![forbid(unsafe_code)]

use zed_hash::Digest;

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::builder::{ModuleBuilder, ParamSpec};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, NodeId, NodeKind, ParBoolOp, PortOp, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType,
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

fn build_key_expr_mod(mode: u8) -> Result<(ZirModule, FuncId, NodeId, NodeId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(SymId(1), &[pspec(1, f_int())], false, sp())?;
    let (mk, mv) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let i0 = c_int(&mut b, body, 0)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(10, f_int()), pspec(11, f_int()), pspec(12, f_map())],
    )?;
    let c1 = c_int(&mut b, tb, 1)?;
    let cmax = c_int(&mut b, tb, i64::MAX)?;
    let c2 = c_int(&mut b, tb, 2)?;
    let ni = if mode == 0 {
        b.emit_prim(tb, PrimOp::Mul, &[tp[0], c2], f_int(), sp())?.1
    } else {
        b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?.1
    };
    let cond = b
        .emit_prim(tb, PrimOp::Lt, &[tp[0], tp[1]], f_bool(), sp())?
        .1;
    let key = match mode {
        0 => {
            b.emit_prim(tb, PrimOp::Mul, &[tp[0], tp[1]], f_int(), sp())?
                .1
        }
        1 => {
            b.emit_prim(tb, PrimOp::Add, &[tp[0], tp[1]], f_int(), sp())?
                .1
        }
        2 => {
            b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[0]], f_int(), sp())?
                .1
        }
        3 => {
            b.emit_prim(tb, PrimOp::Sub, &[tp[0], tp[1]], f_int(), sp())?
                .1
        }
        4 => {
            b.emit_prim(tb, PrimOp::Sub, &[tp[1], tp[0]], f_int(), sp())?
                .1
        }
        5 => {
            b.emit_prim(tb, PrimOp::Mul, &[tp[1], tp[0]], f_int(), sp())?
                .1
        }
        6 => {
            b.emit_prim(tb, PrimOp::Mul, &[tp[0], tp[0]], f_int(), sp())?
                .1
        }
        7 => {
            let big = b
                .emit_prim(tb, PrimOp::Add, &[tp[0], cmax], f_int(), sp())?
                .1;
            b.emit_prim(tb, PrimOp::Add, &[big, cmax], f_int(), sp())?.1
        }
        8 => {
            let neg = b
                .emit_prim(tb, PrimOp::Sub, &[tp[0], cmax], f_int(), sp())?
                .1;
            b.emit_prim(tb, PrimOp::Sub, &[neg, cmax], f_int(), sp())?.1
        }
        9 => {
            let a = b
                .emit_prim(tb, PrimOp::Mul, &[tp[0], cmax], f_int(), sp())?
                .1;
            b.emit_prim(tb, PrimOp::Mul, &[c2, a], f_int(), sp())?.1
        }
        10 => {
            let a = b
                .emit_prim(tb, PrimOp::Mul, &[tp[0], cmax], f_int(), sp())?
                .1;
            b.emit_prim(tb, PrimOp::Mul, &[a, c2], f_int(), sp())?.1
        }
        11 => {
            let mut v = tp[0];
            for _ in 0..10 {
                v = b.emit_prim(tb, PrimOp::Add, &[v, c1], f_int(), sp())?.1;
            }
            v
        }
        13 => {
            let neg = b.emit_prim(tb, PrimOp::Sub, &[c2, tp[0]], f_int(), sp())?.1;
            let big = b.emit_prim(tb, PrimOp::Mul, &[neg, cmax], f_int(), sp())?.1;
            b.emit_prim(tb, PrimOp::Sub, &[big, tp[0]], f_int(), sp())?
                .1
        }
        14 => {
            let a = b
                .emit_prim(tb, PrimOp::Add, &[tp[0], cmax], f_int(), sp())?
                .1;
            b.emit_prim(tb, PrimOp::Mul, &[c2, a], f_int(), sp())?.1
        }
        15 => {
            let a = b
                .emit_prim(tb, PrimOp::Add, &[tp[0], cmax], f_int(), sp())?
                .1;
            b.emit_prim(tb, PrimOp::Mul, &[a, c2], f_int(), sp())?.1
        }
        _ => {
            let big = b
                .emit_prim(tb, PrimOp::Mul, &[tp[0], cmax], f_int(), sp())?
                .1;
            b.emit_prim(tb, PrimOp::Add, &[big, big], f_int(), sp())?.1
        }
    };
    let m1 = b
        .emit_prim(tb, PrimOp::MapSet, &[tp[2], key, tp[0]], f_map(), sp())?
        .1;
    b.set_region_results(tb, &[cond, ni, tp[1], m1])?;
    let (th, _) = b.emit_theta(
        body,
        tb,
        &[i0, ps[0], mv],
        &[f_int(), f_int(), f_map()],
        sp(),
    )?;
    b.set_region_results(body, &[ps[0]])?;
    Ok((b.finish(), fid, mk, th))
}

#[test]
fn cov_step_sub_gamma_range_key_and_affine_overflow_guards() -> TestRes {
    let interner = Interner::new();
    let (after, _) = simple_after()?;

    let (b_sub, fid_sub, make_sub, th_sub) =
        simple_map_before(true, false, true, true, false, false)?;
    let cert_sub = build_map_fuse_cert(
        &b_sub,
        &after,
        &interner,
        fid_sub,
        MapFuseLaw::InjectiveKeyStream,
        (make_sub, th_sub),
        KeyInjectivityCert::AffineInductionVar {
            theta_node: th_sub,
            iv_slot: 0,
            iv_stride: -1,
            scale: 1,
            offset: 0,
        },
    )?;
    assert!(verify_map_fuse_cert(&b_sub, &after, &interner, &cert_sub).is_ok());

    let (b_gam, fid_gam, make_gam, th_gam) =
        simple_map_before(false, true, false, false, false, false)?;
    let cert_gam = build_map_fuse_cert(
        &b_gam,
        &after,
        &interner,
        fid_gam,
        MapFuseLaw::InjectiveKeyStream,
        (make_gam, th_gam),
        KeyInjectivityCert::AffineInductionVar {
            theta_node: th_gam,
            iv_slot: 0,
            iv_stride: 1,
            scale: 1,
            offset: 0,
        },
    )?;
    assert!(verify_map_fuse_cert(&b_gam, &after, &interner, &cert_gam).is_ok());

    for bad_inj in [
        KeyInjectivityCert::AffineInductionVar {
            theta_node: th_gam,
            iv_slot: 0,
            iv_stride: 0,
            scale: 1,
            offset: 0,
        },
        KeyInjectivityCert::AffineInductionVar {
            theta_node: th_gam,
            iv_slot: 99,
            iv_stride: 1,
            scale: 1,
            offset: 0,
        },
        KeyInjectivityCert::AffineInductionVar {
            theta_node: th_gam,
            iv_slot: 0,
            iv_stride: 7,
            scale: 1,
            offset: 0,
        },
    ] {
        let c = build_map_fuse_cert(
            &b_gam,
            &after,
            &interner,
            fid_gam,
            MapFuseLaw::InjectiveKeyStream,
            (make_gam, th_gam),
            bad_inj,
        )?;
        assert!(matches!(
            verify_map_fuse_cert(&b_gam, &after, &interner, &c),
            Err(MapFuseCertError::InvalidKeyInjectivity { .. })
        ));
    }

    let (b_ni, fid_ni, make_ni, th_ni) =
        simple_map_before(false, false, false, false, false, true)?;
    let c_ni = build_map_fuse_cert(
        &b_ni,
        &after,
        &interner,
        fid_ni,
        MapFuseLaw::InjectiveKeyStream,
        (make_ni, th_ni),
        KeyInjectivityCert::AffineInductionVar {
            theta_node: th_ni,
            iv_slot: 0,
            iv_stride: 1,
            scale: 1,
            offset: 0,
        },
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&b_ni, &after, &interner, &c_ni),
        Err(MapFuseCertError::InvalidKeyInjectivity { .. })
    ));

    // Escaping via PortCall + ParBool isolation + dangling/empty region guards
    let mut b_esc = ModuleBuilder::new();
    let (fid_e, body_e, _) = b_esc.begin_function(SymId(1), &[], false, sp())?;
    let (m_esc, m_val) = b_esc.emit_prim(body_e, PrimOp::MapMake, &[], f_map(), sp())?;
    let call_out = b_esc
        .emit_port_call(body_e, SymId(77), PortOp::Read, &[m_val], &[f_int()], sp())?
        .1[0];
    b_esc.set_region_results(body_e, &[call_out])?;
    let mod_esc = b_esc.finish();
    let body_e_id = mod_esc.funcs.get(fid_e).ok_or("f")?.body;
    let regs_e = replay::collect_regions(&mod_esc, body_e_id);
    assert!(matches!(
        replay::verify_make_non_escaping(&mod_esc, body_e_id, &regs_e, m_esc, PrimOp::MapMake),
        Err(MapFuseCertError::EscapingCollection { .. })
    ));
    assert!(matches!(
        replay::verify_make_non_escaping(&mod_esc, body_e_id, &[], m_esc, PrimOp::MapMake),
        Err(MapFuseCertError::InvalidMakeNode(_))
    ));
    assert_eq!(
        replay::collect_regions(&mod_esc, RegionId(999)),
        vec![RegionId(999)]
    );

    let mut mod_pb = b_gam.clone();
    if let Some(n) = mod_pb.nodes.get_mut(make_gam) {
        n.kind = NodeKind::ParBool {
            op: ParBoolOp::And,
            branches: IdSpan::EMPTY,
            full_scan: false,
        };
    }
    let body_pb = mod_pb.funcs.get(fid_gam).ok_or("f")?.body;
    assert!(matches!(
        replay::check_isolation_boundaries(
            &mod_pb,
            fid_gam,
            &replay::collect_regions(&mod_pb, body_pb)
        ),
        Err(MapFuseCertError::ForbiddenIsolationBoundary { .. })
    ));

    let mut bad_th = b_gam.clone();
    if let Some(n) = bad_th.nodes.get_mut(th_gam) {
        n.kind = NodeKind::Theta {
            body: RegionId(999),
        };
    }
    let c_bt = MapFuseCert {
        func: fid_gam,
        law: MapFuseLaw::InjectiveKeyStream,
        eliminated_make_node: make_gam,
        producer_theta: th_gam,
        key_injectivity: KeyInjectivityCert::AffineInductionVar {
            theta_node: th_gam,
            iv_slot: 0,
            iv_stride: 1,
            scale: 1,
            offset: 0,
        },
        before_hash: Digest::ZERO,
        after_hash: Digest::ZERO,
        cert_digest: Digest::ZERO,
    };
    assert!(matches!(
        replay::verify_producer_and_injectivity(&bad_th, &[body_pb], &c_bt),
        Err(MapFuseCertError::InvalidKeyInjectivity { .. })
    ));
    assert!(matches!(
        replay::verify_producer_and_injectivity(&b_gam, &[], &c_bt),
        Err(MapFuseCertError::InvalidKeyInjectivity { .. })
    ));

    // Exercise every non-affine / overflow / depth-limit / non-step branch in eval_affine_of_iv
    for mode in 0..=16 {
        let (km, kfid, kmk, kth) = build_key_expr_mod(mode)?;
        let kr = replay::collect_regions(&km, km.funcs.get(kfid).ok_or("f")?.body);
        let kc = MapFuseCert {
            func: kfid,
            law: MapFuseLaw::InjectiveKeyStream,
            eliminated_make_node: kmk,
            producer_theta: kth,
            key_injectivity: KeyInjectivityCert::AffineInductionVar {
                theta_node: kth,
                iv_slot: 0,
                iv_stride: 1,
                scale: 1,
                offset: 0,
            },
            before_hash: Digest::ZERO,
            after_hash: Digest::ZERO,
            cert_digest: Digest::ZERO,
        };
        assert!(
            matches!(
                replay::verify_producer_and_injectivity(&km, &kr, &kc),
                Err(MapFuseCertError::InvalidKeyInjectivity { .. })
            ),
            "mode={mode}"
        );
    }
    Ok(())
}
