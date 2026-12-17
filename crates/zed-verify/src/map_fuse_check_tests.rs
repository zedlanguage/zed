//! Unit tests and forged-certificate negative controls for [`super`].

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::builder::{ModuleBuilder, ParamSpec};
use zed_zir::{
    ConstVal, EdgeFact, FuncId, NodeId, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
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
fn f_set() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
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

#[derive(Clone, Copy)]
enum KeyMode {
    Direct,
    Affine(i64, i64),
    Tuple(i64, i64),
    Mod7,
    ArrayLoad,
}

fn build_map_module(
    mode: KeyMode,
    with_remove: bool,
    escape_map: bool,
    cryptosafe: bool,
) -> Result<(ZirModule, FuncId, NodeId, NodeId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, body, ps) = b.begin_function(
        SymId(1),
        &[pspec(1, f_int()), pspec(2, f_arr.clone())],
        false,
        sp(),
    )?;
    let c0 = c_int(&mut b, body, 0)?;
    let (make_n, empty_m) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let specs = [
        pspec(3, f_int()),
        pspec(4, f_int()),
        pspec(5, f_arr),
        pspec(6, f_map()),
    ];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let key = match mode {
        KeyMode::Direct => tp[0],
        KeyMode::Affine(a, c) => {
            let ca = c_int(&mut b, tb, a)?;
            let cc = c_int(&mut b, tb, c)?;
            let (_, prod) = b.emit_prim(tb, PrimOp::Mul, &[tp[0], ca], f_int(), sp())?;
            b.emit_prim(tb, PrimOp::Add, &[prod, cc], f_int(), sp())?.1
        }
        KeyMode::Tuple(a, c) => {
            let ca = c_int(&mut b, tb, a)?;
            let cc = c_int(&mut b, tb, c)?;
            let (_, prod) = b.emit_prim(tb, PrimOp::Mul, &[ca, tp[0]], f_int(), sp())?;
            let (_, aff) = b.emit_prim(tb, PrimOp::Sub, &[prod, cc], f_int(), sp())?;
            b.emit_prim(
                tb,
                PrimOp::TupleMake,
                &[tp[1], aff],
                EdgeFact::unknown(),
                sp(),
            )?
            .1
        }
        KeyMode::Mod7 => {
            let c7 = c_int(&mut b, tb, 7)?;
            b.emit_prim(tb, PrimOp::Mod, &[tp[0], c7], f_int(), sp())?.1
        }
        KeyMode::ArrayLoad => {
            b.emit_prim(tb, PrimOp::ArrayGet, &[tp[2], tp[0]], f_int(), sp())?
                .1
        }
    };
    let (_, m1) = b.emit_prim(tb, PrimOp::MapSet, &[tp[3], key, tp[0]], f_map(), sp())?;
    let m_next = if with_remove {
        b.emit_prim(tb, PrimOp::MapRemove, &[m1, key], f_map(), sp())?
            .1
    } else {
        m1
    };
    let c1 = c_int(&mut b, tb, 1)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], tp[2], m_next])?;
    let (theta_n, touts) = b.emit_theta(
        body,
        tb,
        &[c0, ps[0], ps[1], empty_m],
        &[
            f_int(),
            f_int(),
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            f_map(),
        ],
        sp(),
    )?;
    if escape_map {
        b.set_region_results(body, &[touts[3]])?;
    } else {
        let (_, len) = b.emit_prim(body, PrimOp::MapLen, &[touts[3]], f_int(), sp())?;
        b.set_region_results(body, &[len])?;
    }
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    Ok((m, fid, make_n, theta_n))
}

fn build_fused_scalar_module() -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (_fid, body, ps) =
        b.begin_function(SymId(1), &[pspec(1, f_int()), pspec(2, f_arr)], false, sp())?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.finish())
}

fn build_set_module(
    with_remove: bool,
) -> Result<(ZirModule, FuncId, NodeId, NodeId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(SymId(1), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(&mut b, body, 0)?;
    let (make_n, empty_s) = b.emit_prim(body, PrimOp::SetMake, &[], f_set(), sp())?;
    let specs = [pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_set())];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, s1) = b.emit_prim(tb, PrimOp::SetInsert, &[tp[2], tp[0]], f_set(), sp())?;
    let s_next = if with_remove {
        b.emit_prim(tb, PrimOp::SetRemove, &[s1, tp[0]], f_set(), sp())?
            .1
    } else {
        s1
    };
    let c1 = c_int(&mut b, tb, 1)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], s_next])?;
    let (theta_n, touts) = b.emit_theta(
        body,
        tb,
        &[c0, ps[0], empty_s],
        &[f_int(), f_int(), f_set()],
        sp(),
    )?;
    let (_, has) = b.emit_prim(
        body,
        PrimOp::SetContains,
        &[touts[2], ps[0]],
        f_bool(),
        sp(),
    )?;
    b.set_region_results(body, &[has])?;
    Ok((b.finish(), fid, make_n, theta_n))
}

#[test]
fn verifies_valid_m1_m2a_m2b_m2c_and_m3_certs() -> TestRes {
    let intern = Interner::new();
    let after = build_fused_scalar_module()?;
    // M1 with MapRemove allowed
    let (b1, fid, mk, th) = build_map_module(KeyMode::Mod7, true, false, false)?;
    let c1 = build_map_fuse_cert(
        &b1,
        &after,
        &intern,
        fid,
        MapFuseLaw::PointQueryInversion,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    let r1 = verify_map_fuse_cert(&b1, &after, &intern, &c1)?;
    assert_eq!(r1.grade, Grade::Proved);
    assert_eq!((r1.makes_before, r1.makes_after), (1, 0));

    // M2a Direct IV
    let (b2, fid, mk, th) = build_map_module(KeyMode::Direct, false, false, false)?;
    let c2 = build_map_fuse_cert(
        &b2,
        &after,
        &intern,
        fid,
        MapFuseLaw::InjectiveKeyStream,
        (mk, th),
        KeyInjectivityCert::DirectInductionVar {
            theta_node: th,
            iv_slot: 0,
            stride: 1,
        },
    )?;
    assert_eq!(
        verify_map_fuse_cert(&b2, &after, &intern, &c2)?.grade,
        Grade::Proved
    );

    // M2a Affine IV (3*i + 5)
    let (b3, fid, mk, th) = build_map_module(KeyMode::Affine(3, 5), false, false, false)?;
    let c3 = build_map_fuse_cert(
        &b3,
        &after,
        &intern,
        fid,
        MapFuseLaw::InjectiveKeyStream,
        (mk, th),
        KeyInjectivityCert::AffineInductionVar {
            theta_node: th,
            iv_slot: 0,
            iv_stride: 1,
            scale: 3,
            offset: 5,
        },
    )?;
    assert_eq!(
        verify_map_fuse_cert(&b3, &after, &intern, &c3)?.grade,
        Grade::Proved
    );

    // M2c Tuple Component (2*i - 7 at index 1)
    let (b4, fid, mk, th) = build_map_module(KeyMode::Tuple(2, 7), false, false, false)?;
    let c4 = build_map_fuse_cert(
        &b4,
        &after,
        &intern,
        fid,
        MapFuseLaw::MapPipeline,
        (mk, th),
        KeyInjectivityCert::TupleComponent {
            theta_node: th,
            iv_slot: 0,
            iv_stride: 1,
            tuple_index: 1,
            scale: 2,
            offset: -7,
        },
    )?;
    assert_eq!(
        verify_map_fuse_cert(&b4, &after, &intern, &c4)?.grade,
        Grade::Proved
    );

    // M2b Idempotent fold (Mod7 allowed without remove)
    let (b5, fid, mk, th) = build_map_module(KeyMode::Mod7, false, false, false)?;
    let c5 = build_map_fuse_cert(
        &b5,
        &after,
        &intern,
        fid,
        MapFuseLaw::IdempotentKeyFold,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    assert_eq!(
        verify_map_fuse_cert(&b5, &after, &intern, &c5)?.grade,
        Grade::Proved
    );

    // M3 SetMembershipInversion & SetInjectiveStream & SetIdempotentFold
    let (bs, fid, mk, th) = build_set_module(true)?;
    let mut b_after_s = ModuleBuilder::new();
    let (_, body, ps) = b_after_s.begin_function(SymId(1), &[pspec(1, f_int())], false, sp())?;
    let (_, tr) = b_after_s.emit_const(body, ConstVal::Bool(true), f_bool(), sp())?;
    let _ = ps;
    b_after_s.set_region_results(body, &[tr])?;
    let after_s = b_after_s.finish();
    let cs1 = build_map_fuse_cert(
        &bs,
        &after_s,
        &intern,
        fid,
        MapFuseLaw::SetMembershipInversion,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    assert_eq!(
        verify_map_fuse_cert(&bs, &after_s, &intern, &cs1)?.grade,
        Grade::Proved
    );

    let (bs2, fid, mk, th) = build_set_module(false)?;
    let cs2 = build_map_fuse_cert(
        &bs2,
        &after_s,
        &intern,
        fid,
        MapFuseLaw::SetInjectiveStream,
        (mk, th),
        KeyInjectivityCert::DirectInductionVar {
            theta_node: th,
            iv_slot: 0,
            stride: 1,
        },
    )?;
    assert_eq!(
        verify_map_fuse_cert(&bs2, &after_s, &intern, &cs2)?.grade,
        Grade::Proved
    );
    let cs3 = build_map_fuse_cert(
        &bs2,
        &after_s,
        &intern,
        fid,
        MapFuseLaw::SetIdempotentFold,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    assert_eq!(
        verify_map_fuse_cert(&bs2, &after_s, &intern, &cs3)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn rejects_forged_injectivity_mod_and_array_load() -> TestRes {
    let intern = Interner::new();
    let after = build_fused_scalar_module()?;
    for mode in [KeyMode::Mod7, KeyMode::ArrayLoad] {
        let (before, fid, mk, th) = build_map_module(mode, false, false, false)?;
        let forged = build_map_fuse_cert(
            &before,
            &after,
            &intern,
            fid,
            MapFuseLaw::InjectiveKeyStream,
            (mk, th),
            KeyInjectivityCert::DirectInductionVar {
                theta_node: th,
                iv_slot: 0,
                stride: 1,
            },
        )?;
        assert!(matches!(
            verify_map_fuse_cert(&before, &after, &intern, &forged),
            Err(MapFuseCertError::InvalidKeyInjectivity { .. })
        ));
    }
    Ok(())
}

#[test]
fn rejects_escape_isolation_tampering_and_no_elim() -> TestRes {
    let intern = Interner::new();
    let after = build_fused_scalar_module()?;
    // Escaping Map
    let (b_esc, fid, mk, th) = build_map_module(KeyMode::Direct, false, true, false)?;
    let c_esc = build_map_fuse_cert(
        &b_esc,
        &after,
        &intern,
        fid,
        MapFuseLaw::PointQueryInversion,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&b_esc, &after, &intern, &c_esc),
        Err(MapFuseCertError::EscapingCollection { .. })
    ));

    // @cryptosafe boundary
    let (b_cs, fid, mk, th) = build_map_module(KeyMode::Direct, false, false, true)?;
    let c_cs = build_map_fuse_cert(
        &b_cs,
        &after,
        &intern,
        fid,
        MapFuseLaw::PointQueryInversion,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&b_cs, &after, &intern, &c_cs),
        Err(MapFuseCertError::ForbiddenIsolationBoundary { .. })
    ));

    // No allocation eliminated (before == after)
    let (b_ok, fid, mk, th) = build_map_module(KeyMode::Direct, false, false, false)?;
    let c_no_elim = build_map_fuse_cert(
        &b_ok,
        &b_ok,
        &intern,
        fid,
        MapFuseLaw::PointQueryInversion,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&b_ok, &b_ok, &intern, &c_no_elim),
        Err(MapFuseCertError::NoAllocationEliminated {
            before: 1,
            after: 1
        })
    ));

    // Tampered cert digest, before_hash, after_hash
    let mut c_tamper = build_map_fuse_cert(
        &b_ok,
        &after,
        &intern,
        fid,
        MapFuseLaw::PointQueryInversion,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    c_tamper.cert_digest = Digest::ZERO;
    assert_eq!(
        verify_map_fuse_cert(&b_ok, &after, &intern, &c_tamper),
        Err(MapFuseCertError::CertDigestMismatch)
    );
    c_tamper.before_hash = Digest::ZERO;
    c_tamper.cert_digest = compute_map_fuse_cert_digest(&c_tamper);
    assert_eq!(
        verify_map_fuse_cert(&b_ok, &after, &intern, &c_tamper),
        Err(MapFuseCertError::BeforeHashMismatch)
    );
    c_tamper.before_hash = zed_zir::alpha_hash_module(&b_ok, &intern)?;
    c_tamper.after_hash = Digest::ZERO;
    c_tamper.cert_digest = compute_map_fuse_cert_digest(&c_tamper);
    assert_eq!(
        verify_map_fuse_cert(&b_ok, &after, &intern, &c_tamper),
        Err(MapFuseCertError::AfterHashMismatch)
    );

    // MapRemove rejected on M2b / M2a
    let (b_rm, fid, mk, th) = build_map_module(KeyMode::Direct, true, false, false)?;
    let c_rm = build_map_fuse_cert(
        &b_rm,
        &after,
        &intern,
        fid,
        MapFuseLaw::IdempotentKeyFold,
        (mk, th),
        KeyInjectivityCert::NotRequired,
    )?;
    assert!(matches!(
        verify_map_fuse_cert(&b_rm, &after, &intern, &c_rm),
        Err(MapFuseCertError::InvalidKeyInjectivity { .. })
    ));
    Ok(())
}
