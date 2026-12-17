//! Adversarial forged-certificate rejection tests and analysis/rewrite edge-case
//! coverage for UMP-3A (`interproc_sroa_check`, `interproc_sroa_replay`, and
//! `zed-opt::interproc_sroa`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{InterprocSroaConfig, sroa_interproc_aggregates};
use zed_span::Span;
use zed_verify::{
    InterprocSroaCert, InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind,
    SroaAggShape, SroaMapKey, build_interproc_sroa_cert, compute_interproc_sroa_cert_digest,
    verify_interproc_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;
type RecordPair = (ZirModule, ZirModule, InterprocSroaCert, SymId, SymId);

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_atom(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_rec(fields: &[(SymId, ZirType)]) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(fields.to_vec()))
}
fn f_tup(elems: &[ZirType]) -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(elems.to_vec()))
}
fn f_map_any() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Unknown),
        Box::new(ZirType::Int),
    ))
}

fn flip_digest(d: Digest) -> Digest {
    let mut b = *d.as_bytes();
    b[0] ^= 0xFF;
    Digest::from_bytes(b)
}

fn build_simple_record_pair(interner: &mut Interner) -> Result<RecordPair, Box<dyn Error>> {
    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let f_cal = interner.intern("cal");
    let f_main = interner.intern("main");
    let rec_fact = f_rec(&[(sx, ZirType::Int), (sy, ZirType::Int)]);

    let mut b = ModuleBuilder::new();
    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(rec_fact.clone())])?;
    let (_, vx) = b.emit_prim(cr, PrimOp::RecordGet(sx), &[cp[0]], f_int(), sp())?;
    let (_, vy) = b.emit_prim(cr, PrimOp::RecordGet(sy), &[cp[0]], f_int(), sp())?;
    let (_, sum) = b.emit_prim(cr, PrimOp::Add, &[vx, vy], f_int(), sp())?;
    b.set_region_results(cr, &[sum])?;
    let cal_id = b.add_function(f_cal, cr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, kx) = b.emit_const(mr, ConstVal::Atom(sx), f_atom(sx), sp())?;
    let (_, ky) = b.emit_const(mr, ConstVal::Atom(sy), f_atom(sy), sp())?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    let (_, c2) = b.emit_const(mr, ConstVal::Int(Int::from(2_i64)), f_int(), sp())?;
    let (_, rec) = b.emit_prim(mr, PrimOp::RecordMake, &[kx, c1, ky, c2], rec_fact, sp())?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(cal_id),
        },
        &[rec],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(mr, &[out[0]])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);

    let before = b.finish();
    let mut after = before.clone();
    let res = sroa_interproc_aggregates(&mut after, interner, &InterprocSroaConfig::release())?;
    let cert = res.cert.ok_or("missing cert")?;
    Ok((before, after, cert, sx, sy))
}

#[test]
fn forged_cert_digest_and_header_mismatches_rejected() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, cert, _, _) = build_simple_record_pair(&mut interner)?;

    // 1. Tampered before_digest
    let mut bad = cert.clone();
    bad.before_digest = flip_digest(bad.before_digest);
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &bad),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));

    // 2. Tampered after_digest
    let mut bad = cert.clone();
    bad.after_digest = flip_digest(bad.after_digest);
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &bad),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));

    // 3. Tampered cert_digest
    let mut bad = cert.clone();
    bad.cert_digest = flip_digest(bad.cert_digest);
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &bad),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));

    // 4. Changed module.entry with freshly recomputed cert digest
    let mut after_bad_entry = after.clone();
    after_bad_entry.entry = None;
    let c_entry =
        build_interproc_sroa_cert(&before, &after_bad_entry, &interner, cert.entries.clone())?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after_bad_entry, &interner, &c_entry),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));
    Ok(())
}

#[test]
fn forged_cert_entry_ordering_bounds_shapes_and_isolation_rejected() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, cert, sx, sy) = build_simple_record_pair(&mut interner)?;

    // 1. OOB func id
    let oob_entries = vec![InterprocSroaEntry {
        func: FuncId(99),
        kind: InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: SroaAggShape::Tuple(2),
        },
    }];
    let c = build_interproc_sroa_cert(&before, &after, &interner, oob_entries)?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c),
        Err(InterprocSroaCertError::InvalidEntry { .. })
    ));

    // 2. Isolation violation (claiming SROA on exported entry `main` = FuncId(1))
    let iso_entries = vec![InterprocSroaEntry {
        func: FuncId(1),
        kind: InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: SroaAggShape::Tuple(1),
        },
    }];
    let c = build_interproc_sroa_cert(&before, &after, &interner, iso_entries)?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c),
        Err(InterprocSroaCertError::IsolationViolation { .. })
    ));

    // 3. Duplicate / unsorted entries
    let dup_entries = vec![cert.entries[0].clone(), cert.entries[0].clone()];
    let c = build_interproc_sroa_cert(&before, &after, &interner, dup_entries)?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c),
        Err(InterprocSroaCertError::InvalidEntry { .. })
    ));

    // 4. Invalid shapes: empty tuple, unsorted record, duplicate map keys, map return
    let bad_shapes = vec![
        InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: SroaAggShape::Tuple(0),
        },
        InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: SroaAggShape::Record(vec![sy, sx]),
        },
        InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: SroaAggShape::Map(vec![SroaMapKey::Bool(true), SroaMapKey::Bool(true)]),
        },
        InterprocSroaEntryKind::Return {
            result_index: 0,
            shape: SroaAggShape::Map(vec![SroaMapKey::Int(1)]),
        },
    ];
    for kind in bad_shapes {
        let entries = vec![InterprocSroaEntry {
            func: FuncId(0),
            kind,
        }];
        let c = build_interproc_sroa_cert(&before, &after, &interner, entries)?;
        assert!(matches!(
            verify_interproc_sroa_cert(&before, &after, &interner, &c),
            Err(InterprocSroaCertError::InvalidEntry { .. })
        ));
    }

    // 5. Arity mismatch: claim empty entries on actually-rewritten (before, after)
    let c_empty = build_interproc_sroa_cert(&before, &after, &interner, Vec::new())?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c_empty),
        Err(InterprocSroaCertError::ArityMismatch { .. })
    ));

    // 6. OOB param_index on valid func
    let oob_param = vec![InterprocSroaEntry {
        func: FuncId(0),
        kind: InterprocSroaEntryKind::Param {
            param_index: 5,
            shape: SroaAggShape::Tuple(2),
        },
    }];
    let c = build_interproc_sroa_cert(&before, &after, &interner, oob_param)?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c),
        Err(InterprocSroaCertError::InvalidEntry { .. })
    ));

    // 7. Wrong shape (Tuple(2) instead of Record([x, y])) on identical arity
    let wrong_shape = vec![InterprocSroaEntry {
        func: FuncId(0),
        kind: InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: SroaAggShape::Tuple(2),
        },
    }];
    let c = build_interproc_sroa_cert(&before, &after, &interner, wrong_shape)?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c),
        Err(InterprocSroaCertError::CallSiteMismatch { .. }
            | InterprocSroaCertError::LeakedAggregateHandle { .. })
    ));
    Ok(())
}

#[test]
fn map_sroa_bool_atom_str_keys_and_cert_digest_determinism() -> TestRes {
    let mut interner = Interner::new();
    let s_tag = interner.intern("tag");
    let f_read = interner.intern("read_mixed_map");
    let f_main = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (rr, rp) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_map_any())])?;
    let (_, kb) = b.emit_const(rr, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, ka) = b.emit_const(rr, ConstVal::Atom(s_tag), f_atom(s_tag), sp())?;
    let (_, ks) = b.emit_const(rr, ConstVal::Str("k".to_owned()), f_str(), sp())?;
    let (_, vb) = b.emit_prim(rr, PrimOp::MapGet, &[rp[0], kb], f_int(), sp())?;
    let (_, va) = b.emit_prim(rr, PrimOp::MapGet, &[rp[0], ka], f_int(), sp())?;
    let (_, vs) = b.emit_prim(rr, PrimOp::MapGet, &[rp[0], ks], f_int(), sp())?;
    let (_, s1) = b.emit_prim(rr, PrimOp::Add, &[vb, va], f_int(), sp())?;
    let (_, s2) = b.emit_prim(rr, PrimOp::Add, &[s1, vs], f_int(), sp())?;
    b.set_region_results(rr, &[s2])?;
    let read_id = b.add_function(f_read, rr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, mkb) = b.emit_const(mr, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, mvb) = b.emit_const(mr, ConstVal::Int(Int::from(10_i64)), f_int(), sp())?;
    let (_, mka) = b.emit_const(mr, ConstVal::Atom(s_tag), f_atom(s_tag), sp())?;
    let (_, mva) = b.emit_const(mr, ConstVal::Int(Int::from(20_i64)), f_int(), sp())?;
    let (_, mks) = b.emit_const(mr, ConstVal::Str("k".to_owned()), f_str(), sp())?;
    let (_, mvs) = b.emit_const(mr, ConstVal::Int(Int::from(30_i64)), f_int(), sp())?;
    let (_, mp) = b.emit_prim(
        mr,
        PrimOp::MapMake,
        &[mkb, mvb, mka, mva, mks, mvs],
        f_map_any(),
        sp(),
    )?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(read_id),
        },
        &[mp],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(mr, &[out[0]])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);

    let mut module = b.finish();
    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.params_scalarized, 1);
    let cert = res.cert.as_ref().ok_or("missing cert")?;
    let d1 = compute_interproc_sroa_cert_digest(
        cert.before_digest,
        cert.after_digest,
        &cert.entries,
        &interner,
    );
    assert_eq!(d1, cert.cert_digest);
    Ok(())
}

#[test]
fn multi_callsite_fact_joining_and_repr_conflict_refusal() -> TestRes {
    let mut interner = Interner::new();
    let f_use = interner.intern("use_tup");
    let f_main = interner.intern("main");
    let tup_fact = f_tup(&[ZirType::Unknown, ZirType::Int]);

    let build_with_repr = |conflict_repr: bool| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (ur, up) =
            b.create_region(RegionKind::Function, &[ParamSpec::new(tup_fact.clone())])?;
        let (_, v0) = b.emit_prim(ur, PrimOp::TupleGet(0), &[up[0]], EdgeFact::unknown(), sp())?;
        let (_, v1) = b.emit_prim(ur, PrimOp::TupleGet(1), &[up[0]], f_int(), sp())?;
        let (_, _sink) = b.emit_prim(ur, PrimOp::Add, &[v1, v1], f_int(), sp())?;
        b.set_region_results(ur, &[v0])?;
        let use_id = b.add_function(f_use, ur, false, sp())?;

        let (mr, _) = b.create_region(RegionKind::Function, &[])?;
        let (_, a0) = if conflict_repr {
            b.emit_const(mr, ConstVal::Bool(false), f_bool(), sp())?
        } else {
            b.emit_const(mr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?
        };
        let (_, a1) = b.emit_const(mr, ConstVal::Int(Int::from(2_i64)), f_int(), sp())?;
        let (_, t1) = b.emit_prim(mr, PrimOp::TupleMake, &[a0, a1], tup_fact.clone(), sp())?;
        let (_, _o1) = b.emit_node(
            mr,
            NodeKind::Apply {
                target: ApplyTarget::Direct(use_id),
            },
            &[t1],
            &[EdgeFact::unknown()],
            sp(),
        )?;

        let (_, b0) = if conflict_repr {
            b.emit_const(mr, ConstVal::Str("heap".to_owned()), f_str(), sp())?
        } else {
            b.emit_const(mr, ConstVal::Bool(true), f_bool(), sp())?
        };
        let (_, b1) = b.emit_const(mr, ConstVal::Int(Int::from(3_i64)), f_int(), sp())?;
        let (_, t2) = b.emit_prim(mr, PrimOp::TupleMake, &[b0, b1], tup_fact.clone(), sp())?;
        let (_, o2) = b.emit_node(
            mr,
            NodeKind::Apply {
                target: ApplyTarget::Direct(use_id),
            },
            &[t2],
            &[EdgeFact::unknown()],
            sp(),
        )?;
        b.set_region_results(mr, &[o2[0]])?;
        let main_id = b.add_function(f_main, mr, true, sp())?;
        b.set_entry(main_id);
        Ok(b.finish())
    };

    // Without repr conflict: joins Int + Bool -> Union and scalarizes cleanly!
    let mut ok_mod = build_with_repr(false)?;
    let res_ok =
        sroa_interproc_aggregates(&mut ok_mod, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res_ok.stats.params_scalarized, 1);
    assert_eq!(res_ok.stats.call_sites_rewritten, 2);

    // With UnboxedI64 vs BoxedWord conflict: refuses cleanly!
    let mut bad_mod = build_with_repr(true)?;
    let res_bad =
        sroa_interproc_aggregates(&mut bad_mod, &interner, &InterprocSroaConfig::release())?;
    assert!(!res_bad.stats.changed());
    Ok(())
}

#[test]
fn explicit_return_node_in_return_sroa_rewritten() -> TestRes {
    let mut interner = Interner::new();
    let f_mk = interner.intern("mk");
    let f_main = interner.intern("main");
    let tup_fact = f_tup(&[ZirType::Int, ZirType::Int]);

    let mut b = ModuleBuilder::new();
    let (kr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c3) = b.emit_const(kr, ConstVal::Int(Int::from(3_i64)), f_int(), sp())?;
    let (_, c4) = b.emit_const(kr, ConstVal::Int(Int::from(4_i64)), f_int(), sp())?;
    let (_, tup) = b.emit_prim(kr, PrimOp::TupleMake, &[c3, c4], tup_fact.clone(), sp())?;
    let (_, _) = b.emit_node(kr, NodeKind::Return, &[tup], &[], sp())?;
    b.set_region_results(kr, &[tup])?;
    let mk_id = b.add_function(f_mk, kr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(mk_id),
        },
        &[],
        &[tup_fact],
        sp(),
    )?;
    let (_, a) = b.emit_prim(mr, PrimOp::TupleGet(0), &[out[0]], f_int(), sp())?;
    let (_, c) = b.emit_prim(mr, PrimOp::TupleGet(1), &[out[0]], f_int(), sp())?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[a, c], f_int(), sp())?;
    b.set_region_results(mr, &[sum])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);

    let mut module = b.finish();
    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.returns_scalarized, 1);
    assert_eq!(res.stats.allocations_eliminated, 1);
    Ok(())
}

#[test]
fn uncertified_mode_invalid_zir_and_gamma_leaked_return_paths() -> TestRes {
    let mut interner = Interner::new();
    let f_mk = interner.intern("mk");
    let f_main = interner.intern("main");
    let tup_fact = f_tup(&[ZirType::Int, ZirType::Int]);

    // 1. Uncertified mode (certify: false) on a changed module returns (None, None).
    let (before_mod, _, _, _, _) = build_simple_record_pair(&mut interner)?;
    let mut ok_mod = before_mod.clone();
    let mut cfg = InterprocSroaConfig::release();
    cfg.certify = false;
    let res = sroa_interproc_aggregates(&mut ok_mod, &interner, &cfg)?;
    assert!(res.stats.changed() && res.cert.is_none() && res.audit.is_none());

    // 2. Invalid before/after ZIR rejected by build & verify.
    let valid_mod = before_mod;
    let mut bad_mod = valid_mod.clone();
    bad_mod.entry = Some(FuncId(999));
    assert!(build_interproc_sroa_cert(&bad_mod, &valid_mod, &interner, vec![]).is_err());
    assert!(build_interproc_sroa_cert(&valid_mod, &bad_mod, &interner, vec![]).is_err());
    let empty_cert = build_interproc_sroa_cert(&valid_mod, &valid_mod, &interner, vec![])?;
    assert!(verify_interproc_sroa_cert(&bad_mod, &valid_mod, &interner, &empty_cert).is_err());
    assert!(verify_interproc_sroa_cert(&valid_mod, &bad_mod, &interner, &empty_cert).is_err());

    // 3. Return aggregate passed to non-projection op + Gamma subregion in caller.
    let mut b = ModuleBuilder::new();
    let (kr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(kr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    let (_, c2) = b.emit_const(kr, ConstVal::Int(Int::from(2_i64)), f_int(), sp())?;
    let (_, tup) = b.emit_prim(kr, PrimOp::TupleMake, &[c1, c2], tup_fact.clone(), sp())?;
    b.set_region_results(kr, &[tup])?;
    let mk_id = b.add_function(f_mk, kr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(mk_id),
        },
        &[],
        &[tup_fact],
        sp(),
    )?;
    let (_, cond) = b.emit_const(mr, ConstVal::Bool(true), f_bool(), sp())?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b0) = b.emit_const(br0, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    b.set_region_results(br0, &[b0])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b1) = b.emit_const(br1, ConstVal::Int(Int::from(2_i64)), f_int(), sp())?;
    b.set_region_results(br1, &[b1])?;
    let (_, g_out) = b.emit_gamma(mr, cond, &[], &[br0, br1], &[f_int()], sp())?;
    let (_, leaked) = b.emit_prim(mr, PrimOp::Add, &[out[0], g_out[0]], f_int(), sp())?;
    b.set_region_results(mr, &[leaked])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);
    let mut g_mod = b.finish();
    let g_res = sroa_interproc_aggregates(&mut g_mod, &interner, &InterprocSroaConfig::release())?;
    assert!(!g_res.stats.changed());

    let forged = build_interproc_sroa_cert(
        &g_mod,
        &g_mod,
        &interner,
        vec![InterprocSroaEntry {
            func: mk_id,
            kind: InterprocSroaEntryKind::Return {
                result_index: 0,
                shape: SroaAggShape::Tuple(2),
            },
        }],
    )?;
    assert!(verify_interproc_sroa_cert(&g_mod, &g_mod, &interner, &forged).is_err());
    Ok(())
}
