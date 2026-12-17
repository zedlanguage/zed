//! Exhaustive soundness, fail-closed rejection, and coverage tests for
//! `interproc_sroa_check.rs` and `interproc_sroa_replay.rs`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::similar_names,
    clippy::too_many_lines,
    reason = "integration test fixture builders and assertions"
)]

mod edge;
mod helpers;
mod reject;

use helpers::*;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, InterprocSroaCertError, MAX_INTERPROC_SROA_FIELDS, MAX_INTERPROC_SROA_MAP_KEYS,
    SroaAggShape, SroaMapKey, build_interproc_sroa_cert, extract_const_scalar_key,
    extract_shape_from_make, verify_interproc_sroa_cert,
};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

#[test]
fn sroa_shape_validity_and_extractors_cover_all_branches() {
    let mut it = Interner::new();
    let (a, b) = (it.intern("a"), it.intern("b"));
    assert_eq!(SroaAggShape::Record(vec![a, b]).field_count(), 2);
    assert_eq!(SroaAggShape::Tuple(3).field_count(), 3);
    assert_eq!(SroaAggShape::Map(vec![SroaMapKey::Int(1)]).field_count(), 1);

    assert!(SroaAggShape::Record(vec![a, b]).is_valid(true));
    assert!(!SroaAggShape::Record(vec![]).is_valid(false));
    assert!(!SroaAggShape::Record(vec![b, a]).is_valid(false));
    let too_many_rec: Vec<SymId> = (0..=MAX_INTERPROC_SROA_FIELDS)
        .map(|i| it.intern(&format!("f{i}")))
        .collect();
    assert!(!SroaAggShape::Record(too_many_rec).is_valid(false));

    assert!(SroaAggShape::Tuple(1).is_valid(true));
    assert!(!SroaAggShape::Tuple(0).is_valid(false));
    assert!(!SroaAggShape::Tuple((MAX_INTERPROC_SROA_FIELDS + 1) as u32).is_valid(false));

    let mk = vec![
        SroaMapKey::Int(1),
        SroaMapKey::Bool(true),
        SroaMapKey::Atom(a),
        SroaMapKey::Str("k".to_owned()),
    ];
    assert!(SroaAggShape::Map(mk.clone()).is_valid(false));
    assert!(!SroaAggShape::Map(mk).is_valid(true));
    assert!(!SroaAggShape::Map(vec![]).is_valid(false));
    let too_many_map: Vec<SroaMapKey> = (0..=MAX_INTERPROC_SROA_MAP_KEYS)
        .map(|i| SroaMapKey::Int(i as i64))
        .collect();
    assert!(!SroaAggShape::Map(too_many_map).is_valid(false));

    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (r0, ps0) = mb
        .create_region(RegionKind::Function, &[ParamSpec::new(int_f())])
        .unwrap();
    let ci = mb
        .emit_const(r0, ConstVal::Int(Int::from(7)), int_f(), sp)
        .unwrap()
        .1;
    let cb = mb
        .emit_const(r0, ConstVal::Bool(false), bool_f(), sp)
        .unwrap()
        .1;
    let ca = mb
        .emit_const(r0, ConstVal::Atom(a), atom_f(), sp)
        .unwrap()
        .1;
    let cs = mb
        .emit_const(r0, ConstVal::Str("hi".to_owned()), str_f(), sp)
        .unwrap()
        .1;
    let cu = mb
        .emit_const(r0, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
        .unwrap()
        .1;
    let (n_add, add) = mb
        .emit_prim(r0, PrimOp::Add, &[ci, ci], int_f(), sp)
        .unwrap();
    let (n_ro, _) = mb
        .emit_prim(r0, PrimOp::RecordMake, &[ca], unk_f(), sp)
        .unwrap();
    let (n_rk, _) = mb
        .emit_prim(r0, PrimOp::RecordMake, &[ci, ci], unk_f(), sp)
        .unwrap();
    let (n_rd, _) = mb
        .emit_prim(r0, PrimOp::RecordMake, &[ca, ci, ca, ci], unk_f(), sp)
        .unwrap();
    let (n_te, _) = mb
        .emit_prim(r0, PrimOp::TupleMake, &[], unk_f(), sp)
        .unwrap();
    let (n_mo, _) = mb
        .emit_prim(r0, PrimOp::MapMake, &[ci], unk_f(), sp)
        .unwrap();
    let (n_md, _) = mb
        .emit_prim(r0, PrimOp::MapMake, &[ci, ci, ci, ci], unk_f(), sp)
        .unwrap();
    mb.set_region_results(r0, &[add]).unwrap();
    let m0 = mb.add_function(it.intern("f"), r0, true, sp).unwrap();
    mb.set_entry(m0);
    let m = mb.finish();

    assert_eq!(extract_const_scalar_key(&m, ps0[0]), None);
    assert_eq!(extract_const_scalar_key(&m, ci), Some(SroaMapKey::Int(7)));
    assert_eq!(
        extract_const_scalar_key(&m, cb),
        Some(SroaMapKey::Bool(false))
    );
    assert_eq!(extract_const_scalar_key(&m, ca), Some(SroaMapKey::Atom(a)));
    assert_eq!(
        extract_const_scalar_key(&m, cs),
        Some(SroaMapKey::Str("hi".to_owned()))
    );
    assert_eq!(extract_const_scalar_key(&m, cu), None);
    assert_eq!(extract_const_scalar_key(&m, add), None);

    for nid in [n_add, n_ro, n_rk, n_rd, n_te, n_mo, n_md] {
        assert_eq!(extract_shape_from_make(&m, nid), None);
    }
}

#[test]
fn sroa_valid_param_return_and_nested_load_param_regression() {
    let mut it = Interner::new();
    let (fa, fb) = (it.intern("a"), it.intern("b"));
    for shape in [
        SroaAggShape::Record(vec![fa, fb]),
        SroaAggShape::Tuple(2),
        SroaAggShape::Map(vec![
            SroaMapKey::Int(1),
            SroaMapKey::Bool(true),
            SroaMapKey::Atom(fa),
            SroaMapKey::Str("s".to_owned()),
        ]),
    ] {
        let (before, after, entries, _) = build_param_sroa_pair(&mut it, &shape, false);
        let cert = build_interproc_sroa_cert(&before, &after, &it, entries).expect("build");
        let rep = verify_interproc_sroa_cert(&before, &after, &it, &cert).expect("verify");
        assert_eq!(rep.grade, Grade::Proved);
        assert_eq!(rep.param_entries_verified, 1);
        assert_eq!(rep.call_sites_verified, 1);
    }

    for shape in [SroaAggShape::Record(vec![fa, fb]), SroaAggShape::Tuple(2)] {
        let (before, after, entries, _, _) = build_return_to_param_pair(&mut it, &shape);
        let cert = build_interproc_sroa_cert(&before, &after, &it, entries).expect("build");
        let rep = verify_interproc_sroa_cert(&before, &after, &it, &cert).expect("verify");
        assert_eq!(rep.param_entries_verified, 1);
        assert_eq!(rep.return_entries_verified, 1);
        assert_eq!(rep.call_sites_verified, 2);
    }

    // Regression for Soundness Bug #1: LoadParam inside nested Gamma MUST fail closed!
    let shape = SroaAggShape::Tuple(2);
    let (before, after, entries, callee) = build_param_sroa_pair(&mut it, &shape, true);
    let cert = build_interproc_sroa_cert(&before, &after, &it, entries).expect("build");
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &it, &cert),
        Err(InterprocSroaCertError::LeakedAggregateHandle { func, .. }) if func == callee
    ));
}
