//! Unit tests for `vectorize::slp_plan` F32 contiguous memory packs,
//! struct/tuple/array producer-affinity ordering, i64 bounds, and `loop_plan`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp, RemapMoveKind,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail,
};

use super::{SlpPackOp, plan_module_slp_packs};
use crate::vectorize::{SimdElemKind, SimdTargetSpec};

pub(super) type Res = Result<(), Box<dyn Error>>;

pub(super) fn sp() -> Span {
    Span::synthetic()
}

fn iv_int(lo: i64, hi: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

fn cong_int(v: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary {
        congruence: Congruence::new(Int::from(v), Int::from(0)),
        ..DomainSummary::default()
    });
    f
}

fn fset_int(vals: &[i64]) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary {
        finite_set: Some(vals.iter().copied().map(Int::from).collect()),
        ..DomainSummary::default()
    });
    f
}

fn bot_int() -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::bottom());
    f
}

#[test]
fn slp_plan_f32_mem_ops_and_struct_tuple_affinity_order() -> Res {
    assert_eq!(SlpPackOp::LoadF32.elem(), SimdElemKind::F32);
    assert_eq!(SlpPackOp::StoreF32.elem(), SimdElemKind::F32);
    assert_eq!(SlpPackOp::LoadF32.tag(), 17);
    assert_eq!(SlpPackOp::StoreF32.tag(), 18);

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let arr32_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F32)));
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64; 2]));
    let rec_f = EdgeFact::typed(ZirType::Unknown);
    let int_f = EdgeFact::typed(ZirType::Int);

    let (fid, rid, params) = b.begin_function(
        interner.intern("f32_mem_and_agg"),
        &[
            ParamSpec::new(arr32_f.clone()),
            ParamSpec::new(arr32_f.clone()),
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(tup_f),
            ParamSpec::new(rec_f),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (a_in, mut a_out, k32, tup, rec, k64) = (
        params[0], params[1], params[2], params[3], params[4], params[5],
    );

    let mut ys = Vec::new();
    let mut cs = Vec::new();
    for i in 0..4i64 {
        let (_, ci) = b.emit_const(rid, ConstVal::Int(Int::from(i)), int_f.clone(), sp())?;
        let (_, xi) = b.emit_prim(rid, PrimOp::ArrayGet, &[a_in, ci], f32_f.clone(), sp())?;
        let (_, yi) = b.emit_prim(rid, PrimOp::Mul, &[xi, k32], f32_f.clone(), sp())?;
        cs.push(ci);
        ys.push(yi);
    }
    for i in 0..4 {
        let (_, next) = b.emit_prim(
            rid,
            PrimOp::ArraySet,
            &[a_out, cs[i], ys[i]],
            arr32_f.clone(),
            sp(),
        )?;
        a_out = next;
    }

    let (_, neg1) = b.emit_const(rid, ConstVal::Int(Int::from(-1)), int_f, sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[a_in, neg1], f32_f, sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArraySet, &[a_out, neg1, ys[0]], arr32_f, sp())?;

    let (_, t1) = b.emit_prim(rid, PrimOp::TupleGet(1), &[tup], f64_f.clone(), sp())?;
    let (_, t0) = b.emit_prim(rid, PrimOp::TupleGet(0), &[tup], f64_f.clone(), sp())?;
    let (nt1, _) = b.emit_prim(rid, PrimOp::Add, &[t1, k64], f64_f.clone(), sp())?;
    let (nt0, _) = b.emit_prim(rid, PrimOp::Add, &[t0, k64], f64_f.clone(), sp())?;

    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let (_, ry) = b.emit_prim(rid, PrimOp::RecordGet(sy), &[rec], f64_f.clone(), sp())?;
    let (_, rx) = b.emit_prim(rid, PrimOp::RecordGet(sx), &[rec], f64_f.clone(), sp())?;
    let (nry, _) = b.emit_prim(rid, PrimOp::Sub, &[ry, k64], f64_f.clone(), sp())?;
    let (nrx, _) = b.emit_prim(rid, PrimOp::Sub, &[rx, k64], f64_f, sp())?;

    b.set_region_results(rid, &[a_out])?;
    let m = b.finish();

    let plan = plan_module_slp_packs(&m, SimdTargetSpec::avx2(), false)?;
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::LoadF32 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::StoreF32 && p.lanes == 4)
    );
    let add_pack = plan
        .packs
        .iter()
        .find(|p| p.op == SlpPackOp::AddF64)
        .ok_or("expected AddF64 tuple pack")?;
    assert_eq!(add_pack.nodes, vec![nt0, nt1]);
    let sub_pack = plan
        .packs
        .iter()
        .find(|p| p.op == SlpPackOp::SubF64)
        .ok_or("expected SubF64 record pack")?;
    assert_eq!(sub_pack.nodes, vec![nrx, nry]);

    let cplan = plan_module_slp_packs(&m, SimdTargetSpec::avx2(), true)?;
    assert!(cplan.packs.iter().all(|p| !p.op.elem().is_float()));
    Ok(())
}

#[test]
fn slp_plan_f64_i64_bounds_offsets_and_avx512_lanes() -> Res {
    for (op, elem, tag) in [
        (SlpPackOp::MulF64, SimdElemKind::F64, 3u8),
        (SlpPackOp::AddF32, SimdElemKind::F32, 4),
        (SlpPackOp::SubF32, SimdElemKind::F32, 5),
        (SlpPackOp::AddI64, SimdElemKind::I64, 7),
        (SlpPackOp::SubI64, SimdElemKind::I64, 8),
        (SlpPackOp::MulI64, SimdElemKind::I64, 9),
        (SlpPackOp::BitAndI64, SimdElemKind::I64, 10),
        (SlpPackOp::BitOrI64, SimdElemKind::I64, 11),
        (SlpPackOp::BitXorI64, SimdElemKind::I64, 12),
        (SlpPackOp::LoadF64, SimdElemKind::F64, 13),
        (SlpPackOp::LoadI64, SimdElemKind::I64, 14),
        (SlpPackOp::StoreF64, SimdElemKind::F64, 15),
        (SlpPackOp::StoreI64, SimdElemKind::I64, 16),
    ] {
        assert_eq!(op.elem(), elem);
        assert_eq!(op.tag(), tag);
    }

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let arr64_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let arri64_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_bool_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));

    let (fid, rid, p) = b.begin_function(
        interner.intern("slp_plan_all_ops"),
        &[
            arr64_f.clone(),
            arr64_f.clone(),
            arri64_f.clone(),
            arri64_f.clone(),
            arr_bool_f.clone(),
            iv_int(0, 100),
            cong_int(7),
            fset_int(&[1, 3, 5]),
            bot_int(),
            EdgeFact::typed(ZirType::Int),
            f32_f.clone(),
            f64_f.clone(),
        ]
        .map(ParamSpec::new),
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (a64, mut o64, ai64, mut oi64, abool, base, c7, fs, bot, unb, k32, k64) = (
        p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], p[8], p[9], p[10], p[11],
    );

    let (_, one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), iv_int(1, 1), sp())?;
    let (_, five) = b.emit_const(rid, ConstVal::Int(Int::from(5)), iv_int(5, 5), sp())?;
    let (_, six) = b.emit_const(rid, ConstVal::Int(Int::from(6)), iv_int(6, 6), sp())?;
    let (_, im1) = b.emit_prim(rid, PrimOp::Sub, &[base, one], iv_int(-1, 99), sp())?;
    let (_, ip1) = b.emit_prim(rid, PrimOp::Add, &[one, base], iv_int(1, 101), sp())?;
    let (_, ip5) = b.emit_prim(rid, PrimOp::Add, &[base, five], iv_int(5, 105), sp())?;
    let (_, ip6) = b.emit_prim(rid, PrimOp::Add, &[base, six], iv_int(6, 106), sp())?;

    let mut outs = Vec::new();
    for idx in [im1, base, ip1, ip5, ip6] {
        let (_, v) = b.emit_prim(rid, PrimOp::ArrayGet, &[a64, idx], f64_f.clone(), sp())?;
        let (_, m) = b.emit_prim(rid, PrimOp::Mul, &[v, k64], f64_f.clone(), sp())?;
        let (_, next) =
            b.emit_prim(rid, PrimOp::ArraySet, &[o64, idx, m], arr64_f.clone(), sp())?;
        o64 = next;
        outs.push(m);
    }
    let (_, b0) = b.emit_prim(
        rid,
        PrimOp::ArrayGet,
        &[abool, base],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArraySet, &[abool, base, b0], arr_bool_f, sp())?;

    for i in 0..2i64 {
        let (_, ci) = b.emit_const(rid, ConstVal::Int(Int::from(i)), iv_int(i, i), sp())?;
        let (_, li) = b.emit_prim(rid, PrimOp::ArrayGet, &[ai64, ci], iv_int(0, 100), sp())?;
        let (_, a) = b.emit_prim(rid, PrimOp::Add, &[li, c7], iv_int(0, 200), sp())?;
        let (_, s) = b.emit_prim(rid, PrimOp::Sub, &[a, fs], iv_int(-10, 200), sp())?;
        let (_, m) = b.emit_prim(rid, PrimOp::Mul, &[s, fs], iv_int(-100, 1000), sp())?;
        let (_, ba) = b.emit_prim(rid, PrimOp::BitAnd, &[m, c7], iv_int(0, 1000), sp())?;
        let (_, bo) = b.emit_prim(rid, PrimOp::BitOr, &[ba, fs], iv_int(0, 1000), sp())?;
        let (_, bx) = b.emit_prim(rid, PrimOp::BitXor, &[bo, c7], iv_int(0, 1000), sp())?;
        let (_, next) = b.emit_prim(
            rid,
            PrimOp::ArraySet,
            &[oi64, ci, bx],
            arri64_f.clone(),
            sp(),
        )?;
        oi64 = next;
        let (_, _) = b.emit_prim(rid, PrimOp::Add, &[li, c7], bot_int(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::Add, &[unb, c7], iv_int(0, 100), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::Add, &[c7, unb], iv_int(0, 100), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::Add, &[bot, c7], iv_int(0, 100), sp())?;
        outs.push(bx);
    }

    for _ in 0..8 {
        let (_, va) = b.emit_prim(rid, PrimOp::Add, &[k32, k32], f32_f.clone(), sp())?;
        let (_, vs) = b.emit_prim(rid, PrimOp::Sub, &[va, k32], f32_f.clone(), sp())?;
        outs.push(vs);
    }
    outs.push(o64);
    outs.push(oi64);
    b.set_region_results(rid, &outs)?;
    let (rm_nid, _) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[a64, base],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: rm_nid,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: Digest::from_bytes([0u8; 32]),
            detail: ZirWitnessDetail::MonotonePower { exp: 3 },
            sub_witnesses: Vec::new(),
        }),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let avx512 = SimdTargetSpec::avx512_evl();
    let plan = plan_module_slp_packs(&m, avx512, false)?;
    for want in [
        SlpPackOp::LoadF64,
        SlpPackOp::StoreF64,
        SlpPackOp::MulF64,
        SlpPackOp::LoadI64,
        SlpPackOp::StoreI64,
        SlpPackOp::AddI64,
        SlpPackOp::SubI64,
        SlpPackOp::MulI64,
        SlpPackOp::BitAndI64,
        SlpPackOp::BitOrI64,
        SlpPackOp::BitXorI64,
    ] {
        assert!(plan.packs.iter().any(|p| p.op == want));
    }
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::SubF32 && p.lanes == 8)
    );
    Ok(())
}
