//! Unit tests for 2-lane / 4-lane `f64` & `f32` SLP vectorization:
//! struct fields (`RecordGet`/`TupleGet`), contiguous 4-lane `ArrayGet`/`ArraySet`,
//! quaternion/cross-product lane shuffles, strict IEEE-754 non-reassociation,
//! and profitability rejection of small unprofitable packs.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
};

use super::super::mem::{aggregate_lane_source, lanes_share_aggregate};
use super::super::{SlpConfig, SlpOp, plan_strict_ieee_slp};
use crate::vectorize::{SimdElemKind, SimdTargetSpec};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

#[test]
fn slp_4lane_f64_and_f32_contiguous_array_axpy_packs_load_mul_add_store() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_arr64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let f_arr32 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F32)));
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let int_f = bounded_int(0, 1024);

    let (fid, rid, params) = b.begin_function(
        interner.intern("axpy4_f64_f32"),
        &[
            ParamSpec::new(f_arr64.clone()),
            ParamSpec::new(f_arr64.clone()),
            ParamSpec::new(f_arr32.clone()),
            ParamSpec::new(f_arr32.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f32_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (a64, mut out64, a32, mut out32, base, alpha64, alpha32) = (
        params[0], params[1], params[2], params[3], params[4], params[5], params[6],
    );

    let mut idxs = Vec::new();
    for k in 0..4i64 {
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp())?;
        let (_, ik) = b.emit_prim(rid, PrimOp::Add, &[base, ck], int_f.clone(), sp())?;
        idxs.push(ik);
    }

    // 4-lane f64 AXPY: out64[base+k] = a64[base+k] * alpha64 + out64[base+k]
    let mut y64 = Vec::new();
    for &ik in &idxs {
        let (_, xk) = b.emit_prim(rid, PrimOp::ArrayGet, &[a64, ik], f64_f.clone(), sp())?;
        let (_, mk) = b.emit_prim(rid, PrimOp::Mul, &[xk, alpha64], f64_f.clone(), sp())?;
        let (_, ak) = b.emit_prim(rid, PrimOp::Add, &[mk, xk], f64_f.clone(), sp())?;
        y64.push(ak);
    }
    for (k, &ik) in idxs.iter().enumerate() {
        let (_, s) = b.emit_prim(
            rid,
            PrimOp::ArraySet,
            &[out64, ik, y64[k]],
            f_arr64.clone(),
            sp(),
        )?;
        out64 = s;
    }

    // 4-lane f32 SAXPY: out32[k] = a32[k] * alpha32 + a32[k]
    let mut c_idxs = Vec::new();
    for k in 0..4i64 {
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp())?;
        c_idxs.push(ck);
    }
    let mut y32 = Vec::new();
    for &ck in &c_idxs {
        let (_, xk) = b.emit_prim(rid, PrimOp::ArrayGet, &[a32, ck], f32_f.clone(), sp())?;
        let (_, mk) = b.emit_prim(rid, PrimOp::Mul, &[xk, alpha32], f32_f.clone(), sp())?;
        let (_, ak) = b.emit_prim(rid, PrimOp::Add, &[mk, xk], f32_f.clone(), sp())?;
        y32.push(ak);
    }
    for (k, &ck) in c_idxs.iter().enumerate() {
        let (_, s) = b.emit_prim(
            rid,
            PrimOp::ArraySet,
            &[out32, ck, y32[k]],
            f_arr32.clone(),
            sp(),
        )?;
        out32 = s;
    }

    // Negative constant index is ignored cleanly
    let (_, neg1) = b.emit_const(rid, ConstVal::Int(Int::from(-1)), bounded_int(-1, -1), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[a32, neg1], f32_f.clone(), sp())?;
    let (_, _) = b.emit_prim(
        rid,
        PrimOp::ArraySet,
        &[out32, neg1, y32[0]],
        f_arr32.clone(),
        sp(),
    )?;

    b.set_region_results(rid, &[out64])?;
    let m = b.finish();

    let plan = plan_strict_ieee_slp(&m, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecLoad && p.elem == SimdElemKind::F64 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecStore && p.elem == SimdElemKind::F64 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecLoad && p.elem == SimdElemKind::F32 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecStore && p.elem == SimdElemKind::F32 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::Mul && p.elem == SimdElemKind::F64 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::Add && p.elem == SimdElemKind::F64 && p.lanes == 4)
    );
    Ok(())
}

#[test]
fn slp_vec4_struct_fields_tuple_lanes_and_quaternion_shuffle_chain() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let rec_f = EdgeFact::typed(ZirType::Unknown);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64; 4]));
    let (fid, rid, params) = b.begin_function(
        interner.intern("vec4_quat_shuffle"),
        &[
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(tup_f),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (va, vb, tup, scale) = (params[0], params[1], params[2], params[3]);
    let syms = [
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("z"),
        interner.intern("w"),
    ];
    let mut ax = Vec::new();
    let mut bx = Vec::new();
    let mut tx = Vec::new();
    for (i, &sym) in syms.iter().enumerate() {
        let (_, a) = b.emit_prim(rid, PrimOp::RecordGet(sym), &[va], f64_f.clone(), sp())?;
        let (_, bv) = b.emit_prim(rid, PrimOp::RecordGet(sym), &[vb], f64_f.clone(), sp())?;
        let (_, tv) = b.emit_prim(rid, PrimOp::TupleGet(i as u32), &[tup], f64_f.clone(), sp())?;
        ax.push(a);
        bx.push(bv);
        tx.push(tv);
    }
    // Emit in interleaved order (0, 2, 1, 3) to verify producer-affinity restores (x,y,z,w)
    let mut muls = [ax[0]; 4];
    for &i in &[0usize, 2, 1, 3] {
        let (_, mv) = b.emit_prim(rid, PrimOp::Mul, &[ax[i], bx[i]], f64_f.clone(), sp())?;
        muls[i] = mv;
    }
    // Cross-lane shuffle (quaternion-style permutation [1, 2, 3, 0]) chained from `muls`
    let perm = [1usize, 2, 3, 0];
    let mut shuf_adds = Vec::new();
    for i in 0..4 {
        let (_, av) = b.emit_prim(
            rid,
            PrimOp::Add,
            &[muls[perm[i]], tx[i]],
            f64_f.clone(),
            sp(),
        )?;
        shuf_adds.push(av);
    }
    // Final scale multiplies chained identity-aligned
    let mut scaled = Vec::new();
    for &av in &shuf_adds {
        let (_, sv) = b.emit_prim(rid, PrimOp::Mul, &[av, scale], f64_f.clone(), sp())?;
        scaled.push(sv);
    }
    // Second consumer of `muls` in opposite order [0, 1, 2, 3] forces a real cross-lane shuffle
    let mut shuf_subs = Vec::new();
    for i in 0..4 {
        let (_, sv) = b.emit_prim(rid, PrimOp::Sub, &[muls[i], tx[i]], f64_f.clone(), sp())?;
        shuf_subs.push(sv);
    }
    // Sequential IEEE-754 dot-like reduction ((s0 + s1) + s2) + s3 must NOT be reassociated
    let (r01_n, r01) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[scaled[0], scaled[1]],
        f64_f.clone(),
        sp(),
    )?;
    let (r012_n, r012) = b.emit_prim(rid, PrimOp::Add, &[r01, scaled[2]], f64_f.clone(), sp())?;
    let (r_all_n, r_all) =
        b.emit_prim(rid, PrimOp::Add, &[r012, scaled[3]], f64_f.clone(), sp())?;
    b.set_region_results(
        rid,
        &[
            r_all,
            shuf_subs[0],
            shuf_subs[1],
            shuf_subs[2],
            shuf_subs[3],
        ],
    )?;
    let m = b.finish();

    // Verify aggregate helpers directly on all edge cases
    assert!(aggregate_lane_source(&m, ax[0]).is_some());
    assert!(aggregate_lane_source(&m, scale).is_none());
    assert!(lanes_share_aggregate(&m, &ax));
    assert!(lanes_share_aggregate(&m, &tx));
    assert!(!lanes_share_aggregate(&m, &[ax[0]]));
    assert!(!lanes_share_aggregate(&m, &[ax[0], scale]));
    assert!(!lanes_share_aggregate(&m, &[ax[0], bx[1]]));
    assert!(!lanes_share_aggregate(&m, &[ax[0], ax[0]]));
    assert!(!lanes_share_aggregate(&m, &[tx[0], tx[2]]));

    let plan = plan_strict_ieee_slp(&m, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    let add_pack = plan
        .packs
        .iter()
        .find(|p| p.op == SlpOp::Add && p.lanes == 4)
        .ok_or("expected 4-lane shuffled Add pack")?;
    // Bottom-up isomorphic growth aligns `muls` to `shuf_adds` (0 shuffle uops) + 3 TupleGet uops = 3.
    assert_eq!(add_pack.cost.insert_cost, 3);
    // Second consumer `shuf_subs` reads `muls` permuted: 1 shuffle uop + 3 TupleGet uops = 4.
    let sub_pack = plan
        .packs
        .iter()
        .find(|p| p.op == SlpOp::Sub && p.lanes == 4)
        .ok_or("expected 4-lane permuted Sub pack")?;
    assert_eq!(sub_pack.cost.insert_cost, 4);
    // Sequential reduction nodes must remain scalar (never reassociated)
    for red_n in [r01_n, r012_n, r_all_n] {
        assert!(plan.packs.iter().all(|p| !p.nodes.contains(&red_n)));
    }
    Ok(())
}

#[test]
fn slp_rejects_unprofitable_isolated_2lane_and_broken_store_chains() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (fid, rid, params) = b.begin_function(
        interner.intern("unprofitable_and_broken_stores"),
        &[
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f_arr.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // Isolated 2-lane Add of 4 unrelated scalars with 2 scalar uses -> unprofitable
    let (_, a0) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[params[0], params[1]],
        f64_f.clone(),
        sp(),
    )?;
    let (_, a1) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[params[2], params[3]],
        f64_f.clone(),
        sp(),
    )?;
    // Store chain broken by multi-use intermediate array (s0 used by both s1 and region result)
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp())?;
    let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), bounded_int(3, 3), sp())?;
    let (_, s0) = b.emit_prim(
        rid,
        PrimOp::ArraySet,
        &[params[4], c0, a0],
        f_arr.clone(),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(rid, PrimOp::ArraySet, &[s0, c1, a1], f_arr.clone(), sp())?;
    // Non-consecutive store (offset 1 -> 3)
    let (_, s2) = b.emit_prim(rid, PrimOp::ArraySet, &[s1, c3, a0], f_arr.clone(), sp())?;
    let (_, cf) = b.emit_const(
        rid,
        ConstVal::F32(CanonF32::new(1.0)),
        EdgeFact::typed(ZirType::F32),
        sp(),
    )?;
    let _ = cf;
    let (_, cf64) = b.emit_const(rid, ConstVal::F64(CanonF64::new(1.0)), f64_f, sp())?;
    let _ = cf64;
    b.set_region_results(rid, &[s0, s2])?;
    let m = b.finish();

    let plan = plan_strict_ieee_slp(&m, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(plan.packs.is_empty());
    assert!(plan.rejected_unprofitable >= 1);
    Ok(())
}

#[test]
fn slp_mem_const_lhs_add_and_sub_offsets_pack_contiguously() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, rid, params) = b.begin_function(
        interner.intern("const_lhs_and_sub_offsets"),
        &[
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (arr, base, k) = (params[0], params[1], params[2]);
    // 2-lane loads at (base - 2) and (base - 1) using PrimOp::Sub
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, sub2) = b.emit_prim(rid, PrimOp::Sub, &[base, c2], int_f.clone(), sp())?;
    let (_, sub1) = b.emit_prim(rid, PrimOp::Sub, &[base, c1], int_f.clone(), sp())?;
    // 2-lane loads at (0 + base) and (1 + base) using const-on-LHS PrimOp::Add
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    let (_, add0) = b.emit_prim(rid, PrimOp::Add, &[c0, base], int_f.clone(), sp())?;
    let (_, add1) = b.emit_prim(rid, PrimOp::Add, &[c1, base], int_f, sp())?;
    let mut acc = Vec::new();
    for idx in [sub2, sub1, add0, add1] {
        let (_, v) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, idx], f64_f.clone(), sp())?;
        let (_, y) = b.emit_prim(rid, PrimOp::Mul, &[v, k], f64_f.clone(), sp())?;
        acc.push(y);
    }
    let (_, neg1) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(-1)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, bad_ld) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, neg1], f64_f.clone(), sp())?;
    let (_, bad_st) = b.emit_prim(rid, PrimOp::ArraySet, &[arr, neg1, bad_ld], f_arr, sp())?;
    let (_, tail_k) = b.emit_prim(rid, PrimOp::Add, &[acc[0], k], f64_f, sp())?;
    acc.push(bad_st);
    acc.push(tail_k);
    b.set_region_results(rid, &acc)?;
    let m = b.finish();
    let plan = plan_strict_ieee_slp(&m, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecLoad && p.lanes == 4)
    );
    Ok(())
}
