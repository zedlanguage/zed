#![forbid(unsafe_code)]
//! Non-vacuous `#1077` regression tests for `PB14 / P0-2`:
//! `DisjointWriteWitness` must be grounded in actual keyed collection writes
//! (`ArraySet`, `MapSet`, `MapRemove`, `SetInsert`, `SetRemove`) whose constant
//! keys are pairwise distinct and equal to `witness.partition_keys`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    DisjointWriteWitness, Grade, TraceOrderCert, TraceOrderError, verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank,
    VersionRank, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_any() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn rk(
    v: zed_zir::ValueId,
    src: Option<zed_zir::ValueId>,
    edge: DdgEdgeRank,
    st: u64,
) -> ValueDdgRank {
    ValueDdgRank::new(v, src, edge, VersionRank::new(0, st))
}

#[test]
fn rejects_colliding_mismatched_nonconst_unsupported_and_apply_disjoint_writes() -> TestRes {
    let t1 = DdgEdgeRank::Tier1Static;
    let dw = DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 };

    // Case 1 (P0 counterexample): two MapSets with colliding key Const 0, witness claims [0, 1].
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, body, ps) = b.begin_function(
            interner.intern("collide"),
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let (_, m0) = b.emit_prim(body, PrimOp::MapMake, &[], f_any(), sp())?;
        let (_, k0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, m1) = b.emit_prim(body, PrimOp::MapSet, &[m0, k0, ps[0]], f_any(), sp())?;
        let (_, m2) = b.emit_prim(body, PrimOp::MapSet, &[m1, k0, ps[1]], f_any(), sp())?;
        b.set_region_results(body, &[m2])?;
        let mut m = b.finish();
        m.ddg_ranks = vec![
            rk(ps[0], None, t1, 0),
            rk(ps[1], None, t1, 0),
            rk(m0, None, t1, 1),
            rk(k0, None, t1, 1),
            rk(m1, Some(m0), t1, 2),
            rk(m2, Some(m1), dw, 3),
        ];
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![DisjointWriteWitness {
                witness_id: 7,
                target_value: m2,
                region: body,
                partition_keys: vec![0, 1],
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::UngroundedDisjointWrite {
                value: m2,
                witness_id: 7,
                detail: "write keys in region are not pairwise distinct",
            })
        );
    }
    Ok(())
}

#[test]
fn rejects_mismatched_key_set_and_accepts_matching_control() -> TestRes {
    let t1 = DdgEdgeRank::Tier1Static;
    let dw = DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 };
    // Case 2 (mismatched key set) + Positive Control ([0, 1] -> Proved).
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, body, ps) = b.begin_function(
            interner.intern("mismatch_or_ok"),
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let (_, m0) = b.emit_prim(body, PrimOp::MapMake, &[], f_any(), sp())?;
        let (_, k0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, k1) = b.emit_const(body, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, m1) = b.emit_prim(body, PrimOp::MapSet, &[m0, k0, ps[0]], f_any(), sp())?;
        let (_, m2) = b.emit_prim(body, PrimOp::MapSet, &[m1, k1, ps[1]], f_any(), sp())?;
        b.set_region_results(body, &[m2])?;
        let mut m = b.finish();
        m.ddg_ranks = vec![
            rk(ps[0], None, t1, 0),
            rk(ps[1], None, t1, 0),
            rk(m0, None, t1, 1),
            rk(k0, None, t1, 1),
            rk(k1, None, t1, 1),
            rk(m1, Some(m0), t1, 2),
            rk(m2, Some(m1), dw, 3),
        ];
        let alpha = alpha_hash_module(&m, &interner)?;
        let c_bad = TraceOrderCert::new(
            alpha,
            vec![DisjointWriteWitness {
                witness_id: 7,
                target_value: m2,
                region: body,
                partition_keys: vec![0, 2],
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c_bad, &interner),
            Err(TraceOrderError::UngroundedDisjointWrite {
                value: m2,
                witness_id: 7,
                detail: "partition_keys do not equal the region's write keys",
            })
        );
        let c_ok = TraceOrderCert::new(
            alpha,
            vec![DisjointWriteWitness {
                witness_id: 7,
                target_value: m2,
                region: body,
                partition_keys: vec![0, 1],
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c_ok, &interner)?.grade,
            Grade::Proved
        );
    }
    Ok(())
}

#[test]
fn rejects_apply_origin_in_region_with_valid_keyed_writes() -> TestRes {
    let t1 = DdgEdgeRank::Tier1Static;
    let dw = DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 };
    // Case 3: Apply output in a region that also has valid keyed writes -> rejected.
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (hf, hr, _) = b.begin_function(interner.intern("h"), &[], false, sp())?;
        let (_, hc) = b.emit_const(hr, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(hr, &[hc])?;
        let (_, body, ps) = b.begin_function(
            interner.intern("apply_dw"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let (_, m0) = b.emit_prim(body, PrimOp::MapMake, &[], f_any(), sp())?;
        let (_, k0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, k1) = b.emit_const(body, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, m1) = b.emit_prim(body, PrimOp::MapSet, &[m0, k0, ps[0]], f_any(), sp())?;
        let (_, m2) = b.emit_prim(body, PrimOp::MapSet, &[m1, k1, ps[0]], f_any(), sp())?;
        let (_, app) = b.emit_apply(
            body,
            ApplyTarget::Direct(hf),
            &[],
            std::slice::from_ref(&f_int()),
            sp(),
        )?;
        b.set_region_results(body, &app)?;
        let mut m = b.finish();
        m.ddg_ranks = vec![
            rk(ps[0], None, t1, 0),
            rk(m0, None, t1, 1),
            rk(k0, None, t1, 1),
            rk(k1, None, t1, 1),
            rk(m1, Some(m0), t1, 2),
            rk(m2, Some(m1), t1, 3),
            rk(app[0], Some(m2), dw, 4),
        ];
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![DisjointWriteWitness {
                witness_id: 7,
                target_value: app[0],
                region: body,
                partition_keys: vec![0, 1],
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::UngroundedDisjointWrite {
                value: app[0],
                witness_id: 7,
                detail: "value does not originate from a keyed collection write primitive",
            })
        );
    }
    Ok(())
}

#[test]
fn rejects_nonconst_negative_write_hole_and_accepts_all_five_keyed_write_prims() -> TestRes {
    let t1 = DdgEdgeRank::Tier1Static;
    let dw = DdgEdgeRank::Tier2DisjointWrite { witness_id: 9 };

    // Non-constant key (param, computed Prim, Bool const, negative Int const) -> "non-constant write key".
    for kind in 0u8..4 {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, body, ps) = b.begin_function(
            interner.intern("nonconst"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let (_, m0) = b.emit_prim(body, PrimOp::MapMake, &[], f_any(), sp())?;
        let (_, k0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let bad_k = match kind {
            0 => ps[0],
            1 => {
                b.emit_const(body, ConstVal::Int(Int::from(-1)), f_int(), sp())?
                    .1
            }
            2 => {
                b.emit_const(
                    body,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    sp(),
                )?
                .1
            }
            _ => {
                b.emit_prim(body, PrimOp::Add, &[ps[0], k0], f_int(), sp())?
                    .1
            }
        };
        let (_, m1) = b.emit_prim(body, PrimOp::MapSet, &[m0, k0, ps[0]], f_any(), sp())?;
        let (_, m2) = b.emit_prim(body, PrimOp::MapSet, &[m1, bad_k, ps[0]], f_any(), sp())?;
        b.set_region_results(body, &[m2])?;
        let mut m = b.finish();
        m.ddg_ranks = vec![
            rk(ps[0], None, t1, 0),
            rk(m0, None, t1, 1),
            rk(k0, None, t1, 1),
            rk(m1, Some(m0), t1, 2),
            rk(m2, Some(m1), dw, 3),
        ];
        if kind > 0 {
            m.ddg_ranks.push(rk(bad_k, None, t1, 1));
        }
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![DisjointWriteWitness {
                witness_id: 9,
                target_value: m2,
                region: body,
                partition_keys: vec![0, 1],
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::UngroundedDisjointWrite {
                value: m2,
                witness_id: 9,
                detail: "non-constant write key",
            })
        );
    }
    Ok(())
}

#[test]
fn rejects_write_hole_slot_in_region() -> TestRes {
    let t1 = DdgEdgeRank::Tier1Static;
    let dw = DdgEdgeRank::Tier2DisjointWrite { witness_id: 9 };
    // WriteHoleSlot in region -> "unsupported keyed write".
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, body, ps) = b.begin_function(
            interner.intern("hole_wr"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let (_, m0) = b.emit_prim(body, PrimOp::MapMake, &[], f_any(), sp())?;
        let (_, k0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, k1) = b.emit_const(body, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, m1) = b.emit_prim(body, PrimOp::MapSet, &[m0, k0, ps[0]], f_any(), sp())?;
        let (_, hole) = b.emit_prim(body, PrimOp::WriteHoleSlot, &[m1, k1], f_any(), sp())?;
        let (_, m2) = b.emit_prim(body, PrimOp::MapSet, &[m1, k1, ps[0]], f_any(), sp())?;
        b.set_region_results(body, &[m2])?;
        let mut m = b.finish();
        m.ddg_ranks = vec![
            rk(ps[0], None, t1, 0),
            rk(m0, None, t1, 1),
            rk(k0, None, t1, 1),
            rk(k1, None, t1, 1),
            rk(m1, Some(m0), t1, 2),
            rk(hole, Some(m1), t1, 3),
            rk(m2, Some(m1), dw, 4),
        ];
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![DisjointWriteWitness {
                witness_id: 9,
                target_value: m2,
                region: body,
                partition_keys: vec![0, 1],
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::UngroundedDisjointWrite {
                value: m2,
                witness_id: 9,
                detail: "unsupported keyed write",
            })
        );
    }
    Ok(())
}

#[test]
fn accepts_all_five_keyed_write_primitives_with_distinct_keys() -> TestRes {
    let t1 = DdgEdgeRank::Tier1Static;
    let dw = DdgEdgeRank::Tier2DisjointWrite { witness_id: 9 };
    // Positive control exercising all 5 keyed write primitives: ArraySet, MapSet, MapRemove, SetInsert, SetRemove.
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, body, ps) = b.begin_function(
            interner.intern("all5"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let (_, c0) = b.emit_prim(body, PrimOp::MapMake, &[], f_any(), sp())?;
        let (_, k0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
        let (_, k1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, k2) = b.emit_const(body, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, k3) = b.emit_const(body, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, k4) = b.emit_const(body, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, w0) = b.emit_prim(body, PrimOp::ArraySet, &[c0, k0, ps[0]], f_any(), sp())?;
        let (_, w1) = b.emit_prim(body, PrimOp::MapSet, &[w0, k1, ps[0]], f_any(), sp())?;
        let (_, w2) = b.emit_prim(body, PrimOp::MapRemove, &[w1, k2], f_any(), sp())?;
        let (_, w3) = b.emit_prim(body, PrimOp::SetInsert, &[w2, k3], f_any(), sp())?;
        let (_, w4) = b.emit_prim(body, PrimOp::SetRemove, &[w3, k4], f_any(), sp())?;
        b.set_region_results(body, &[w4])?;
        let mut m = b.finish();
        m.ddg_ranks = vec![
            rk(ps[0], None, t1, 0),
            rk(c0, None, t1, 1),
            rk(k0, None, t1, 1),
            rk(k1, None, t1, 1),
            rk(k2, None, t1, 1),
            rk(k3, None, t1, 1),
            rk(k4, None, t1, 1),
            rk(w0, Some(c0), t1, 2),
            rk(w1, Some(w0), t1, 3),
            rk(w2, Some(w1), t1, 4),
            rk(w3, Some(w2), t1, 5),
            rk(w4, Some(w3), dw, 6),
        ];
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![DisjointWriteWitness {
                witness_id: 9,
                target_value: w4,
                region: body,
                partition_keys: vec![0, 1, 2, 3, 4],
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c, &interner)?.grade,
            Grade::Proved
        );
    }
    Ok(())
}
