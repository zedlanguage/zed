//! Unit tests for `vectorize::loop_plan` error, ElseHandle, and hyperplane paths.

use super::f32_struct_tests::{Res, sp};
use crate::vectorize::loop_plan::plan_module_loop_vectorization;
use crate::vectorize::{SimdElemKind, SimdTargetSpec, VecError};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_verify::{HyperplaneWitness, TraceOrderCert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeRemapInfo, ParamSpec, PrimOp, RegionKind, RemapMoveKind, ValueDdgRank, VersionRank,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_module,
};
#[test]
fn loop_plan_errors_and_else_traversal_coverage() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let (fid, rid, p) = b.begin_function(
        interner.intern("loop_plan_err_fn"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (body_r, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (arm_r, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (def_r, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    b.set_region_results(body_r, &[p[0]])?;
    b.set_region_results(arm_r, &[p[0]])?;
    b.set_region_results(def_r, &[p[0]])?;
    let (_, ev) = b.emit_else_handle(
        rid,
        body_r,
        &[ElseArm {
            atom: interner.intern("Err"),
            handler: arm_r,
        }],
        Some(def_r),
        &[],
        &[f64_f],
        sp(),
    )?;
    let (b2_r, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(b2_r, &[ev[0]])?;
    let (_, ev2) = b.emit_else_handle(
        rid,
        b2_r,
        &[],
        None,
        &[],
        &[EdgeFact::typed(ZirType::F64)],
        sp(),
    )?;
    let (rn, _) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[ev2[0], p[0]],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    b.set_region_results(rid, &[ev2[0]])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::from_bytes([0u8; 32]),
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        }),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let err =
        plan_module_loop_vectorization(&m, None, SimdTargetSpec::avx2(), SimdElemKind::F64, true);
    assert!(matches!(
        err,
        Err(VecError::CryptosafeFloatForbidden { .. })
    ));

    let mut no_f64 = SimdTargetSpec::avx2();
    no_f64.supports_f64 = false;
    let err2 = plan_module_loop_vectorization(&m, None, no_f64, SimdElemKind::F64, false);
    assert!(matches!(err2, Err(VecError::UnsupportedF64Target { .. })));

    let ok =
        plan_module_loop_vectorization(&m, None, SimdTargetSpec::avx2(), SimdElemKind::F64, false)?;
    assert!(ok.vectorized_loops.is_empty());
    let bad = TraceOrderCert::new(
        Digest::from_bytes([9u8; 32]),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let _ = plan_module_loop_vectorization(
        &m,
        Some(&bad),
        SimdTargetSpec::avx2(),
        SimdElemKind::F64,
        false,
    );
    m.entry = Some(zed_zir::FuncId(999));
    assert!(
        plan_module_loop_vectorization(&m, None, SimdTargetSpec::avx2(), SimdElemKind::F64, false)
            .is_err()
    );
    Ok(())
}

#[test]
fn loop_plan_hyperplane_wavefront_unlock_coverage() -> Res {
    use crate::vectorize::VecProofBasis;

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (fid, fn_reg, fn_params) = b.begin_function(
        interner.intern("hyperplane_loop"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);

    let (body, bp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
    )?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, lim) = b.emit_const(body, ConstVal::Int(Int::from(16)), int_f.clone(), sp())?;
    let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[bp[0], one], int_f.clone(), sp())?;
    let (_, cond) = b.emit_prim(body, PrimOp::Lt, &[i_next, lim], bool_f, sp())?;
    let (_, acc_next) = b.emit_prim(body, PrimOp::Add, &[bp[1], bp[2]], f64_f.clone(), sp())?;
    b.set_region_results(body, &[cond, i_next, acc_next, bp[2]])?;

    let (_, theta_outs) = b.emit_theta(
        fn_reg,
        body,
        &[fn_params[0], fn_params[1], fn_params[2]],
        &[int_f, f64_f.clone(), f64_f],
        sp(),
    )?;
    b.set_region_results(fn_reg, &[theta_outs[1]])?;

    let mut m = b.finish();
    for (idx, _) in m.values.iter_enumerated() {
        if idx != theta_outs[1] {
            m.ddg_ranks.push(ValueDdgRank::new(
                idx,
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, u64::from(idx.0)),
            ));
        }
    }
    m.ddg_ranks.push(ValueDdgRank::new(
        theta_outs[1],
        Some(theta_outs[2]),
        DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 },
        VersionRank::new(1, 0),
    ));
    let mod_hash = alpha_hash_module(&m, &interner)?;
    let cert = TraceOrderCert::new(
        mod_hash,
        Vec::new(),
        vec![HyperplaneWitness {
            schedule_id: 7,
            region: fn_reg,
            target_value: theta_outs[1],
            normal: vec![1, 1],
            deps: vec![vec![1, 0], vec![0, 1]],
        }],
        Vec::new(),
    );

    let plan = plan_module_loop_vectorization(
        &m,
        Some(&cert),
        SimdTargetSpec::avx2(),
        SimdElemKind::F64,
        false,
    )?;
    assert_eq!(plan.vectorized_loops.len(), 1);
    assert!(matches!(
        plan.vectorized_loops[0].proof_basis,
        VecProofBasis::HyperplaneWavefront { schedule_id: 7, .. }
    ));
    Ok(())
}
