//! Additional Slice C3 coverage tests (split for <= 500 LOC hygiene).

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType, plan_module_rc,
};

#[test]
fn scalar_ret_lower_intrinsics_wavefront_mlir_cov() -> Result<(), Box<dyn std::error::Error>> {
    use zed_codegen::{
        AffineSimdStripKernelSpec, AffineStripCombine, AffineStripElem, OptLevel,
        compile_affine_wavefront_simd_strip_jit, dump_affine_wavefront_simd_clif,
        mlir::{MlirCompileConfig, MlirPgoMode, compile_mlir_with_config, mlir_llvm_tool_plan},
    };
    use zed_zir::{
        ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, IntrinsicId, ModuleBuilder,
        ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
    };
    let mut intr = zed_intern::Interner::new();
    let sp = zed_span::Span::synthetic();
    let int_f =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(0i64.into()),
            hi: Some(1000i64.into()),
        }));
    let f32_f = EdgeFact::typed(ZirType::F32);
    let any_f = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    // Non-inlined Tuple2 & Record2 helpers (40 Adds each -> never leaf-inlined)
    let (f_t2, r_t2, tps) = b.begin_function(
        intr.intern("big_t2"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, c1) = b.emit_const(r_t2, ConstVal::Int(1i64.into()), int_f.clone(), sp)?;
    let mut acc = tps[0];
    for _ in 0..40 {
        acc = b
            .emit_prim(r_t2, PrimOp::Add, &[acc, c1], int_f.clone(), sp)?
            .1;
    }
    let (_, tup) = b.emit_prim(r_t2, PrimOp::TupleMake, &[acc, tps[0]], any_f.clone(), sp)?;
    b.set_region_results(r_t2, &[tup])?;

    let kx = intr.intern("kx");
    let ky = intr.intern("ky");
    let (f_r2, r_r2, rps) = b.begin_function(
        intr.intern("big_r2"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, rc1) = b.emit_const(r_r2, ConstVal::Int(1i64.into()), int_f.clone(), sp)?;
    let mut racc = rps[0];
    for _ in 0..40 {
        racc = b
            .emit_prim(r_r2, PrimOp::Add, &[racc, rc1], int_f.clone(), sp)?
            .1;
    }
    let (_, akx) = b.emit_const(r_r2, ConstVal::Atom(kx), any_f.clone(), sp)?;
    let (_, aky) = b.emit_const(r_r2, ConstVal::Atom(ky), any_f.clone(), sp)?;
    let (_, rec) = b.emit_prim(
        r_r2,
        PrimOp::RecordMake,
        &[akx, racc, aky, rps[0]],
        any_f.clone(),
        sp,
    )?;
    b.set_region_results(r_r2, &[rec])?;

    // Unboxed F32 MathAbs intrinsic called from main -> hits intrinsics_emit.rs lines 429 & 471
    let (f_abs, r_abs, aps) = b.begin_function(
        intr.intern("f32_abs"),
        &[ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    b.set_region_results(r_abs, &[aps[0]])?;
    b.record_intrinsic(f_abs, IntrinsicId::MathAbs);

    let (f_m, r_m, mps) = b.begin_function(
        intr.intern("main_sr_intr"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, ot) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_t2),
        &[mps[0]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, t0) = b.emit_prim(r_m, PrimOp::TupleGet(0), &[ot[0]], int_f.clone(), sp)?;
    let (_, t1) = b.emit_prim(r_m, PrimOp::TupleGet(1), &[ot[0]], int_f.clone(), sp)?;
    let (_, or) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_r2),
        &[t0],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, r0) = b.emit_prim(r_m, PrimOp::RecordGet(kx), &[or[0]], int_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(r_m, PrimOp::RecordGet(ky), &[or[0]], int_f.clone(), sp)?;
    let (_, _fa) = b.emit_apply(r_m, ApplyTarget::Direct(f_abs), &[mps[1]], &[f32_f], sp)?;
    let (_, s0) = b.emit_prim(r_m, PrimOp::Add, &[r0, r1], int_f.clone(), sp)?;
    let (_, s1) = b.emit_prim(r_m, PrimOp::Add, &[s0, t1], int_f.clone(), sp)?;
    b.set_region_results(r_m, &[s1])?;
    b.set_entry(f_m);
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let atoms = zed_codegen::AtomTable::from_interner(&mut intr);
    let _ = zed_codegen::JitModule::compile(
        &z,
        &rc,
        zed_codegen::JitConfig {
            opt_level: zed_codegen::OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    // closure_gen: lambda param_count > u16::MAX error path (line 66)
    let mut bl = ModuleBuilder::new();
    let (fl, rl, _) = bl.begin_function(intr.intern("lam_big"), &[], true, sp)?;
    let (lb, _) = bl.create_region(RegionKind::Lambda, &[])?;
    let (_, c0) = bl.emit_const(lb, ConstVal::Int(0i64.into()), int_f, sp)?;
    bl.set_region_results(lb, &[c0])?;
    let (_, lv) = bl.emit_lambda(rl, lb, 70_000, 1, &[], any_f, sp)?;
    bl.set_region_results(rl, &[lv])?;
    bl.set_entry(fl);
    let zl = bl.finish();
    let rcl = zed_zir::ModuleRcPlan::default();
    assert!(
        zed_codegen::JitModule::compile(
            &zl,
            &rcl,
            zed_codegen::JitConfig {
                opt_level: zed_codegen::OptLevel::Speed,
                enable_proof_opts: false,
                atoms
            }
        )
        .is_err()
    );

    // wavefront_affine + wavefront_affine_ir: SumWrap + cost_dep=None + spec() + strip_fn() + eval_affine_cell
    let sw_spec = AffineSimdStripKernelSpec {
        dims: vec![4, 4],
        normal: vec![1, 1],
        deps: vec![vec![1, 0], vec![0, 1]],
        weights: vec![1, 2],
        cost_dep: None,
        combine: AffineStripCombine::SumWrap,
        elem: AffineStripElem::I64X2,
        symbol: "sw_i32x4".to_owned(),
    };
    let _ = dump_affine_wavefront_simd_clif(&sw_spec)?;
    let k = compile_affine_wavefront_simd_strip_jit(&sw_spec, OptLevel::Speed)?;
    assert_eq!(k.spec().symbol, "sw_i32x4");
    let _ = k.strip_fn();
    let grid = vec![1i64; 16];
    let _ = sw_spec.eval_cell_ref(&[2, 2], 10, &grid, &grid);
    // wavefront_affine: SingleTileWave (line 156) + d < 2 error (line 232)
    let mut pol = zed_codegen::AffineWavefrontDispatchPolicy::for_target(
        zed_codegen::strategy::TargetKind::X86_64Avx2,
        false,
        4,
    );
    pol.min_work_quantum = 1;
    let _ =
        zed_codegen::decide_affine_wavefront_dispatch(&[4, 4], &[1, 1], &[&[1, 0], &[0, 1]], &pol);
    let mut bad1d = sw_spec.clone();
    bad1d.dims = vec![4];
    bad1d.normal = vec![1];
    bad1d.deps = vec![vec![1]];
    assert!(dump_affine_wavefront_simd_clif(&bad1d).is_err());

    // mlir: PGO relative Generate + nonexistent Use error paths
    let pgo_use = MlirCompileConfig {
        pgo: MlirPgoMode::Use(std::path::PathBuf::from("/nonexistent/zed_c3.profdata")),
        ..MlirCompileConfig::default()
    };
    let _ = mlir_llvm_tool_plan(&pgo_use);
    assert!(
        compile_mlir_with_config(
            &z,
            &intr,
            zed_codegen::AtomTable::default(),
            &pgo_use,
            std::path::Path::new("/tmp/zed_c3_pgo.o")
        )
        .is_err()
    );
    let pgo_gen = MlirCompileConfig {
        pgo: MlirPgoMode::Generate(Some(std::path::PathBuf::from("rel_pgo_dir"))),
        ..MlirCompileConfig::default()
    };
    let _ = mlir_llvm_tool_plan(&pgo_gen);
    let _ = compile_mlir_with_config(
        &z,
        &intr,
        zed_codegen::AtomTable::default(),
        &pgo_gen,
        std::path::Path::new("/tmp/zed_c3_pgo2.o"),
    );
    Ok(())
}

#[test]
fn closure_reuse_alloc_cov() -> Result<(), Box<dyn std::error::Error>> {
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (f_m, r_m, mps) = b.begin_function(
        intr.intern("main"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (lb0, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c0) = b.emit_const(lb0, ConstVal::Int(0i64.into()), int_f.clone(), sp)?;
    b.set_region_results(lb0, &[c0])?;
    let (_, old_c) = b.emit_lambda(r_m, lb0, 1, 1, &[mps[0]], any_f.clone(), sp)?;
    let (f_h, r_h, hps) = b.begin_function(
        intr.intern("hlp"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(r_h, &[hps[0]])?;
    let (lb, lbps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, hres) = b.emit_apply(lb, ApplyTarget::Direct(f_h), &[lbps[0]], &[int_f], sp)?;
    b.set_region_results(lb, &[hres[0]])?;
    let (lam_nid, lam_v) = b.emit_lambda(r_m, lb, 1, 1, &[mps[0]], any_f, sp)?;
    b.set_region_results(r_m, &[lam_v])?;
    b.set_entry(f_m);
    let z = b.finish();
    let mut rc = plan_module_rc(&z)?;
    if let Some(nops) = rc.node_ops.get_mut(lam_nid)
        && !nops
            .pre
            .iter()
            .any(|op| matches!(op, zed_zir::RcOp::TryReuse { .. }))
    {
        nops.pre.push(zed_zir::RcOp::TryReuse {
            from: old_c,
            target_node: lam_nid,
        });
    }
    let _ = JitModule::compile(
        &z,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut intr),
        },
    )?;
    Ok(())
}

#[test]
fn wavefront_affine_errors_match_lut_and_intrinsic_arity_cov()
-> Result<(), Box<dyn std::error::Error>> {
    use zed_codegen::{
        AffineSimdStripKernelSpec, AffineStripCombine, AffineStripElem,
        AffineWavefrontDispatchPolicy, decide_affine_wavefront_dispatch,
        dump_affine_wavefront_simd_clif, strategy::TargetKind,
    };
    use zed_zir::{DomainSummary, IntInterval, IntrinsicId, PrimOp};

    // wavefront_affine: invalid dims/normal error paths (lines 135, 219, 291, 292)
    let pol = AffineWavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, false, 4);
    assert!(decide_affine_wavefront_dispatch(&[], &[1], &[], &pol).is_err());
    let bad_norm = AffineSimdStripKernelSpec {
        dims: vec![4, 4],
        normal: vec![0, 0],
        deps: vec![vec![1, 0]],
        weights: vec![1],
        cost_dep: None,
        combine: AffineStripCombine::MinPlus,
        elem: AffineStripElem::I64X2,
        symbol: "bad_n".to_owned(),
    };
    assert!(dump_affine_wavefront_simd_clif(&bad_norm).is_err());
    assert!(bad_norm.reference_grid(&[]).is_err());
    let bad_dims = AffineSimdStripKernelSpec {
        dims: vec![0, 4],
        normal: vec![1, 1],
        deps: vec![vec![1, 0]],
        weights: vec![1],
        cost_dep: None,
        combine: AffineStripCombine::MinPlus,
        elem: AffineStripElem::I64X2,
        symbol: "bad_d".to_owned(),
    };
    assert!(bad_dims.reference_grid(&[]).is_err());
    let spec_1d = AffineSimdStripKernelSpec {
        dims: vec![4],
        normal: vec![1],
        deps: vec![vec![1]],
        weights: vec![1],
        cost_dep: None,
        combine: AffineStripCombine::MinPlus,
        elem: AffineStripElem::I64X2,
        symbol: "bad_1d".to_owned(),
    };
    assert!(dump_affine_wavefront_simd_clif(&spec_1d).is_err());
    let mut pol = zed_codegen::AffineWavefrontDispatchPolicy::for_target(
        zed_codegen::strategy::TargetKind::host(),
        false,
        4,
    );
    pol.min_work_quantum = 1;
    pol.max_tile_cells = 1024;
    let p_1d = zed_codegen::decide_affine_wavefront_dispatch(&[64], &[1], &[&[1]], &pol)?;
    assert_eq!(
        p_1d.serial_reason,
        Some(zed_codegen::AffineSerialReason::SingleTileWave)
    );

    // match_gen: dense 3-arm SwitchKind::Int -> RODATA LUT (line 179)
    // + intrinsics_emit: wrong-arity BitClz call (lines 290/326)
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let int_f =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(0i64.into()),
            hi: Some(100i64.into()),
        }));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (f_bad_intr, r_bi, bips) = b.begin_function(
        intr.intern("bad_clz"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_region_results(r_bi, &[bips[0]])?;
    b.record_intrinsic(f_bad_intr, IntrinsicId::BitClz);

    let (fm, rm, mps) = b.begin_function(
        intr.intern("lut_main"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, bi_out) = b.emit_apply(
        rm,
        ApplyTarget::Direct(f_bad_intr),
        &[mps[0], mps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, k0) = b.emit_const(rm, ConstVal::Int(0i64.into()), int_f.clone(), sp)?;
    let (_, e0) = b.emit_prim(rm, PrimOp::Eq, &[bi_out[0], k0], bool_f.clone(), sp)?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, v0) = b.emit_const(b0, ConstVal::Int(10i64.into()), int_f.clone(), sp)?;
    b.set_region_results(b0, &[v0])?;
    let (e_r1, ep1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k1) = b.emit_const(e_r1, ConstVal::Int(1i64.into()), int_f.clone(), sp)?;
    let (_, e1) = b.emit_prim(e_r1, PrimOp::Eq, &[ep1[0], k1], bool_f.clone(), sp)?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, v1) = b.emit_const(b1, ConstVal::Int(20i64.into()), int_f.clone(), sp)?;
    b.set_region_results(b1, &[v1])?;
    let (e_r2, ep2) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k2) = b.emit_const(e_r2, ConstVal::Int(2i64.into()), int_f.clone(), sp)?;
    let (_, e2) = b.emit_prim(e_r2, PrimOp::Eq, &[ep2[0], k2], bool_f, sp)?;
    let (b2, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, v2) = b.emit_const(b2, ConstVal::Int(30i64.into()), int_f.clone(), sp)?;
    b.set_region_results(b2, &[v2])?;
    let (bd, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, vd) = b.emit_const(bd, ConstVal::Int(40i64.into()), int_f.clone(), sp)?;
    b.set_region_results(bd, &[vd])?;
    let (_, g2) = b.emit_gamma(
        e_r2,
        e2,
        &[ep2[0]],
        &[bd, b2],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(e_r2, &[g2[0]])?;
    let (_, g1) = b.emit_gamma(
        e_r1,
        e1,
        &[ep1[0]],
        &[e_r2, b1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(e_r1, &[g1[0]])?;
    let (_, g0) = b.emit_gamma(
        rm,
        e0,
        &[bi_out[0]],
        &[e_r1, b0],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(rm, &[g0[0]])?;
    b.set_entry(fm);
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let _ = JitModule::compile(
        &z,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut intr),
        },
    )?;
    Ok(())
}

#[test]
fn intrinsics_f32_copysign_cov() -> Result<(), Box<dyn std::error::Error>> {
    use zed_zir::IntrinsicId;
    let sp = Span::synthetic();
    let mut intr = Interner::new();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let mut b = ModuleBuilder::new();
    let (fc, rc_reg, cps) = b.begin_function(
        intr.intern("f32_cs"),
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    b.set_region_results(rc_reg, &[cps[0]])?;
    b.record_intrinsic(fc, IntrinsicId::MathCopysign);
    let (fm, rm, mps) = b.begin_function(
        intr.intern("cs_main"),
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, out) = b.emit_apply(rm, ApplyTarget::Direct(fc), &[mps[0], mps[1]], &[f32_f], sp)?;
    b.set_region_results(rm, &[out[0]])?;
    b.set_entry(fm);
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let _ = JitModule::compile(
        &z,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut intr),
        },
    )?;
    Ok(())
}
