//! Pre-v0.0.1 deep soundness, security, and coverage tests for `crates/zed-codegen` Slice C3.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::slice;
use std::sync::Mutex;

use zed_codegen::gpu::*;
use zed_codegen::intrinsics::*;
use zed_codegen::mlir::*;
use zed_codegen::opt_summary::*;
use zed_codegen::strategy::*;
use zed_codegen::wavefront_affine::*;
use zed_codegen::*;
use zed_intern::Interner;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::*;

type TestRes = Result<(), Box<dyn Error>>;
static ENV_LOCK: Mutex<()> = Mutex::new(());

fn pure_ty(ty: ZirType) -> EdgeFact {
    let mut f = EdgeFact::unknown();
    f.ty = ty;
    f.purity = Purity::Pure;
    f
}

fn i64_fact() -> EdgeFact {
    let mut f = pure_ty(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        0i64.into(),
        1_000_000i64.into(),
    )));
    f
}

#[test]
fn wavefront_affine_simd_parity_and_overflow_guards() -> TestRes {
    use AffineWavefrontDispatchPolicy as Pol;
    use TargetKind as Tk;
    for tk in [
        Tk::X86_64Avx2,
        Tk::Arm64Neon,
        Tk::WasmScalar,
        Tk::McuCortexM,
    ] {
        let _ = affine_simd_for_target(tk);
        let _ = Pol::for_target(tk, false, 4)
            .with_min_work_quantum(16)
            .allows_parallel();
        let _ = Pol::for_target(tk, true, 4).allows_parallel();
    }
    let lev4 = AffineSimdStripKernelSpec::levenshtein(6, 5, AffineStripElem::I32X4);
    let lev2 = AffineSimdStripKernelSpec::levenshtein(6, 5, AffineStripElem::I64X2);
    assert!(dump_affine_wavefront_simd_clif(&lev4)?.contains("zed_wf_affine_lev"));
    let obj = emit_affine_wavefront_simd_object(&lev2, OptLevel::Speed)?;
    assert!(!find_disallowed_symbols(&obj, &["zed_wf"])?.is_empty());
    let deps_s: [&[i32]; 3] = [&[1, 0], &[0, 1], &[1, 1]];
    let avx = Tk::X86_64Avx2;
    let pols = [
        Pol::for_target(avx, false, 4).with_min_work_quantum(4),
        Pol::for_target(avx, true, 4),
        Pol::for_target(Tk::WasmScalar, false, 4),
        Pol::for_target(avx, false, 1),
        Pol::for_target(avx, false, 4).with_min_work_quantum(1_000_000),
    ];
    for pol in pols {
        let _ = decide_affine_wavefront_dispatch(&lev4.dims, &lev4.normal, &deps_s, &pol)?;
    }
    let cost: Vec<i64> = (0..(7 * 6)).map(|i| (i % 2) as i64).collect();
    for spec in [&lev4, &lev2] {
        let c = compile_affine_wavefront_simd_strip_jit(spec, OptLevel::Speed)?;
        let (gs, g0) = (
            c.run(2, true, false, 4, &cost)?,
            c.run(1, false, true, 4, &cost)?,
        );
        assert_eq!(gs, g0);
        assert_eq!(spec.reference_grid(&cost)?, g0);
        assert_eq!(c.run(2, true, false, 1usize << 32, &cost)?, g0);
        assert!(c.run(1, true, true, 4, &[0i64; 3]).is_err());
    }
    let (mut s1, mut s2, mut s3, mut s4) = (lev4.clone(), lev4.clone(), lev4.clone(), lev4);
    s1.weights.pop();
    s2.cost_dep = Some(9);
    s3.combine = AffineStripCombine::SumWrap;
    (s4.dims, s4.cost_dep) = (vec![(i32::MAX as usize) + 2, 2], None);
    for bad in [&s1, &s2, &s3, &s4] {
        assert!(dump_affine_wavefront_simd_clif(bad).is_err());
    }
    Ok(())
}

#[test]
fn intrinsics_matrix_clif_dump_and_proof_fold() -> TestRes {
    let _ = host_active_tier();
    let feat = cpu_feat::POPCNT
        | cpu_feat::SSE41
        | cpu_feat::SSE42
        | cpu_feat::BMI1
        | cpu_feat::FMA
        | cpu_feat::LZCNT;
    for &id in IntrinsicId::ALL {
        for arch in [
            TargetArch::X86_64,
            TargetArch::Aarch64,
            TargetArch::Wasm32,
            TargetArch::Riscv64,
        ] {
            for mask in [0u64, feat] {
                let tier = CpuTierSpec::from_host_mask(arch, mask);
                let _ = target_intrinsic_lowering(arch, mask, id).is_native();
                let _ = effective_intrinsic_lowering(arch, &tier, id, false);
                let _ = effective_intrinsic_lowering(arch, &tier, id, true);
            }
        }
    }
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f64_f, f32_f, i64_f, unk) = (
        pure_ty(ZirType::F64),
        pure_ty(ZirType::F32),
        i64_fact(),
        EdgeFact::unknown(),
    );
    let specs: &[(IntrinsicId, u8, u8, &str)] = &[
        (IntrinsicId::BitClz, 0, 1, "c0"),
        (IntrinsicId::BitCtz, 0, 1, "c1"),
        (IntrinsicId::BitPopcount, 0, 1, "c2"),
        (IntrinsicId::BitBitreverse, 0, 1, "c3"),
        (IntrinsicId::BitRotl, 0, 2, "c4"),
        (IntrinsicId::BitRotr, 0, 2, "c5"),
        (IntrinsicId::MathSqrt, 1, 1, "c6"),
        (IntrinsicId::MathAbs, 2, 1, "c7"),
        (IntrinsicId::MathFloor, 1, 1, "c8"),
        (IntrinsicId::MathCeil, 1, 1, "c9"),
        (IntrinsicId::MathTrunc, 1, 1, "c10"),
        (IntrinsicId::MathRoundEven, 1, 1, "c11"),
        (IntrinsicId::MathCopysign, 1, 2, "c12"),
        (IntrinsicId::MathMinIeee, 1, 2, "c13"),
        (IntrinsicId::MathMaxIeee, 1, 2, "c14"),
        (IntrinsicId::MathFma, 1, 3, "c15"),
    ];
    let fact_of = |k: u8| match k {
        0 => i64_f.clone(),
        2 => f32_f.clone(),
        _ => f64_f.clone(),
    };
    let (mut tags, mut fids) = (Vec::new(), Vec::new());
    for &(id, k, arity, name) in specs {
        let pspecs: Vec<ParamSpec> = (0..arity).map(|_| ParamSpec::new(fact_of(k))).collect();
        let (fid, r, ps) = b.begin_function(interner.intern(name), &pspecs, false, sp)?;
        b.set_region_results(r, &[ps[0]])?;
        tags.push(IntrinsicTag { func: fid, id });
        fids.push((fid, k, arity));
    }
    let mparams = [
        ParamSpec::new(i64_f.clone()),
        ParamSpec::new(f64_f.clone()),
        ParamSpec::new(f32_f.clone()),
        ParamSpec::new(unk.clone()),
    ];
    let (main_fid, mr, mps) = b.begin_function(interner.intern("main"), &mparams, true, sp)?;
    let mut keep = Vec::new();
    for &(fid, k, arity) in &fids {
        let args = vec![mps[usize::from(k)]; usize::from(arity)];
        keep.push(
            b.emit_apply(mr, ApplyTarget::Direct(fid), &args, &[fact_of(k)], sp)?
                .1[0],
        );
    }
    keep.push(
        b.emit_apply(
            mr,
            ApplyTarget::Direct(fids[12].0),
            &[mps[3], mps[3]],
            slice::from_ref(&unk),
            sp,
        )?
        .1[0],
    );
    keep.push(
        b.emit_apply(
            mr,
            ApplyTarget::Direct(fids[6].0),
            &[mps[2]],
            slice::from_ref(&f64_f),
            sp,
        )?
        .1[0],
    );
    let pi = pure_ty(ZirType::Int);
    let (_, ci) = b.emit_const(mr, ConstVal::Int((-7i64).into()), pi.clone(), sp)?;
    let (_, ci2) = b.emit_const(mr, ConstVal::Int(3i64.into()), pi.clone(), sp)?;
    let (_, cf32) = b.emit_const(
        mr,
        ConstVal::F32(zed_num::CanonF32::new(-2.5)),
        f32_f.clone(),
        sp,
    )?;
    for (op, args, f) in [
        (PrimOp::Abs, vec![ci], pi.clone()),
        (PrimOp::BitNot, vec![ci], pi.clone()),
        (PrimOp::Sub, vec![ci, ci2], pi.clone()),
        (PrimOp::Mul, vec![ci, ci2], pi),
        (PrimOp::Neg, vec![cf32], f32_f.clone()),
        (PrimOp::Abs, vec![cf32], f32_f),
    ] {
        keep.push(b.emit_prim(mr, op, &args, f, sp)?.1);
    }
    let (lam_r, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f64_f.clone())])?;
    let (_, lc) = b.emit_apply(
        lam_r,
        ApplyTarget::Direct(fids[6].0),
        &[lps[0]],
        slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(lam_r, &[lc[0]])?;
    keep.push(b.emit_lambda(mr, lam_r, 1, 1, &[], unk.clone(), sp)?.1);
    let (_, tup) = b.emit_prim(mr, PrimOp::TupleMake, &keep, unk, sp)?;
    b.set_region_results(mr, &[tup])?;
    b.set_entry(main_fid);
    let mut zir = b.finish();
    zir.intrinsics = tags;
    zir.cpu_tiers = vec![CpuTierSpec::from_host_mask(TargetArch::X86_64, feat)];
    let rc = plan_module_rc(&zir)?;
    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        emit: EmitKind::Clif,
        enable_proof_opts: true,
    };
    assert!(!inspect_module_codegen(&zir, &rc, atoms, Some(&interner), cfg)?.is_empty());
    assert!(!dump_module_clif(&zir, &rc, atoms, OptLevel::Speed, true)?.is_empty());
    Ok(())
}

#[test]
fn mlir_and_gpu_hermetic_mock_tool_pipeline() -> TestRes {
    let _guard = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, r, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, c) = b.emit_const(r, ConstVal::Int(42.into()), i64_fact(), sp)?;
    b.set_region_results(r, &[c])?;
    b.set_entry(fid);
    let mut zir = b.finish();
    for cfg in [
        MlirCompileConfig::default(),
        MlirCompileConfig::speed(),
        MlirCompileConfig::pgo_generate(None),
    ] {
        let _ = mlir_llvm_tool_plan(&cfg);
    }
    let _ = with_temporary_artifact(|p| Ok::<_, MlirLowerError>(p.to_path_buf()))?;
    let pl = GpuPlacementMetadata {
        gpu_offloaded_values: 2,
        max_antichain_width: 4,
        estimated_makespan_us: 10,
        wavefront_schedule_ids: vec![1],
        plan_digest: [0xAB; 32],
    };
    let cert = || Ok(include_bytes!("../src/gpu/ozaki2.cert").to_vec());
    for tgt in [GpuTarget::Cuda, GpuTarget::Spirv] {
        assert!(
            lower_gpu_with_placement(&zir, &interner, atoms, tgt, false, &pl, cert)?
                .contains("placement")
        );
    }
    assert!(
        lower_gpu_with_placement(&zir, &interner, atoms, GpuTarget::Cuda, false, &pl, || Ok(
            vec![0u8; 8]
        ))
        .is_err()
    );
    zir.cryptosafe_funcs.push(fid);
    assert!(
        lower_gpu_with_placement(&zir, &interner, atoms, GpuTarget::Cuda, false, &pl, cert)
            .is_err()
    );
    zir.cryptosafe_funcs.clear();
    let tmp = std::env::temp_dir().join(format!("zed_c3_mock_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let bin_dir = tmp.join("bin");
    fs::create_dir_all(&bin_dir)?;
    let sh = "#!/bin/sh\nout=\"\"; prev=\"\"\nfor a in \"$@\"; do [ \"$prev\" = \"-o\" ] && out=\"$a\"; prev=\"$a\"; done\n[ -n \"$out\" ] && printf 'OK' > \"$out\"\nexit 0\n";
    for t in [
        "mlir-opt",
        "mlir-translate",
        "llvm-as",
        "clang++",
        "llvm-link",
        "opt",
        "llc",
        "nvcc",
        "glslc",
        "spirv-val",
    ] {
        let p = bin_dir.join(t);
        fs::write(&p, sh)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755))?;
        }
    }
    let orig_path = std::env::var("PATH").unwrap_or_default();
    let new_path = format!("{}:{orig_path}", bin_dir.display());
    #[expect(unsafe_code, reason = "serialized by ENV_LOCK for hermetic PATH mock")]
    // SAFETY: ENV_LOCK serializes PATH mutation in this test binary.
    unsafe {
        std::env::set_var("PATH", &new_path);
    }
    let rel_pgo = PathBuf::from(format!("zed_c3_rel_{}.profdata", std::process::id()));
    fs::write(&rel_pgo, b"prof")?;
    let r_def = compile_mlir(&zir, &interner, atoms, false, &tmp.join("m"));
    let r_use = compile_mlir_with_config(
        &zir,
        &interner,
        atoms,
        &MlirCompileConfig {
            pgo: MlirPgoMode::Use(rel_pgo.clone()),
            ..MlirCompileConfig::speed()
        },
        &tmp.join("u"),
    );
    let r_err = compile_mlir_with_config(
        &zir,
        &interner,
        atoms,
        &MlirCompileConfig::pgo_use(PathBuf::from("no_pgo.profdata")),
        &tmp.join("e"),
    );
    let r_spv = compile_gpu(
        &zir,
        &interner,
        atoms,
        GpuTarget::Spirv,
        false,
        &tmp.join("o.spv"),
        cert,
    );
    let r_cu = compile_gpu(
        &zir,
        &interner,
        atoms,
        GpuTarget::Cuda,
        false,
        &tmp.join("o.cu"),
        cert,
    );
    let _ = fs::remove_file(&rel_pgo);
    #[expect(unsafe_code, reason = "restore PATH under ENV_LOCK")]
    // SAFETY: ENV_LOCK serializes PATH restoration in this test binary.
    unsafe {
        std::env::set_var("PATH", &orig_path);
    }
    let _ = fs::remove_dir_all(&tmp);
    assert!(r_def.is_ok() && r_use.is_ok() && r_err.is_err() && r_spv.is_ok() && r_cu.is_ok());
    Ok(())
}

#[test]
fn scalar_ret_keypath_dag_schedule_niche_jit_and_static_elf() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (unk, i_f) = (EdgeFact::unknown(), i64_fact());
    let (ka, kb, nil_s) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("nil"),
    );
    let rec_ty = ZirType::Record(vec![(ka, ZirType::Int), (kb, ZirType::Int)]);
    let (mk_fid, mkr, mkps) = b.begin_function(
        interner.intern("mk_rec"),
        &[ParamSpec::new(i_f.clone()), ParamSpec::new(i_f.clone())],
        false,
        sp,
    )?;
    let (_, ka_v) = b.emit_const(
        mkr,
        ConstVal::Atom(ka),
        pure_ty(ZirType::Atom(Some(ka))),
        sp,
    )?;
    let (_, kb_v) = b.emit_const(
        mkr,
        ConstVal::Atom(kb),
        pure_ty(ZirType::Atom(Some(kb))),
        sp,
    )?;
    let (_, rec_v) = b.emit_prim(
        mkr,
        PrimOp::RecordMake,
        &[ka_v, mkps[0], kb_v, mkps[1]],
        pure_ty(rec_ty.clone()),
        sp,
    )?;
    b.set_region_results(mkr, &[rec_v])?;
    let nested_u = pure_ty(ZirType::Union(vec![
        ZirType::Set(Box::new(ZirType::Int)),
        ZirType::Atom(None),
    ]));
    let niche_u = pure_ty(ZirType::Union(vec![
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
        ZirType::Atom(Some(nil_s)),
    ]));
    let ps_spec = [
        ParamSpec::new(nested_u.clone()),
        ParamSpec::new(i_f.clone()),
        ParamSpec::new(niche_u),
    ];
    let (fid, r, ps) = b.begin_function(interner.intern("all_ops"), &ps_spec, true, sp)?;
    let (_, rc_call) = b.emit_apply(
        r,
        ApplyTarget::Direct(mk_fid),
        &[ps[1], ps[1]],
        &[pure_ty(rec_ty)],
        sp,
    )?;
    let (_, f_a) = b.emit_prim(r, PrimOp::RecordGet(ka), &[rc_call[0]], i_f.clone(), sp)?;
    let mut keep = vec![f_a, ps[2]];
    for op in [
        PrimOp::KeypathShow,
        PrimOp::KeypathOriginShow,
        PrimOp::KeypathEntries,
        PrimOp::StrNfc,
    ] {
        keep.push(b.emit_prim(r, op, &[ps[0]], unk.clone(), sp)?.1);
    }
    for op in [PrimOp::KeypathOrigin, PrimOp::KeypathShard] {
        keep.push(
            b.emit_prim(r, op, &[ps[0], ps[0], ps[0]], unk.clone(), sp)?
                .1,
        );
    }
    let (_, cond) = b.emit_const(r, ConstVal::Bool(true), pure_ty(ZirType::Bool), sp)?;
    let (gt, gtps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
    b.set_region_results(gt, &[gtps[0]])?;
    let (gf, gfps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
    b.set_region_results(gf, &[gfps[0]])?;
    keep.push(
        b.emit_gamma(r, cond, &[f_a], &[gt, gf], slice::from_ref(&i_f), sp)?
            .1[0],
    );
    let (_, tup) = b.emit_prim(r, PrimOp::TupleMake, &keep, unk, sp)?;
    b.set_region_results(r, &[tup])?;
    b.set_entry(fid);
    let dup = interner.intern("dup");
    for _ in 0..2 {
        let (_, dr, _) = b.begin_function(dup, &[], false, sp)?;
        let (_, z) = b.emit_const(dr, ConstVal::Int(0.into()), i_f.clone(), sp)?;
        b.set_region_results(dr, &[z])?;
    }
    let mut zir = b.finish();
    zir.c_exports.push(ZirCExport {
        func: mk_fid,
        c_symbol: "c_mk_rec".to_owned(),
        zed_name: "mk_rec".to_owned(),
        arena_mode: false,
    });
    let rc = plan_module_rc(&zir)?;
    assert_eq!(summarize_func_opt_stats(&zir, &rc, true)?.1.len(), 2);
    let opt = analyze_module_opts(&zir, &rc, true);
    assert_eq!(
        analyze_func_tail_calls(&zir, &rc, &opt, fid, r).direct_tail_count(),
        0
    );
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let jit = JitModule::compile(&zir, &rc, cfg)?;
    assert_eq!(jit.func_by_name(interner.intern("all_ops")), Some(fid));
    assert_eq!(jit.func_by_name(dup), None);
    let _ = (jit.share_plan(), jit.share_stats());
    let mut ctx = RtContext::new(256);
    #[expect(unsafe_code, reason = "verifies ambiguous duplicate symbol error path")]
    // SAFETY: call_by_name returns Err on duplicate symbol before invoking JIT code.
    let dup_res = unsafe { jit.call_by_name(dup, &mut ctx, &[]) };
    assert!(dup_res.is_err());
    Ok(())
}
