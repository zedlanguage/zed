//! Second companion Slice C3 coverage & soundness test suite.

use std::error::Error;
use std::slice;

use zed_codegen::gpu::{GpuPlacementMetadata, GpuTarget, lower_gpu_with_placement};
use zed_codegen::static_syscall_elf::*;
use zed_codegen::*;
use zed_intern::Interner;
use zed_intern::SymId;
use zed_num::Int;
use zed_rt::PortCaps;
use zed_rt::limits::MainLimits;
use zed_span::Span;
use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::*;

type TestRes = Result<(), Box<dyn Error>>;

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
fn gpu_cryptosafe_and_wavefront_clif_and_tiled_detection() -> TestRes {
    let mut z = ZirModule::new();
    z.cryptosafe_funcs.push(FuncId(0));
    let pl = GpuPlacementMetadata {
        gpu_offloaded_values: 1,
        ..GpuPlacementMetadata::default()
    };
    let interner = Interner::new();
    assert!(
        lower_gpu_with_placement(
            &z,
            &interner,
            AtomTable::default(),
            GpuTarget::Cuda,
            false,
            &pl,
            || Ok(Vec::new()),
        )
        .is_err()
    );

    let spec = AffineSimdStripKernelSpec::levenshtein(8, 8, AffineStripElem::I32X4);
    let clif = dump_affine_wavefront_simd_clif(&spec)?;
    assert!(clif.contains("function"));

    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let unk = EdgeFact::unknown();
    let (fid, r, ps) =
        b.begin_function(intr.intern("wf"), &[ParamSpec::new(unk.clone())], true, sp)?;
    let (ob, obp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
    let (ib, ibp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
    let (_, f_c) = b.emit_const(ib, ConstVal::Bool(false), pure_ty(ZirType::Bool), sp)?;
    b.set_region_results(ib, &[f_c, ibp[0]])?;
    let (_, inner_out) = b.emit_theta(ob, ib, &[obp[0]], slice::from_ref(&unk), sp)?;
    let (_, f_o) = b.emit_const(ob, ConstVal::Bool(false), pure_ty(ZirType::Bool), sp)?;
    b.set_region_results(ob, &[f_o, inner_out[0]])?;
    let (outer_nid, outer_out) = b.emit_theta(r, ob, &[ps[0]], slice::from_ref(&unk), sp)?;
    b.set_region_results(r, &[outer_out[0]])?;
    b.set_entry(fid);
    let mut zir = b.finish();
    zir.ddg_ranks.push(ValueDdgRank {
        value: outer_out[0],
        source: None,
        edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 },
        version_rank: VersionRank::default(),
    });
    let det = detect_certified_wavefront_2d_thetas(&zir);
    assert_eq!(det.len(), 1);
    assert_eq!(det[0].outer_theta, outer_nid);
    assert_eq!(det[0].schedule_id, 7);
    Ok(())
}

#[test]
fn static_elf_rejections_and_par_fork_nested_union_taint() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let caps = PortCaps::stdio();

    let mut b = ModuleBuilder::new();
    let (f, r, _) = b.begin_function(interner.intern("m"), &[], true, sp)?;
    let (_, c) = b.emit_const(r, ConstVal::Int(1.into()), i64_fact(), sp)?;
    let (_, sum) = b.emit_prim(r, PrimOp::Add, &[c, c], i64_fact(), sp)?;
    b.set_region_results(r, &[sum])?;
    b.set_entry(f);
    let non_const_z = b.finish();
    let lim_steps = MainLimits {
        max_steps: Some(10),
        ..MainLimits::default()
    };
    assert!(
        detect_minimal_static_plan(
            &non_const_z,
            &atoms,
            &caps,
            &lim_steps,
            AotOutputMode::ExitCode
        )
        .is_none()
    );
    assert!(
        detect_minimal_static_plan(
            &non_const_z,
            &atoms,
            &caps,
            &MainLimits::default(),
            AotOutputMode::ExitCode
        )
        .is_none()
    );

    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("multi"), &[], true, sp)?;
    let (_, st) = b2.emit_const(r2, ConstVal::Unit, pure_ty(ZirType::State(SymId(0))), sp)?;
    let (_, v1) = b2.emit_const(r2, ConstVal::Int(1.into()), i64_fact(), sp)?;
    let (_, v2) = b2.emit_const(r2, ConstVal::Int(2.into()), i64_fact(), sp)?;
    b2.set_region_results(r2, &[st, v1, v2])?;
    b2.set_entry(f2);
    assert!(
        detect_minimal_static_plan(
            &b2.finish(),
            &atoms,
            &caps,
            &MainLimits::default(),
            AotOutputMode::ExitCode
        )
        .is_none()
    );

    let mut b3 = ModuleBuilder::new();
    let unk = EdgeFact::unknown();
    let nested_taint = pure_ty(ZirType::Union(vec![
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]),
        ZirType::Bool,
    ]));
    let (df, dr, dps) = b3.begin_function(
        interner.intern("dag_taint"),
        &[ParamSpec::new(nested_taint.clone())],
        true,
        sp,
    )?;
    let (c0, c0p) = b3.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::new(nested_taint.clone())],
    )?;
    b3.set_region_results(c0, &[c0p[0]])?;
    let (c1, c1p) = b3.create_region(RegionKind::DagChunk, &[ParamSpec::new(nested_taint)])?;
    b3.set_region_results(c1, &[c1p[0]])?;
    let (_, drs) = b3.emit_dag_schedule(
        dr,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[dps[0]],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::constant(50_000, 50_000, 0),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    result_count: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                },
                DagChunkMeta {
                    region: c1,
                    quantum: WorkQuantum::constant(50_000, 50_000, 0),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 1,
                    result_count: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                },
            ],
            edges: vec![],
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[unk.clone(), unk],
        },
        sp,
    )?;
    b3.set_region_results(dr, &[drs[0]])?;
    b3.set_entry(df);
    let dz = b3.finish();
    let rc = plan_module_rc(&dz)?;
    let _ = JitModule::compile(
        &dz,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok(())
}

#[test]
fn proof_fold_congruence_closure_and_intrinsics_boxed_cryptosafe() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (i_f, pi, unk) = (i64_fact(), pure_ty(ZirType::Int), EdgeFact::unknown());

    let mut cong_f = pi.clone();
    cong_f.domain = Some(DomainSummary {
        congruence: Some(Congruence {
            rem: 7i64.into(),
            modulus: 0i64.into(),
        }),
        ..DomainSummary::default()
    });
    let mut big_set = pi.clone();
    big_set.domain = Some(DomainSummary {
        finite_set: Some(vec![
            Int::from(i64::MAX)
                .mul(&Int::from(i64::MAX))
                .mul(&Int::from(i64::MAX)),
        ]),
        ..DomainSummary::default()
    });

    let (clz_f, clz_r, clz_p) = b.begin_function(
        interner.intern("clz_fn"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp,
    )?;
    b.set_region_results(clz_r, &[clz_p[0]])?;

    let (cs_f, cs_r, cs_p) = b.begin_function(
        interner.intern("cs_caller"),
        &[ParamSpec::new(i_f.clone()), ParamSpec::new(unk.clone())],
        false,
        sp,
    )?;
    let (_, c1) = b.emit_apply(
        cs_r,
        ApplyTarget::Direct(clz_f),
        &[cs_p[0]],
        slice::from_ref(&i_f),
        sp,
    )?;
    let (_, c2) = b.emit_apply(
        cs_r,
        ApplyTarget::Direct(clz_f),
        &[cs_p[1]],
        slice::from_ref(&unk),
        sp,
    )?;
    let (_, ct) = b.emit_prim(cs_r, PrimOp::TupleMake, &[c1[0], c2[0]], unk.clone(), sp)?;
    b.set_region_results(cs_r, &[ct])?;

    let (main_f, mr, mps) = b.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::new(cong_f),
            ParamSpec::new(big_set),
            ParamSpec::new(unk.clone()),
        ],
        true,
        sp,
    )?;
    let (_, cmin) = b.emit_const(mr, ConstVal::Int(i64::MIN.into()), pi.clone(), sp)?;
    let (_, cm1) = b.emit_const(mr, ConstVal::Int((-1i64).into()), pi.clone(), sp)?;
    let (_, div_ovf) = b.emit_prim(mr, PrimOp::Div, &[cmin, cm1], pi.clone(), sp)?;
    let (_, csr) = b.emit_apply(
        mr,
        ApplyTarget::Direct(cs_f),
        &[mps[0], mps[2]],
        slice::from_ref(&unk),
        sp,
    )?;
    let (_, box_clz) = b.emit_apply(
        mr,
        ApplyTarget::Direct(clz_f),
        &[mps[2]],
        slice::from_ref(&unk),
        sp,
    )?;

    let (lb0, lb0p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb0, &[lb0p[0]])?;
    let (_, lam0) = b.emit_lambda(mr, lb0, 1, 1, &[], unk.clone(), sp)?;
    let (lb1, lb1p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    let (_, l1t) = b.emit_prim(lb1, PrimOp::TupleMake, &[lb1p[0], lb1p[1]], unk.clone(), sp)?;
    b.set_region_results(lb1, &[l1t])?;
    let (_, lam1) = b.emit_lambda(mr, lb1, 1, 1, &[mps[2]], unk.clone(), sp)?;
    let (_, tup) = b.emit_prim(
        mr,
        PrimOp::TupleMake,
        &[div_ovf, csr[0], box_clz[0], lam0, lam1, mps[1]],
        unk,
        sp,
    )?;
    b.set_region_results(mr, &[tup])?;
    b.set_entry(main_f);

    let mut zir = b.finish();
    zir.intrinsics.push(IntrinsicTag {
        func: clz_f,
        id: IntrinsicId::BitClz,
    });
    zir.cryptosafe_funcs.push(cs_f);
    let feat = cpu_feat::POPCNT | cpu_feat::BMI1 | cpu_feat::LZCNT;
    zir.cpu_tiers = vec![
        CpuTierSpec::from_host_mask(TargetArch::X86_64, 0),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, feat),
    ];
    let rc = plan_module_rc(&zir)?;
    let _ = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok(())
}

#[test]
fn loop_body_extract_theta_gamma_err_paths_cov() -> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        zed_zir::IntInterval {
            lo: Some(Int::from(0)),
            hi: Some(Int::from(100)),
        },
    ));
    let (unb, bf, af) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    );
    for mode in 0u8..5 {
        let mut intr = Interner::new();
        let mut b = ModuleBuilder::new();
        let (f, r0, ps) = b.begin_function(
            intr.intern("tg"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(unb.clone())],
            true,
            sp,
        )?;
        let (_, cstr) = b.emit_const(
            r0,
            ConstVal::Atom(intr.intern("not_scalar")),
            af.clone(),
            sp,
        )?;
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
        let (_, z0) = b.emit_const(tb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(tb, PrimOp::Eq, &[tps[0], z0], bf.clone(), sp)?;
        let (ga, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        if mode < 2 {
            b.set_region_results(ga, &[if mode == 1 { cstr } else { tps[0] }])?;
            b.set_region_results(gb, &[if mode == 0 { cstr } else { tps[0] }])?;
        } else if mode < 4 {
            let (rc_r, ok_r) = if mode == 2 { (gb, ga) } else { (ga, gb) };
            let (_, tup) =
                b.emit_prim(rc_r, PrimOp::TupleMake, &[tps[0], tps[0]], af.clone(), sp)?;
            let (_, g0) = b.emit_prim(rc_r, PrimOp::TupleGet(0), &[tup], int_f.clone(), sp)?;
            b.set_region_results(rc_r, &[g0])?;
            b.set_region_results(ok_r, &[tps[0]])?;
        } else {
            let (_, fa) = b.emit_const(ga, ConstVal::Atom(intr.intern("err_x")), af.clone(), sp)?;
            b.set_region_results(ga, &[fa])?;
            let (_, tup) = b.emit_prim(gb, PrimOp::TupleMake, &[tps[0], tps[0]], af.clone(), sp)?;
            let (_, g0) = b.emit_prim(gb, PrimOp::TupleGet(0), &[tup], int_f.clone(), sp)?;
            b.set_region_results(gb, &[g0])?;
        }
        let (_, gv) = b.emit_gamma(tb, cond, &[], &[ga, gb], std::slice::from_ref(&int_f), sp)?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bf.clone(), sp)?;
        b.set_region_results(tb, &[cont, gv[0]])?;
        let (_, tout) = b.emit_theta(r0, tb, &[ps[0]], std::slice::from_ref(&int_f), sp)?;
        b.set_region_results(r0, &[tout[0]])?;
        b.set_entry(f);
        let z = b.finish();
        let jc = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut intr),
        };
        let _ = JitModule::compile(&z, &plan_module_rc(&z)?, jc)?;
    }
    Ok(())
}

#[test]
fn scalar_ret_record_non_atom_second_key_cov() -> Result<(), Box<dyn std::error::Error>> {
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        zed_zir::IntInterval {
            lo: Some(Int::from(0)),
            hi: Some(Int::from(100)),
        },
    ));
    let any_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (f_rec, r_rec, ps) = b.begin_function(
        intr.intern("rec_bad_k2"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, k0) = b.emit_const(r_rec, ConstVal::Atom(intr.intern("a")), any_f.clone(), sp)?;
    let (_, rec) = b.emit_prim(
        r_rec,
        PrimOp::RecordMake,
        &[k0, ps[0], ps[1], ps[1]],
        any_f.clone(),
        sp,
    )?;
    b.set_region_results(r_rec, &[rec])?;
    let (f_m, r_m, _) = b.begin_function(intr.intern("main"), &[], true, sp)?;
    let (_, c1) = b.emit_const(r_m, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, cv) = b.emit_apply(
        r_m,
        zed_zir::ApplyTarget::Direct(f_rec),
        &[c1, c1],
        &[any_f],
        sp,
    )?;
    b.set_region_results(r_m, &[cv[0]])?;
    b.set_entry(f_m);
    let z = b.finish();
    let _ = JitModule::compile(
        &z,
        &plan_module_rc(&z)?,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut intr),
        },
    );
    Ok(())
}
