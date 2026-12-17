//! Companion Slice C3 coverage & soundness tests (`par_fork`, `static_syscall_elf`, `dwarf5`,
//! `proof_fold`, `intrinsics_emit`, `scalar_ret`, `tail_return_call`).

use std::error::Error;
use std::slice;

use zed_codegen::static_syscall_elf::*;
use zed_codegen::*;
use zed_intern::Interner;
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
fn par_fork_outer_captures_and_guarded_dag_lowering() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (unk, i_f) = (EdgeFact::unknown(), i64_fact());
    let (fid, r, ps) = b.begin_function(
        interner.intern("par_main"),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(i_f.clone())],
        true,
        sp,
    )?;
    let (_, cond) = b.emit_const(r, ConstVal::Bool(true), pure_ty(ZirType::Bool), sp)?;
    let nu = pure_ty(ZirType::Union(vec![
        ZirType::Union(vec![ZirType::Int]),
        ZirType::Bool,
    ]));
    let (l0, l0p) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(nu)])?;
    let (_, l0_t) = b.emit_prim(l0, PrimOp::TupleMake, &[l0p[0], ps[1]], unk.clone(), sp)?;
    b.set_region_results(l0, &[l0_t])?;
    let (l1, l1p) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(l1, &[l1p[0]])?;
    let (_, pf_res) = b.emit_par_fork(
        r,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[ps[0]],
            branches: &[l0, l1],
            branch_quanta: vec![
                WorkQuantum::constant(50_000, 50_000, 0),
                WorkQuantum::constant(50_000, 50_000, 0),
            ],
            out_facts: &[unk.clone(), unk.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (c0, c0p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(unk.clone())])?;
    let (_, c0_t) = b.emit_prim(c0, PrimOp::TupleMake, &[c0p[0], ps[1]], unk.clone(), sp)?;
    b.set_region_results(c0, &[c0_t])?;
    let (c1, c1p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(c1, &[c1p[0]])?;
    let (_, dag_res) = b.emit_dag_schedule(
        r,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Guarded,
            guard: Some(cond),
            outer_inputs: &[ps[0]],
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
            out_facts: &[unk.clone(), unk.clone()],
        },
        sp,
    )?;
    let mut all = pf_res;
    all.extend(dag_res);
    let (_, tup) = b.emit_prim(r, PrimOp::TupleMake, &all, unk, sp)?;
    b.set_region_results(r, &[tup])?;
    b.set_entry(fid);
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let cfg = AotConfig {
        atoms,
        emit_dwarf: true,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&zir, &rc, None, Some(&interner), &cfg)?;
    assert!(!obj.bytes.is_empty());
    assert!(check_standalone_elf(&obj.bytes, &["par_main"], None).is_ok());
    assert!(check_standalone_elf(&obj.bytes, &["par_main"], Some(1)).is_err());
    assert!(check_standalone_elf(&obj.bytes, &["zed_"], None).is_err());
    assert!(inspect_elf_summary(&obj.bytes)?.total_bytes > 0);
    assert!(!find_disallowed_symbols(&obj.bytes, &["zed_"])?.is_empty());
    let all_caps = PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        log: true,
        pmu: true,
        ..PortCaps::deny_all()
    };
    assert_eq!(decode_port_caps(encode_port_caps(&all_caps)), all_caps);
    Ok(())
}

#[test]
fn static_syscall_elf_detection_modes_and_rejection_paths() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let stdout_s = interner.intern("stdout");
    let stderr_s = interner.intern("stderr");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (ef, er, eps) = b.begin_function(
        interner.intern("e"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    let (_, s0) = b.emit_const(er, ConstVal::Str(String::new()), EdgeFact::unknown(), sp)?;
    let (_, s1) = b.emit_const(er, ConstVal::Str("hi".to_owned()), EdgeFact::unknown(), sp)?;
    let (_, s2) = b.emit_const(er, ConstVal::Bytes(b"!".to_vec()), EdgeFact::unknown(), sp)?;
    let (_, se) = b.emit_const(er, ConstVal::Str("err".to_owned()), EdgeFact::unknown(), sp)?;
    for (port, val) in [
        (stdout_s, s0),
        (stdout_s, s1),
        (stdout_s, s2),
        (stderr_s, se),
    ] {
        let _ = b.emit_port_call(
            er,
            port,
            PortOp::Push,
            &[eps[0], val],
            &[EdgeFact::unknown()],
            sp,
        )?;
    }
    let (_, rc7) = b.emit_const(er, ConstVal::Int(7.into()), i64_fact(), sp)?;
    b.set_region_results(er, &[rc7])?;
    b.set_entry(ef);
    let ezir = b.finish();
    let caps = PortCaps::stdio();
    let lim = MainLimits::default();
    assert_eq!(
        detect_minimal_static_plan(&ezir, &atoms, &caps, &lim, AotOutputMode::ExitCode)
            .map(|p| p.exit_code),
        Some(7)
    );
    assert_eq!(
        detect_minimal_static_plan(&ezir, &atoms, &caps, &lim, AotOutputMode::Silent)
            .map(|p| p.exit_code),
        Some(7)
    );
    assert!(
        detect_minimal_static_plan(&ezir, &atoms, &caps, &lim, AotOutputMode::PrintResult)
            .is_some()
    );
    assert!(
        detect_minimal_static_plan(
            &ezir,
            &atoms,
            &PortCaps::deny_all(),
            &lim,
            AotOutputMode::ExitCode
        )
        .is_none()
    );
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("big"), &[], true, sp)?;
    let (_, big) = b2.emit_const(
        r2,
        ConstVal::Str("x".repeat(16 * 1024 * 1024 + 1)),
        EdgeFact::unknown(),
        sp,
    )?;
    b2.set_region_results(r2, &[big])?;
    b2.set_entry(f2);
    let big_zir = b2.finish();
    assert!(
        detect_minimal_static_plan(&big_zir, &atoms, &caps, &lim, AotOutputMode::PrintResult)
            .is_none()
    );
    let huge = MinimalStaticPlan {
        writes: vec![StaticWrite {
            fd: 1,
            bytes: vec![b'a'; 16 * 1024 * 1024 + 1],
        }],
        exit_code: 0,
    };
    assert!(emit_minimal_static_elf(&huge, StaticElfArch::X86_64).is_empty());
    Ok(())
}

#[test]
fn intrinsics_tier_variant_proof_fold_and_tail_return_call() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (i_f, pi, unk) = (i64_fact(), pure_ty(ZirType::Int), EdgeFact::unknown());
    let (clz_f, clz_r, clz_p) = b.begin_function(
        interner.intern("clz"),
        &[ParamSpec::new(i_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(clz_r, &[clz_p[0]])?;
    let (var_f, var_r, var_p) = b.begin_function(
        interner.intern("var"),
        &[ParamSpec::new(i_f.clone())],
        false,
        sp,
    )?;
    let (_, vc) = b.emit_apply(
        var_r,
        ApplyTarget::Direct(clz_f),
        &[var_p[0]],
        slice::from_ref(&i_f),
        sp,
    )?;
    b.set_region_results(var_r, &[vc[0]])?;
    let (rec_f, rec_r, rec_p) = b.begin_function(
        interner.intern("self_tail"),
        &[
            ParamSpec::new(pure_ty(ZirType::Bool)),
            ParamSpec::new(unk.clone()),
        ],
        false,
        sp,
    )?;
    let (gt, gtp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(gt, &[gtp[0]])?;
    let (gf, gfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    let (_, fls) = b.emit_const(gf, ConstVal::Bool(false), pure_ty(ZirType::Bool), sp)?;
    let (_, tc) = b.emit_apply(
        gf,
        ApplyTarget::Direct(rec_f),
        &[fls, gfp[0]],
        slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(gf, &[tc[0]])?;
    let (_, gr) = b.emit_gamma(
        rec_r,
        rec_p[0],
        &[rec_p[1]],
        &[gt, gf],
        slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(rec_r, &[gr[0]])?;
    let (main_f, mr, mps) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(i_f.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, c10) = b.emit_const(mr, ConstVal::Int(10.into()), pi.clone(), sp)?;
    let (_, c3) = b.emit_const(mr, ConstVal::Int(3.into()), pi.clone(), sp)?;
    let mut keep = vec![];
    for op in [
        PrimOp::Div,
        PrimOp::Mod,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
    ] {
        keep.push(b.emit_prim(mr, op, &[c10, c3], pi.clone(), sp)?.1);
    }
    keep.push(
        b.emit_apply(
            mr,
            ApplyTarget::Direct(var_f),
            &[mps[0]],
            slice::from_ref(&i_f),
            sp,
        )?
        .1[0],
    );
    let (_, tru) = b.emit_const(mr, ConstVal::Bool(true), pure_ty(ZirType::Bool), sp)?;
    keep.push(
        b.emit_apply(
            mr,
            ApplyTarget::Direct(rec_f),
            &[tru, mps[1]],
            slice::from_ref(&unk),
            sp,
        )?
        .1[0],
    );
    let (_, tup) = b.emit_prim(mr, PrimOp::TupleMake, &keep, unk, sp)?;
    b.set_region_results(mr, &[tup])?;
    b.set_entry(main_f);
    let mut zir = b.finish();
    zir.intrinsics.push(IntrinsicTag {
        func: clz_f,
        id: IntrinsicId::BitClz,
    });
    let feat = cpu_feat::POPCNT | cpu_feat::BMI1 | cpu_feat::LZCNT;
    zir.cpu_tiers = vec![
        CpuTierSpec::from_host_mask(TargetArch::X86_64, 0),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, feat),
    ];
    zir.tier_variants.push(TierVariantEntry {
        base_func: clz_f,
        tier_idx: 1,
        variant_func: var_f,
    });
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let _ = JitModule::compile(&zir, &plan_module_rc(&zir)?, cfg)?;
    Ok(())
}

#[test]
fn static_elf_zero_param_modes_and_proof_fold_scalar_ret() -> TestRes {
    let mut interner = Interner::new();
    let log_s = interner.intern("log");
    let stdio_s = interner.intern("stdio");
    let other_s = interner.intern("other_port");
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let caps = PortCaps::stdio();
    let lim = MainLimits::default();
    for (val, expect_exit) in [
        (ConstVal::Unit, Some(0)),
        (ConstVal::Bool(true), None),
        (ConstVal::Int(5.into()), Some(5)),
        (ConstVal::Atom(other_s), Some(1)),
    ] {
        let mut b = ModuleBuilder::new();
        let (f, r, _) = b.begin_function(interner.intern("z"), &[], true, sp)?;
        let (_, v) = b.emit_const(r, val, EdgeFact::unknown(), sp)?;
        b.set_region_results(r, &[v])?;
        b.set_entry(f);
        let z = b.finish();
        assert_eq!(
            detect_minimal_static_plan(&z, &atoms, &caps, &lim, AotOutputMode::ExitCode)
                .map(|p| p.exit_code),
            expect_exit
        );
        assert_eq!(
            detect_minimal_static_plan(&z, &atoms, &caps, &lim, AotOutputMode::Silent)
                .map(|p| p.exit_code),
            Some(0)
        );
        let _ = detect_minimal_static_plan(&z, &atoms, &caps, &lim, AotOutputMode::PrintResult);
    }
    for (port, ok_val) in [
        (log_s, true),
        (stdio_s, true),
        (other_s, true),
        (stdio_s, false),
    ] {
        let mut b = ModuleBuilder::new();
        let (f, r, ps) = b.begin_function(
            interner.intern("p"),
            &[ParamSpec::new(EdgeFact::unknown())],
            true,
            sp,
        )?;
        let (_, v) = b.emit_const(
            r,
            if ok_val {
                ConstVal::Str("x".to_owned())
            } else {
                ConstVal::Int(1.into())
            },
            EdgeFact::unknown(),
            sp,
        )?;
        let _ = b.emit_port_call(
            r,
            port,
            PortOp::Push,
            &[ps[0], v],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let (_, u) = b.emit_const(r, ConstVal::Unit, EdgeFact::unknown(), sp)?;
        b.set_region_results(r, &[u])?;
        b.set_entry(f);
        let _ =
            detect_minimal_static_plan(&b.finish(), &atoms, &caps, &lim, AotOutputMode::ExitCode);
    }
    let mut b = ModuleBuilder::new();
    let (i_f, pi, unk) = (i64_fact(), pure_ty(ZirType::Int), EdgeFact::unknown());
    let mut one_of = pi.clone();
    let ds = DomainSummary {
        finite_set: Some(vec![1i64.into(), 2i64.into()]),
        ..Default::default()
    };
    one_of.domain = Some(ds);
    let (pair_f, pair_r, pair_p) = b.begin_function(
        interner.intern("mk_pair"),
        &[ParamSpec::new(one_of.clone()), ParamSpec::new(i_f.clone())],
        false,
        sp,
    )?;
    let (_, pt) = b.emit_prim(
        pair_r,
        PrimOp::TupleMake,
        &[pair_p[0], pair_p[1]],
        pure_ty(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
        sp,
    )?;
    b.set_region_results(pair_r, &[pt])?;
    let (main_f, mr, mps) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(one_of), ParamSpec::new(i_f.clone())],
        true,
        sp,
    )?;
    let (_, c10) = b.emit_const(mr, ConstVal::Int(10.into()), pi.clone(), sp)?;
    let (_, c3) = b.emit_const(mr, ConstVal::Int(3.into()), pi.clone(), sp)?;
    let mut keep = vec![];
    for op in [PrimOp::Abs, PrimOp::BitNot] {
        keep.push(b.emit_prim(mr, op, &[c10], pi.clone(), sp)?.1);
    }
    for op in [
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Mod,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
    ] {
        keep.push(b.emit_prim(mr, op, &[c10, c3], EdgeFact::unknown(), sp)?.1);
    }
    let (_, pr) = b.emit_apply(
        mr,
        ApplyTarget::Direct(pair_f),
        &[mps[0], mps[1]],
        &[pure_ty(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))],
        sp,
    )?;
    keep.push(
        b.emit_prim(mr, PrimOp::TupleGet(0), &[pr[0]], i_f.clone(), sp)?
            .1,
    );
    keep.push(b.emit_prim(mr, PrimOp::TupleGet(1), &[pr[0]], i_f, sp)?.1);
    let (_, out) = b.emit_prim(mr, PrimOp::TupleMake, &keep, unk, sp)?;
    b.set_region_results(mr, &[out])?;
    b.set_entry(main_f);
    let (zir, cfg) = (
        b.finish(),
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    );
    let _ = JitModule::compile(&zir, &plan_module_rc(&zir)?, cfg)?;
    Ok(())
}
