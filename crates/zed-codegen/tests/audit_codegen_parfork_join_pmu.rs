//! Soundness, 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`),
//! `live_objects() == 0`, and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative
//! controls for `par_fork/**`, `rt_par_fold*`, `rt_join*`, and `join_ops.rs`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::par_fork::count_admitted_par_forks;
use zed_codegen::strategy::TargetSpec;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable, list_elf_symbols,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, PortCaps, RtContext};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DomainSummary,
    EdgeFact, ForkMode, FuncId, IntInterval, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec,
    PrimOp, RegionId, RegionKind, ValueId, WorkQuantum, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn b_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn mk_chunk(region: RegionId, q: WorkQuantum, ins: Vec<DagInputSource>) -> DagChunkMeta {
    DagChunkMeta {
        region,
        quantum: q,
        heft_rank: 1,
        lpt_rank: 1,
        heft_lane: 0,
        input_sources: ins,
        result_count: 1,
    }
}

fn mk_const_br(
    b: &mut ModuleBuilder,
    c: ConstVal,
    f: EdgeFact,
) -> Result<RegionId, Box<dyn Error>> {
    let (r, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, v) = b.emit_const(r, c, f, Span::synthetic())?;
    b.set_region_results(r, &[v])?;
    Ok(r)
}

fn mk_fork<'a>(
    modes: (JoinMode, ForkMode),
    mask: u32,
    guard: Option<ValueId>,
    fwd: &'a [ValueId],
    branches: &'a [RegionId],
    out_facts: &'a [EdgeFact],
    q: WorkQuantum,
) -> ParForkEmitSpec<'a> {
    ParForkEmitSpec {
        join_mode: modes.0,
        fork_mode: modes.1,
        spec_arm_mask: mask,
        guard,
        forwarded_inputs: fwd,
        branches,
        out_facts,
        branch_quanta: vec![q; branches.len()],
        cryptosafe: false,
        spec_mem_headroom_pct: 25,
    }
}

fn log_report(r: &ScalingReport) {
    let (ws, wl, bs, bl) = (r.work_small, r.work_large, r.bytes_small, r.bytes_large);
    eprintln!(
        "[pfj-pmu] {}: metric={:?} work={:.2}x ({ws}->{wl}) bytes={:?} ({bs:?}->{bl:?})",
        r.name, r.metric, r.work_ratio, r.bytes_ratio
    );
}

fn compile_jit(zir: &ZirModule, atoms: AtomTable) -> Result<JitModule, Box<dyn Error>> {
    let rc = plan_module_rc(zir)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    Ok(JitModule::compile(zir, &rc, cfg)?)
}

fn aot_cfg(atoms: AtomTable, name: &str, emit_dwarf: bool, emit_main: bool) -> AotConfig {
    AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf,
        emit_main,
        stack_limit: 256 * 1024,
        port_caps: PortCaps::default(),
        main_limits: zed_rt::MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: name.to_owned(),
        target: TargetSpec::default(),
    }
}

fn build_inline_parfork_dag_loop() -> Result<(ZirModule, AtomTable, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (n_f, i_f) = (b_i64(0, 1_000_000), b_i64(0, 1_000_001));
    let acc_f = b_i64(0, 1_000_000_000_000);
    let sym = interner.intern("inline_parfork_dag_loop");
    let (fid, reg, ps) = b.begin_function(sym, &[ParamSpec::new(n_f.clone())], true, sp)?;
    b.set_entry(fid);
    let (_, z0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, a0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), acc_f.clone(), sp)?;
    let theta_ps = [
        ParamSpec::new(i_f.clone()),
        ParamSpec::new(acc_f.clone()),
        ParamSpec::new(n_f.clone()),
    ];
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &theta_ps)?;
    let (iv, acc, lim) = (bp[0], bp[1], bp[2]);

    let (br0, p0) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(i_f.clone())])?;
    let (_, c3) = b.emit_const(br0, ConstVal::Int(Int::from(3)), b_i64(3, 3), sp)?;
    let (_, r0) = b.emit_prim(br0, PrimOp::Mul, &[p0[0], c3], acc_f.clone(), sp)?;
    b.set_region_results(br0, &[r0])?;

    let (br1, p1) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(i_f.clone())])?;
    let (_, c7) = b.emit_const(br1, ConstVal::Int(Int::from(7)), b_i64(7, 7), sp)?;
    let (_, r1) = b.emit_prim(br1, PrimOp::Add, &[p1[0], c7], acc_f.clone(), sp)?;
    b.set_region_results(br1, &[r1])?;

    let q1 = WorkQuantum::constant(1, 1, 0);
    let pf_outs_f = [acc_f.clone(), acc_f.clone()];
    let (_, pf_outs) = b.emit_par_fork(
        body,
        mk_fork(
            (JoinMode::All, ForkMode::Always),
            0,
            None,
            &[iv],
            &[br0, br1],
            &pf_outs_f,
            q1,
        ),
        sp,
    )?;

    let (dc0, dp0) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(acc_f.clone())])?;
    let (_, c1d) = b.emit_const(dc0, ConstVal::Int(Int::from(1)), b_i64(1, 1), sp)?;
    let (_, dr0) = b.emit_prim(dc0, PrimOp::Add, &[dp0[0], c1d], acc_f.clone(), sp)?;
    b.set_region_results(dc0, &[dr0])?;

    let d1_ps = [ParamSpec::new(acc_f.clone()), ParamSpec::new(acc_f.clone())];
    let (dc1, dp1) = b.create_region(RegionKind::DagChunk, &d1_ps)?;
    let (_, dr1) = b.emit_prim(dc1, PrimOp::Add, &[dp1[0], dp1[1]], acc_f.clone(), sp)?;
    b.set_region_results(dc1, &[dr1])?;

    let ch1_ins = vec![
        DagInputSource::ChunkOutput {
            chunk: 0,
            result_idx: 0,
        },
        DagInputSource::OuterInput(1),
    ];
    let dag_spec = DagScheduleEmitSpec {
        fork_mode: ForkMode::Always,
        guard: None,
        outer_inputs: &[pf_outs[0], pf_outs[1]],
        chunks: vec![
            mk_chunk(dc0, q1, vec![DagInputSource::OuterInput(0)]),
            mk_chunk(dc1, q1, ch1_ins),
        ],
        edges: vec![DagChunkEdge {
            from_chunk: 0,
            to_chunk: 1,
        }],
        output_sources: vec![(1, 0)],
        out_facts: std::slice::from_ref(&acc_f),
    };
    let (_, dag_outs) = b.emit_dag_schedule(body, dag_spec, sp)?;
    let (_, step) = b.emit_prim(body, PrimOp::Add, &[acc, dag_outs[0]], acc_f.clone(), sp)?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), b_i64(1, 1), sp)?;
    let (_, iv_next) = b.emit_prim(body, PrimOp::Add, &[iv, c1], i_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(
        body,
        PrimOp::Lt,
        &[iv_next, lim],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(body, &[cont, iv_next, step, lim])?;
    let (_, touts) = b.emit_theta(reg, body, &[z0, a0, ps[0]], &[i_f, acc_f, n_f], sp)?;
    b.set_region_results(reg, &[touts[1]])?;
    Ok((b.finish(), atoms, fid))
}

#[test]
fn four_way_differential_parity_parfork_parfold_join_and_aot_elf() -> TestRes {
    let src = "main() -> int = { a = [1,2,3,4,5,6,7,8]; b = [10,20,30,40]; s = a >< (+); p = b >< (+); both = (s == 36) &&& (p == 100); either = (s == 0) ||| both; bonus = if either then 1000 else 0; s + p + bonus };";
    let mut sources = SourceMap::new();
    let fid = sources.add_file("pfj_4way.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym = interner.intern("main");

    assert_eq!(
        elab.kernel.eval_call(main_sym, &[], &mut interner)?,
        Value::Int(Int::from(1136))
    );
    for (opt, proof) in [(OptLevel::Fast, false), (OptLevel::Speed, true)] {
        let cfg = JitConfig {
            opt_level: opt,
            enable_proof_opts: proof,
            atoms,
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        let mut rt = RtContext::new(256 * 1024);
        let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
        assert_eq!(out.as_raw_word().as_int(), Some(1136));
        assert_eq!(rt.heap.live_objects(), 0);
    }

    let tmp_dir = std::env::temp_dir().join(format!("zed-pfj-4way-{}", std::process::id()));
    fs::create_dir_all(&tmp_dir)?;
    let exe_path = tmp_dir.join("pfj_4way");
    let cfg = aot_cfg(atoms, "pfj_4way", false, true);
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &cfg,
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(linked.size_bytes < 1_000_000);
    let syms = list_elf_symbols(&fs::read(&linked.path)?)?;
    assert!(
        ["zed_kernel", "zed_check", "zed_opt", "cranelift"]
            .iter()
            .all(|b| !syms.iter().any(|s| s.contains(b)))
    );
    let run = Command::new(&linked.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:1136");
    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn par_fork_parallel_guarded_spec_dag_and_determinism() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let (i_f, b_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let big_q = WorkQuantum::constant(80, 100, 0);

    let mut b = ModuleBuilder::new();
    let fn_ps = [ParamSpec::new(b_f.clone()), ParamSpec::new(i_f.clone())];
    let (fid, reg, ps) = b.begin_function(interner.intern("par_matrix"), &fn_ps, true, sp)?;
    b.set_entry(fid);
    let (guard_v, x_v) = (ps[0], ps[1]);

    let (a0, ap0) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(i_f.clone())])?;
    let (_, ar0) = b.emit_prim(a0, PrimOp::Add, &[ap0[0], x_v], i_f.clone(), sp)?;
    b.set_region_results(a0, &[ar0])?;
    let (a1, ap1) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(i_f.clone())])?;
    let (_, c2) = b.emit_const(a1, ConstVal::Int(Int::from(2)), i_f.clone(), sp)?;
    let (_, ar1) = b.emit_prim(a1, PrimOp::Mul, &[ap1[0], c2], i_f.clone(), sp)?;
    b.set_region_results(a1, &[ar1])?;
    let pair_i = [i_f.clone(), i_f.clone()];
    let (_, all_outs) = b.emit_par_fork(
        reg,
        mk_fork(
            (JoinMode::All, ForkMode::Always),
            0,
            None,
            &[x_v],
            &[a0, a1],
            &pair_i,
            big_q,
        ),
        sp,
    )?;

    for jm in [JoinMode::CancelOnFalse, JoinMode::CancelOnTrue] {
        let c0 = mk_const_br(&mut b, ConstVal::Bool(true), b_f.clone())?;
        let c1 = mk_const_br(&mut b, ConstVal::Bool(false), b_f.clone())?;
        let _ = b.emit_par_fork(
            reg,
            mk_fork(
                (jm, ForkMode::Always),
                0,
                None,
                &[],
                &[c0, c1],
                std::slice::from_ref(&b_f),
                big_q,
            ),
            sp,
        )?;
    }

    let sc = mk_const_br(&mut b, ConstVal::Bool(true), b_f.clone())?;
    let sa0 = mk_const_br(&mut b, ConstVal::Int(Int::from(11)), i_f.clone())?;
    let sa1 = mk_const_br(&mut b, ConstVal::Int(Int::from(22)), i_f.clone())?;
    let (_, spec_out) = b.emit_par_fork(
        reg,
        mk_fork(
            (JoinMode::SpeculativeSelect, ForkMode::Guarded),
            0b11,
            Some(guard_v),
            &[],
            &[sc, sa0, sa1],
            std::slice::from_ref(&i_f),
            big_q,
        ),
        sp,
    )?;

    let (d0, dp0) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(i_f.clone())])?;
    let (_, dr0) = b.emit_prim(d0, PrimOp::Add, &[dp0[0], x_v], i_f.clone(), sp)?;
    b.set_region_results(d0, &[dr0])?;
    let d1_ps = [ParamSpec::new(i_f.clone()), ParamSpec::new(i_f.clone())];
    let (d1, dp1) = b.create_region(RegionKind::DagChunk, &d1_ps)?;
    let (_, dr1) = b.emit_prim(d1, PrimOp::Add, &[dp1[0], dp1[1]], i_f.clone(), sp)?;
    b.set_region_results(d1, &[dr1])?;
    let d1_ins = vec![
        DagInputSource::ChunkOutput {
            chunk: 0,
            result_idx: 0,
        },
        DagInputSource::OuterInput(1),
    ];
    let dag_spec = DagScheduleEmitSpec {
        fork_mode: ForkMode::Guarded,
        guard: Some(guard_v),
        outer_inputs: &[all_outs[0], all_outs[1]],
        chunks: vec![
            mk_chunk(d0, big_q, vec![DagInputSource::OuterInput(0)]),
            mk_chunk(d1, big_q, d1_ins),
        ],
        edges: vec![DagChunkEdge {
            from_chunk: 0,
            to_chunk: 1,
        }],
        output_sources: vec![(1, 0)],
        out_facts: std::slice::from_ref(&i_f),
    };
    let (_, dag_out) = b.emit_dag_schedule(reg, dag_spec, sp)?;
    let (_, sum) = b.emit_prim(reg, PrimOp::Add, &[dag_out[0], spec_out[0]], i_f, sp)?;
    b.set_region_results(reg, &[sum])?;
    let zir = b.finish();

    let host = TargetSpec::default();
    assert_eq!(count_admitted_par_forks(&zir, &host), (5, 5));
    assert_eq!(count_admitted_par_forks(&zir, &host.single_core()), (5, 0));

    let jit = compile_jit(&zir, atoms)?;
    for guard_flag in [false, true] {
        let mut results = Vec::new();
        for workers in [1u32, 4u32] {
            let mut rt = RtContext::new(256 * 1024);
            rt.set_par_fold_workers(Some(workers));
            let args = [&OwnedWord::bool(guard_flag), &OwnedWord::int(10)];
            let w = jit.call_func_owned(fid, &mut rt, &args)?;
            results.push(w.as_raw_word().as_int());
            assert_eq!(rt.heap.live_objects(), 0);
        }
        assert_eq!(results, vec![Some(61), Some(61)]);
    }

    Ok(())
}

#[test]
fn pmu_inline_parfork_dag_sub_tau_fork_scaling_and_negative_controls() -> TestRes {
    let (zir, atoms, fid) = build_inline_parfork_dag_loop()?;
    assert_eq!(
        count_admitted_par_forks(&zir, &TargetSpec::default()),
        (2, 0)
    );
    let jit = compile_jit(&zir, atoms)?;
    let mut rt = RtContext::new(256 * 1024);
    for n in [4_000i64, 32_000i64] {
        let w = jit.call_func_owned(fid, &mut rt, &[&OwnedWord::int(n)])?;
        assert_eq!(w.as_raw_word().as_int(), Some(2 * n * (n - 1) + 8 * n));
        assert_eq!(rt.heap.live_objects(), 0);
    }

    let rep = check_scaling(
        "pfj_inline_sub_tau_fork_4k_to_32k",
        4_000,
        5,
        |n| n,
        |&n| {
            let w = jit
                .call_func_owned(fid, &mut rt, &[&OwnedWord::int(n as i64)])
                .expect("jit");
            black_box(w.as_raw_word().as_int())
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert_eq!(rt.heap.live_objects(), 0);

    let rep_alloc = check_scaling_allocating(
        "pfj_alloc_linear_4k_to_32k",
        4_000,
        5,
        |n| n,
        |&n| {
            let v: Vec<i64> = (0..n as i64).map(|i| i.wrapping_mul(3)).collect();
            black_box(v.iter().copied().sum::<i64>())
        },
    )?;
    log_report(&rep_alloc);
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;

    let err_q = check_scaling(
        "pfj_neg_quad",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(i ^ j);
                }
            }
            black_box(s)
        },
    )
    .expect_err("quadratic must fail");
    assert!(matches!(err_q, BenchError::WorkLimitExceeded { .. }));

    let alloc_rep = check_scaling(
        "pfj_neg_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let err_a = alloc_rep
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect_err("alloc must fail");
    assert!(matches!(err_a, BenchError::UnexpectedAllocation { .. }));
    Ok(())
}
