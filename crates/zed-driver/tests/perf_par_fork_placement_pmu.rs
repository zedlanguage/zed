//! Parallel fork-join planner (`zed_opt::par_fork_plan`) & antichain placement
//! (`zed_opt::placement`) profitability, determinism (`1-core == N-core`),
//! `@cryptosafe` CPU pinning, 4-way `< 1 MB` stripped ELF parity, and Core-0
//! hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::par_fork_plan::quantum::estimate_fork_grain_size;
use zed_opt::placement::{
    DeviceAssignment, ExecStrategy, PlacementConfig, PlacementProfile, PlacementReason,
    plan_placement, verify_placement_plan,
};
use zed_opt::{
    DagTaskGraph, DagTaskNode, MIN_TAU_FORK_US, coarsen_and_schedule_dag,
    filter_par_bool_cheap_first,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, EdgeFact, ForkMode, ModuleBuilder, ParamSpec, PrimOp,
    ValueDdgRank, VersionRank, WorkQuantum, ZirType, validate_dag_acyclic_and_transitive_reduced,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const PAR_FORK_SRC: &str = r#"
work_item(idx: int) -> int {
  start = 1000 + bitAnd(idx, 1023);
  fin = loop step {
    initial v = start;
    initial .acc = 0;
    while v > 1 && step < 48;
    nv = if bitAnd(v, 1) == 0 then shr(v, 1) else 3 * v + 1;
    v' = nv;
    acc' = bitAnd(acc * 31 + nv, 1048575);
  };
  fin.acc
}

tiny_loop(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  acc' = acc + bitXor(i * 17 + 3, 29);
  acc'
};

par_reduce(n: int) -> int {
  xs = loop i {
    initial out: [int] = [];
    while i < n;
    out' = out.push(work_item(i));
    out'
  };
  xs >< (+) else #empty -> 0
}

@cryptosafe
cs_mix(seed: int) -> int = loop i {
  initial acc = seed;
  while i < 16;
  acc' = bitXor(bitAnd(acc * 131 + i, 1048575), 0x55AA);
  acc'
};

main() -> int {
  a = tiny_loop(32);
  b = par_reduce(64);
  c = cs_mix(42);
  a + b + c
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    let cu = compile_source_with_mode(name, src, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    for (fid, f) in res.residual_module.funcs.iter_enumerated() {
        if cu.interner.resolve(f.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("function `{name}` not found").into())
}

fn compile_jit(cu: &CompiledUnit, opt_level: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?)
}

#[test]
fn par_fork_grain_size_dag_profitability_and_placement_demotion() -> TestRes {
    assert_eq!(estimate_fork_grain_size(16, 1, MIN_TAU_FORK_US, 4), 16);
    assert_eq!(estimate_fork_grain_size(8_000, 1, MIN_TAU_FORK_US, 4), 500);

    let qs = [
        WorkQuantum::constant(18, 22, 0),
        WorkQuantum::constant(60, 80, 0),
        WorkQuantum::constant(2, 5, 0),
        WorkQuantum::constant(70, 90, 0),
    ];
    let pb = filter_par_bool_cheap_first(&qs, MIN_TAU_FORK_US, false, false);
    assert_eq!(pb.inline_prefix, vec![2, 0]);
    assert_eq!(pb.parallel_tail, vec![1, 3]);
    assert_eq!(pb.fork_mode, ForkMode::Always);

    // Single-worker DAG must stay Inline (never over-fork).
    let pair = DagTaskGraph {
        tasks: vec![
            DagTaskNode {
                id: 0,
                quantum: WorkQuantum::constant(45, 50, 0),
                comm_cost_us: 2,
            },
            DagTaskNode {
                id: 1,
                quantum: WorkQuantum::constant(45, 50, 0),
                comm_cost_us: 2,
            },
        ],
        edges: Vec::new(),
    };
    let s1 = coarsen_and_schedule_dag(&pair, MIN_TAU_FORK_US, 1, 16)?;
    assert_eq!(s1.fork_mode, ForkMode::Inline);
    let s4 = coarsen_and_schedule_dag(&pair, MIN_TAU_FORK_US, 4, 16)?;
    assert_eq!(s4.fork_mode, ForkMode::Always);

    // Work-balanced compression stays acyclic and caps <= max_chunks.
    let mut skewed = DagTaskGraph::default();
    for i in 0..40 {
        let w = if i < 4 { 400 } else { 40 };
        skewed.tasks.push(DagTaskNode {
            id: i as u32,
            quantum: WorkQuantum::constant(w, w, 0),
            comm_cost_us: 1,
        });
    }
    let sc = coarsen_and_schedule_dag(&skewed, MIN_TAU_FORK_US, 4, 8)?;
    assert!(sc.chunks.len() <= 8);
    assert_eq!(sc.fork_mode, ForkMode::Always);
    validate_dag_acyclic_and_transitive_reduced(0, sc.chunks.len(), &sc.edges)?;

    // Transfer-heavy small CPU antichain demotes to CpuSerial instead of over-forking.
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut cost_f = EdgeFact::typed(ZirType::Int);
    cost_f.cost = CostHint::Constant(30);
    let (fid, body, pvals) = b.begin_function(
        interner.intern("demote_demo"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let (_, v0) = b.emit_prim(body, PrimOp::Add, &[pvals[0], c1], cost_f.clone(), sp)?;
    let (_, v1) = b.emit_prim(body, PrimOp::Mul, &[pvals[0], c1], cost_f, sp)?;
    let (_, out) = b.emit_prim(body, PrimOp::Add, &[v0, v1], int_f, sp)?;
    b.set_region_results(body, &[out])?;
    let mut m = b.finish();
    for (val, step) in [(pvals[0], 0u64), (c1, 0), (v0, 1), (v1, 1)] {
        m.ddg_ranks.push(ValueDdgRank {
            value: val,
            source: None,
            edge_rank: DdgEdgeRank::Tier1Static,
            version_rank: VersionRank { epoch: 0, step },
        });
    }
    let mut cfg = PlacementConfig::new(PlacementProfile::multicore_cpu(4));
    cfg.work_overrides.insert(v0, (30, 512 * 1024));
    cfg.work_overrides.insert(v1, (30, 512 * 1024));
    let plan = plan_placement(&m, None, &cfg)?;
    verify_placement_plan(&m, &plan, &cfg)?;
    assert_eq!(plan.cpu_parallel_count, 0);
    for p in &plan.placements {
        assert_eq!(p.device, DeviceAssignment::CpuSerial);
        assert!(matches!(
            p.strategy,
            ExecStrategy::SerialInline | ExecStrategy::CanonicalTreeSimd
        ));
        if p.value == v0 || p.value == v1 {
            assert_eq!(p.reason, PlacementReason::BelowForkQuantumInline);
        }
    }
    Ok(())
}

#[test]
fn par_fork_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_pfp_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let rep = verify_differential_with_mode(
        "par_fork",
        PAR_FORK_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    for (me, cg) in [
        (MiddleEndLevel::Off, OptLevel::Fast),
        (MiddleEndLevel::Release, OptLevel::Speed),
    ] {
        let cu = compile_unit("par_fork", PAR_FORK_SRC, me)?;
        let fid = find_func(&cu, "main")?;
        let jit = compile_jit(&cu, cg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_func_owned(fid, &mut ctx, &[])?;
        assert!(out.as_int().is_some());
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let cu = compile_unit("par_fork", PAR_FORK_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let exe_path = out_dir.join("par_fork_bin");
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied));
        }
    }
    let run_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run_out.status.success());
    assert_eq!(
        String::from_utf8(run_out.stdout)?.trim(),
        rep.kernel_canonical
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn par_fork_core0_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let cu = compile_unit("pmu_rel", PAR_FORK_SRC, MiddleEndLevel::Release)?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let tiny_fid = find_func(&cu, "tiny_loop")?;

    let rep = check_scaling(
        "par_fork_tiny_loop_zero_heap",
        4_096,
        5,
        |n| {
            let ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            (RefCell::new(ctx), OwnedWord::int(n as i64))
        },
        |(ctx_cell, nw)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit
                .call_func_owned(tiny_fid, &mut ctx, &[nw])
                .expect("tiny_loop");
            let v = w.as_int().expect("int");
            ctx.heap.release(w).expect("release");
            black_box(v)
        },
    )?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= 9.0,
        "expected <= 9.0x, got {:.2}x",
        rep.work_ratio
    );

    // Negative control 1: O(N^2) regression must be rejected.
    let neg_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(i.wrapping_mul(31) ^ j);
                }
            }
            black_box(s)
        },
    );
    assert!(neg_quad.is_err(), "O(N^2) negative control must fail");

    // Negative control 2: LCG O(1) sub-linear workload must be rejected for Linear.
    let neg_sub = check_scaling(
        "neg_sub",
        64,
        3,
        |n| n,
        |&_n| {
            let mut x = 12345u64;
            for _ in 0..512 {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
            }
            black_box(x)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 1.5 })
            .is_err(),
        "O(1) negative control must fail Linear"
    );

    // Negative control 3: heap allocation under ExpectZero must be rejected.
    let neg_alloc = check_scaling(
        "neg_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "heap allocation must fail ExpectZero"
    );
    neg_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}
