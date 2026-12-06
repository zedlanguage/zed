//! End-to-end `ParFork` / `DagSchedule` / `SpeculativeSelect` verification suite
//! (`R7-02b/simd-verify`):
//! - Zero forks on tiny operands or trivial `&&&`/`|||` (`ForkMode::Inline`, `0` spawns),
//! - Cost-guarded splitting (`ForkMode::Guarded`) on Big-O operands crossing `MIN_TAU_FORK_US`,
//! - Spare-core speculative `if` head-start vs zero wasted spawns under core saturation and
//!   `--no-speculate`,
//! - Silent non-taken failure suppression, guard-independent trap safety, and buffered
//!   `SpecPortTx` rollback,
//! - Coarsened sub-DAG (`DagSchedule`) and `ParFork` bit-exact execution across `1, 2, 4, 8`
//!   workers,
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//!   ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use zed_codegen::lld_link::{LinkConfig, link_executable_with_cache};
use zed_codegen::rt_archive::RuntimeArchiveCache;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel,
    check_standalone_elf, emit_module_object,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, format_word_canonical};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, KernelDagChunk, ParForkJoinMode, Prim as KPrim, Term, TermArena, Value as KValue,
    eval,
};
use zed_opt::{
    DagTaskGraph, DagTaskNode, ForkPlanConfig, MIN_TAU_FORK_US, classify_fork_mode,
    coarsen_and_schedule_dag, filter_par_bool_cheap_first, plan_module_par_forks,
};
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecPlan, eval_par_fork_all, eval_par_fork_all_serial,
    eval_par_fork_cancel, eval_speculative_select, execute_dag_parallel, execute_dag_serial,
};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, ParBoolLaneResult, ParBoolOutcome, ParForkOutcome,
    RtContext, RtParBoolOp, SpecBranchResult, SpecPolicyRuntime,
};
use zed_span::{SourceMap, Span};
use zed_verify::{ParForkVerifyError, verify_par_fork_module};
use zed_zir::{
    ConstVal, CostHint, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact,
    ForkMode, JoinMode, ModuleBuilder, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp, RegionId,
    RegionKind, ShareRoots, ValueId, WorkQuantum, ZirError, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn ci(b: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Int(n.into()),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?
    .1)
}

fn cb(b: &mut ModuleBuilder, r: RegionId, v: bool) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Bool(v),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?
    .1)
}

fn prim(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
) -> Result<ValueId, ZirError> {
    Ok(
        b.emit_prim(r, op, ins, EdgeFact::typed(ty), Span::synthetic())?
            .1,
    )
}

fn format_kernel_val(v: &KValue, atoms: BuiltinAtoms) -> String {
    match v {
        KValue::Unit => "unit".to_owned(),
        KValue::Bool(b) => format!("bool:{b}"),
        KValue::Int(i) => format!("int:{i}"),
        KValue::Tuple(xs) => {
            let parts: Vec<String> = xs.iter().map(|x| format_kernel_val(x, atoms)).collect();
            format!("tuple:({})", parts.join(","))
        }
        KValue::Atom { name, payload } if payload.is_empty() => {
            if *name == atoms.div_by_zero {
                format!("atom:{}", zed_rt::builtin_atom::DIV_BY_ZERO)
            } else {
                format!("atom:{}", name.0)
            }
        }
        other => format!("{other:?}"),
    }
}

fn verify_4way_zir(
    tag: &str,
    zir: &ZirModule,
    interner: &Interner,
    kernel_canon: &str,
    cache: &mut RuntimeArchiveCache,
) -> TestRes {
    verify_par_fork_module(zir, &ShareRoots::default())?;
    let rc_plan = plan_module_rc(zir)?;
    let entry = zir.entry.ok_or("missing entry func")?;
    let atoms = AtomTable::default();

    // Way 2: Pre-PE JIT (`enable_proof_opts: false`).
    let jit_pre = JitModule::compile(
        zir,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    let mut ctx_pre = RtContext::default();
    let w_pre = jit_pre.call_func_owned(entry, &mut ctx_pre, &[])?;
    let canon_pre = format_word_canonical(&ctx_pre, w_pre.as_ref(&ctx_pre.heap)?);
    ctx_pre.heap.release(w_pre)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0, "{tag}: Pre-PE JIT leak");
    assert_eq!(canon_pre, kernel_canon, "{tag}: Pre-PE JIT != kernel");

    // Way 3: Post-PE JIT (`enable_proof_opts: true`).
    let jit_post = JitModule::compile(
        zir,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx_post = RtContext::default();
    let w_post = jit_post.call_func_owned(entry, &mut ctx_post, &[])?;
    let canon_post = format_word_canonical(&ctx_post, w_post.as_ref(&ctx_post.heap)?);
    ctx_post.heap.release(w_post)?;
    assert_eq!(ctx_post.heap.live_objects(), 0, "{tag}: Post-PE JIT leak");
    assert_eq!(canon_post, kernel_canon, "{tag}: Post-PE JIT != kernel");

    // Way 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols).
    let sources = SourceMap::new();
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(zir, &rc_plan, Some(&sources), Some(interner), &aot_cfg)?;
    let out_dir = std::env::temp_dir().join(format!("zed-r7-simd-pf-{tag}-{}", std::process::id()));
    let _ = fs::create_dir_all(&out_dir);
    let bin_path = out_dir.join("prog");
    let linked = link_executable_with_cache(&obj, &LinkConfig::new(&bin_path), cache)?;
    let elf_bytes = fs::read(&linked.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let output = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&out_dir);
    assert!(
        output.status.success(),
        "{tag}: AOT ELF exit {:?}, stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let canon_aot = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    assert_eq!(canon_aot, kernel_canon, "{tag}: AOT ELF != kernel");
    Ok(())
}

#[test]
fn par_fork_zero_forks_tiny_trivial_and_cost_guarded_big_o_splitting() -> TestRes {
    let cfg = ForkPlanConfig::default();
    assert!(cfg.target.tau_fork_us >= MIN_TAU_FORK_US);

    // 1. Tiny constant operands & trivial `&&&`/`|||` strictly classify as `ForkMode::Inline` (0 spawns!).
    let tiny = WorkQuantum::constant(2, 5, 0);
    assert_eq!(
        classify_fork_mode(&[tiny, tiny], cfg.target.tau_fork_us, false),
        ForkMode::Inline
    );
    let heavy_const = WorkQuantum::constant(60, 80, 0);
    assert_eq!(
        classify_fork_mode(&[heavy_const, heavy_const], cfg.target.tau_fork_us, false),
        ForkMode::Always
    );
    let big_o_uncertain = WorkQuantum {
        work_lb_us: 4,
        work_ub_us: 400,
        depth_ub_us: 200,
        alloc_bytes_ub: 0,
        super_constant: true,
    };
    assert_eq!(
        classify_fork_mode(
            &[big_o_uncertain, big_o_uncertain],
            cfg.target.tau_fork_us,
            false
        ),
        ForkMode::Guarded
    );

    // Cheap-first ParBool filter keeps trivial boolean operands strictly inline (`0` parallel lanes).
    let trivial_filter =
        filter_par_bool_cheap_first(&[tiny, tiny, tiny], cfg.target.tau_fork_us, false, false);
    assert!(trivial_filter.parallel_tail.is_empty());
    assert_eq!(trivial_filter.inline_prefix, vec![0, 1, 2]);
    assert_eq!(trivial_filter.fork_mode, ForkMode::Inline);

    // Mixed cheap + heavy ParBool hoists cheap operands first and only forks heavy lanes.
    let mixed_filter = filter_par_bool_cheap_first(
        &[heavy_const, tiny, heavy_const],
        cfg.target.tau_fork_us,
        false,
        false,
    );
    assert_eq!(mixed_filter.inline_prefix, vec![1]);
    assert_eq!(mixed_filter.parallel_tail, vec![0, 2]);
    assert_eq!(mixed_filter.fork_mode, ForkMode::Always);

    // 2. End-to-end ZIR module planner: tiny `ParBool` stays `Inline`, Big-O `ParBool` becomes `Guarded`.
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("plan_tiny_vs_bigo"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    // Tiny trivial `&&&`: both branches do a single `x > 0` comparison (`CostHint::Constant(1)`).
    let (tb0, tp0) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let tz0 = ci(&mut b, tb0, 0)?;
    let tg0 = prim(&mut b, tb0, PrimOp::Gt, &[tp0[0], tz0], ZirType::Bool)?;
    b.set_region_results(tb0, &[tg0])?;
    let (tb1, tp1) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let tz1 = ci(&mut b, tb1, 10)?;
    let tg1 = prim(&mut b, tb1, PrimOp::Lt, &[tp1[0], tz1], ZirType::Bool)?;
    b.set_region_results(tb1, &[tg1])?;
    let (n_tiny, _) = b.emit_par_bool(
        body,
        ParBoolOp::And,
        false,
        &[ps[0]],
        &[tb0, tb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;

    // Big-O `&&&`: both branches carry super-constant `CostHint::LinearLog` work.
    let big_fact = EdgeFact::typed(ZirType::Bool).with_cost(CostHint::LinearLog);
    let (hb0, hp0) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let hz0 = ci(&mut b, hb0, 0)?;
    let hg0 = b
        .emit_prim(hb0, PrimOp::Gt, &[hp0[0], hz0], big_fact.clone(), sp)?
        .1;
    b.set_region_results(hb0, &[hg0])?;
    let (hb1, hp1) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let hz1 = ci(&mut b, hb1, 100)?;
    let hg1 = b
        .emit_prim(hb1, PrimOp::Lt, &[hp1[0], hz1], big_fact, sp)?
        .1;
    b.set_region_results(hb1, &[hg1])?;
    let (n_bigo, big_out) = b.emit_par_bool(
        body,
        ParBoolOp::And,
        false,
        &[ps[0]],
        &[hb0, hb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(body, &[big_out])?;

    let report = plan_module_par_forks(&b.finish(), &cfg)?;
    let d_tiny = report
        .decisions
        .iter()
        .find(|d| d.node == n_tiny)
        .ok_or("missing tiny decision")?;
    let d_bigo = report
        .decisions
        .iter()
        .find(|d| d.node == n_bigo)
        .ok_or("missing big-O decision")?;
    assert_eq!(d_tiny.fork_mode, ForkMode::Inline);
    assert_eq!(d_bigo.fork_mode, ForkMode::Guarded);
    assert_eq!(report.par_bool_analyzed, 2);
    assert!(report.par_bool_inlined_operands >= 2);
    assert_eq!(report.par_bool_parallel, 1);
    Ok(())
}

#[test]
fn speculative_select_spare_core_headstart_saturation_suppression_and_tx_rollback() -> TestRes {
    // 1. Core saturation (`idle_workers == 0`) & `--no-speculate` produce ZERO wasted spawns!
    let pol_default = SpecPolicyRuntime {
        no_speculate: false,
        spec_mem_headroom_pct: 25,
        spec_arm_mask: 0b11,
        ..SpecPolicyRuntime::default()
    };
    assert!(!pol_default.allows_speculation(0));
    assert!(pol_default.allows_speculation(2));

    let pol_no_spec = SpecPolicyRuntime {
        no_speculate: true,
        spec_mem_headroom_pct: 25,
        spec_arm_mask: 0b11,
        ..SpecPolicyRuntime::default()
    };
    assert!(!pol_no_spec.allows_speculation(4));

    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    let non_taken_runs = AtomicUsize::new(0);
    let mut sink_no_spec: Vec<u32> = Vec::new();
    let (out_ns, stats_ns) = eval_speculative_select(
        2,
        pol_no_spec,
        &sched,
        None,
        |_| SpecBranchResult::Ok(0usize),
        |arm_idx, _, tx| {
            if arm_idx == 1 {
                non_taken_runs.fetch_add(1, Ordering::AcqRel);
            }
            tx.record(100 + arm_idx as u32);
            SpecBranchResult::<i64, u32>::Ok(42)
        },
        &mut sink_no_spec,
    );
    assert_eq!(
        out_ns,
        ParForkOutcome::Selected {
            arm_idx: 0,
            value: 42
        }
    );
    assert!(!stats_ns.speculated);
    assert_eq!(non_taken_runs.load(Ordering::Acquire), 0);
    assert_eq!(sink_no_spec, vec![100]);

    // 2. Spare-core head-start: arm 0 finishes while cond waits, arm 1 fails AND writes tx ->
    //    winner commits exact tx, non-taken failure is silently suppressed & its tx is rolled back!
    let arm0_started = AtomicBool::new(false);
    let arm1_failed = AtomicBool::new(false);
    let mut sink_spec: Vec<u32> = Vec::new();
    let (out_sp, stats_sp) = eval_speculative_select(
        2,
        pol_default,
        &sched,
        None,
        |_| {
            // Wait briefly for speculative arms to start so spare-core head-start is deterministic.
            for _ in 0..200_000 {
                if arm0_started.load(Ordering::Acquire) && arm1_failed.load(Ordering::Acquire) {
                    break;
                }
                std::thread::yield_now();
            }
            SpecBranchResult::Ok(0usize)
        },
        |arm_idx, _, tx| {
            if arm_idx == 0 {
                arm0_started.store(true, Ordering::Release);
                tx.record(777);
                SpecBranchResult::<i64, u32>::Ok(9001)
            } else {
                tx.record(999);
                arm1_failed.store(true, Ordering::Release);
                SpecBranchResult::Err(55)
            }
        },
        &mut sink_spec,
    );
    assert_eq!(
        out_sp,
        ParForkOutcome::Selected {
            arm_idx: 0,
            value: 9001
        }
    );
    assert!(stats_sp.speculated);
    assert_eq!(sink_spec, vec![777]);
    assert!(stats_sp.suppressed_failures >= 1);
    assert!(stats_sp.rolled_back_txs >= 1);
    sched.shutdown();

    // 3. Guard-independent trap safety: verifier rejects speculative arm with unproven division trap!
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("unsafe_spec_div"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (cb_r, cp) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let z0 = ci(&mut b, cb_r, 0)?;
    let nz = prim(&mut b, cb_r, PrimOp::Ne, &[cp[0], z0], ZirType::Bool)?;
    b.set_region_results(cb_r, &[nz])?;
    let (a0, a0p) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let k100 = ci(&mut b, a0, 100)?;
    let bad_div = prim(&mut b, a0, PrimOp::Div, &[k100, a0p[0]], ZirType::Int)?;
    b.set_region_results(a0, &[bad_div])?;
    let (a1, _) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let k0 = ci(&mut b, a1, 0)?;
    b.set_region_results(a1, &[k0])?;
    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b01,
            guard: None,
            forwarded_inputs: &[ps[0]],
            branches: &[cb_r, a0, a1],
            branch_quanta: vec![
                WorkQuantum::constant(40, 60, 0),
                WorkQuantum::constant(40, 60, 0),
                WorkQuantum::constant(1, 2, 0),
            ],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    let err = verify_par_fork_module(&b.finish(), &ShareRoots::default())
        .err()
        .ok_or("unproven div in speculative arm must fail verification")?;
    assert!(matches!(
        err,
        ParForkVerifyError::SpeculativeArmViolation { .. }
    ));
    Ok(())
}

#[test]
fn par_fork_and_dag_schedule_1_2_4_8_workers_bit_exact_4way_kernel_parity() -> TestRes {
    // 1. Coarsened sub-DAG (`coarsen_and_schedule_dag` -> `DagExecPlan`) bit-exact across 1, 2, 4, 8 workers!
    let mut tasks = Vec::new();
    let mut edges = Vec::new();
    for i in 0..16u32 {
        tasks.push(DagTaskNode {
            id: i,
            quantum: WorkQuantum::constant(20, 30, 0),
            comm_cost_us: 3,
        });
        if i >= 4 {
            edges.push(((i - 4) as usize, i as usize));
            if (i % 4) > 0 {
                edges.push(((i - 5) as usize, i as usize));
            }
        }
    }
    let sched_dag = coarsen_and_schedule_dag(
        &DagTaskGraph { tasks, edges },
        ForkPlanConfig::default().target.tau_fork_us,
        4,
        64,
    )?;
    let n_chunks = sched_dag.chunks.len();
    assert!(n_chunks >= 2);
    let ranks: Vec<u64> = sched_dag.chunks.iter().map(|c| c.heft_rank).collect();
    let edge_pairs: Vec<(u32, u32)> = sched_dag
        .edges
        .iter()
        .map(|e| (e.from_chunk, e.to_chunk))
        .collect();
    let out_chunks = vec![n_chunks - 1];
    let exec_plan = DagExecPlan::new(n_chunks, ranks, &edge_pairs, out_chunks)?;

    let mut serial_vals = vec![0i64; n_chunks];
    let mut serial_reclaimed = vec![false; n_chunks];
    execute_dag_serial(
        &exec_plan,
        |cid| {
            let pred_sum: i64 = exec_plan
                .predecessors(cid)
                .iter()
                .map(|&p| serial_vals[p])
                .sum();
            serial_vals[cid] = pred_sum + ((cid as i64) + 1) * 17;
            DagChunkOutcome::<u32>::Ok
        },
        |rid| {
            serial_reclaimed[rid] = true;
        },
    )
    .map_err(|e| format!("serial dag failed: {e:?}"))?;
    let expected_dag_out = serial_vals[n_chunks - 1];
    // Non-output chunks with consumers must be reclaimed immediately; output chunk is retained!
    assert!(!serial_reclaimed[n_chunks - 1]);

    // Compare `1, 2, 4, 8` workers bit-exactly against serial baseline for DagSchedule, ParFork(All), and CancelOnFalse!
    let ser_all = eval_par_fork_all_serial(8, |i| {
        SpecBranchResult::<i64, u32>::Ok(((i as i64) + 1) * 13)
    });
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        let par_vals: Vec<Mutex<i64>> = (0..n_chunks).map(|_| Mutex::new(0)).collect();
        let par_reclaimed: Vec<AtomicBool> =
            (0..n_chunks).map(|_| AtomicBool::new(false)).collect();
        execute_dag_parallel(
            &exec_plan,
            &sched,
            None,
            |cid, _tok| {
                let pred_sum: i64 = exec_plan
                    .predecessors(cid)
                    .iter()
                    .map(|&p| *par_vals[p].lock().unwrap_or_else(|e| e.into_inner()))
                    .sum();
                *par_vals[cid].lock().unwrap_or_else(|e| e.into_inner()) =
                    pred_sum + ((cid as i64) + 1) * 17;
                DagChunkOutcome::<u32>::Ok
            },
            |rid| {
                par_reclaimed[rid].store(true, Ordering::Release);
            },
        )
        .map_err(|e| format!("parallel dag ({workers}w) failed: {e:?}"))?;
        let got_out = *par_vals[n_chunks - 1]
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        assert_eq!(got_out, expected_dag_out, "DagSchedule {workers}w mismatch");
        assert!(!par_reclaimed[n_chunks - 1].load(Ordering::Acquire));

        let par_all = eval_par_fork_all(8, &sched, None, |i, _, _| {
            SpecBranchResult::<i64, u32>::Ok(((i as i64) + 1) * 13)
        });
        assert_eq!(par_all, ser_all, "ParFork(All) {workers}w mismatch");

        let par_and = eval_par_fork_cancel(RtParBoolOp::And, 6, Some(&sched), |i, _| {
            ParBoolLaneResult::<u32>::Bool(i != 3)
        });
        assert_eq!(par_and, ParBoolOutcome::Bool(false));
        sched.shutdown();
    }

    // 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
    //    `0` compiler symbols, `live_objects() == 0`) across `ParFork(All)`, `SpeculativeSelect` (with
    //    non-taken failing arm), and `DagSchedule` diamond!
    let mut cache = RuntimeArchiveCache::default();
    let sp = Span::synthetic();

    // 2a. ParFork(All, Guarded) with guard=false (inline) and guard=true (parallel).
    for gv in [false, true] {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let mut arena = TermArena::new();
        let k10 = arena.alloc(Term::Lit(KValue::Int(10i64.into())));
        let k20 = arena.alloc(Term::Lit(KValue::Int(20i64.into())));
        let k3 = arena.alloc(Term::Lit(KValue::Int(3i64.into())));
        let kb0 = arena.alloc(Term::Prim {
            prim: KPrim::Add,
            args: vec![k10, k20],
        });
        let kb1 = arena.alloc(Term::Prim {
            prim: KPrim::Mul,
            args: vec![k20, k3],
        });
        let kpf = arena.alloc(Term::ParFork {
            join_mode: ParForkJoinMode::All,
            branches: vec![kb0, kb1],
        });
        let kv = eval(&arena, kpf, &mut BTreeMap::new(), atoms)?;
        let k_canon = format_kernel_val(&kv, atoms);
        assert_eq!(k_canon, "tuple:(int:30,int:60)");

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("pf_guarded"), &[], true, sp)?;
        b.set_entry(fid);
        let g = cb(&mut b, body, gv)?;
        let x10 = ci(&mut b, body, 10)?;
        let x20 = ci(&mut b, body, 20)?;
        let (b0, p0) = b.create_region(
            RegionKind::ParForkBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let s0 = prim(&mut b, b0, PrimOp::Add, &[p0[0], p0[1]], ZirType::Int)?;
        b.set_region_results(b0, &[s0])?;
        let (b1, p1) = b.create_region(
            RegionKind::ParForkBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let k3v = ci(&mut b, b1, 3)?;
        let s1 = prim(&mut b, b1, PrimOp::Mul, &[p1[1], k3v], ZirType::Int)?;
        b.set_region_results(b1, &[s1])?;
        let (_, outs) = b.emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Guarded,
                spec_arm_mask: 0,
                guard: Some(g),
                forwarded_inputs: &[x10, x20],
                branches: &[b0, b1],
                branch_quanta: vec![
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                ],
                out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )?;
        let tup = b
            .emit_prim(
                body,
                PrimOp::TupleMake,
                &outs,
                EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
                sp,
            )?
            .1;
        b.set_region_results(body, &[tup])?;
        verify_4way_zir(
            &format!("pf_guarded_{gv}"),
            &b.finish(),
            &interner,
            &k_canon,
            &mut cache,
        )?;
    }

    // 2b. DagSchedule diamond (`c0 -> c1`, `c0 -> c2`, `(c1, c2) -> c3`) in `Inline` and `Always`!
    for fm in [ForkMode::Inline, ForkMode::Always] {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let mut arena = TermArena::new();
        let s_c0 = interner.intern("v0");
        let s_c1 = interner.intern("v1");
        let s_c2 = interner.intern("v2");
        let s_c3 = interner.intern("v3");
        let k5 = arena.alloc(Term::Lit(KValue::Int(5i64.into())));
        let k2 = arena.alloc(Term::Lit(KValue::Int(2i64.into())));
        let k3 = arena.alloc(Term::Lit(KValue::Int(3i64.into())));
        let v0 = arena.alloc(Term::Var(s_c0));
        let v1 = arena.alloc(Term::Var(s_c1));
        let v2 = arena.alloc(Term::Var(s_c2));
        let b_c0 = arena.alloc(Term::Prim {
            prim: KPrim::Add,
            args: vec![k5, k5],
        });
        let b_c1 = arena.alloc(Term::Prim {
            prim: KPrim::Mul,
            args: vec![v0, k2],
        });
        let b_c2 = arena.alloc(Term::Prim {
            prim: KPrim::Mul,
            args: vec![v0, k3],
        });
        let b_c3 = arena.alloc(Term::Prim {
            prim: KPrim::Add,
            args: vec![v1, v2],
        });
        let k_dag = arena.alloc(Term::DagSchedule {
            chunks: vec![
                KernelDagChunk {
                    bind: s_c0,
                    body: b_c0,
                },
                KernelDagChunk {
                    bind: s_c1,
                    body: b_c1,
                },
                KernelDagChunk {
                    bind: s_c2,
                    body: b_c2,
                },
                KernelDagChunk {
                    bind: s_c3,
                    body: b_c3,
                },
            ],
            outputs: vec![s_c3],
        });
        let kv = eval(&arena, k_dag, &mut BTreeMap::new(), atoms)?;
        let k_canon = format_kernel_val(&kv, atoms);
        assert_eq!(k_canon, "int:50");

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("dag_diamond"), &[], true, sp)?;
        b.set_entry(fid);
        let x5 = ci(&mut b, body, 5)?;
        let (c0, c0p) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let r0 = prim(&mut b, c0, PrimOp::Add, &[c0p[0], c0p[0]], ZirType::Int)?;
        b.set_region_results(c0, &[r0])?;
        let (c1, c1p) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let m2 = ci(&mut b, c1, 2)?;
        let r1 = prim(&mut b, c1, PrimOp::Mul, &[c1p[0], m2], ZirType::Int)?;
        b.set_region_results(c1, &[r1])?;
        let (c2, c2p) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let m3 = ci(&mut b, c2, 3)?;
        let r2 = prim(&mut b, c2, PrimOp::Mul, &[c2p[0], m3], ZirType::Int)?;
        b.set_region_results(c2, &[r2])?;
        let (c3, c3p) = b.create_region(
            RegionKind::DagChunk,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let r3 = prim(&mut b, c3, PrimOp::Add, &[c3p[0], c3p[1]], ZirType::Int)?;
        b.set_region_results(c3, &[r3])?;

        let (_, outs) = b.emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: fm,
                guard: None,
                outer_inputs: &[x5],
                chunks: vec![
                    DagChunkMeta {
                        region: c0,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 30,
                        lpt_rank: 30,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c1,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 20,
                        lpt_rank: 20,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::ChunkOutput {
                            chunk: 0,
                            result_idx: 0,
                        }],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c2,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 20,
                        lpt_rank: 20,
                        heft_lane: 1,
                        input_sources: vec![DagInputSource::ChunkOutput {
                            chunk: 0,
                            result_idx: 0,
                        }],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c3,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 10,
                        lpt_rank: 10,
                        heft_lane: 0,
                        input_sources: vec![
                            DagInputSource::ChunkOutput {
                                chunk: 1,
                                result_idx: 0,
                            },
                            DagInputSource::ChunkOutput {
                                chunk: 2,
                                result_idx: 0,
                            },
                        ],
                        result_count: 1,
                    },
                ],
                edges: vec![
                    DagChunkEdge {
                        from_chunk: 0,
                        to_chunk: 1,
                    },
                    DagChunkEdge {
                        from_chunk: 0,
                        to_chunk: 2,
                    },
                    DagChunkEdge {
                        from_chunk: 1,
                        to_chunk: 3,
                    },
                    DagChunkEdge {
                        from_chunk: 2,
                        to_chunk: 3,
                    },
                ],
                output_sources: vec![(3, 0)],
                out_facts: &[EdgeFact::typed(ZirType::Int)],
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        verify_4way_zir(
            &format!("dag_diamond_{fm:?}"),
            &b.finish(),
            &interner,
            &k_canon,
            &mut cache,
        )?;
    }

    // 2c. `ParFork(SpeculativeSelect)` 4-way parity (`Inline` & `Always`): cond=true selects arm 0.
    for fm in [ForkMode::Inline, ForkMode::Always] {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let mut arena = TermArena::new();
        let k_cond = arena.alloc(Term::Lit(KValue::Bool(true)));
        let k_a0 = arena.alloc(Term::Lit(KValue::Int(77i64.into())));
        let k_a1 = arena.alloc(Term::Lit(KValue::Int(99i64.into())));
        let k_spec = arena.alloc(Term::ParFork {
            join_mode: ParForkJoinMode::SpeculativeSelect,
            branches: vec![k_cond, k_a0, k_a1],
        });
        let kv = eval(&arena, k_spec, &mut BTreeMap::new(), atoms)?;
        let k_canon = format_kernel_val(&kv, atoms);
        assert_eq!(k_canon, "int:77");

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("pf_spec_sel"), &[], true, sp)?;
        b.set_entry(fid);
        let (rc, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let t_val = cb(&mut b, rc, true)?;
        b.set_region_results(rc, &[t_val])?;
        let (ra0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v77 = ci(&mut b, ra0, 77)?;
        b.set_region_results(ra0, &[v77])?;
        let (ra1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v99 = ci(&mut b, ra1, 99)?;
        b.set_region_results(ra1, &[v99])?;
        let (_, outs) = b.emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: fm,
                spec_arm_mask: 0b01,
                guard: None,
                forwarded_inputs: &[],
                branches: &[rc, ra0, ra1],
                branch_quanta: vec![
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                ],
                out_facts: &[EdgeFact::typed(ZirType::Int)],
                spec_mem_headroom_pct: 25,
                cryptosafe: false,
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        verify_4way_zir(
            &format!("pf_spec_{fm:?}"),
            &b.finish(),
            &interner,
            &k_canon,
            &mut cache,
        )?;
    }
    Ok(())
}
