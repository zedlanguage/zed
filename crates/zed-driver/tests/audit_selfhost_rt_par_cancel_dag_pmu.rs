//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`),
//! direct Rust `zed-rt` oracle cross-checks, and Core-0 Hardware-PMU `1x -> 8x`
//! scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls for
//! `zed/selfhost/rt/par_cancel_dag/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box, check_scaling,
    check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::cancel_group::{
    CancelGroup, ParBoolLaneResult, ParBoolOutcome, RaceBranchResult, RaceOutcome, RtParBoolOp,
    SyncRefHandle, TestAspectRunner, TestClockRt, UpdaterEffectContract, eval_par_bool_serial,
    race_serial, race_virtual,
};
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecPlan, ParForkOutcome, SpecBranchResult, eval_par_fork_all_serial,
    eval_speculative_select_serial, execute_dag_serial,
};
use zed_rt::heartbeat::{HeartbeatConfig, HeartbeatScheduler};
use zed_rt::par_fold::par_search::{ParSearchMode, ParSearchOutcome, par_search_chunks};
use zed_rt::par_fold::{
    F64ReduceOp, ScanKind, par_fold_f64_canonical, par_fold_f64_compensated,
    par_scan_canonical_with_total,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, SerialScheduler, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_par_cancel_dag_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_import = false;
    for line in src.lines() {
        let t = line.trim();
        if in_import || t.starts_with("import ") {
            in_import = !t.ends_with(';');
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_pkg_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/rt/par_cancel_dag");
    let mut combined = String::new();
    for rel in rel_paths {
        combined.push_str(&strip_imports(&fs::read_to_string(root.join(rel))?));
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[par_cancel_dag_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[par_cancel_dag_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes failed: {rep:?}");
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes {br:.2}x > {max_bytes:.2}x for `{}`",
            rep.name
        );
    }
}

fn check_cluster_a_rust_oracle() -> Result<i64, Box<dyn Error>> {
    let mut clk = TestClockRt::with_start_ms(10);
    let _ = (clk.schedule_after(50, None), clk.schedule_after(20, None));
    let fired = clk.adjust_ms(25);
    assert_eq!(fired.len(), 1);
    let g_ser = CancelGroup::new(3);
    let rs_ser = match race_serial(&g_ser, |idx, _| match idx {
        0 => RaceBranchResult::<i64, i64>::err(4),
        1 => RaceBranchResult::ok_at(77, 50),
        _ => RaceBranchResult::ok_at(88, 10),
    }) {
        RaceOutcome::Won { branch, value, .. } => (branch as i64) * 100 + value,
        _ => -1,
    };
    let g_vir = CancelGroup::new(3);
    let mut clk_vir = TestClockRt::new();
    let rs_vir = match race_virtual(&g_vir, &mut clk_vir, |idx, _, _| match idx {
        0 => RaceBranchResult::<i64, i64>::ok_at(77, 50),
        1 => RaceBranchResult::ok_at(88, 10),
        _ => RaceBranchResult::err(4),
    }) {
        RaceOutcome::Won { branch, value, .. } => (branch as i64) * 100 + value,
        _ => -1,
    };
    let rs_pb = match eval_par_bool_serial(
        RtParBoolOp::And,
        false,
        &SerialScheduler,
        3,
        |idx, _| match idx {
            0 => ParBoolLaneResult::<i64>::Bool(true),
            1 => ParBoolLaneResult::Failure(5),
            _ => ParBoolLaneResult::Failure(8),
        },
    ) {
        ParBoolOutcome::Failure(e) => e,
        _ => -1,
    };
    let sr = SyncRefHandle::new(100i64);
    let _ = sr.update_pure(UpdaterEffectContract::PURE, |x| x + 20)?;
    let em = sr.modify_effect(|x| (x + 5, x * 2))?;
    let rep = TestAspectRunner::new()
        .with_repeat(3)
        .with_timeout(50)
        .with_seed(42)
        .run(|ctx| {
            let _ = ctx.adjust_ms(10);
            Ok::<i64, i64>(ctx.attempt() as i64 + 10)
        })
        .map_err(|e| format!("{e:?}"))?;
    let total = fired[0].fire_at_ms as i64 + rs_ser + rs_vir + rs_pb + *em.current + em.output;
    Ok(total + rep.final_value + rep.total_virtual_ms as i64)
}

#[test]
fn selfhost_par_cancel_dag_cluster_a_4way_and_oracle() -> TestRes {
    let want_val = check_cluster_a_rust_oracle()?;
    let driver = r#"
main() -> int {
  c0 = test_clock_with_start_ms(10);
  (c1, _t1) = test_clock_schedule_after(c0, 50);
  (c2, _t2) = test_clock_schedule_after(c1, 20);
  (_c3, fired) = test_clock_adjust_ms(c2, 25);
  f0 = (fired[0] else #outOfBounds -> FiredTimer(id: 0, fire_at_ms: 0)).fire_at_ms;
  (r_ser, _gs) = race_serial(cancel_group_new(3), [#err(4), #ok(77, 50), #ok(88, 10)]);
  sv = match r_ser { #won(idx, v, _ts) -> idx * 100 + v, _ -> -1 };
  (r_vir, _gv) = race_virtual(cancel_group_new(3), [#ok(77, 50), #ok(88, 10), #err(4)]);
  vv = match r_vir { #won(idx, v, _ts) -> idx * 100 + v, _ -> -1 };
  pb = match eval_par_bool_serial(#parAnd, false, [#boolVal(true), #failure(5), #failure(8)]) { #failure(e) -> e, _ -> -1 };
  sr_v = match sync_ref_update_pure(sync_ref_new(100), effect_contract_pure(), 0, (x: int) -> x + 20) {
    (h1, _u) -> match sync_ref_modify_effect(h1, (x: int) -> (x + 5, x * 2)) { (_h2, em) -> em.current + em.output, _ -> -1 },
    _ -> -1,
  };
  r1 = test_aspect_with_aspect(test_aspect_runner_new(), #repeat(3));
  r2 = test_aspect_with_aspect(test_aspect_with_aspect(r1, #timeout(50)), #seeded(42));
  ar_v = match test_aspect_run(r2, (c: TestAspectCtx) -> {
    (c1, _f) = test_aspect_ctx_adjust_ms(c, 10);
    (c1, #ok(c1.attempt + 10))
  }) {
    (rep is TestAspectReport) -> rep.final_value + rep.total_virtual_ms,
    _ -> -1,
  };
  f0 + sv + vv + pb + sr_v + ar_v
}
"#;
    let combined = load_pkg_bundle(
        &[
            "test_clock.zed",
            "cancel_group.zed",
            "cancel_group_par.zed",
            "sync_ref.zed",
            "test_aspect.zed",
        ],
        driver,
    )?;
    audit_4way_and_stripped_elf(
        "par_cancel_dag_cluster_a",
        &combined,
        &format!("int:{want_val}"),
    )
}

fn check_cluster_bcd_rust_oracle() -> Result<i64, Box<dyn Error>> {
    let all_sum = match eval_par_fork_all_serial(3, |i| {
        SpecBranchResult::<i64, i64>::Ok((i as i64 + 1) * 10)
    }) {
        ParForkOutcome::Values(vs) => vs.into_iter().sum::<i64>(),
        _ => -1,
    };
    let mut rs_sink = Vec::new();
    let sel_v = match eval_speculative_select_serial(
        2,
        |_| SpecBranchResult::<usize, i64>::Ok(1),
        |arm, _, tx| {
            tx.record(if arm == 0 { 100 } else { 200 });
            SpecBranchResult::Ok(if arm == 0 { 11 } else { 22 })
        },
        &mut rs_sink,
    ) {
        ParForkOutcome::Selected { arm_idx, value } => (arm_idx as i64) * 100 + value,
        _ => -1,
    };
    let plan = DagExecPlan::new(
        4,
        vec![100, 30, 50, 10],
        &[(0, 1), (0, 2), (1, 3), (2, 3)],
        vec![3],
    )?;
    let (mut exec_ord, mut rec_ord) = (Vec::new(), Vec::new());
    execute_dag_serial(
        &plan,
        |u| {
            exec_ord.push(u as i64);
            DagChunkOutcome::<i64>::Ok
        },
        |p| rec_ord.push(p as i64),
    )
    .map_err(|e| format!("dag failed: {e:?}"))?;
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1))?;
    let (incl, tot) = par_scan_canonical_with_total(
        &sched,
        &[1i64, 2, 3, 4, 5],
        ScanKind::Inclusive,
        &|| 0i64,
        &|x| *x,
        &|a, b| a + b,
    );
    let f64_comp = par_fold_f64_compensated(&sched, &[1.0e16, 1.0, -1.0e16]);
    let f64_mul = par_fold_f64_canonical(&sched, &[2.0, 3.0, 4.0], F64ReduceOp::Mul).unwrap_or(0.0);
    let srch_v = match par_search_chunks(100, 16, false, ParSearchMode::First, |i| {
        (i == 33 || i == 77).then_some(i as i64 * 10)
    }) {
        ParSearchOutcome::Found { index, value } => index as i64 + value,
        _ => -1,
    };
    let total = all_sum + sel_v + rs_sink[0] + exec_ord[1] * 10 + rec_ord.len() as i64;
    Ok(total + tot + incl[4] + (f64_comp + f64_mul) as i64 + srch_v)
}

#[test]
fn selfhost_par_cancel_dag_cluster_bcd_4way_and_oracle() -> TestRes {
    let want_val = check_cluster_bcd_rust_oracle()?;
    let driver = r#"
main() -> int {
  (all_ok, _g1) = eval_par_fork_all([#ok(10), #ok(20), #ok(30)], false);
  all_sum = match all_ok { #values(vs) -> (vs[0] else #outOfBounds -> 0) + (vs[1] else #outOfBounds -> 0) + (vs[2] else #outOfBounds -> 0), _ -> -1 };
  tx0 = spec_port_tx_stage(spec_port_tx_new(), 100);
  tx1 = spec_port_tx_stage(spec_port_tx_new(), 200);
  pol = SpecPolicyRuntime(spec_arm_mask: 3, min_idle_workers: 1);
  (sel, sink, _st) = eval_speculative_select([#ok(11), #ok(22)], [tx0, tx1], #ok(1), pol, 2, []);
  sel_v = match sel { #selected(idx, v) -> idx * 100 + v, _ -> -1 };
  sink0 = sink[0] else #outOfBounds -> 0;
  es = [DagEdge(src: 0, dst: 1), DagEdge(src: 0, dst: 2), DagEdge(src: 1, dst: 3), DagEdge(src: 2, dst: 3)];
  dag_v = match dag_plan_new(4, [100, 30, 50, 10], es, [3]) {
    (plan is DagExecPlan) -> { tr = execute_dag_serial(plan, [#ok, #ok, #ok, #ok]); (tr.executed[1] else #outOfBounds -> 0) * 10 + tr.reclaimed.len },
    _ -> -1,
  };
  (incl, tot) = par_scan_canonical_with_total([1, 2, 3, 4, 5], #inclusive, 0, (x: int) -> x, (a: int, b: int) -> a + b);
  f64_v = if par_fold_f64_compensated([1.0e16, 1.0, -1.0e16]) == 1.0
    && (match par_fold_f64_canonical([2.0, 3.0, 4.0], #mul) { (m is f64) -> m == 24.0, #none -> false })
  then 25 else -1;
  srch_v = match par_search_chunks(100, 4, #leftmostMatch, false, (i: int) -> if i == 33 || i == 77 then i * 10 else #none) { #found(idx, v) -> idx + v, _ -> -1 };
  all_sum + sel_v + sink0 + dag_v + tot + (incl[4] else #outOfBounds -> 0) + f64_v + srch_v
}
"#;
    let combined = load_pkg_bundle(
        &[
            "test_clock.zed",
            "cancel_group.zed",
            "cancel_group_par.zed",
            "dag_exec.zed",
            "dag_schedule.zed",
            "par_fold_core.zed",
            "par_fold_f64.zed",
            "par_fold_scan.zed",
            "par_fold_quant_search.zed",
        ],
        driver,
    )?;
    audit_4way_and_stripped_elf(
        "par_cancel_dag_cluster_bcd",
        &combined,
        &format!("int:{want_val}"),
    )
}

fn assert_pmu_negative_controls() -> TestRes {
    let rep_o1 = check_scaling(
        "selfhost_par_cancel_dag_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                if Word::int((n + i) as i64).is_scalar() {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    let quad_res = check_scaling(
        "selfhost_par_cancel_dag_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&sum);
        },
    );
    eprintln!("[par_cancel_dag_pmu] neg_quadratic_trap result: {quad_res:?}");
    assert!(
        quad_res.is_err(),
        "O(n^2) negative control must fail-closed, got: {quad_res:?}"
    );

    let alloc_neg = check_scaling(
        "selfhost_par_cancel_dag_neg_expect_zero_trap",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}

#[test]
fn pmu_selfhost_par_cancel_dag_1x_to_8x_and_negative_controls() -> TestRes {
    let bench_driver = r#"
bench_blelloch_scan(n: int) -> int {
  xs = loop i { initial .out: [int] = []; while i < n; out' = out.push(i + 1); }.out;
  (_incl, tot) = par_scan_canonical_with_total(xs, #inclusive, 0, (x: int) -> x, (a: int, b: int) -> a + b);
  tot
}
main() -> int = bench_blelloch_scan(16);
"#;
    let bench_src = load_pkg_bundle(&["par_fold_core.zed", "par_fold_scan.zed"], bench_driver)?;
    let unit = compile_source_with_mode(
        "par_cancel_dag_scan_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_blelloch_scan")
        .ok_or("missing bench_blelloch_scan")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_scan = check_scaling_fresh(
        "selfhost_par_cancel_dag_blelloch_scan_64_to_512",
        64,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_scan,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );
    assert_pmu_negative_controls()
}
