//! Hardware-PMU `1x -> 8x` scaling and negative-control suite for the pure-Zed
//! canonical formatter, reactive lattice+planner, topological RVSDG hoister,
//! Adapton early-cutoff & memo-churn reactive DAG runtime, multi-port retention
//! knapsack, LRU handle pool churn, and retained DOM/GPU/SQL warm-wave staging.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const O1_CAP: f64 = 1.5;

struct CompiledJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledJit {
    fn compile_sources(name: &str, rels: &[&str]) -> Result<Self, Box<dyn Error>> {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut src = String::new();
        for (i, rel) in rels.iter().enumerate() {
            let s = fs::read_to_string(root.join(rel))?;
            if i + 1 < rels.len() {
                src.push_str(&strip_main(&s));
            } else {
                src.push_str(&s);
            }
            src.push('\n');
        }
        let unit =
            compile_source_with_mode(name, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        if unit.has_errors() {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        let elab = unit.elaborated().ok_or("missing elaborated module")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn strip_main(src: &str) -> String {
    let (mut out, mut skip, mut depth) = (String::with_capacity(src.len()), false, 0i32);
    for line in src.lines() {
        if !skip && line.trim_start().starts_with("main()") {
            (skip, depth) = (true, 0);
        }
        if skip {
            depth += line
                .chars()
                .map(|c| i32::from(c == '{') - i32::from(c == '}'))
                .sum::<i32>();
            if depth <= 0 && line.trim_end().ends_with(';') {
                skip = false;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn invoke_int(jit: &JitModule, sym: SymId, ctx: &mut RtContext, arg: &OwnedWord) -> i64 {
    let res = match jit.call_by_name_owned(sym, ctx, &[arg]) {
        Ok(w) => w,
        Err(_) => return -1,
    };
    let val = res
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(res);
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak");
    assert!(val >= 0, "benchmark returned sentinel error {val}");
    black_box(val)
}

struct PrebuiltFixture {
    ctx: RtContext,
    handle: Option<OwnedWord>,
    arg_n: usize,
}

impl PrebuiltFixture {
    fn build(jit: &JitModule, sym: SymId, build_arg: usize, call_arg: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(build_arg as i64);
        let handle = jit.call_by_name_owned(sym, &mut ctx, &[&arg]).ok();
        assert!(handle.is_some(), "fixture build failed");
        Self {
            ctx,
            handle,
            arg_n: call_arg,
        }
    }
}

impl Drop for PrebuiltFixture {
    fn drop(&mut self) {
        if let Some(h) = self.handle.take() {
            let _ = self.ctx.heap.release(h);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "fixture teardown leak");
    }
}

fn invoke_prebuilt_1(
    jit: &JitModule,
    sym: SymId,
    mut fx: PrebuiltFixture,
) -> (i64, PrebuiltFixture) {
    let val = if let Some(h) = fx.handle.as_ref() {
        match jit.call_by_name_owned(sym, &mut fx.ctx, &[h]) {
            Ok(res) => {
                let v = res
                    .as_ref(&fx.ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(-1);
                let _ = fx.ctx.heap.release(res);
                v
            }
            Err(_) => -1,
        }
    } else {
        -1
    };
    assert!(val >= 0, "prebuilt benchmark returned sentinel {val}");
    (black_box(val), fx)
}

fn invoke_prebuilt_2(
    jit: &JitModule,
    sym: SymId,
    mut fx: PrebuiltFixture,
    extra: i64,
    reps: usize,
) -> (i64, PrebuiltFixture) {
    let arg = OwnedWord::int(extra);
    let mut acc = 0i64;
    if let Some(h) = fx.handle.as_ref() {
        for _ in 0..reps {
            let res = match jit.call_by_name_owned(sym, &mut fx.ctx, &[h, &arg]) {
                Ok(w) => w,
                Err(_) => {
                    acc = -1;
                    break;
                }
            };
            let val = res
                .as_ref(&fx.ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            let _ = fx.ctx.heap.release(res);
            assert!(val >= 0, "prebuilt driver returned sentinel {val}");
            acc = acc.wrapping_add(val);
        }
    }
    assert!(acc >= 0, "prebuilt driver failed");
    (black_box(acc), fx)
}

fn assert_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_cap: f64,
    bytes_cap: f64,
) -> TestRes {
    eprintln!(
        "[r9_port_fmt_reactive_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        matches!(rep.metric, WorkMetric::RetiredInstructions),
        "{}: hardware PMU required, got {:?}",
        rep.name,
        rep.metric
    );
    assert!(
        rep.work_ratio <= work_cap,
        "{}: work {:.2}x > {work_cap:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes_exp)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= bytes_cap,
            "{}: bytes {br:.2}x > {bytes_cap:.2}x",
            rep.name
        );
    }
    Ok(())
}

fn check_linear_prebuilt(
    name: &str,
    base_n: usize,
    jit: &CompiledJit,
    build_fn: &str,
    run_fn: &str,
    work_cap: f64,
) -> Result<ScalingReport, Box<dyn Error>> {
    let sb = jit.sym(build_fn)?;
    let sr = jit.sym(run_fn)?;
    let rep = check_scaling_fresh(
        name,
        base_n,
        3,
        |n| PrebuiltFixture::build(&jit.jit, sb, n, 0),
        |fx| invoke_prebuilt_1(&jit.jit, sr, fx),
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(&rep, BytesExpectation::MustAllocate, work_cap, work_cap)?;
    Ok(rep)
}

fn run_compiler_scaling() -> Result<(ScalingReport, ScalingReport), Box<dyn Error>> {
    let doc_jit = CompiledJit::compile_sources(
        "r9_pfr_doc_scaling.zed",
        &["zed/bootstrap_full/compiler/format/doc.zed"],
    )?;
    let lat_jit = CompiledJit::compile_sources(
        "r9_pfr_lat_scaling.zed",
        &[
            "zed/bootstrap_full/compiler/reactive/lattice/model.zed",
            "zed/bootstrap_full/compiler/reactive/lattice.zed",
        ],
    )?;
    let plan_jit = CompiledJit::compile_sources(
        "r9_pfr_plan_scaling.zed",
        &["zed/bootstrap_full/compiler/reactive.zed"],
    )?;
    let hoist_jit = CompiledJit::compile_sources(
        "r9_pfr_hoist_scaling.zed",
        &["zed/bootstrap_full/compiler/hoist.zed"],
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Real Wadler-Lindig formatter layout (`128 -> 1,024`, MustAllocate, <= 9.0x).
    let sym_doc = doc_jit.sym("fdoc_bench_layout")?;
    let r_doc = check_scaling(
        "r9_pfr_fmt_wadler_lindig_128_to_1024",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_int(&doc_jit.jit, sym_doc, &mut ctx, arg),
    )?;
    r_doc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_doc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2a. Real `rlat_analyze` CSR worklist partitioner (`64 -> 512` nodes, prebuilt outside closure).
    let _ = check_linear_prebuilt(
        "r9_pfr_reactive_lattice_64_to_512",
        64,
        &lat_jit,
        "rlat_build_bench_graph",
        "rlat_bench_analyze",
        PREFERRED_RATIO,
    )?;

    // 2b. Real `rplan_solve` Rules 1-5 + O(N log N) `rplan_admit_knapsack` (`128 -> 1,024` nodes).
    let r_plan = check_linear_prebuilt(
        "r9_pfr_reactive_planner_solve_128_to_1024",
        128,
        &plan_jit,
        "rplan_build_bench_input",
        "rplan_bench_solve",
        HARD_LIMIT_RATIO,
    )?;

    // 2c. Real `rhoist_pass` region preorder + Kahn topo + nested-Theta hoist (`64 -> 512` nodes).
    let _ = check_linear_prebuilt(
        "r9_pfr_rvsdg_hoist_pass_64_to_512",
        64,
        &hoist_jit,
        "rhoist_build_bench_input",
        "rhoist_bench_pass",
        PREFERRED_RATIO,
    )?;
    Ok((r_doc, r_plan))
}

fn run_runtime_scaling() -> TestRes {
    let rdag_jit = CompiledJit::compile_sources(
        "r9_pfr_rdag_scaling.zed",
        &[
            "zed/bootstrap_full/rt/reactive_dag/memo.zed",
            "zed/bootstrap_full/rt/reactive_dag/topo.zed",
            "zed/bootstrap_full/rt/reactive_dag.zed",
        ],
    )?;
    let rpkn_jit = CompiledJit::compile_sources(
        "r9_pfr_rpkn_scaling.zed",
        &["zed/bootstrap_full/rt/retained_port/planner.zed"],
    )?;
    let rpool_jit = CompiledJit::compile_sources(
        "r9_pfr_rpool_scaling.zed",
        &["zed/bootstrap_full/rt/retained_port/pool.zed"],
    )?;
    let rport_jit = CompiledJit::compile_sources(
        "r9_pfr_rport_scaling.zed",
        &["zed/bootstrap_full/rt/retained_port.zed"],
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 3a. Real `rdag_eval_wave` bounded memo churn (`128 -> 1,024` waves, O(W) linear, zero tombstone leak).
    let sb_ch = rdag_jit.sym("rdag_build_churn_fixture")?;
    let sr_ch = rdag_jit.sym("rdag_bench_memo_churn")?;
    let r_ch = check_scaling_fresh(
        "r9_pfr_rdag_memo_churn_128_to_1024",
        128,
        3,
        |n| PrebuiltFixture::build(&rdag_jit.jit, sb_ch, 8, n),
        |fx| {
            let waves = fx.arg_n as i64;
            invoke_prebuilt_2(&rdag_jit.jit, sr_ch, fx, waves, 1)
        },
    )?;
    r_ch.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_ch,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3b. Real `rdag_eval_wave` O(1) early cutoff (`256 -> 2,048` downstream nodes, <= 1.5x).
    let sb_cut = rdag_jit.sym("rdag_build_o1_fixture")?;
    let sr_cut = rdag_jit.sym("rdag_bench_o1_cutoff")?;
    let r_cut = check_scaling_fresh(
        "r9_pfr_rdag_o1_early_cutoff_256_to_2048",
        256,
        3,
        |n| PrebuiltFixture::build(&rdag_jit.jit, sb_cut, n, 42),
        |fx| invoke_prebuilt_2(&rdag_jit.jit, sr_cut, fx, 42, 64),
    )?;
    r_cut.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_cut, BytesExpectation::MustAllocate, O1_CAP, O1_CAP)?;

    // 4a. Real `rpkn_plan_retention` across `64 -> 512` distinct `port_id`s (O(N log N), zero O(N^2)).
    let _ = check_linear_prebuilt(
        "r9_pfr_rpool_distinct_ports_64_to_512",
        64,
        &rpkn_jit,
        "rpkn_build_distinct_ports",
        "rpkn_bench_knapsack",
        HARD_LIMIT_RATIO,
    )?;

    // 4b. Real `rpool_dispatch` + `rpool_release_all` bounded LRU churn (`256 -> 2,048` waves, O(W)).
    let sym_lru = rpool_jit.sym("rpool_bench_lru_churn")?;
    let r_lru = check_scaling(
        "r9_pfr_rpool_lru_churn_256_to_2048",
        256,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_int(&rpool_jit.jit, sym_lru, &mut ctx, arg),
    )?;
    r_lru.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_lru,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4c. Real O(1) retained DOM/GPU/SQL warm-wave patch+invoke (`1,024 -> 8,192`, O(1) <= 1.5x).
    let sb_port = rport_jit.sym("rport_build_o1_fixture")?;
    let sr_port = rport_jit.sym("rport_bench_warm_wave_o1")?;
    let r_port = check_scaling_fresh(
        "r9_pfr_retained_port_o1_warm_wave_1024_to_8192",
        1024,
        3,
        |n| PrebuiltFixture::build(&rport_jit.jit, sb_port, n, 256),
        |fx| invoke_prebuilt_2(&rport_jit.jit, sr_port, fx, 256, 4),
    )?;
    r_port.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_port, BytesExpectation::MustAllocate, O1_CAP, O1_CAP)?;
    Ok(())
}

fn run_negative_controls(r_doc: &ScalingReport, r_plan: &ScalingReport) -> TestRes {
    let quad_err = check_scaling(
        "r9_pfr_neg_ctrl_quadratic_work",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio >= HARD_LIMIT_RATIO, "got {ratio:.2}x");
            eprintln!("[r9_port_fmt_reactive_scaling] neg_ctrl_quadratic rejected: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    assert!(matches!(
        r_doc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_plan.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn r9_port_fmt_reactive_pmu_scaling_and_negative_controls() -> TestRes {
    let (r_doc, r_plan) = run_compiler_scaling()?;
    run_runtime_scaling()?;
    run_negative_controls(&r_doc, &r_plan)
}
