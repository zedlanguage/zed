//! P1 UMP-3A Loop-Carried Record SROA: 4-way differential parity, soundness
//! barriers (`@cryptosafe`, `else`), Core-0 Hardware-PMU `1x -> 8x` scaling
//! (`0 -> 0 B`), `--opt off` instruction drop, and fail-closed controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: i64::try_from(n).unwrap_or(i64::MAX),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

const SRC_SINGLE_STAGE: &str = r#"
type Body = { x: int, y: int, vx: int, vy: int };
local step(b: Body) -> Body = { .x = b.x + b.vx; .y = b.y + b.vy; .vx = b.vx; .vy = b.vy; };
bench_sroa_gap(n: int) -> int = loop i {
  initial .b: Body = { .x = 0; .y = 0; .vx = 3; .vy = 5; };
  while i < n;
  b' = step(b);
}.b.x;
main() -> int { bench_sroa_gap(25) }
"#;

const SRC_THREE_STAGE: &str = r#"
type Body = { x: int, y: int, vx: int, vy: int };
local s1(b: Body) -> Body = { .x = b.x + b.vx; .y = b.y; .vx = b.vx; .vy = b.vy; };
local s2(b: Body) -> Body = { .x = b.x; .y = b.y + b.vy; .vx = b.vx + 1; .vy = b.vy; };
local s3(b: Body) -> Body = { .x = b.x + 1; .y = b.y + 2; .vx = b.vx; .vy = b.vy + 1; };
bench_3stage(n: int) -> int = loop i {
  initial .b = { .x = 1; .y = 2; .vx = 3; .vy = 4; };
  while i < n;
  b' = s3(s2(s1(b)));
}.b.x;
main() -> int { bench_3stage(25) }
"#;

const SRC_RECORD_WITH: &str = r#"
type Body = { x: int, y: int, vx: int, vy: int };
bench_with(n: int) -> int = loop i {
  initial .b: Body = { .x = 0; .y = 0; .vx = 3; .vy = 5; };
  while i < n;
  b' = b with { x = b.x + b.vx, y = b.y + b.vy };
}.b.x;
main() -> int { bench_with(25) }
"#;

const SRC_BIG_HELPER: &str = r#"
type Body = { x: int, y: int, vx: int, vy: int };
local step_big(b: Body, k: int) -> Body {
  a0 = b.x + b.vx + k;
  a1 = b.y + b.vy + k;
  a2 = if a0 > a1 { a0 - a1 + 3 } else { a1 - a0 + 5 };
  a3 = if a2 > 100 { a2 - 19 } else { a2 + 23 };
  a4 = a3 + b.vx * 2;
  a5 = if a4 > 200 { a4 - 31 } else { a4 + 17 };
  a6 = a5 + b.vy * 3;
  a7 = if a6 > 300 { a6 - 41 } else { a6 + 13 };
  { .x = b.x + (a7 - a5); .y = b.y + (a5 - a3); .vx = b.vx; .vy = b.vy; }
}
bench_big(n: int) -> int = loop i {
  initial .b = { .x = 1; .y = 2; .vx = 3; .vy = 5; };
  while i < n;
  b' = step_big(b, i);
}.b.x;
main() -> int { bench_big(25) }
"#;

const SRC_WIDE_MIXED_12: &str = r#"
type Wide = {
  a: int, b: int, c: int, d: int,
  e: f64, f: f64, g: f64, h: f64,
  p: bool, q: bool, r: int, s: int
};
bench_wide(n: int) -> int {
  w = loop i {
    initial .w: Wide = { .a = 1; .b = 2; .c = 3; .d = 4;
      .e = 1.5; .f = 2.5; .g = 3.5; .h = 4.5;
      .p = true; .q = false; .r = 7; .s = 9; };
    while i < n;
    w' = w with { a = w.a + w.b, c = w.c + w.r, e = w.e + w.f, p = !w.p };
  }.w;
  w.a + (if w.p { 1 } else { 0 })
}
main() -> int { bench_wide(20) }
"#;

const SRC_CRYPTOSAFE_BARRIER: &str = r#"
type Body = { x: int, y: int, vx: int, vy: int };
@cryptosafe
crypto_loop(n: int[1..=32]) -> int {
  r = loop i {
    initial .b: Body = { .x = 0; .y = 0; .vx = 3; .vy = 5; };
    while i < n;
    b' = { .x = b.x + b.vx; .y = b.y + b.vy; .vx = b.vx; .vy = b.vy; };
  };
  r.b.x
}
main() -> int { crypto_loop(10) }
"#;

const SRC_ELSE_SEMANTICS: &str = r#"
type Acc = { x: int, y: int };
local checked_step(a: Acc, k: int) -> Acc {
  q = (100 / (k - 7)) else #divByZero -> 777;
  { .x = a.x + q; .y = a.y + 1; }
}
run_else(n: int) -> int = loop i {
  initial .a: Acc = { .x = 0; .y = 0; };
  while i < n;
  a' = checked_step(a, i);
}.a.x;
main() -> int { run_else(10) }
"#;

fn count_record_allocs_in_func(
    module: &ZirModule,
    func_name: &str,
    interner: &zed_intern::Interner,
) -> usize {
    let Some(sym) = interner.get(func_name) else {
        return usize::MAX;
    };
    let Some((_, func)) = module.funcs.iter_enumerated().find(|(_, f)| f.name == sym) else {
        return usize::MAX;
    };
    let mut stack = vec![func.body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::RecordMake | PrimOp::RecordWith(_)) => count += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    count
}

fn assert_4way_parity_and_zero_record_allocs(
    tag: &str,
    src: &str,
    target_fn: &str,
    expected: Option<i64>,
) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    if let Some(exp) = expected {
        assert_eq!(rep.kernel_canonical, format!("int:{exp}"), "[{tag}]");
    }
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    assert_eq!(
        count_record_allocs_in_func(&res.residual_module, target_fn, &unit.interner),
        0,
        "[{tag}] expected 0 RecordMake/RecordWith left in {target_fn}"
    );
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int();
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] RC leak in JIT");
    if let Some(exp) = expected {
        assert_eq!(val, Some(exp), "[{tag}] JIT value mismatch");
    }
    Ok(())
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[ump3a_loop_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

fn run_jit_pmu_scaling(
    tag: &str,
    src: &str,
    fn_name: &str,
    level: MiddleEndLevel,
) -> Result<ScalingReport, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit.interner.get(fn_name).ok_or("missing target symbol")?;
    let report = check_scaling(tag, 1_000, 5, RtFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = OwnedWord::int(fx.n);
        let out = match jit.call_by_name_owned(sym, &mut ctx, &[&arg]) {
            Ok(v) => v,
            Err(e) => {
                assert_eq!(format!("{e}"), "", "{tag}: JIT call failed");
                return 0;
            }
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: RC leak");
        black_box(v.cast_unsigned())
    })?;
    Ok(report)
}

#[test]
fn ump3a_loop_record_sroa_4way_differential_parity_all_workloads() -> TestRes {
    for (tag, src, fn_name, exp) in [
        ("single_stage", SRC_SINGLE_STAGE, "bench_sroa_gap", Some(75)),
        ("three_stage", SRC_THREE_STAGE, "bench_3stage", Some(401)),
        ("record_with", SRC_RECORD_WITH, "bench_with", Some(75)),
        ("big_helper", SRC_BIG_HELPER, "bench_big", None),
        ("wide_12_mixed", SRC_WIDE_MIXED_12, "bench_wide", Some(42)),
    ] {
        assert_4way_parity_and_zero_record_allocs(tag, src, fn_name, exp)?;
    }
    Ok(())
}

#[test]
fn ump3a_loop_record_sroa_cryptosafe_and_else_semantics_barriers() -> TestRes {
    let crypto = compile_source_with_mode(
        "crypto_barrier",
        SRC_CRYPTOSAFE_BARRIER,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res = crypto.residual().ok_or("missing crypto residual")?;
    assert!(
        count_record_allocs_in_func(&res.residual_module, "crypto_loop", &crypto.interner) >= 1,
        "@cryptosafe loop must preserve RecordMake barrier"
    );
    let rep_c = verify_differential_with_mode(
        "crypto_barrier",
        SRC_CRYPTOSAFE_BARRIER,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep_c.kernel_canonical, "int:30");
    assert_eq!(rep_c.kernel_canonical, rep_c.aot_canonical);

    let rep_e = verify_differential_with_mode(
        "else_semantics",
        SRC_ELSE_SEMANTICS,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep_e.kernel_canonical, rep_e.jit_pre_pe_canonical);
    assert_eq!(rep_e.kernel_canonical, rep_e.jit_post_pe_canonical);
    assert_eq!(rep_e.jit_post_pe_canonical, rep_e.aot_canonical);
    Ok(())
}

fn assert_opt_off_allocates(src: &str, fn_name: &str, n: i64) -> TestRes {
    let unit = compile_source_with_mode(
        "off_heap_check",
        src,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing off residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit.interner.get(fn_name).ok_or("missing sym")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg = OwnedWord::int(n);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
    let allocs = ctx.heap.stats().total_allocs;
    ctx.heap.release(out)?;
    assert!(
        allocs >= n.cast_unsigned(),
        "expected >= {n} allocs, got {allocs}"
    );
    Ok(())
}

#[test]
fn pmu_loop_record_sroa_zero_alloc_1x_to_8x_and_opt_off_drop() -> TestRes {
    let cases = [
        (
            "ump3a_single_stage_0B_1k_to_8k",
            SRC_SINGLE_STAGE,
            "bench_sroa_gap",
        ),
        ("ump3a_3stage_0B_1k_to_8k", SRC_THREE_STAGE, "bench_3stage"),
        (
            "ump3a_record_with_0B_1k_to_8k",
            SRC_RECORD_WITH,
            "bench_with",
        ),
        ("ump3a_big_helper_0B_1k_to_8k", SRC_BIG_HELPER, "bench_big"),
    ];
    let mut r_single = None;
    for (tag, src, fn_name) in cases {
        let rep = run_jit_pmu_scaling(tag, src, fn_name, MiddleEndLevel::Release)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        assert_pmu_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
        if r_single.is_none() {
            r_single = Some(rep);
        }
    }
    let r_single = r_single.ok_or("missing single_stage report")?;

    let r_off = run_jit_pmu_scaling(
        "ump3a_single_stage_opt_off",
        SRC_SINGLE_STAGE,
        "bench_sroa_gap",
        MiddleEndLevel::Off,
    )?;
    eprintln!(
        "[ump3a_loop_pmu] single_stage Release vs Off @8k: work={} vs {} ({:.2}x speedup), bytes={} vs {} B",
        r_single.work_large,
        r_off.work_large,
        r_off.work_large as f64 / r_single.work_large.max(1) as f64,
        r_single.bytes_large,
        r_off.bytes_large
    );
    assert_opt_off_allocates(SRC_SINGLE_STAGE, "bench_sroa_gap", 1_000)?;
    assert!(
        r_single.work_large * 5 < r_off.work_large,
        "expected >= 5x retired-instruction reduction vs --opt off ({} vs {})",
        r_single.work_large,
        r_off.work_large
    );
    Ok(())
}

#[test]
fn pmu_fail_closed_negative_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[ump3a_loop_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[ump3a_loop_pmu] neg_ctrl_unexpected_alloc: rejected UnexpectedAllocation");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
