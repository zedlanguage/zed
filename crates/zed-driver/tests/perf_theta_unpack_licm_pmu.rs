//! Theta generation-state unpacking & aggressive pure `Theta` LICM:
//! 4-way differential parity (`< 1 MB` stripped AOT ELF), `@cryptosafe` /
//! `@fuel` / trap-order (`else`) barriers, `0` aggregate/invariant-len ops
//! inside `Theta`, Core-0 Hardware-PMU `1x -> 8x` scaling (`0 -> 0 B` heap),
//! `--opt off` retired-instruction speedup, and fail-closed negative controls.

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

const SRC_TUPLE_GEN_STATE: &str = r#"
bench_tuple_state(n: int) -> int {
  res = loop i { initial st: (int, int, int) = (0, 1, 3); while i < n;
    (a, b, c) = st; st' = (a + b, b + c, c); st' };
  (out, _, _) = res; out
}
main() -> int = bench_tuple_state(25);
"#;

const SRC_RECORD_WITH_LICM: &str = r#"
type Frame = { acc: int, step: int, bias: int };
bench_record_licm(n: int, xs: [int], cfg: (int, int)) -> int {
  (c0, _) = cfg;
  loop i { initial .st: Frame = { .acc = 0; .step = 3; .bias = 7; }; while i < n;
    k = xs.len + (st.step * 4 + st.bias) + c0;
    st' = st with { acc = st.acc + k }; }.st.acc
}
bench_record_licm_n(n: int) -> int = bench_record_licm(n, [10, 20, 30, 40], (5, 9));
main() -> int = bench_record_licm_n(25);
"#;

const SRC_NESTED_GEN_FRAME: &str = r#"
type GenFrame = { pair: (int, int), stride: int };
bench_nested_frame(n: int) -> int {
  res = loop i { initial .g: GenFrame = { .pair = (0, 2); .stride = 3; }; while i < n;
    (p0, p1) = g.pair; g' = { .pair = (p0 + p1, p1 + g.stride); .stride = g.stride; }; }.g;
  (out, _) = res.pair; out
}
main() -> int = bench_nested_frame(20);
"#;

const SRC_CRYPTOSAFE_BARRIER: &str = r#"
@cryptosafe
crypto_tuple_loop(n: int[1..=32]) -> int {
  res = loop i { initial st: (int, int) = (0, 3); while i < n;
    (a, b) = st; st' = (a + b, b); st' };
  (out, _) = res; out
}
main() -> int = crypto_tuple_loop(10);
"#;

const SRC_FUEL_BARRIER: &str = r#"
@fuel(8)
fuel_tuple_loop(n: int) -> int | #fuelExhausted {
  res = loop i { initial st: (int, int) = (0, 3); while i < n;
    (a, b) = st; st' = (a + b, b); st' };
  (out, _) = res; out
}
main() -> int = fuel_tuple_loop(100) else #fuelExhausted -> 999;
"#;

const SRC_TRAP_ORDER_ELSE: &str = r#"
trap_order_loop(n: int) -> int {
  res = loop i { initial st: (int, int) = (0, 5); while i < n;
    (a, b) = st; q = (100 / (i - 4)) else #divByZero -> 777;
    st' = (a + q + b, b); st' };
  (out, _) = res; out
}
main() -> int = trap_order_loop(10);
"#;

fn count_ops_in_func(
    module: &ZirModule,
    func_name: &str,
    interner: &zed_intern::Interner,
    inside_theta_only: bool,
    pred: impl Fn(&PrimOp) -> bool,
) -> usize {
    let Some(sym) = interner.get(func_name) else {
        return usize::MAX;
    };
    let Some((_, func)) = module.funcs.iter_enumerated().find(|(_, f)| f.name == sym) else {
        return usize::MAX;
    };
    let mut stack = vec![(func.body, false)];
    let mut count = 0usize;
    while let Some((rid, in_theta)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match &node.kind {
                NodeKind::Prim(op) if (!inside_theta_only || in_theta) && pred(op) => count += 1,
                NodeKind::Theta { body } => stack.push((*body, true)),
                NodeKind::Lambda { body, .. } => stack.push((*body, in_theta)),
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    for &br in module.gamma_branches(*branches).unwrap_or(&[]) {
                        stack.push((br, in_theta));
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push((*body, in_theta));
                    for arm in module.else_arms(*arms).unwrap_or(&[]) {
                        stack.push((arm.handler, in_theta));
                    }
                    if let Some(d) = default_arm {
                        stack.push((*d, in_theta));
                    }
                }
                _ => {}
            }
        }
    }
    count
}

fn is_agg_alloc(op: &PrimOp) -> bool {
    matches!(
        op,
        PrimOp::TupleMake | PrimOp::RecordMake | PrimOp::RecordWith(_)
    )
}

fn compile_jit(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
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
    Ok((unit, jit))
}

fn assert_4way_oracle(tag: &str, src: &str, expected: Option<i64>) -> TestRes {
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
    eprintln!(
        "[theta_unpack_licm_pmu] 4-way {tag}: {} ({} B stripped AOT ELF)",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

fn assert_4way_parity_and_ir(
    tag: &str,
    src: &str,
    target_fn: &str,
    expected: i64,
    check_hoisted_len: bool,
) -> TestRes {
    assert_4way_oracle(tag, src, Some(expected))?;
    let (unit, jit) = compile_jit(tag, src, MiddleEndLevel::Release)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let in_theta_aggs = count_ops_in_func(
        &res.residual_module,
        target_fn,
        &unit.interner,
        true,
        is_agg_alloc,
    );
    assert_eq!(in_theta_aggs, 0, "[{tag}] aggs left in Theta({target_fn})");
    if check_hoisted_len {
        let rem_len = count_ops_in_func(
            &res.residual_module,
            target_fn,
            &unit.interner,
            true,
            |op| matches!(op, PrimOp::ArrayLen | PrimOp::BytesLen),
        );
        assert_eq!(rem_len, 0, "[{tag}] len ops left in Theta({target_fn})");
    }
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int();
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] RC leak in JIT");
    assert_eq!(val, Some(expected), "[{tag}] JIT value mismatch");
    Ok(())
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[theta_unpack_licm_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
    let (unit, jit) = compile_jit(tag, src, level)?;
    let sym = unit.interner.get(fn_name).ok_or("missing target symbol")?;
    Ok(check_scaling(tag, 1_000, 5, RtFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = OwnedWord::int(fx.n);
        let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) else {
            assert_eq!(0usize, 1usize, "{tag}: JIT call failed");
            return 0;
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: RC leak");
        black_box(v.cast_unsigned())
    })?)
}

fn count_heap_allocs(
    src: &str,
    fn_name: &str,
    n: i64,
    level: MiddleEndLevel,
) -> Result<u64, Box<dyn Error>> {
    let (unit, jit) = compile_jit("heap_alloc_check", src, level)?;
    let sym = unit.interner.get(fn_name).ok_or("missing sym")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg = OwnedWord::int(n);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
    let allocs = ctx.heap.stats().total_allocs;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in heap alloc check");
    Ok(allocs)
}

#[test]
fn theta_unpack_licm_4way_differential_parity_all_workloads() -> TestRes {
    assert_4way_parity_and_ir(
        "tuple_gen_state",
        SRC_TUPLE_GEN_STATE,
        "bench_tuple_state",
        925,
        false,
    )?;
    assert_4way_parity_and_ir(
        "record_with_licm",
        SRC_RECORD_WITH_LICM,
        "bench_record_licm",
        700,
        true,
    )?;
    assert_4way_parity_and_ir(
        "nested_gen_frame",
        SRC_NESTED_GEN_FRAME,
        "bench_nested_frame",
        610,
        false,
    )?;
    Ok(())
}

#[test]
fn theta_unpack_licm_cryptosafe_fuel_and_trap_order_barriers() -> TestRes {
    let (crypto, _) = compile_jit(
        "crypto_barrier",
        SRC_CRYPTOSAFE_BARRIER,
        MiddleEndLevel::Release,
    )?;
    let res = crypto.residual().ok_or("missing crypto residual")?;
    let crypto_aggs = count_ops_in_func(
        &res.residual_module,
        "crypto_tuple_loop",
        &crypto.interner,
        false,
        is_agg_alloc,
    );
    assert!(crypto_aggs >= 1, "@cryptosafe must preserve TupleMake");

    for (tag, src, expected) in [
        ("crypto_barrier", SRC_CRYPTOSAFE_BARRIER, Some(30)),
        ("fuel_barrier", SRC_FUEL_BARRIER, Some(999)),
        ("trap_order_else", SRC_TRAP_ORDER_ELSE, None),
    ] {
        assert_4way_oracle(tag, src, expected)?;
    }
    Ok(())
}

#[test]
fn pmu_theta_unpack_licm_zero_alloc_1x_to_8x_and_speedup() -> TestRes {
    for (tag, src, fn_name) in [
        (
            "theta_tuple_gen_0B_1k_to_8k",
            SRC_TUPLE_GEN_STATE,
            "bench_tuple_state",
        ),
        (
            "theta_nested_frame_0B_1k_to_8k",
            SRC_NESTED_GEN_FRAME,
            "bench_nested_frame",
        ),
        (
            "theta_record_licm_1k_to_8k",
            SRC_RECORD_WITH_LICM,
            "bench_record_licm_n",
        ),
    ] {
        let rep = run_jit_pmu_scaling(tag, src, fn_name, MiddleEndLevel::Release)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        assert_pmu_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    }

    let r_rel = run_jit_pmu_scaling(
        "theta_tuple_gen_rel_cmp",
        SRC_TUPLE_GEN_STATE,
        "bench_tuple_state",
        MiddleEndLevel::Release,
    )?;
    let r_off = run_jit_pmu_scaling(
        "theta_tuple_gen_opt_off",
        SRC_TUPLE_GEN_STATE,
        "bench_tuple_state",
        MiddleEndLevel::Off,
    )?;
    let speedup = r_off.work_large as f64 / r_rel.work_large.max(1) as f64;
    let rel_1k = count_heap_allocs(
        SRC_TUPLE_GEN_STATE,
        "bench_tuple_state",
        1_000,
        MiddleEndLevel::Release,
    )?;
    let rel_8k = count_heap_allocs(
        SRC_TUPLE_GEN_STATE,
        "bench_tuple_state",
        8_000,
        MiddleEndLevel::Release,
    )?;
    eprintln!(
        "[theta_unpack_licm_pmu] tuple_gen Release vs Off @8k: {} vs {} ({speedup:.2}x), \
         rel_heap_allocs_1k_vs_8k={rel_1k}->{rel_8k} (0/iter)",
        r_rel.work_large, r_off.work_large
    );
    assert_eq!(
        rel_1k, rel_8k,
        "expected O(1) heap allocs (0/iter) in Release"
    );
    assert!(
        r_rel.work_large * 3 < r_off.work_large,
        "expected > 3x speedup"
    );
    Ok(())
}

#[test]
fn pmu_theta_unpack_licm_fail_closed_negative_controls() -> TestRes {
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
            eprintln!("[theta_unpack_licm_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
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
            eprintln!("[theta_unpack_licm_pmu] neg_ctrl_unexpected_alloc: rejected");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
