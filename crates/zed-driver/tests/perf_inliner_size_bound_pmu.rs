//! Caller-growth-bounded inliner & cold-branch no-inline guard verification:
//! - Bounded ZIR / `< 1 MB` stripped AOT ELF on deep multi-call physics-style programs
//! - Cold `else` error-arm no-inline guard (multi-node fallback helper stays out-of-line)
//! - Preserved hot-loop SROA & leaf inlining (`0` aggregate allocs in `Theta`, speedup vs `--opt off`)
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
//! - Core-0 Hardware-PMU `1x -> 8x` scaling + all 3 fail-closed negative controls (`neg_super`,
//!   `neg_sub` with LCG, `neg_alloc`).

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

/// Deep multi-call rigid-body physics-style program combining:
/// 1. Repeated calls to multi-node impulse/contact helpers (stresses per-caller growth cap).
/// 2. Cold `else #divByZero` error-handling arm calling a multi-node recovery helper.
/// 3. Hot `Theta` loop calling a small tuple-returning SROA helper (must remain inlined!).
const SRC_PHYSICS_BOUNDED_INLINER: &str = r#"
type Body = { px: int, vx: int, mass: int };

cold_recover(x: int, k: int) -> int {
  a = (x * 3 + k) + 7;
  b = (a * 5 - x) + 11;
  c = (b + a * 2) - k;
  d = (c * 3 + b) - 13;
  e = (d + c - a) + 17;
  f = (e * 2 + d) - b;
  g = (f + e - c) + 19;
  g + f
}

impulse_pair(p: int, v: int, m: int) -> int {
  t0 = (p * 3 + v * 5) - m;
  t1 = (t0 + p * 2) - (v * 3) + 7;
  t2 = (t1 * 2 + t0) - (m * 4) + 11;
  t3 = (t2 - t1 + p) + (v * 2) - 5;
  t4 = (t3 + t2 - t0) + (m * 3) + 13;
  t5 = (t4 * 2 - t3) + (t1 + p) - 9;
  t6 = (t5 + t4 - t2) + (v + m) + 17;
  t6 + t5
}

giant_contact_solver(seed: int) -> int {
  s0 = impulse_pair(seed, seed + 1, 3);
  s1 = impulse_pair(s0, seed + 2, 5);
  s2 = impulse_pair(s1, s0 + 3, 7);
  s3 = impulse_pair(s2, s1 + 4, 3);
  s4 = impulse_pair(s3, s2 + 5, 5);
  s5 = impulse_pair(s4, s3 + 6, 7);
  s6 = impulse_pair(s5, s4 + 7, 3);
  s7 = impulse_pair(s6, s5 + 8, 5);
  s8 = impulse_pair(s7, s6 + 9, 7);
  s9 = impulse_pair(s8, s7 + 10, 3);
  s10 = impulse_pair(s9, s8 + 11, 5);
  s11 = impulse_pair(s10, s9 + 12, 7);
  s12 = impulse_pair(s11, s10 + 13, 3);
  s13 = impulse_pair(s12, s11 + 14, 5);
  s14 = impulse_pair(s13, s12 + 15, 7);
  s15 = impulse_pair(s14, s13 + 16, 3);
  q = (s15 / (seed + 1)) else #divByZero -> cold_recover(s15, seed);
  q + (s15 mod 97)
}

step_body_pair(px: int, vx: int, grav: int) -> (int, int) = (px + vx, vx + grav);

bench_physics_sroa(n: int) -> int {
  res = loop i { initial st: (int, int) = (0, 2); while i < n;
    (px, vx) = st;
    st' = step_body_pair(px, vx, 3);
    st' };
  (out_px, _) = res;
  out_px
}

main() -> int = (giant_contact_solver(4) mod 1000) + bench_physics_sroa(20);
"#;

/// Hot `Theta` loop with record-returning helper to prove SROA + leaf inlining
/// speedup is 100% preserved under the tightened per-caller growth cap.
const SRC_HOT_RECORD_SROA: &str = r#"
type State = { acc: int, vel: int, bias: int };

advance_state(st: State) -> State = {
  .acc = st.acc + st.vel + st.bias;
  .vel = st.vel + 1;
  .bias = st.bias;
};

bench_record_sroa(n: int) -> int {
  loop i { initial .st: State = { .acc = 0; .vel = 1; .bias = 5; }; while i < n;
    st' = advance_state(st);
  }.st.acc
}

main() -> int = bench_record_sroa(25);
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

fn count_total_func_nodes(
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
    let mut total = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        total += reg.nodes.len();
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match &node.kind {
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(*body),
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => stack.extend_from_slice(module.gamma_branches(*branches).unwrap_or(&[])),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(*body);
                    for arm in module.else_arms(*arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(*d);
                    }
                }
                _ => {}
            }
        }
    }
    total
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
        "[inliner_size_bound_pmu] 4-way {tag}: {} ({} B stripped AOT ELF)",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[inliner_size_bound_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

#[test]
fn inliner_size_bound_4way_parity_and_bounded_zir_growth() -> TestRes {
    assert_4way_oracle("physics_bounded_inliner", SRC_PHYSICS_BOUNDED_INLINER, None)?;
    assert_4way_oracle("hot_record_sroa", SRC_HOT_RECORD_SROA, Some(450))?;

    let (unit, jit) = compile_jit(
        "physics_bounded_inliner",
        SRC_PHYSICS_BOUNDED_INLINER,
        MiddleEndLevel::Release,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let solver_nodes =
        count_total_func_nodes(&res.residual_module, "giant_contact_solver", &unit.interner);
    eprintln!("[inliner_size_bound_pmu] giant_contact_solver residual ZIR nodes = {solver_nodes}");
    assert!(
        solver_nodes <= 900,
        "giant_contact_solver expanded beyond per-caller cap: {solver_nodes} nodes"
    );

    let theta_aggs = count_ops_in_func(
        &res.residual_module,
        "bench_physics_sroa",
        &unit.interner,
        true,
        is_agg_alloc,
    );
    assert_eq!(
        theta_aggs, 0,
        "hot Theta tuple helper must still inline + SROA"
    );

    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT");
    Ok(())
}

#[test]
fn pmu_inliner_size_bound_preserved_sroa_1x_to_8x_and_speedup() -> TestRes {
    for (tag, src, fn_name) in [
        (
            "inliner_physics_sroa_0B_1k_to_8k",
            SRC_PHYSICS_BOUNDED_INLINER,
            "bench_physics_sroa",
        ),
        (
            "inliner_record_sroa_0B_1k_to_8k",
            SRC_HOT_RECORD_SROA,
            "bench_record_sroa",
        ),
    ] {
        let rep = run_jit_pmu_scaling(tag, src, fn_name, MiddleEndLevel::Release)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        assert_pmu_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    }

    let r_rel = run_jit_pmu_scaling(
        "inliner_sroa_rel_cmp",
        SRC_HOT_RECORD_SROA,
        "bench_record_sroa",
        MiddleEndLevel::Release,
    )?;
    let r_off = run_jit_pmu_scaling(
        "inliner_sroa_off_cmp",
        SRC_HOT_RECORD_SROA,
        "bench_record_sroa",
        MiddleEndLevel::Off,
    )?;
    let speedup = r_off.work_large as f64 / r_rel.work_large.max(1) as f64;
    eprintln!(
        "[inliner_size_bound_pmu] record_sroa Release vs Off @8k: {} vs {} ({speedup:.2}x)",
        r_rel.work_large, r_off.work_large
    );
    assert!(
        r_rel.work_large * 2 < r_off.work_large,
        "expected > 2x speedup from preserved hot-loop inlining + SROA"
    );
    Ok(())
}

#[test]
fn pmu_inliner_size_bound_fail_closed_negative_controls() -> TestRes {
    // 1. neg_super: O(n^2) rejected by work cap.
    let quad = check_scaling(
        "neg_super_quadratic_256_to_2048",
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
            eprintln!("[inliner_size_bound_pmu] neg_super: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. neg_sub: O(1) LCG loop rejected by Linear expectation (LCG prevents LLVM folding).
    let flat = check_scaling(
        "neg_sub_lcg_constant",
        1_000,
        3,
        |n| n,
        |&_n| {
            let mut s = 1u64;
            for i in 0..256usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        flat.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_err(),
        "expected Linear expectation to reject O(1) LCG workload (ratio={:.2}x)",
        flat.work_ratio
    );

    // 3. neg_alloc: unexpected heap allocation rejected by ExpectZero.
    let alloc_rep = check_scaling(
        "neg_alloc_unexpected_vec",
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
            eprintln!("[inliner_size_bound_pmu] neg_alloc: rejected");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
