//! Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`,
//! `RetiredInstructions`, `0 -> 0 B` heap, `O(1) <= 1.5x`) plus fail-closed
//! negative controls (planted 4-way oracle divergence, `WorkLimitExceeded` on
//! `O(n^2)`, and `UnexpectedAllocation` on `ExpectZero`).

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, WorkExpectation, assert_bytes_ratio, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{CompileConfig, MiddleEndLevel, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::{
    TestRes, assert_4way_program, assert_elf_unique_and_zero_leaks, assert_planted_divergence_fails,
};

const WAVE13_PMU_KERNEL_SRC: &str = r#"
local OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3, #div <-> 4 };

struct StateRec { acc: int, weight: f64, tag: #ok | #warn }

bench_wave13_linear(n: int[0..=200000]) -> int {
  fused = (0..<n)
    .where(x -> (x mod 3) != 0)
    .map(x -> ((x * 7 + 5) mod 1009) + 1)
    .fold(0, (a, v) -> (a + v) mod 1000003);
  res = loop i {
    initial .st: StateRec = StateRec(acc: fused, weight: 0.5, tag: #ok);
    while i < n;
    op = match i mod 4 { 0 -> #add, 1 -> #sub, 2 -> #mul, _ -> #div };
    code = OPS[op];
    back = match OPS.inv[code] { #add -> 1, #sub -> 2, #mul -> 3, #div -> 4 };
    nt: #ok | #warn = if back > 2 { #warn } else { #ok };
    st' = st with { acc = (st.acc + back) mod 1000003, weight = st.weight + 0.25, tag = nt };
  };
  bonus = match res.st.tag { #ok -> 1, #warn -> 2 };
  if res.st.weight > 0.0 then res.st.acc + bonus else res.st.acc
}

bench_wave13_o1(n: int[0..=200000]) -> int {
  op = match n mod 4 { 0 -> #add, 1 -> #sub, 2 -> #mul, _ -> #div };
  code = OPS[op];
  back = match OPS.inv[code] { #add -> 10, #sub -> 20, #mul -> 30, #div -> 40 };
  code + back
}

main() -> int = bench_wave13_linear(32) + bench_wave13_o1(32);
"#;

fn compile_wave13_jit(tag: &str, src: &str) -> Result<(JitModule, FuncId, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual module")?;
    let lin_sym = unit
        .interner
        .get("bench_wave13_linear")
        .ok_or("missing bench_wave13_linear sym")?;
    let o1_sym = unit
        .interner
        .get("bench_wave13_o1")
        .ok_or("missing bench_wave13_o1 sym")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    let lin_id = jit
        .func_by_name(lin_sym)
        .ok_or("missing bench_wave13_linear func")?;
    let o1_id = jit
        .func_by_name(o1_sym)
        .ok_or("missing bench_wave13_o1 func")?;
    Ok((jit, lin_id, o1_id))
}

fn call_i64_fn(
    jit: &JitModule,
    fid: FuncId,
    ctx: &RefCell<RtContext>,
    arg: i64,
) -> Result<i64, Box<dyn Error>> {
    let mut guard = ctx.borrow_mut();
    let arg_w = OwnedWord::int(arg);
    let out = jit.call_func_owned(fid, &mut guard, &[&arg_w])?;
    let val = out.as_int().unwrap_or(0);
    if guard.heap.live_objects() != 0 {
        return Err(format!("PMU hot loop leaked {} objects", guard.heap.live_objects()).into());
    }
    Ok(val)
}

fn run_negative_controls() -> TestRes {
    assert_planted_divergence_fails()?;

    let neg_quad = check_scaling(
        "neg_ctrl_wave13_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[PMU] neg_ctrl_wave13_quadratic: rejected at {ratio:.2}x (PASS)");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_wave13_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(black_box(i as u64));
            }
            black_box(v)
        },
    )?;
    match assert_bytes_ratio(&alloc_rep, BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!(
                "[PMU] neg_ctrl_wave13_unexpected_alloc: rejected UnexpectedAllocation (PASS)"
            );
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}

/// Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.
pub fn run_core0_hw_pmu_suite() -> TestRes {
    assert_4way_program("wave13_pmu_kernel_4way", WAVE13_PMU_KERNEL_SRC)?;
    let _ = assert_elf_unique_and_zero_leaks("wave13_pmu_kernel_elf", WAVE13_PMU_KERNEL_SRC)?;
    let (jit, lin_fid, o1_fid) = compile_wave13_jit("wave13_pmu_kernel", WAVE13_PMU_KERNEL_SRC)?;

    let lin = check_scaling(
        "linear_wave13_0B_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let r = call_i64_fn(&jit, lin_fid, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(r, -1, "linear wave13 kernel failed");
            black_box(r)
        },
    )?;
    lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(&lin, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] linear_wave13_0B_256_to_2048: metric={:?} work={:.2}x ({} -> {}), bytes={} -> {} B",
        lin.metric,
        lin.work_ratio,
        lin.work_small,
        lin.work_large,
        lin.bytes_small,
        lin.bytes_large
    );

    let o1 = check_scaling(
        "o1_wave13_bimap_0B_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let r = call_i64_fn(&jit, o1_fid, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(r, -1, "o1 wave13 kernel failed");
            black_box(r)
        },
    )?;
    o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&o1, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] o1_wave13_bimap_0B_256_to_2048: metric={:?} work={:.2}x ({} -> {}), bytes={} -> {} B",
        o1.metric, o1.work_ratio, o1.work_small, o1.work_large, o1.bytes_small, o1.bytes_large
    );

    run_negative_controls()
}
