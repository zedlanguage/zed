//! Family F (12 mega-interaction programs) + Core-0 Hardware-PMU `1x -> 8x`
//! scaling (`RetiredInstructions <= 9.0x`, `0 -> 0 B` heap, `O(1) <= 1.5x`) and
//! BOTH fail-closed negative controls (`WorkLimitExceeded` on `O(n^2)` with
//! `black_box`, `UnexpectedAllocation` on `ExpectZero`).

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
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
    FamilySummary, SeededRng, TestRes, assert_4way_program, assert_elf_and_zero_leaks,
};

const WAVE2_PMU_KERNEL_SRC: &str = r#"
local energy(x: f64, y: f64) -> f64 = 0.25 * (x * x - 1.0) * (x * x - 1.0) + 0.5 * y * y;

hot_mix(i: int, acc: int) -> int {
  a = i + acc;
  b = a * 3 + 7;
  if b > 1000000 { b - 999983 } else { b + 13 }
}

bench_wave2_linear(n: int[0..=200000]) -> int {
  res = loop i {
    initial .acc = 0;
    initial .x = 0.5;
    while i < n;
    (gx, _) = grad(energy, x, 0.5);
    nx = x - 0.001 * gx;
    h = hot_mix(i, acc);
    acc' = (acc + h) mod 1000003;
    x' = nx;
  };
  if res.x > 0.0 then res.acc else res.acc + 1
}

bench_wave2_o1(n: int[0..=200000]) -> int {
  (gx, _) = grad(energy, 0.5, 0.25);
  h = hot_mix(n mod 997, 17);
  if gx > 0.0 then h else h + 1
}

main() -> int = bench_wave2_linear(16) + bench_wave2_o1(16);
"#;

fn build_mega_program(iters: usize, seed: usize, with_cold_siblings: bool) -> String {
    let mut s = String::with_capacity(if with_cold_siblings { 7500 } else { 2400 });
    if with_cold_siblings {
        for c in 0..85 {
            let _ = writeln!(s, "cold_{c}(x: int) -> int = (x * 3 + {c}) mod 997;");
        }
    }
    let _ = writeln!(
        s,
        r#"
struct Frame14 grammar {{
  magic: u16 with endian(#big)
  seq: u32 with endian(#little)
  ts: u64 with endian(#big)
}}

struct StateBox {{ seq: int, weights: [f64], tag: Utf8String }}

local loss(x: f64, y: f64) -> f64 = 0.25 * (x * x - 1.0) * (x * x - 1.0) + 0.5 * y * y;

@cryptosafe
guard_step(x: f64) -> f64 {{
  (gx, _) = grad(loss, x, 0.25);
  x - 0.01 * gx
}}

make_weights(n: int) -> [f64] = loop i {{
  initial .xs: [f64] = [];
  while i < n;
  v = if (i mod 2) == 0 then 1.25 else -0.5;
  xs' = xs.push(v);
}}.xs;

dot_w(a: [f64], n: int) -> f64 = loop k {{
  initial .s = -0.0;
  while k < n;
  va = a[k] else #outOfBounds -> 0.0;
  s' = s + va * va;
}}.s;

recycle_state(ws: [f64], label: Utf8String, seq: int) -> StateBox {{
  StateBox(seq: seq, weights: ws, tag: label ++ "!")
}}

main() -> int {{
  ws = make_weights({iters} + 3);
  utf = "é🚀αβγ";
  res = loop i {{
    initial .acc = {seed};
    initial .x = 0.5;
    initial .box = StateBox(seq: 0, weights: ws, tag: "s");
    while i < {iters};
    (gx, _) = grad(loss, x, 0.5);
    nx = guard_step(x - 0.005 * gx);
    raw = Frame14(magic: 0x5A4C, seq: i + {seed}, ts: i * 1000 + 3).serializeBytes;
    pkt = Frame14.parseBytes(raw) else #syntaxError(_) -> Frame14(magic: 0, seq: 0, ts: 0);
    sb = raw[i mod 16] else #outOfBounds -> 7;
    ub = utf.byte_at(i mod 12) else #outOfBounds -> 11;
    nb = recycle_state(box.weights, box.tag, pkt.seq);
    d = dot_w(nb.weights, {iters} + 3);
    di = if d > 0.0 then 1 else 0;
    acc' = (acc + pkt.seq + sb + ub + di + nb.tag.len) mod 1000003;
    x' = nx;
    box' = nb;
  }};
  res.acc + res.box.seq
}}"#
    );
    s
}

/// Runs 12 deterministic seeded Family F mega-interaction programs exercising
/// all 6 Wave 2 optimization & soundness waves simultaneously in single units.
pub fn run_family_f(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for idx in 0..12 {
        let tag = format!("wave2_fam_f_{idx:02}");
        let iters = 3 + (idx % 5) * 2;
        let seed = 1 + rng.gen_range(101);
        let with_cold = idx == 0 || idx == 6 || idx == 11;
        let src = build_mega_program(iters, seed, with_cold);
        let rep = assert_4way_program(&tag, &src)?;
        let elf_bytes = if idx % 3 == 0 || with_cold {
            assert_elf_and_zero_leaks(&tag, &src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf_bytes);
    }
    Ok(summary)
}

fn compile_wave2_jit(tag: &str, src: &str) -> Result<(JitModule, FuncId, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let lin_sym = unit.interner.get("bench_wave2_linear").ok_or("no linear")?;
    let o1_sym = unit.interner.get("bench_wave2_o1").ok_or("no o1")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    let lin_id = jit
        .func_by_name(lin_sym)
        .ok_or("missing bench_wave2_linear")?;
    let o1_id = jit.func_by_name(o1_sym).ok_or("missing bench_wave2_o1")?;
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
    assert_eq!(guard.heap.live_objects(), 0, "PMU hot loop leaked objects");
    Ok(val)
}

fn run_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "neg_ctrl_wave2_quadratic",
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
            eprintln!("[PMU] neg_ctrl_wave2_quadratic: rejected at {ratio:.2}x (PASS)");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_wave2_unexpected_alloc",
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
                "[PMU] neg_ctrl_wave2_unexpected_alloc: rejected UnexpectedAllocation (PASS)"
            );
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}

/// Core-0 Hardware-PMU `1x -> 8x` scaling (`RetiredInstructions`, `0 -> 0 B` heap)
/// plus BOTH fail-closed negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`).
pub fn run_core0_hw_pmu_suite() -> TestRes {
    assert_4way_program("wave2_pmu_kernel_4way", WAVE2_PMU_KERNEL_SRC)?;
    let (jit, lin_fid, o1_fid) = compile_wave2_jit("wave2_pmu_kernel", WAVE2_PMU_KERNEL_SRC)?;

    let lin = check_scaling(
        "linear_wave2_0B_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let r = call_i64_fn(&jit, lin_fid, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(r, -1, "linear kernel failed");
            black_box(r)
        },
    )?;
    lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(&lin, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] linear_wave2_0B_256_to_2048: metric={:?} work={:.2}x ({} -> {}), bytes={} -> {} B",
        lin.metric,
        lin.work_ratio,
        lin.work_small,
        lin.work_large,
        lin.bytes_small,
        lin.bytes_large
    );

    let o1 = check_scaling(
        "o1_wave2_guard_0B_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let r = call_i64_fn(&jit, o1_fid, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(r, -1, "o1 kernel failed");
            black_box(r)
        },
    )?;
    o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&o1, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] o1_wave2_guard_0B_256_to_2048: metric={:?} work={:.2}x ({} -> {}), bytes={} -> {} B",
        o1.metric, o1.work_ratio, o1.work_small, o1.work_large, o1.bytes_small, o1.bytes_large
    );

    run_negative_controls()
}
