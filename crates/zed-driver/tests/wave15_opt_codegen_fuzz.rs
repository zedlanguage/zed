//! Wave 15 Adversarial 4-Way Differential SMT Fuzzer (`#158`-`#166` compiler & codegen passes):
//! 160 deterministic pure-Zed programs across 8 targeted families verifying
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `debug_bytes == 0`,
//! `0` RPATHs, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`, and `live_objects() == 0`,
//! plus Core-0 hardware-PMU `1x -> 8x` scaling and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

mod wave15_fuzz;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::JitModule;
use zed_driver::MiddleEndLevel;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use wave15_fuzz::gen_a::{
    gen_f1_nan_sink, gen_f2_bounds_elim, gen_f3_inliner_cold_else, gen_f4_int64_overflow,
};
use wave15_fuzz::gen_b::{
    gen_f5_cse_record_len, gen_f6_simd_remainders, gen_f7_clif_peephole, gen_f8_gamma_perceus,
};
use wave15_fuzz::{
    TestRes, assert_negative_controls, assert_pmu_linear, assert_pmu_o1, compile_jit_fn,
    run_family_cases,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

#[test]
fn wave15_f1_nan_sink_20() -> TestRes {
    run_family_cases("w15_f1_nan", 0x1580_0001, gen_f1_nan_sink)
}

#[test]
fn wave15_f2_bounds_elim_20() -> TestRes {
    run_family_cases("w15_f2_bce", 0x1590_0002, gen_f2_bounds_elim)
}

#[test]
fn wave15_f3_inliner_cold_else_20() -> TestRes {
    run_family_cases("w15_f3_inl", 0x1600_0003, gen_f3_inliner_cold_else)
}

#[test]
fn wave15_f4_int64_overflow_20() -> TestRes {
    run_family_cases("w15_f4_i64", 0x1610_0004, gen_f4_int64_overflow)
}

#[test]
fn wave15_f5_cse_record_len_20() -> TestRes {
    run_family_cases("w15_f5_cse", 0x1620_0005, gen_f5_cse_record_len)
}

#[test]
fn wave15_f6_simd_remainders_20() -> TestRes {
    run_family_cases("w15_f6_simd", 0x1630_0006, gen_f6_simd_remainders)
}

#[test]
fn wave15_f7_clif_peephole_20() -> TestRes {
    run_family_cases("w15_f7_clif", 0x1640_0007, gen_f7_clif_peephole)
}

#[test]
fn wave15_f8_gamma_perceus_20() -> TestRes {
    run_family_cases("w15_f8_rc", 0x1660_0008, gen_f8_gamma_perceus)
}

const PMU_KERNELS_SRC: &str = r#"
type State = { px: int, vx: int, bias: int };

step_state(s: State) -> State = {
  .px = s.px + s.vx + s.bias;
  .vx = s.vx + 1;
  .bias = s.bias;
};

bench_zero_alloc_fused(n: int) -> int {
  st = loop i {
    initial .s: State = { .px = 0; .vx = 1; .bias = 3; };
    while i < n;
    s' = step_state(s);
  }.s;
  masked = loop i {
    initial .acc = 0;
    while i < n;
    lo = bitAnd(i, 1023);
    hi = bitAnd(shr(i, 4), 255);
    acc' = bitXor(bitOr((acc + lo * 3 - hi + abs(-hi) + 0) * 1, 0), 0);
  }.acc;
  st.px + masked
}

bench_f64_horner_zero_alloc(n: int) -> f64 = loop i {
  initial .acc = 0.0;
  while i < n;
  x = f64(i) * 0.001 + 0.25;
  p = (((0.125 * x - 0.5) * x + 1.25) * x - 0.75) * x + 1.0;
  acc' = acc + p;
}.acc;

bench_o1_const_probe(n: int) -> int {
  a = bitAnd(n, 255);
  b = bitXor(bitOr((a + 0) * 1, 0), 0);
  b + (a * 3 - a * 2)
}

bench_alloc_gamma_linear(n: int) -> int {
  xs = loop i {
    initial out: [int] = [];
    while i < n;
    v = if (i mod 2) == 0 { i * 3 + 1 } else { i * 5 - 1 };
    out' = out.push(v);
    out'
  };
  xs.len
}

main() -> int = bench_zero_alloc_fused(32) + bench_o1_const_probe(32) + bench_alloc_gamma_linear(16);
"#;

fn run_jit_int(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let a = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&a]);
    assert!(out.is_ok());
    if let Ok(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn wave15_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let lv = MiddleEndLevel::Release;
    let (j_fused, f_fused) =
        compile_jit_fn("w15_fused", PMU_KERNELS_SRC, lv, "bench_zero_alloc_fused")?;
    let (j_f64, f_f64) = compile_jit_fn(
        "w15_f64",
        PMU_KERNELS_SRC,
        lv,
        "bench_f64_horner_zero_alloc",
    )?;
    let (j_o1, f_o1) = compile_jit_fn("w15_o1", PMU_KERNELS_SRC, lv, "bench_o1_const_probe")?;
    let (j_alloc, f_alloc) =
        compile_jit_fn("w15_alloc", PMU_KERNELS_SRC, lv, "bench_alloc_gamma_linear")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_fused = check_scaling(
        "w15_fused_zero_alloc",
        512,
        5,
        |n| n as i64,
        |&n| {
            run_jit_int(&j_fused, f_fused, &mut ctx, n);
        },
    )?;
    assert_pmu_linear(&r_fused, BytesExpectation::ExpectZero, WORK_CAP, WORK_CAP)?;

    let r_f64 = check_scaling(
        "w15_f64_horner_zero_alloc",
        512,
        5,
        |n| n as i64,
        |&n| {
            run_jit_int(&j_f64, f_f64, &mut ctx, n);
        },
    )?;
    assert_pmu_linear(&r_f64, BytesExpectation::ExpectZero, WORK_CAP, WORK_CAP)?;

    let r_o1 = check_scaling(
        "w15_o1_const_probe",
        512,
        5,
        |n| n as i64,
        |&n| {
            run_jit_int(&j_o1, f_o1, &mut ctx, n);
        },
    )?;
    assert_pmu_o1(&r_o1, 1.5)?;

    let r_alloc = check_scaling_allocating(
        "w15_gamma_alloc_linear",
        256,
        5,
        |n| n as i64,
        |&n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            run_jit_int(&j_alloc, f_alloc, &mut c, n);
        },
    )?;
    assert_pmu_linear(
        &r_alloc,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    assert_negative_controls(&r_fused, &r_alloc)
}
