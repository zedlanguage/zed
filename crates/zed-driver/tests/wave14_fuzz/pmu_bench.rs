//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! and fail-closed negative controls:
//! 1. Quadratic work rejection (`> HARD_LIMIT_RATIO` or `Err`).
//! 2. Sublinear / constant-work LCG rejection (fails `WorkExpectation::Linear`).
//! 3. Allocation polarity (`ExpectZero` / `MustAllocate`) + invalid Zed source rejection.
//! 4. Planted 4-way canonical divergence proving the differential harness fails closed.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::{TestRes, check_canonical_4way_parity};

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
bench_bv_o1(n: int) -> int {
  _ = n;
  x = 1234567;
  bitAnd(bitAnd(x, 65535), 255) + shl(1, 8)
}

bench_sroa_bv_zero_alloc(n: int) -> int {
  res = loop i {
    initial .acc: int = 0;
    initial .cnt: int = 0;
    while i < n;
    m = bitAnd(bitAnd(i * 3 + 7, 1023), 63);
    acc' = (acc + m + (i div 4)) mod 1000003;
    cnt' = cnt + 1;
  };
  res.acc + res.cnt
}

bench_cse_arr_push_linear(n: int) -> int {
  loop i {
    initial .xs: [int] = [];
    initial .acc = 0;
    while i < n;
    l0 = xs.len;
    xs1 = xs.push(i + 1);
    l1 = xs1.len;
    xs' = xs1;
    acc' = acc + (l1 - l0);
  }.acc
}

main() -> int =
  bench_bv_o1(1)
  + bench_sroa_bv_zero_alloc(16)
  + bench_cse_arr_push_linear(8);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave14_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err("Wave 14 PMU workload source had compile errors".into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let syms: Vec<SymId> = names
        .iter()
        .map(|n| {
            unit.interner
                .get(n)
                .ok_or_else(|| format!("missing function `{n}`"))
        })
        .collect::<Result<_, _>>()?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, syms))
}

fn check_report(
    rep: &ScalingReport,
    expect_bytes: BytesExpectation,
    max_work: f64,
    work_exp: Option<WorkExpectation>,
) -> TestRes {
    eprintln!(
        "[wave14-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(expect_bytes)
        .map_err(|e| format!("{}: bytes check failed: {e}", rep.name))?;
    if let Some(exp) = work_exp {
        rep.assert_work(exp)
            .map_err(|e| format!("{}: work expectation failed: {e}", rep.name))?;
    }
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, max_work
        )
        .into());
    }
    Ok(())
}

fn verify_ctx_clean(label: &str, ctx: &RefCell<RtContext>) -> TestRes {
    let c = ctx.borrow();
    if c.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "{label}: ZED_RT_ASSERT_UNIQUE tripped {} times",
            c.heap.unique_poison_trips()
        )
        .into());
    }
    if c.heap.live_objects() != 0 {
        return Err(format!("{label}: live_objects() == {}", c.heap.live_objects()).into());
    }
    Ok(())
}

fn invoke_once(jit: &JitModule, sym: SymId, ctx: &RefCell<RtContext>, arg: &OwnedWord) {
    let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg]);
    if let Ok(w) = out {
        black_box(&w);
        let _ = ctx.borrow_mut().heap.release(w);
    }
}

/// Runs Wave 14 Core-0 PMU scaling benchmarks and all fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_bv_o1",
            "bench_sroa_bv_zero_alloc",
            "bench_cse_arr_push_linear",
        ],
    )?;
    let (bv_o1_sym, sroa_zero_sym, arr_alloc_sym) = (syms[0], syms[1], syms[2]);

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    let o1_rep = check_scaling(
        "wave14_bv_o1_const_fold",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            for _ in 0..256 {
                invoke_once(&jit, bv_o1_sym, &ctx, arg);
            }
        },
    )?;
    verify_ctx_clean("wave14_bv_o1_const_fold", &ctx)?;
    check_report(
        &o1_rep,
        BytesExpectation::ExpectZero,
        O1_MAX_RATIO,
        Some(WorkExpectation::Sublinear {
            max_ratio: O1_MAX_RATIO,
        }),
    )?;

    let zero_rep = check_scaling(
        "wave14_sroa_bv_zero_alloc_1x_to_8x",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit, sroa_zero_sym, &ctx, arg),
    )?;
    verify_ctx_clean("wave14_sroa_bv_zero_alloc_1x_to_8x", &ctx)?;
    check_report(
        &zero_rep,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        Some(WorkExpectation::Linear { min_ratio: 5.0 }),
    )?;

    let alloc_rep = check_scaling_allocating(
        "wave14_cse_arr_push_linear_1x_to_8x",
        256,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit, arr_alloc_sym, &ctx, arg),
    )?;
    verify_ctx_clean("wave14_cse_arr_push_linear_1x_to_8x", &ctx)?;
    check_report(
        &alloc_rep,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        Some(WorkExpectation::Linear { min_ratio: 4.0 }),
    )?;

    run_fail_closed_negative_controls()
}

fn run_fail_closed_negative_controls() -> TestRes {
    // 1. Quadratic negative control: must exceed HARD_LIMIT_RATIO or return Err.
    let quad_res = check_scaling(
        "wave14_neg_quad",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s);
        },
    );
    if let Ok(rep) = quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_quad failed: ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 2. Sublinear / constant-work LCG negative control: LLVM cannot fold the LCG,
    //    and it must fail `WorkExpectation::Linear { min_ratio: 3.0 }`.
    let sub_rep = check_scaling(
        "wave14_neg_sub_lcg",
        SCALE_SMALL_N,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..512_usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )?;
    if sub_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
        .is_ok()
    {
        return Err(format!(
            "neg_sub_lcg failed: constant LCG unexpectedly passed Linear(3.0): {:.2}x",
            sub_rep.work_ratio
        )
        .into());
    }

    // 3. Allocation polarity negative controls + invalid Zed source rejection.
    let alloc_rep = check_scaling_allocating(
        "wave14_neg_expect_zero_on_alloc",
        1_024,
        SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("neg_alloc failed: allocating closure passed ExpectZero".into());
    }

    let zero_rep = check_scaling(
        "wave14_neg_must_alloc_on_zero",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s);
        },
    )?;
    if zero_rep
        .assert_bytes(BytesExpectation::MustAllocate)
        .is_ok()
    {
        return Err("neg_zero failed: zero-alloc closure passed MustAllocate".into());
    }

    let bad_unit = compile_source_with_mode(
        "wave14_neg_invalid.zed",
        "main() -> int = undefined_wave14_symbol + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }

    // 4. Planted 4-way canonical divergence: proves the differential harness fails closed.
    let planted =
        check_canonical_4way_parity("wave14_neg_planted_divergence", "42", "42", "43", "42");
    if planted.is_ok() {
        return Err(
            "neg_planted_divergence failed: harness accepted mismatched post-PE output".into(),
        );
    }
    Ok(())
}
