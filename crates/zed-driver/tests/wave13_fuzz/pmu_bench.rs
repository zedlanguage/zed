//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! and all 3 fail-closed negative controls (quadratic work rejection, LCG sublinear
//! rejection, and `BytesExpectation::{ExpectZero, MustAllocate}` + invalid Zed source).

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

use super::harness::TestRes;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
local A64_LOGIC = {
  #bic -> 1,
  #orn -> 2,
  #eon -> 3,
};

local INT_CODES = {
  0 -> 10,
  1 -> 20,
  2 -> 30,
  3 -> 40,
};

local HTTP_METHODS = {
  "GET" -> 1,
  "POST" -> 2,
};

type LogicOp = #bic | #orn | #eon;

pick_logic(i: int) -> LogicOp = match i mod 3 {
  0 -> #bic,
  1 -> #orn,
  _ -> #eon,
};

bench_ascii_nfc_o1(s: Utf8String) -> int {
  if s::nfc == s && s::nfd == s then s.len else 0
}

bench_total_const_map_o1(n: int) -> int {
  _ = n;
  A64_LOGIC[#eon] + HTTP_METHODS["POST"] + INT_CODES[3]
}

bench_block_method_and_map_loop(n: int) -> int {
  m_logic = A64_LOGIC;
  m_int = INT_CODES;
  scale = 3;
  int.mix(delta: int) -> int = (this + delta * scale) mod 1000003;
  loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    v = m_logic[pick_logic(i)] + m_int[i mod 4];
    acc' = acc.mix(v);
    i' = i + 1;
  }.acc
}

comb_remap(a: int, b: int) -> int = a * 5 + b;

bench_unicode_nfkd_and_remap(n: int) -> int {
  base = "cafe\u{0301} \u{FB01}le \u{D55C}";
  loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    u = base::nfkd;
    m = { 1 -> i, 2 -> i + 1, 3 -> u.len, 4 -> i + 2 };
    g = (m as k -> v into (k mod 2) -> v >< comb_remap) else #empty -> m;
    g0 = g[0] else #notFound -> 0;
    g1 = g[1] else #notFound -> 0;
    acc' = acc + g0 + g1;
    i' = i + 1;
  }.acc
}

main() -> int =
  bench_ascii_nfc_o1("zedpl_ascii_zero_copy_fast_path_0123456789")
  + bench_total_const_map_o1(1)
  + bench_block_method_and_map_loop(8)
  + bench_unicode_nfkd_and_remap(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave13_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err("PMU workload source had compile errors".into());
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
        "[wave13-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

/// Runs all Wave 13 Core-0 PMU scaling benchmarks and all 3 fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_ascii_nfc_o1",
            "bench_total_const_map_o1",
            "bench_block_method_and_map_loop",
            "bench_unicode_nfkd_and_remap",
        ],
    )?;
    let (ascii_sym, map_o1_sym, loop_zero_sym, alloc_sym) = (syms[0], syms[1], syms[2], syms[3]);

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    let ascii_str = ctx
        .borrow_mut()
        .heap
        .alloc_rope_str_owned("zedpl_ascii_zero_copy_fast_path_0123456789")?;
    let ascii_o1 = check_scaling(
        "wave13_unicode_ascii_nfc_o1",
        SCALE_SMALL_N,
        SAMPLES,
        |_n| (),
        |()| {
            for _ in 0..256 {
                invoke_once(&jit, ascii_sym, &ctx, &ascii_str);
            }
        },
    )?;
    ctx.borrow_mut().heap.release(ascii_str)?;
    verify_ctx_clean("wave13_unicode_ascii_nfc_o1", &ctx)?;
    check_report(
        &ascii_o1,
        BytesExpectation::ExpectZero,
        O1_MAX_RATIO,
        Some(WorkExpectation::Sublinear {
            max_ratio: O1_MAX_RATIO,
        }),
    )?;

    let map_o1 = check_scaling(
        "wave13_total_const_map_o1",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            for _ in 0..256 {
                invoke_once(&jit, map_o1_sym, &ctx, arg);
            }
        },
    )?;
    verify_ctx_clean("wave13_total_const_map_o1", &ctx)?;
    check_report(
        &map_o1,
        BytesExpectation::ExpectZero,
        O1_MAX_RATIO,
        Some(WorkExpectation::Sublinear {
            max_ratio: O1_MAX_RATIO,
        }),
    )?;

    let zero_loop = check_scaling(
        "wave13_block_method_and_map_loop_zero_alloc",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit, loop_zero_sym, &ctx, arg),
    )?;
    verify_ctx_clean("wave13_block_method_and_map_loop_zero_alloc", &ctx)?;
    check_report(
        &zero_loop,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        Some(WorkExpectation::Linear { min_ratio: 5.0 }),
    )?;

    let alloc_loop = check_scaling_allocating(
        "wave13_unicode_nfkd_and_remap_linear",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit, alloc_sym, &ctx, arg),
    )?;
    verify_ctx_clean("wave13_unicode_nfkd_and_remap_linear", &ctx)?;
    check_report(
        &alloc_loop,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        Some(WorkExpectation::Linear { min_ratio: 4.0 }),
    )?;

    run_fail_closed_negative_controls()
}

fn run_fail_closed_negative_controls() -> TestRes {
    // 1. Quadratic negative control: must exceed HARD_LIMIT_RATIO or return Err.
    let quad_res = check_scaling(
        "wave13_neg_quad",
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
        "wave13_neg_sub_lcg",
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
        "wave13_neg_expect_zero_on_alloc",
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
        "wave13_neg_must_alloc_on_zero",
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
        "wave13_neg_invalid.zed",
        "main() -> int = undefined_wave13_symbol + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }
    Ok(())
}
