//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! proving `RC == 1` in-place reuse under generalized `else _ -> xs` outcome-disjoint
//! restitution stays `O(n)` instructions & `O(1)` heap allocations (NOT `O(n^2)`),
//! with `ZED_RT_ASSERT_UNIQUE=1` (`unique_poison_trips() == 0`, `live_objects() == 0`)
//! and fail-closed negative controls (Rust & Zed `O(n^2)` rejection, LCG sublinear
//! rejection, `BytesExpectation` polarity checks, and invalid Zed rejection).

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::TestRes;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_HEAP_MAX_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
make_vec_n(k: int, acc: Vec(int)) -> Vec(int) =
    if k <= 0 { acc } else { make_vec_n(k - 1, acc.push(k)) };

loop_wild_set(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {
        xs
    } else {
        idx = (n mod 40) - 4;
        xs2 = xs.set(idx, n * 3 + 1) else _ -> xs;
        loop_wild_set(n - 1, xs2)
    };

bench_else_wildcard_inplace(n: int) -> int = {
    v = loop_wild_set(n, make_vec_n(32, []));
    (v[0] else _ -> 0) + (v[15] else _ -> 0) + len(v)
};

loop_oob_set(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {
        xs
    } else {
        idx = (n mod 40) - 4;
        xs2 = xs.set(idx, n * 3 + 1) else #outOfBounds -> xs;
        loop_oob_set(n - 1, xs2)
    };

bench_else_oob_inplace(n: int) -> int = {
    v = loop_oob_set(n, make_vec_n(32, []));
    (v[0] else _ -> 0) + (v[15] else _ -> 0) + len(v)
};

mixed_checked(xs: Vec(int), idx: int, val: int) -> Vec(int) | #eNeg | #eBig | #eTouch =
    if idx < 0 {
        #eNeg
    } else if idx >= len(xs) {
        #eBig
    } else if val == -999999 {
        t = xs.push(0);
        if len(t) > 0 { #eTouch } else { t }
    } else {
        xs.set(idx, val) else _ -> xs
    };

loop_mixed_wild(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {
        xs
    } else {
        idx = (n mod 40) - 4;
        xs2 = mixed_checked(xs, idx, n * 5) else #eTouch -> [0], _ -> xs;
        loop_mixed_wild(n - 1, xs2)
    };

bench_mixed_wildcard_inplace(n: int) -> int = {
    v = loop_mixed_wild(n, make_vec_n(32, []));
    (v[0] else _ -> 0) + (v[15] else _ -> 0) + len(v)
};

loop_rec_wild(n: int, st: { xs: Vec(int), count: int }) -> { xs: Vec(int), count: int } =
    if n <= 0 {
        st
    } else {
        idx = (n mod 40) - 4;
        loop_rec_wild(
            n - 1,
            st with {
                xs = st.xs.set(idx, n * 7) else _ -> st.xs,
                count = st.count + 1
            }
        )
    };

bench_record_wildcard_inplace(n: int) -> int = {
    s = loop_rec_wild(n, { xs: make_vec_n(32, []), count: 0 });
    s.count + (s.xs[0] else _ -> 0)
};

bench_aliased_rc2_cow_linear(n: int) -> int = {
    orig = make_vec_n(32, []);
    upd = loop_wild_set(n, orig);
    (orig[0] else _ -> 0) + (upd[0] else _ -> 0) + len(orig) + len(upd)
};

inner_quad(j: int, acc: int) -> int =
    if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
    if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
    bench_else_wildcard_inplace(8)
    + bench_else_oob_inplace(8)
    + bench_mixed_wildcard_inplace(8)
    + bench_record_wildcard_inplace(8)
    + bench_aliased_rc2_cow_linear(8)
    + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>, usize), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave26_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err("Wave 26 PMU workload source had compile errors".into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let restitute_count = res.residual_rc_plan.restitute_count();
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
    Ok((jit, syms, restitute_count))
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

fn invoke_and_check_allocs(
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
    arg: &OwnedWord,
    max_delta_allocs: Option<u64>,
) -> TestRes {
    let before = ctx.borrow().heap.stats().total_allocs;
    let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg])?;
    black_box(&out);
    ctx.borrow_mut().heap.release(out)?;
    let delta = ctx.borrow().heap.stats().total_allocs - before;
    if let Some(limit) = max_delta_allocs
        && delta > limit
    {
        return Err(format!(
            "in-place reuse violated: allocated {delta} objects (limit {limit}) in O(1)-heap loop"
        )
        .into());
    }
    Ok(())
}

fn check_o1_heap_linear_work(rep: &ScalingReport, max_work: f64) -> TestRes {
    eprintln!(
        "[wave26-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)
        .map_err(|e| format!("{}: MustAllocate failed: {e}", rep.name))?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .map_err(|e| format!("{}: Linear work check failed: {e}", rep.name))?;
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, max_work
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > O1_HEAP_MAX_RATIO
    {
        return Err(format!(
            "{}: heap bytes scaled {:.2}x > {:.2}x (expected O(1) in-place reuse)",
            rep.name, br, O1_HEAP_MAX_RATIO
        )
        .into());
    }
    Ok(())
}

fn run_one_inplace_bench(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
    max_delta_allocs: u64,
) -> TestRes {
    let probe = OwnedWord::int(SCALE_SMALL_N as i64);
    invoke_and_check_allocs(jit, sym, ctx, &probe, Some(max_delta_allocs))?;
    verify_ctx_clean(name, ctx)?;
    let rep = check_scaling_fresh(
        name,
        SCALE_SMALL_N,
        SAMPLES,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (RefCell::new(rt), OwnedWord::int(n as i64))
        },
        |(fresh_ctx, arg)| {
            let res = invoke_and_check_allocs(jit, sym, &fresh_ctx, &arg, Some(max_delta_allocs));
            assert!(res.is_ok(), "{name}: {res:?}");
            assert!(verify_ctx_clean(name, &fresh_ctx).is_ok());
        },
    )?;
    check_o1_heap_linear_work(&rep, PREFERRED_RATIO)
}

/// Runs all Wave 26 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms, restitute_count) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_else_wildcard_inplace",
            "bench_else_oob_inplace",
            "bench_mixed_wildcard_inplace",
            "bench_record_wildcard_inplace",
            "bench_aliased_rc2_cow_linear",
            "bench_neg_zed_quadratic",
        ],
    )?;
    if restitute_count < 4 {
        return Err(format!(
            "expected >= 4 Restitute edges in PMU workload ZIR, got {restitute_count}"
        )
        .into());
    }

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    run_one_inplace_bench("wave26_else_wildcard_pvec_inplace", &jit, syms[0], &ctx, 48)?;
    run_one_inplace_bench("wave26_else_oob_pvec_inplace", &jit, syms[1], &ctx, 48)?;
    run_one_inplace_bench("wave26_mixed_wildcard_inplace", &jit, syms[2], &ctx, 48)?;
    run_one_inplace_bench("wave26_record_wildcard_inplace", &jit, syms[3], &ctx, 64)?;
    run_one_inplace_bench("wave26_aliased_rc2_cow_linear", &jit, syms[4], &ctx, 64)?;

    run_fail_closed_negative_controls(&jit, syms[5], &ctx)
}

fn run_fail_closed_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    run_work_negative_controls(jit, zed_quad_sym, ctx)?;
    run_alloc_and_syntax_negative_controls()
}

fn run_work_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    // 1. Real compiled Zed O(n^2) loop MUST fail 1x -> 8x scaling check!
    let zed_quad_res = check_scaling(
        "wave26_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = invoke_and_check_allocs(jit, zed_quad_sym, ctx, arg, None);
        },
    );
    verify_ctx_clean("wave26_neg_zed_quadratic", ctx)?;
    if let Ok(rep) = zed_quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_zed_quad failed: O(n^2) Zed loop ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 2. Rust O(n^2) loop negative control.
    let quad_res = check_scaling(
        "wave26_neg_rust_quadratic",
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
            "neg_rust_quad failed: ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 3. Constant-work LCG negative control must fail WorkExpectation::Linear(3.0).
    let sub_rep = check_scaling(
        "wave26_neg_sub_lcg",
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
            "neg_sub_lcg failed: constant LCG passed Linear(3.0): {:.2}x",
            sub_rep.work_ratio
        )
        .into());
    }
    Ok(())
}

fn run_alloc_and_syntax_negative_controls() -> TestRes {
    // 4. Allocation polarity negative controls + invalid Zed source rejection.
    let alloc_rep = check_scaling_allocating(
        "wave26_neg_expect_zero_on_alloc",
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
        "wave26_neg_must_alloc_on_zero",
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
        "wave26_neg_invalid.zed",
        "main() -> int = undefined_wave26_symbol + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }
    Ok(())
}
