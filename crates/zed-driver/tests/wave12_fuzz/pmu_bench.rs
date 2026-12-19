//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (with `RefCell<RtContext>` + pre-built
//! inputs in setup for zero setup/teardown noise inside measured closures) plus all 3
//! fail-closed negative controls (`neg_quad`, LCG `neg_sub`, and `neg_alloc` / invalid source).

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::{TestRes, verify_program_4way};
use super::prng::FuzzProgram;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const SRC_PMU_WAVE12: &str = r#"
struct Wrapper { v: int }
inv(w: Wrapper) -> int = w.v * 10;

OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3, #div <-> 4 };

make_arr(n: int) -> [int] = loop i {
  initial .xs: [int] = [];
  while i < n;
  xs' = xs.push(i + 1);
}.xs;

bench_direct_first_o1(xs: [int]) -> int = xs.first else #none -> -1;

bench_bimap_inv_o1(code: int) -> int {
  tag = match code { 1 -> #add, 2 -> #sub, 3 -> #mul, _ -> #div };
  c = OPS[tag];
  back = OPS.inv[c];
  OPS.inv.inv[back] + Wrapper(v: c).inv
}

bench_stream_fuse_fold(n: int) -> int = (0..<n)
  .where(x -> (x mod 2) == 0)
  .whereMap(x -> {
    y = x * 3 + 1;
    if (y mod 5) != 0 { y } else { #none }
  })
  .map(v -> v + 2)
  .fold(0, (acc, v) -> (acc + v) mod 1000003);

bench_flatmap_and_map_cow(xs: [int]) -> int {
  ys = xs.flatMap(x -> [x, x + 1]);
  m = loop i {
    initial .acc: Map(int, int) = Map();
    while i < xs.len;
    acc' = acc.set(i, i * 2 + 1);
  }.acc;
  snap = m;
  m2 = m.set(0, 999);
  ys.len + snap.len + m2.len + (m2[0] else #notFound -> 0)
}

main() -> int {
  xs = make_arr(16);
  bench_direct_first_o1(xs)
    + bench_bimap_inv_o1(2)
    + bench_stream_fuse_fold(32)
    + bench_flatmap_and_map_cow(xs)
}
"#;

fn compile_pmu_module(
    name: &str,
    src: &str,
) -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "PMU module compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

fn lookup_fn(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled fn `{name}`").into())
}

fn log_and_assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[wave12-pmu 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn log_and_assert_o1(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[wave12-pmu O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= 1.5,
        "{}: O(1) work ratio {:.2}x > 1.5x",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

fn new_poisoned_ctx() -> RefCell<RtContext> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    RefCell::new(ctx)
}

/// Runs all Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, interner) = compile_pmu_module("wave12_pmu.zed", SRC_PMU_WAVE12)?;
    let f_mk = lookup_fn(&jit, &interner, "make_arr")?;
    let f_first = lookup_fn(&jit, &interner, "bench_direct_first_o1")?;
    let f_bimap = lookup_fn(&jit, &interner, "bench_bimap_inv_o1")?;
    let f_stream = lookup_fn(&jit, &interner, "bench_stream_fuse_fold")?;
    let f_flatmap = lookup_fn(&jit, &interner, "bench_flatmap_and_map_cow")?;

    // 1. ExpectZero O(1): Direct-array `xs.first` on pre-built 256 vs 2048 arrays.
    let r_first = check_scaling(
        "wave12_direct_array_first_o1",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            let nw = OwnedWord::int(n as i64);
            let arr = jit.call_func_owned(f_mk, &mut ctx, &[&nw]).ok();
            let base_live = ctx.heap.live_objects();
            (arr, base_live, RefCell::new(ctx))
        },
        |(arr, base_live, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let val = if let Some(a) = arr {
                match jit.call_func_owned(f_first, &mut ctx, &[a]) {
                    Ok(w) => {
                        let v = w.as_int().unwrap_or(0);
                        let _ = ctx.heap.release(w);
                        assert_eq!(ctx.heap.live_objects(), *base_live);
                        assert_eq!(ctx.heap.unique_poison_trips(), 0);
                        v
                    }
                    Err(_) => -1,
                }
            } else {
                -1
            };
            black_box(val)
        },
    )?;
    log_and_assert_o1(&r_first)?;

    // 2. ExpectZero O(1): `BiMap` `.inv` + `.inv.inv` + UFCS non-shadowing `Wrapper.inv`.
    let r_bimap = check_scaling(
        "wave12_bimap_inv_ufcs_o1",
        256,
        5,
        |n| {
            let code = if n <= 256 { 2 } else { 3 };
            (OwnedWord::int(code), new_poisoned_ctx())
        },
        |(arg, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let val = match jit.call_func_owned(f_bimap, &mut ctx, &[arg]) {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    assert_eq!(ctx.heap.live_objects(), 0);
                    assert_eq!(ctx.heap.unique_poison_trips(), 0);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    log_and_assert_o1(&r_bimap)?;

    // 3. ExpectZero 1x -> 8x: Fused `.where.whereMap.map.fold` stream pipeline (`0 -> 0 B` heap).
    let r_stream = check_scaling(
        "wave12_stream_fuse_fold_zero_alloc",
        512,
        5,
        |n| (OwnedWord::int(n as i64), new_poisoned_ctx()),
        |(arg, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let val = match jit.call_func_owned(f_stream, &mut ctx, &[arg]) {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    assert_eq!(ctx.heap.live_objects(), 0);
                    assert_eq!(ctx.heap.unique_poison_trips(), 0);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    log_and_assert_linear(
        &r_stream,
        BytesExpectation::ExpectZero,
        LINEAR_CAP,
        LINEAR_CAP,
    )?;

    // 4. MustAllocate 1x -> 8x: O(N) `flatMap` + unique/CoW `Map` chain on pre-built arrays.
    let r_flatmap = check_scaling_allocating(
        "wave12_flatmap_and_map_cow_linear",
        64,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            let nw = OwnedWord::int(n as i64);
            let arr = jit.call_func_owned(f_mk, &mut ctx, &[&nw]).ok();
            let base_live = ctx.heap.live_objects();
            (arr, base_live, RefCell::new(ctx))
        },
        |(arr, base_live, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let val = if let Some(a) = arr {
                match jit.call_func_owned(f_flatmap, &mut ctx, &[a]) {
                    Ok(w) => {
                        let v = w.as_int().unwrap_or(0);
                        let _ = ctx.heap.release(w);
                        assert_eq!(ctx.heap.live_objects(), *base_live);
                        assert_eq!(ctx.heap.unique_poison_trips(), 0);
                        v
                    }
                    Err(_) => -1,
                }
            } else {
                -1
            };
            black_box(val)
        },
    )?;
    log_and_assert_linear(
        &r_flatmap,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    run_negative_controls(&r_stream, &r_flatmap)
}

fn run_negative_controls(r_zero: &ScalingReport, r_alloc: &ScalingReport) -> TestRes {
    // Negative control 1: synthetic O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "wave12_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {neg_quad:?}"
    );

    // Negative control 2: LCG O(log n) sublinear workload MUST fail Linear { min_ratio: 3.0 }.
    let neg_sub = check_scaling(
        "wave12_neg_ctrl_sublinear_lcg",
        1024,
        5,
        |n| n,
        |&n| {
            let steps = (usize::BITS - n.leading_zeros()) as usize * 8;
            let mut s = (n as u64) | 1;
            for i in 0..steps {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
            .is_err(),
        "sublinear LCG negative control unexpectedly passed Linear check: {neg_sub:?}"
    );

    // Negative control 3: MustAllocate MUST fail ExpectZero; ExpectZero MUST fail MustAllocate;
    // invalid duplicate-value BiMap MUST fail closed in 4-way verifier.
    assert!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "zero-alloc workload unexpectedly passed MustAllocate"
    );
    let bad_prog = FuzzProgram {
        tag: "wave12_neg_ctrl_bad_bimap".to_owned(),
        category: "neg_ctrl",
        source: "BAD = { #a <-> 1, #b <-> 1 };\nmain() -> int = BAD[#a];\n".to_owned(),
        audit_elf_deep: false,
    };
    assert!(
        verify_program_4way(&bad_prog).is_err(),
        "duplicate-value BiMap program unexpectedly passed 4-way verifier"
    );

    eprintln!("[wave12-neg-ctrl] 3/3 fail-closed negative controls verified PASS");
    Ok(())
}
