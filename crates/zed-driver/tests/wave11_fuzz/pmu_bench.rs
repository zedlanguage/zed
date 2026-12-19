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

const SRC_PMU_WAVE11: &str = r#"
type GenFrame = { pair: (int, int), stride: int };
local TOK = { #a <-> 10, #b <-> 20, #c <-> 30, #d <-> 40 };

bench_theta_unpack_licm(n: int) -> int {
  res = loop i {
    initial .g: GenFrame = { .pair = (0, 2); .stride = 3; };
    while i < n;
    (p0, p1) = g.pair;
    g' = { .pair = ((p0 + p1) mod 1000003, (p1 + g.stride) mod 1000003); .stride = g.stride; };
  }.g;
  (out, _) = res.pair;
  out
}

bench_bimap_inv_o1(k: int) -> int {
  t = TOK.inv[k] else #notFound -> #a;
  TOK.inv.inv[t] + TOK.len
}

bench_str_split_join(s: Utf8String, sep: Utf8String, rep: Utf8String) -> int =
  s.split(sep).concat(rep).byte_len;

bench_pvec_map_unique(n: int) -> int {
  xs = loop i {
    initial .v: [int] = [];
    while i < n;
    v' = v.push(i * 3 + 1);
  }.v;
  m = loop i {
    initial .acc: Map(int, int) = Map();
    while i < n;
    acc' = acc.set(i, i * 2 + 1);
  }.acc;
  xs.len + m.len + (m[0] else #notFound -> 0)
}

main() -> int =
  bench_theta_unpack_licm(16)
    + bench_bimap_inv_o1(20)
    + bench_str_split_join("a&&&b&&&c", "&&&", "&&")
    + bench_pvec_map_unique(16);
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
        "[wave11-pmu 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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

fn new_poisoned_ctx() -> RefCell<RtContext> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    RefCell::new(ctx)
}

/// Runs all Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, interner) = compile_pmu_module("wave11_pmu.zed", SRC_PMU_WAVE11)?;
    let f_theta = lookup_fn(&jit, &interner, "bench_theta_unpack_licm")?;
    let f_bimap = lookup_fn(&jit, &interner, "bench_bimap_inv_o1")?;
    let f_str = lookup_fn(&jit, &interner, "bench_str_split_join")?;
    let f_pvec = lookup_fn(&jit, &interner, "bench_pvec_map_unique")?;

    // 1. ExpectZero 1x -> 8x: multi-level Theta state unpack + LICM (0 -> 0 B heap).
    let r_theta = check_scaling(
        "wave11_theta_unpack_licm_zero_alloc",
        1024,
        5,
        |n| (OwnedWord::int(n as i64), new_poisoned_ctx()),
        |(arg, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let val = match jit.call_func_owned(f_theta, &mut ctx, &[arg]) {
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
        &r_theta,
        BytesExpectation::ExpectZero,
        LINEAR_CAP,
        LINEAR_CAP,
    )?;

    // 2. ExpectZero O(1): BiMap `.inv` + `.inv.inv` lookup (<= 1.5x, 0 -> 0 B heap).
    let r_bimap = check_scaling(
        "wave11_bimap_inv_o1_zero_alloc",
        1024,
        5,
        |n| {
            let key = if n <= 1024 { 20 } else { 30 };
            (OwnedWord::int(key), new_poisoned_ctx())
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
    eprintln!(
        "[wave11-pmu O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        r_bimap.name,
        r_bimap.metric,
        r_bimap.work_ratio,
        r_bimap.work_small,
        r_bimap.work_large,
        r_bimap.bytes_small,
        r_bimap.bytes_large,
    );
    assert_eq!(r_bimap.metric, WorkMetric::RetiredInstructions);
    r_bimap.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r_bimap.work_ratio <= 1.5,
        "O(1) BiMap .inv work ratio {:.2}x > 1.5x",
        r_bimap.work_ratio
    );

    // 3. MustAllocate 1x -> 8x: streaming `rope_split_inner` + direct-array `StrJoin`.
    let r_str = check_scaling_allocating(
        "wave11_str_split_join_linear",
        128,
        5,
        |n| {
            let s = vec!["ab &&& cd; "; n].concat();
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            let sw = ctx.heap.alloc_rope_str_owned(&s).ok();
            let sep = ctx.heap.alloc_rope_str_owned("&&&").ok();
            let rep = ctx.heap.alloc_rope_str_owned("&&").ok();
            let base_live = ctx.heap.live_objects();
            (sw, sep, rep, base_live, RefCell::new(ctx))
        },
        |(sw, sep, rep, base_live, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let val = if let (Some(a), Some(b), Some(c)) = (sw, sep, rep) {
                match jit.call_func_owned(f_str, &mut ctx, &[a, b, c]) {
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
        &r_str,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 4. MustAllocate 1x -> 8x: unique-owner PVec + FlatMap/PMap linear chain.
    let r_pvec = check_scaling_allocating(
        "wave11_pvec_map_unique_linear",
        64,
        5,
        |n| (OwnedWord::int(n as i64), new_poisoned_ctx()),
        |(arg, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let val = match jit.call_func_owned(f_pvec, &mut ctx, &[arg]) {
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
        &r_pvec,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    run_negative_controls(&r_theta, &r_str)
}

fn run_negative_controls(r_zero: &ScalingReport, r_alloc: &ScalingReport) -> TestRes {
    // Negative control 1: synthetic O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "wave11_neg_ctrl_quadratic",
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
        "wave11_neg_ctrl_sublinear_lcg",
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
    // invalid Zed source MUST fail closed in 4-way verifier.
    assert!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "zero-alloc workload unexpectedly passed MustAllocate"
    );
    let bad_prog = FuzzProgram {
        tag: "wave11_neg_ctrl_bad_bimap".to_owned(),
        category: "neg_ctrl",
        source: "local BAD = { #a <-> 1, #b <-> 1 };\nmain() -> int = BAD[#a];\n".to_owned(),
        audit_elf_deep: false,
    };
    assert!(
        verify_program_4way(&bad_prog).is_err(),
        "duplicate-value BiMap program unexpectedly passed 4-way verifier"
    );

    eprintln!("[wave11-neg-ctrl] 3/3 fail-closed negative controls verified PASS");
    Ok(())
}
