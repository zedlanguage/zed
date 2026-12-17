//! Core-0 Hardware-PMU & 4-Way `< 1 MB` Stripped ELF Parity Suite for:
//! - Part A: Direct fixed-width `struct ... grammar` stack-buffer / `SmallBytes`
//!   `serializeBytes` & `parseBytes` lowering (`ssa_user_grammar*.rs`).
//! - Part B: Per-caller / loop-depth-aware hotness leaf inlining (`leaf_inline.rs`)
//!   eliminating the flat `LARGE_MODULE_INLINE_CAP` cliff.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_GRAMMAR_FRAME: &str = r#"
struct Frame grammar {
  magic: u16 with endian(#big)
  val: u32 with endian(#little)
  ts: u64 with endian(#big)
}

bench_gram(n: int[0..=100000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  b = Frame(magic: 0x5A4C, val: i, ts: i * 1000).serializeBytes;
  f = Frame.parseBytes(b) else #syntaxError(_) -> Frame(magic: 0, val: 0, ts: 0);
  acc' = (acc + f.val + (f.ts mod 97)) mod 1000003;
}.acc;

bench_truncated() -> int {
  short = Bytes(0x5A, 0x4C, 0x01);
  f = Frame.parseBytes(short) else #syntaxError(_) -> Frame(magic: 99, val: 77, ts: 55);
  f.magic * 10000 + f.val * 100 + f.ts
}

main() -> int = bench_gram(64) + bench_truncated();
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn build_leaf_inline_src(cold_count: usize) -> String {
    let mut s = String::with_capacity(cold_count * 120 + 1024);
    for i in 0..cold_count {
        let _ = writeln!(
            s,
            "cold_fn_{i}(x: int) -> int {{ a = x + {i}; b = a * 3 + 7; b mod 997 }}"
        );
    }
    s.push_str(
        r#"
hot_leaf_25(x: int, y: int) -> int {
  a = x + y;
  b = a * 3 + 1;
  c = b - (x mod 7);
  d = c + (y mod 5);
  e = d * 2 + 3;
  f = e - (a mod 11);
  g = f + (b mod 13);
  h = g * 5 + 1;
  if h > 1000 { h - 997 } else { h + 17 }
}

bench_hot_loop(n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = hot_leaf_25(i, acc);
  acc' = (acc + v) mod 1000003;
}.acc;

main() -> int = bench_hot_loop(64);
"#,
    );
    s
}

#[test]
fn part_a_grammar_frame_4way_parity_and_truncated_error() -> TestRes {
    verify_differential_with_mode(
        "perf_grammar_frame_4way",
        SRC_GRAMMAR_FRAME,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    Ok(())
}

#[test]
fn part_a_grammar_frame_pmu_scaling_and_zero_heap() -> TestRes {
    let rel = compile_at("gram_rel", SRC_GRAMMAR_FRAME, MiddleEndLevel::Release)?;
    let rel_res = rel.residual().ok_or("missing rel residual")?;
    let jit_rel = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let off = compile_at("gram_off", SRC_GRAMMAR_FRAME, MiddleEndLevel::Off)?;
    let off_res = off.residual().ok_or("missing off residual")?;
    let jit_off = JitModule::compile(
        &off_res.residual_module,
        &off_res.residual_rc_plan,
        JitConfig {
            atoms: off.atoms,
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
        },
    )?;

    let f_rel = find_func(&rel, "bench_gram")?;
    let f_trunc = find_func(&rel, "bench_truncated")?;
    let f_off = find_func(&off, "bench_gram")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_trunc = jit_rel.call_func_owned(f_trunc, &mut ctx, &[])?;
    assert_eq!(r_trunc.as_int(), Some(99 * 10000 + 77 * 100 + 55));
    ctx.heap.release(r_trunc)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let small: usize = 512;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    let out_rel = jit_rel.call_func_owned(f_rel, &mut ctx, &[&n_s])?;
    let out_off = jit_off.call_func_owned(f_off, &mut ctx, &[&n_s])?;
    assert_eq!(out_rel.as_int(), out_off.as_int());
    ctx.heap.release(out_rel)?;
    ctx.heap.release(out_off)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let res_rel = check_scaling(
        "grammar_frame_14b_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_rel
                .call_func_owned(f_rel, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    eprintln!(
        "[perf-grammar] rel 1x->8x: metric={:?} work={:.2}x ({}->{}) bytes={}->{}",
        res_rel.metric,
        res_rel.work_ratio,
        res_rel.work_small,
        res_rel.work_large,
        res_rel.bytes_small,
        res_rel.bytes_large,
    );
    assert_eq!(ctx.heap.live_objects(), 0);

    let res_off = check_scaling(
        "grammar_frame_off_baseline",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_off
                .call_func_owned(f_off, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let speedup = res_off.work_large as f64 / res_rel.work_large.max(1) as f64;
    eprintln!(
        "[perf-grammar] off vs rel: off_large={} rel_large={} speedup={:.2}x",
        res_off.work_large, res_rel.work_large, speedup,
    );

    res_rel.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        res_rel.work_ratio <= PREFERRED_RATIO,
        "grammar rel ratio {:.2}x > {PREFERRED_RATIO}",
        res_rel.work_ratio
    );
    res_rel.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        speedup >= 2.0,
        "expected >= 2x speedup vs --opt off, got {speedup:.2}x"
    );
    Ok(())
}

#[test]
fn part_b_hot_leaf_inline_no_cliff_with_80_cold_fns() -> TestRes {
    let src_1 = build_leaf_inline_src(0);
    let src_80 = build_leaf_inline_src(84);

    let u1 = compile_at("leaf_1fn", &src_1, MiddleEndLevel::Release)?;
    let r1 = u1.residual().ok_or("missing r1")?;
    let jit1 = JitModule::compile(
        &r1.residual_module,
        &r1.residual_rc_plan,
        JitConfig {
            atoms: u1.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let u80 = compile_at("leaf_84fn", &src_80, MiddleEndLevel::Release)?;
    let r80 = u80.residual().ok_or("missing r80")?;
    let jit80 = JitModule::compile(
        &r80.residual_module,
        &r80.residual_rc_plan,
        JitConfig {
            atoms: u80.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let f1 = find_func(&u1, "bench_hot_loop")?;
    let f80 = find_func(&u80, "bench_hot_loop")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 4096;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );

    let v1 = jit1.call_func_owned(f1, &mut ctx, &[&n_l])?;
    let v80 = jit80.call_func_owned(f80, &mut ctx, &[&n_l])?;
    assert_eq!(v1.as_int(), v80.as_int());
    ctx.heap.release(v1)?;
    ctx.heap.release(v80)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let m1 = check_scaling(
        "leaf_inline_1fn_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit1
                .call_func_owned(f1, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let m80 = check_scaling(
        "leaf_inline_84fn_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit80
                .call_func_owned(f80, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;

    let ratio_80_vs_1 = m80.work_large as f64 / m1.work_large.max(1) as f64;
    eprintln!(
        "[perf-leaf] 1fn_large={} (ratio={:.2}x) 84fn_large={} (ratio={:.2}x) 84vs1={:.4}x",
        m1.work_large, m1.work_ratio, m80.work_large, m80.work_ratio, ratio_80_vs_1
    );
    m1.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    m80.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(m80.work_ratio <= PREFERRED_RATIO);
    m80.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        ratio_80_vs_1 <= 1.05,
        "expected <= 1.05x with 84 cold fns vs 1 fn, got {ratio_80_vs_1:.4}x"
    );

    // Fail-closed negative controls: WorkLimitExceeded & UnexpectedAllocation.
    let err_work = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        err_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    let err_alloc = rep_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(
        err_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
