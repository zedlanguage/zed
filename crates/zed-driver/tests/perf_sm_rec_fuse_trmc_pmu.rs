//! Core-0 Hardware-PMU `1x -> 8x` Scaling, Zero-Heap (`ExpectZero`), and
//! 4-Way `< 1 MB` Stripped ELF Parity Suite for Strengthened `sm_fuse` &
//! `rec_fuse` (RLE Decode Inner-Loop Fusion, `while alive && j < len` Early-Exit
//! Consumers, and Multi-Output State Transitions).
//!
//! Run with:
//! `ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test`
//! `--profile bench-test -p zed-driver --test perf_sm_rec_fuse_trmc_pmu`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, inspect_elf64, run_jit,
    verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_SM_REC_FUSE_SUITE: &str = r#"
rle_decode(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  run_len = (i mod 3) + 1;
  sym = (i mod 7) + 1;
  out' = loop k {
    initial acc: [int] = out;
    while k < run_len;
    acc' = acc.push(sym);
    acc'
  };
  out'
};

rle_consume(xs: [int], cap: int) -> int = loop j {
  initial sum: int = 0;
  initial mode: int = 1;
  while j < xs.len && sum < cap;
  v = xs[j] else #outOfBounds -> 0;
  if mode == 1 {
    sum' = sum + v;
    mode' = 2;
  } else {
    sum' = sum + v * 3;
    mode' = 1;
  };
  sum'
};

lex_multi(n: int) -> [int] = loop i {
  initial out: [int] = [];
  initial st: int = 0;
  while i < n;
  c = i mod 5;
  if st == 0 {
    if c == 4 {
      st' = 1;
    } else {
      t1 = out.push(c + 1);
      out' = t1.push(c * 2 + 1);
    };
  } else {
    if c == 0 {
      st' = 0;
    };
  };
  out'
};

parse_early(toks: [int]) -> int = loop j {
  initial acc: int = 0;
  while j < toks.len && acc < 1000000000;
  t = toks[j] else #outOfBounds -> 0;
  acc' = acc + t;
  acc'
};

bench_rle_fused(n: int) -> int = rle_consume(rle_decode(n), 1000000000);
bench_lex_early_fused(n: int) -> int = parse_early(lex_multi(n));
bench_escaped_rle(n: int) -> int {
  buf = rle_decode(n);
  first = buf[0] else #outOfBounds -> 0;
  rle_consume(buf, 1000000000) + first
}

main() -> int = bench_rle_fused(32) + bench_lex_early_fused(32) + bench_escaped_rle(16);
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(level))?;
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

#[test]
fn sm_rec_fuse_four_way_stripped_elf_parity() -> TestRes {
    let rep = verify_differential(
        "perf_sm_rec_fuse_suite",
        SRC_SM_REC_FUSE_SUITE,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} >= 1 MB",
        rep.aot_size_bytes
    );

    let rel = compile_at("sm_rec_rel", SRC_SM_REC_FUSE_SUITE, MiddleEndLevel::Release)?;
    let jit_run = run_jit(&rel, &RunConfig::default(), None)?;
    assert_eq!(jit_run.live_objects, 0, "live_objects != 0");

    let out_path = std::env::temp_dir().join("zed_perf_sm_rec_fuse_trmc_aot");
    let _ = fs::remove_file(&out_path);
    let build = build_aot(&rel, &BuildConfig::new(out_path))?;
    let bytes = fs::read(&build.binary.path)?;
    let _ = fs::remove_file(&build.binary.path);
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF has debug bytes");
    Ok(())
}

#[test]
fn sm_rec_fuse_core0_pmu_expect_zero_and_negative_controls() -> TestRes {
    let rel = compile_at(
        "sm_rec_pmu_rel",
        SRC_SM_REC_FUSE_SUITE,
        MiddleEndLevel::Release,
    )?;
    let rel_res = rel.staged.residual.as_ref().ok_or("missing rel residual")?;
    let jit_after = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let off = compile_at("sm_rec_pmu_off", SRC_SM_REC_FUSE_SUITE, MiddleEndLevel::Off)?;
    let off_res = off.staged.residual.as_ref().ok_or("missing off residual")?;
    let jit_before = JitModule::compile(
        &off_res.residual_module,
        &off_res.residual_rc_plan,
        JitConfig {
            atoms: off.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
        },
    )?;

    let f_rle_after = find_func(&rel, "bench_rle_fused")?;
    let f_lex_after = find_func(&rel, "bench_lex_early_fused")?;
    let f_esc_after = find_func(&rel, "bench_escaped_rle")?;
    let f_rle_before = find_func(&off, "bench_rle_fused")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 256;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    for (jit, fid) in [
        (&jit_after, f_rle_after),
        (&jit_after, f_lex_after),
        (&jit_after, f_esc_after),
        (&jit_before, f_rle_before),
    ] {
        let warm = jit.call_func_owned(fid, &mut ctx, &[&n_s])?;
        ctx.heap.release(warm)?;
    }

    // BEFORE (unfused): allocates intermediate RLE buffer.
    let rep_before = check_scaling(
        "sm_rec_before_unfused_rle",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_before
                .call_func_owned(f_rle_before, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    rep_before.assert_bytes(BytesExpectation::MustAllocate)?;

    // AFTER (fused): 0 B heap allocation + linear O(n) PMU scaling.
    for (label, fid) in [
        ("sm_rec_after_fused_rle", f_rle_after),
        ("sm_rec_after_fused_lex_early", f_lex_after),
    ] {
        let rep = check_scaling(
            label,
            small,
            3,
            |n| n,
            |&n| {
                let arg = if n == small { &n_s } else { &n_l };
                let w = jit_after
                    .call_func_owned(fid, &mut ctx, &[arg])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                black_box(w.as_int().unwrap_or(0))
            },
        )?;
        eprintln!(
            "[{label}] work={:.2}x ({}->{}) bytes={}->{}",
            rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_small, rep.bytes_large
        );
        rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{label}: ratio {:.2}x > {PREFERRED_RATIO}x",
            rep.work_ratio
        );
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        if label == "sm_rec_after_fused_rle" {
            assert!(
                rep.work_large < rep_before.work_large,
                "expected fused RLE work ({}) < unfused ({})",
                rep.work_large,
                rep_before.work_large
            );
        }
    }

    // Escaped buffer must NOT fuse unsafely (still allocates intermediate buffer).
    let rep_esc = check_scaling(
        "sm_rec_escaped_rle",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_after
                .call_func_owned(f_esc_after, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    rep_esc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Fail-closed negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes.
    let nq = check_scaling(
        "sm_rec_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(a)
        },
    );
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));

    let na = check_scaling(
        "sm_rec_neg_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).map(black_box).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let nz = check_scaling(
        "sm_rec_neg_zero",
        64,
        3,
        |n| n,
        |&n| black_box((0..n).fold(0usize, |a, i| a.wrapping_add(black_box(i)))),
    )?;
    assert!(matches!(
        nz.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
