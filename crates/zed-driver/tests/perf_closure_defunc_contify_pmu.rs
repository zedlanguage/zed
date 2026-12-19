//! Core-0 Hardware-PMU `1x -> 8x` Scaling, Zero-Heap & 4-Way `< 1 MB` Stripped ELF
//! Parity Suite for `closure_defunc` (monomorphic private helper specialization,
//! multi-capture scalar unboxing, `Gamma` tagged-switch loop forwarding) and
//! `contify_scc` (2-node / 3-node mutually tail-recursive state machines).
//!
//! Run with:
//! Run with `ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 taskset -c 0`
//! `cargo test --profile bench-test -p zed-driver`
//! `--test perf_closure_defunc_contify_pmu -- --test-threads=1 --nocapture`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, SyntaxMode, build_aot, compile_source, compile_source_with_mode,
    inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SRC_CLOSURE_CONTIFY: &str = r#"
fold_steps(n: int, init: int, step: (int, int) -> int) -> int = loop i {
  initial acc: int = init;
  while i < n;
  acc' = step(acc, i);
  acc'
};

bench_ho_fold_captures(n: int) -> int {
  bias = 3;
  stride = 5;
  fold_steps(n, 1, (acc, i) -> acc + (i mod stride) + bias)
}

bench_gamma_switch_loop(n: int) -> int {
  bias = 7;
  stride = 4;
  f: (int) -> int = if (n mod 2) == 0 {
    (x -> x + bias)
  } else {
    (x -> x + stride)
  };
  loop i {
    initial acc: int = 0;
    while i < n;
    acc' = f(acc) + (i mod 3);
    acc'
  }
}

s0(n: int, acc: int) -> int =
  if n <= 0 {
    if acc > 10 { acc } else { acc + 1 }
  } else {
    s1(n - 1, acc + 3)
  };

s1(n: int, acc: int) -> int =
  if n <= 0 {
    acc
  } else {
    if (n mod 2) == 0 {
      s2(n - 1, acc + 5)
    } else {
      s0(n - 1, acc + 7)
    }
  };

s2(n: int, acc: int) -> int =
  if n <= 0 {
    acc + 2
  } else {
    s0(n - 1, acc + 11)
  };

bench_mut_rec_3node(n: int) -> int = s0(n, 0);

main() -> int =
  bench_ho_fold_captures(24) + bench_gamma_switch_loop(24) + bench_mut_rec_3node(24);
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
fn perf_closure_defunc_contify_4way_parity_and_aot_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "closure_defunc_contify_4way",
        SRC_CLOSURE_CONTIFY,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(
        (&rep.jit_pre_pe_canonical, &rep.jit_post_pe_canonical),
        (&rep.jit_post_pe_canonical, &rep.aot_canonical)
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "closure_defunc_contify_4way",
        SRC_CLOSURE_CONTIFY,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak detected");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-cdef-elf-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let bin = dir.join("cdef_contify_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_dir_all(&dir);

    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!((audit.debug_bytes, elf.debug_bytes), (0, 0));
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    eprintln!(
        "[perf_closure_defunc_contify_4way] surface={} stripped={} B debug=0 B rpaths=0 live_objects=0",
        jit_out.surface, elf.total_bytes
    );
    Ok(())
}

#[test]
fn perf_closure_defunc_contify_hardware_pmu_scaling() -> TestRes {
    let rel_unit = compile_at("cdef_pmu_rel", SRC_CLOSURE_CONTIFY, MiddleEndLevel::Release)?;
    let rel_res = rel_unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing release residual")?;
    let jit = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel_unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let f_fold = find_func(&rel_unit, "bench_ho_fold_captures")?;
    let f_gamma = find_func(&rel_unit, "bench_gamma_switch_loop")?;
    let f_sm3 = find_func(&rel_unit, "bench_mut_rec_3node")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 512;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );

    for (label, fid) in [
        ("ho_fold_captures", f_fold),
        ("gamma_switch_loop", f_gamma),
        ("mut_rec_3node_sm", f_sm3),
    ] {
        let warm = jit.call_func_owned(fid, &mut ctx, &[&n_s])?;
        ctx.heap.release(warm)?;

        let rep = check_scaling(
            label,
            small,
            3,
            |n| n,
            |&n| {
                let arg = if n == small { &n_s } else { &n_l };
                let w = jit
                    .call_func_owned(fid, &mut ctx, &[arg])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                black_box(w.as_int().unwrap_or(0))
            },
        )?;
        eprintln!(
            concat!(
                "[perf_closure_defunc_contify_pmu] {}: ",
                "work_s={} work_l={} ratio={:.2}x bytes_s={} bytes_l={}",
            ),
            label, rep.work_small, rep.work_large, rep.work_ratio, rep.bytes_small, rep.bytes_large,
        );
        rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
        assert!(rep.work_ratio <= PREFERRED_RATIO, "{label}: {rep:?}");
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    }

    // Negative control #1: O(n^2) workload MUST trip WorkLimitExceeded.
    let neg_quad = check_scaling(
        "cdef_neg_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control #2: sub-linear O(sqrt(n)) workload MUST fail Linear { min_ratio: 3.0 }.
    let neg_sub = check_scaling(
        "cdef_neg_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let iters = ((n as f64).sqrt().ceil() as usize).max(1) * 64;
            let mut s = 1u64;
            for i in 0..iters {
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
        "sub-linear negative control must fail Linear check: {neg_sub:?}"
    );

    // Negative control #3: allocating workload MUST fail ExpectZero and pass MustAllocate.
    let neg_bytes = check_scaling(
        "cdef_neg_bytes",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..(n as u64)).collect();
            black_box(v.len())
        },
    )?;
    neg_bytes.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        neg_bytes
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
