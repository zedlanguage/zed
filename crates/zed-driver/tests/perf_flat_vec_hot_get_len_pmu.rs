//! Core-0 hardware-PMU `1x -> 8x` scaling, large-module (`> 80` fns) vs small-module
//! parity (`<= 1.05x` retired instructions, `0 -> 0 B` heap), 4-way `< 1 MB` stripped
//! AOT ELF parity, and fail-closed negative controls for `FlatVec` Gaps 3 & 4
//! (`crates/zed-codegen/src/ssa_flat_vec.rs`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = 9.0;

fn build_module_source(filler_count: usize) -> String {
    let mut s = String::with_capacity(16 * 1024);
    for k in 0..filler_count {
        s.push_str(&format!(
            "local filler_{k}(x: int) -> int {{ x * 3 + {k} }}\n"
        ));
    }
    if filler_count > 0 {
        s.push_str("local cold_dispatch(k: int) -> int {\n  match k {\n");
        for k in 0..filler_count {
            s.push_str(&format!("    {k} -> filler_{k}(k),\n"));
        }
        s.push_str("    _ -> 0\n  }\n}\n");
    }
    // Straight-line helpers called from a loop: exercise FlatVec.len, FlatI64 get,
    // FlatF64 get, boxed `else #outOfBounds` get, and in-place ArraySet.
    s.push_str(
        r#"
local read_int_step(xs: [int], i: int) -> int {
  n = xs.len();
  idx = i mod n else #divByZero -> 0;
  v0 = xs[idx] else #outOfBounds -> 0;
  v1 = xs[idx + 1] else #outOfBounds -> 7;
  v0 + v1 + n
}

local read_f64_step(fs: [f64], i: int) -> f64 {
  n = fs.len();
  idx = i mod n else #divByZero -> 0;
  a = fs[idx] else #outOfBounds -> 0.0;
  b = fs[idx + 1] else #outOfBounds -> 1.5;
  a + b
}

bench_flat_int_hot(xs: [int], reps: int) -> int {
  acc = loop i {
    initial .s = 0;
    while i < reps;
    s' = s + read_int_step(xs, i);
  }.s;
"#,
    );
    if filler_count > 0 {
        s.push_str("  if reps < 0 { acc + cold_dispatch(reps) } else { acc }\n}\n");
    } else {
        s.push_str("  acc\n}\n");
    }
    s.push_str(
        r#"
bench_flat_f64_hot(fs: [f64], reps: int) -> f64 = loop i {
  initial .s = 0.0;
  while i < reps;
  s' = s + read_f64_step(fs, i);
}.s;

bench_flat_set_oob() -> int {
  a = [10, 20, 30, 40];
  b = a.set(2, 99);
  empty: [int] = [];
  oob = b[99] else #outOfBounds -> 5;
  b[2] + b.len() + empty.len() + oob
}

make_int_arr() -> [int] {
  [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48]
}

make_f64_arr() -> [f64] {
  [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0, 6.5, 7.0, 7.5, 8.0]
}

main() -> int {
  xs = make_int_arr();
  fs = make_f64_arr();
  iv = bench_flat_int_hot(xs, 16);
  fv = bench_flat_f64_hot(fs, 8);
  sv = bench_flat_set_oob();
  iv + sv + (if fv > 30.0 { 1 } else { 0 })
}
"#,
    );
    s
}

struct CompiledBench {
    jit: JitModule,
    sym_int: SymId,
    sym_f64: SymId,
    sym_make_int: SymId,
    sym_make_f64: SymId,
    func_count: usize,
}

impl CompiledBench {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "{name} diagnostics: {:?}",
            unit.diagnostics
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let func_count = res.residual_module.funcs.len();
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        let sym_int = unit
            .interner
            .get("bench_flat_int_hot")
            .ok_or("missing bench_flat_int_hot")?;
        let sym_f64 = unit
            .interner
            .get("bench_flat_f64_hot")
            .ok_or("missing bench_flat_f64_hot")?;
        let sym_make_int = unit
            .interner
            .get("make_int_arr")
            .ok_or("missing make_int_arr")?;
        let sym_make_f64 = unit
            .interner
            .get("make_f64_arr")
            .ok_or("missing make_f64_arr")?;
        Ok(Self {
            jit,
            sym_int,
            sym_f64,
            sym_make_int,
            sym_make_f64,
            func_count,
        })
    }
}

struct ArrFixture {
    reps: i64,
    arr: OwnedWord,
    ctx: RefCell<RtContext>,
}

impl ArrFixture {
    fn new_with(bench: &CompiledBench, sym_make: SymId, reps: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arr = match bench.jit.call_by_name_owned(sym_make, &mut ctx, &[]) {
            Ok(v) => v,
            Err(e) => {
                assert_eq!(format!("{e}"), "", "fixture array init failed");
                OwnedWord::unit()
            }
        };
        Self {
            reps: reps as i64,
            arr,
            ctx: RefCell::new(ctx),
        }
    }
}

impl Drop for ArrFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let arr = std::mem::replace(&mut self.arr, OwnedWord::unit());
        let _ = ctx.heap.release(arr);
        assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak in ArrFixture");
    }
}

fn call_hot_int(bench: &CompiledBench, fx: &ArrFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let reps = OwnedWord::int(fx.reps);
    let out = match bench
        .jit
        .call_by_name_owned(bench.sym_int, &mut ctx, &[&fx.arr, &reps])
    {
        Ok(v) => v,
        Err(e) => {
            assert_eq!(format!("{e}"), "", "hot int call failed");
            return 0;
        }
    };
    let v = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or(-1);
    assert!(v >= 0, "expected non-negative int result");
    let _ = ctx.heap.release(out);
    black_box(v as u64)
}

fn call_hot_f64(bench: &CompiledBench, fx: &ArrFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let reps = OwnedWord::int(fx.reps);
    let out = match bench
        .jit
        .call_by_name_owned(bench.sym_f64, &mut ctx, &[&fx.arr, &reps])
    {
        Ok(v) => v,
        Err(e) => {
            assert_eq!(format!("{e}"), "", "hot f64 call failed");
            return 0;
        }
    };
    let v = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_f64())
        .unwrap_or(f64::NAN);
    assert!(v.is_finite(), "expected finite f64 result");
    let _ = ctx.heap.release(out);
    black_box(v.to_bits())
}

fn assert_report(r: &ScalingReport, bytes: BytesExpectation, max_work: f64) -> TestRes {
    eprintln!(
        "[flat_vec_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= max_work,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        max_work
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

#[test]
fn flat_vec_large_module_matches_small_module_insns_and_zero_heap() -> TestRes {
    let small_src = build_module_source(0);
    let large_src = build_module_source(84);
    let small = CompiledBench::compile("flat_vec_small", &small_src)?;
    let large = CompiledBench::compile("flat_vec_large_84", &large_src)?;
    assert!(
        large.func_count > 80,
        "expected >80 funcs in large module, got {}",
        large.func_count
    );

    let rep_small = check_scaling(
        "flat_vec_small_int_256_to_2048",
        256,
        5,
        |n| ArrFixture::new_with(&small, small.sym_make_int, n),
        |fx| call_hot_int(&small, fx),
    )?;
    assert_report(&rep_small, BytesExpectation::ExpectZero, LINEAR_CAP)?;

    let rep_large = check_scaling(
        "flat_vec_large84_int_256_to_2048",
        256,
        5,
        |n| ArrFixture::new_with(&large, large.sym_make_int, n),
        |fx| call_hot_int(&large, fx),
    )?;
    assert_report(&rep_large, BytesExpectation::ExpectZero, LINEAR_CAP)?;

    let large_vs_small = (rep_large.work_large as f64) / (rep_small.work_large.max(1) as f64);
    eprintln!(
        "[flat_vec_pmu] large_84_vs_small_int ratio={large_vs_small:.4}x ({} vs {} insns, funcs={})",
        rep_large.work_large, rep_small.work_large, large.func_count
    );
    assert!(
        large_vs_small <= 1.05,
        "large >80-fn module regressed vs small module: {large_vs_small:.4}x > 1.05x"
    );

    let rep_f64 = check_scaling(
        "flat_vec_large84_f64_256_to_2048",
        256,
        5,
        |n| ArrFixture::new_with(&large, large.sym_make_f64, n),
        |fx| call_hot_f64(&large, fx),
    )?;
    assert_report(&rep_f64, BytesExpectation::ExpectZero, LINEAR_CAP)?;
    Ok(())
}

#[test]
fn flat_vec_large_module_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let large_src = build_module_source(84);
    let rep = verify_differential_with_mode(
        "flat_vec_4way",
        &large_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "flat_vec_elf_audit",
        &large_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in run_jit");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-flat-vec-elf-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let bin = dir.join("flat_vec_aot");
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
        "[flat_vec_4way] canonical={} stripped={} B debug=0 B rpaths=0 live_objects=0",
        rep.aot_canonical, elf.total_bytes
    );
    Ok(())
}

#[test]
fn flat_vec_pmu_negative_controls_fail_closed() -> TestRes {
    let q_err = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(q_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {q_err:?}"
    );

    let leak = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n).map(|i| black_box(i as u64)).collect();
            black_box(v.len() as u64)
        },
    )?;
    let a_err = leak.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(a_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {a_err:?}"
    );
    Ok(())
}
