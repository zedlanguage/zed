//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`), Core-0 Hardware-PMU `1x -> 8x` `ExpectZero` scaling,
//! `Release` vs `Off` retired-instruction speedup, and all 3 fail-closed negative
//! controls (`neg_super`, `neg_sub` with LCG, `neg_alloc`) for profitability-guided
//! counted `Theta` loop unrolling (`2x`/`4x` with exact scalar remainder epilogue).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, assert_bytes_ratio,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LOOP_UNROLL_BENCH_SRC: &str = r#"
checksum_loop(n: int) -> int = loop i {
  initial .acc = 17;
  while i < n;
  acc' = (acc * 31 + i * 7 + 3) mod 1000003;
}.acc;

prefix_accumulate(n: int) -> int = loop i {
  initial .s1 = 0;
  initial .s2 = 0;
  while i < n;
  ns1 = s1 + i + 1;
  s1' = ns1;
  s2' = (s2 + ns1) mod 1000003;
}.s2;

dot_product_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  a = (i * 5 + 1) mod 29;
  b = (i * 3 + 2) mod 17;
  acc' = acc + a * b;
}.acc;

main() -> int {
  c = checksum_loop(-5)
    + checksum_loop(-1)
    + checksum_loop(0)
    + checksum_loop(1)
    + checksum_loop(2)
    + checksum_loop(3)
    + checksum_loop(4)
    + checksum_loop(5)
    + checksum_loop(7)
    + checksum_loop(8)
    + checksum_loop(9)
    + checksum_loop(1000);
  p = prefix_accumulate(0)
    + prefix_accumulate(1)
    + prefix_accumulate(3)
    + prefix_accumulate(4)
    + prefix_accumulate(5)
    + prefix_accumulate(8)
    + prefix_accumulate(9);
  d = dot_product_loop(0) + dot_product_loop(3) + dot_product_loop(4) + dot_product_loop(9);
  c + p + d
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_loop_unroll_pmu_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_level_jit(level: MiddleEndLevel) -> Result<(JitModule, FuncId, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "loop_unroll_bench",
        LOOP_UNROLL_BENCH_SRC,
        CompileConfig::at(level),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual module")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    let lookup = |name: &str| -> Result<FuncId, Box<dyn Error>> {
        let sym = unit.interner.get(name).ok_or("missing bench symbol")?;
        Ok(jit.func_by_name(sym).ok_or("missing bench func")?)
    };
    let chk = lookup("checksum_loop")?;
    let pre = lookup("prefix_accumulate")?;
    Ok((jit, chk, pre))
}

fn call_i64(
    jit: &JitModule,
    fid: FuncId,
    ctx: &RefCell<RtContext>,
    n: i64,
) -> Result<i64, Box<dyn Error>> {
    let mut guard = ctx.borrow_mut();
    let arg = OwnedWord::int(n);
    let out = jit.call_func_owned(fid, &mut guard, &[&arg])?;
    if guard.heap.live_objects() != 0 {
        return Err(format!("PMU hot loop leaked {} objects", guard.heap.live_objects()).into());
    }
    Ok(out.as_int().unwrap_or(0))
}

#[test]
fn loop_unroll_4way_boundary_parity_and_stripped_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "loop_unroll_boundaries",
        LOOP_UNROLL_BENCH_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "loop_unroll_elf",
        LOOP_UNROLL_BENCH_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let guard = TempDirGuard::new("elf")?;
    let elf_path = guard.0.join("loop_unroll_elf");
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());

    let out = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("AOT failed under ZED_RT_ASSERT_UNIQUE=1: {stderr}").into());
    }
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "JIT leaked heap objects");
    Ok(())
}

fn run_all_three_negative_controls() -> TestRes {
    // 1. neg_super: O(n^2) must fail linear check with WorkLimitExceeded
    let neg_super = check_scaling(
        "neg_super_loop_unroll",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    match neg_super {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => return Err(format!("neg_super expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. neg_sub: O(1) LCG must fail Linear { min_ratio: 4.0 }
    let neg_sub = check_scaling(
        "neg_sub_loop_unroll_lcg",
        256,
        5,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            x ^= x >> 33;
            black_box(x)
        },
    )?;
    match neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }) {
        Err(BenchError::WorkBelowMinimum { .. }) => {}
        other => return Err(format!("neg_sub expected WorkBelowMinimum, got {other:?}").into()),
    }

    // 3. neg_alloc: heap allocation must fail ExpectZero
    let neg_alloc = check_scaling(
        "neg_alloc_loop_unroll",
        64,
        5,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(black_box(i as u64));
            }
            black_box(v)
        },
    )?;
    match assert_bytes_ratio(&neg_alloc, BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => Ok(()),
        other => Err(format!("neg_alloc expected UnexpectedAllocation, got {other:?}").into()),
    }
}

#[test]
fn core0_hw_pmu_loop_unroll_scaling_speedup_and_negative_controls() -> TestRes {
    let (jit_off, chk_off, _) = compile_level_jit(MiddleEndLevel::Off)?;
    let (jit_rel, chk_rel, pre_rel) = compile_level_jit(MiddleEndLevel::Release)?;

    let rep_off = check_scaling(
        "checksum_opt_off_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let v = call_i64(&jit_off, chk_off, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(v, -1);
            black_box(v)
        },
    )?;
    let rep_rel = check_scaling(
        "checksum_opt_release_unroll_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let v = call_i64(&jit_rel, chk_rel, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(v, -1);
            black_box(v)
        },
    )?;
    rep_rel.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(&rep_rel, BytesExpectation::ExpectZero)?;
    assert!(
        rep_rel.work_large < rep_off.work_large,
        "expected Release unrolled work {} < Off work {}",
        rep_rel.work_large,
        rep_off.work_large
    );
    eprintln!(
        "[PMU] checksum Off={} vs Release={} ({:.2}x speedup), scaling={:.2}x, bytes={}->{} B",
        rep_off.work_large,
        rep_rel.work_large,
        rep_off.work_large as f64 / (rep_rel.work_large.max(1) as f64),
        rep_rel.work_ratio,
        rep_rel.bytes_small,
        rep_rel.bytes_large
    );

    let rep_pre = check_scaling(
        "prefix_accumulate_unroll_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let v = call_i64(&jit_rel, pre_rel, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(v, -1);
            black_box(v)
        },
    )?;
    rep_pre.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(&rep_pre, BytesExpectation::ExpectZero)?;

    run_all_three_negative_controls()
}
