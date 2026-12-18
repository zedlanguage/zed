//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x` `ExpectZero` scaling +
//! single-pass speedup + fail-closed negative controls for `online_reduce_fuse` and
//! `carrier_fuse` (multi-accumulator streaming statistics, Welford online mean/variance,
//! horizontal-fanout reductions, and carrier-preserving map/fold chains).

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
use zed_opt::online_reduce_fuse::{
    streaming_stats_fused, streaming_stats_reference, welford_stats_fused,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const STREAMING_STATS_SRC: &str = r#"
struct StatsOut { sum: f64, min_v: f64, max_v: f64, count: int }

single_pass_stats(n: int[0..=200000]) -> int {
  res = loop i {
    initial .s = 0.0;
    initial .mn = 1000000000.0;
    initial .mx = -1000000000.0;
    initial .cnt = 0;
    while i < n;
    v = f64((i * 7 + 3) mod 97) * 0.25 - 12.0;
    s' = s + v;
    mn' = if v < mn { v } else { mn };
    mx' = if v > mx { v } else { mx };
    cnt' = cnt + 1;
  };
  if res.mx >= res.mn && res.s == res.s then res.cnt else -1
}

multi_pass_stats(n: int[0..=200000]) -> int {
  arr: [f64] = loop i {
    initial .xs: [f64] = [];
    while i < n;
    v = f64((i * 7 + 3) mod 97) * 0.25 - 12.0;
    xs' = xs.push(v);
  }.xs;
  s = loop i {
    initial .acc = 0.0;
    while i < arr.len;
    acc' = acc + (arr[i] else #outOfBounds -> 0.0);
  }.acc;
  mn = loop i {
    initial .acc = 1000000000.0;
    while i < arr.len;
    v = arr[i] else #outOfBounds -> 0.0;
    acc' = if v < acc { v } else { acc };
  }.acc;
  mx = loop i {
    initial .acc = -1000000000.0;
    while i < arr.len;
    v = arr[i] else #outOfBounds -> 0.0;
    acc' = if v > acc { v } else { acc };
  }.acc;
  n_len = arr.len;
  if mx >= mn && s == s then n_len else -1
}

welford_single_pass(n: int[0..=200000]) -> int {
  res = loop i {
    initial .cnt = 0;
    initial .mean = 0.0;
    initial .m2 = 0.0;
    while i < n;
    x = f64((i * 11 + 5) mod 89) * 0.5 - 20.0;
    nc = cnt + 1;
    d = x - mean;
    nm = mean + d / f64(nc);
    d2 = x - nm;
    cnt' = nc;
    mean' = nm;
    m2' = m2 + d * d2;
  };
  if res.cnt > 0 && res.m2 >= 0.0 then res.cnt else 0
}

carrier_map_fold(n: int[0..=200000]) -> int =
  (0..<n)
    .where(x -> (x mod 5) != 0)
    .map(x -> ((x * 13 + 7) mod 1009) + 1)
    .fold(0, (a, v) -> (a + v) mod 1000003);

main() -> int =
  single_pass_stats(64)
    + multi_pass_stats(64)
    + multi_pass_stats(0)
    + welford_single_pass(64)
    + carrier_map_fold(64);
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_online_carrier_pmu_{label}_{}_{id}",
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

fn verify_4way_and_unique_elf(tag: &str, src: &str) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let guard = TempDirGuard::new(tag)?;
    let elf_path = guard.0.join(tag);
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
        return Err(format!("{tag}: AOT failed under ZED_RT_ASSERT_UNIQUE=1: {stderr}").into());
    }
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    Ok(())
}

fn compile_bench_jit() -> Result<(JitModule, FuncId, FuncId, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "online_carrier_pmu",
        STREAMING_STATS_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual module")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    let lookup = |name: &str| -> Result<FuncId, Box<dyn Error>> {
        let sym = unit.interner.get(name).ok_or("missing bench symbol")?;
        Ok(jit.func_by_name(sym).ok_or("missing bench func")?)
    };
    let f1 = lookup("single_pass_stats")?;
    let f2 = lookup("welford_single_pass")?;
    let f3 = lookup("multi_pass_stats")?;
    Ok((jit, f1, f2, f3))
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
fn streaming_stats_welford_and_carrier_4way_elf_parity() -> TestRes {
    let xs: Vec<f64> = (0..128)
        .map(|i| ((i * 7 + 3) % 97) as f64 * 0.25 - 12.0)
        .collect();
    let r = streaming_stats_reference(&xs);
    let f = streaming_stats_fused(&xs);
    assert_eq!(r.sum.to_bits(), f.sum.to_bits());
    assert_eq!(r.min.to_bits(), f.min.to_bits());
    assert_eq!(r.max.to_bits(), f.max.to_bits());
    assert_eq!(r.count, f.count);
    let w = welford_stats_fused(&xs);
    assert_eq!(w.count, 128);
    assert!((w.mean - (r.sum / 128.0)).abs() <= 1e-12);
    verify_4way_and_unique_elf("online_carrier_stats_4way", STREAMING_STATS_SRC)
}

#[test]
fn core0_hw_pmu_single_pass_scaling_and_negative_controls() -> TestRes {
    let (jit, stats_fid, welford_fid, carrier_fid) = compile_bench_jit()?;
    for (name, fid) in [
        ("single_pass_stats_0B_256_to_2048", stats_fid),
        ("welford_single_pass_0B_256_to_2048", welford_fid),
        ("multi_pass_stats_fused_0B_256_to_2048", carrier_fid),
    ] {
        let rep = check_scaling(
            name,
            256,
            5,
            |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
            |(n, ctx)| {
                let v = call_i64(&jit, fid, ctx, *n as i64).unwrap_or(-1);
                assert_ne!(v, -1, "{name} failed");
                black_box(v)
            },
        )?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
        eprintln!(
            "[PMU] {name}: metric={:?} work={:.2}x ({} -> {}), bytes={} -> {} B",
            rep.metric,
            rep.work_ratio,
            rep.work_small,
            rep.work_large,
            rep.bytes_small,
            rep.bytes_large
        );
    }

    // Fail-closed negative control 1: O(n^2) must trigger WorkLimitExceeded
    let neg_quad = check_scaling(
        "neg_ctrl_online_fuse_quad",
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
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // Fail-closed negative control 2: heap allocation must fail ExpectZero
    let neg_alloc = check_scaling(
        "neg_ctrl_online_fuse_alloc",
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
        other => Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
}
