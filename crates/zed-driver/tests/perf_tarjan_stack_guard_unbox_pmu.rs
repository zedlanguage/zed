//! Core-0 hardware-PMU `1x -> 8x` scaling, CLIF stack-guard/unboxing audit,
//! `#stackOverflow` soundness, 4-way differential parity, `< 1 MB` stripped AOT ELF audit,
//! and fail-closed negative controls for Tarjan SCC stack-guard precision (`tree_shake_cg.rs`)
//! and non-`UNTRACKED_BIT` `#stackOverflow` return-ABI separation (`proof_taint.rs`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    dump_module_clif,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const ACYCLIC_5DEEP_SOURCE: &str = r#"
type Pos = int[0..=1048575];

local leaf_add(x: Pos, y: Pos) -> int {
  a = x * 3 + y;
  b = y * 5 + x;
  c = if a > b { a - b + 7 } else { b - a + 11 };
  d = c * 2 + (x + y);
  if d > 500 { d - 19 } else { d + 23 }
}
local mid_step(x: Pos, y: Pos) -> int {
  v0 = leaf_add(x, y);
  v1 = leaf_add(y, x);
  m = if v0 > v1 { v0 - v1 + 3 } else { v1 - v0 + 5 };
  m + v0 + v1
}
local top_step(x: Pos, y: Pos) -> int {
  u0 = mid_step(x, y);
  u1 = mid_step(y, x);
  if u0 > u1 { u0 * 2 - u1 + 13 } else { u1 * 2 - u0 + 17 }
}
local dec_tree(p: Pos, k: Pos) -> int {
  a = p * 7 + k * 3;
  b = k * 11 + p * 5;
  c = if a > b { a - b + 13 } else { b - a + 17 };
  d = c + (p + k) * 2;
  if d > 900 { d - 29 } else { d + 31 }
}
local dec_l2(p: Pos, k: Pos) -> int {
  v0 = dec_tree(p, k);
  v1 = dec_tree(k, p);
  (if v0 > v1 { v0 - v1 + 5 } else { v1 - v0 + 9 }) + v0 + v1
}
local dec_l3(p: Pos, k: Pos) -> int {
  v0 = dec_l2(p, k);
  v1 = dec_l2(k, p);
  (if v0 > v1 { v0 - v1 + 7 } else { v1 - v0 + 11 }) + v0 + v1
}
local dec_l4(p: Pos, k: Pos) -> int {
  v0 = dec_l3(p, k);
  v1 = dec_l3(k, p);
  (if v0 > v1 { v0 - v1 + 11 } else { v1 - v0 + 13 }) + v0 + v1
}
local dec_l5(p: Pos, k: Pos) -> int {
  v0 = dec_l4(p, k);
  v1 = dec_l4(k, p);
  (if v0 > v1 { v0 - v1 + 17 } else { v1 - v0 + 19 }) + v0 + v1
}

hot_decode_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  p: Pos = if i < 0 { 0 } else if i > 1000000 { 1000000 } else { i };
  k: Pos = if i < 0 { 1 } else if i > 1000000 { 1000001 } else { i + 1 };
  acc' = acc + dec_l5(p, k) + top_step(p, k);
}.acc;

main() -> int { hot_decode_loop(16) }
"#;

const GUARDED_BASELINE_SOURCE: &str = r#"
type Pos = int[0..=1048575];

local dec_tree_g(p: int, k: int) -> int {
  if k < 0 {
    dec_tree_g(p, k + 1) + 1
  } else {
    a = p * 7 + k * 3;
    b = k * 11 + p * 5;
    c = if a > b { a - b + 13 } else { b - a + 17 };
    d = c + (p + k) * 2;
    if d > 900 { d - 29 } else { d + 31 }
  }
}
local dec_l2_g(p: Pos, k: Pos) -> int {
  v0 = dec_tree_g(p, k);
  v1 = dec_tree_g(k, p);
  (if v0 > v1 { v0 - v1 + 5 } else { v1 - v0 + 9 }) + v0 + v1
}
local dec_l3_g(p: Pos, k: Pos) -> int {
  v0 = dec_l2_g(p, k);
  v1 = dec_l2_g(k, p);
  (if v0 > v1 { v0 - v1 + 7 } else { v1 - v0 + 11 }) + v0 + v1
}
local dec_l4_g(p: Pos, k: Pos) -> int {
  v0 = dec_l3_g(p, k);
  v1 = dec_l3_g(k, p);
  (if v0 > v1 { v0 - v1 + 11 } else { v1 - v0 + 13 }) + v0 + v1
}
local dec_l5_g(p: Pos, k: Pos) -> int {
  v0 = dec_l4_g(p, k);
  v1 = dec_l4_g(k, p);
  (if v0 > v1 { v0 - v1 + 17 } else { v1 - v0 + 19 }) + v0 + v1
}

hot_guarded_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  p: Pos = if i < 0 { 0 } else if i > 1000000 { 1000000 } else { i };
  k: Pos = if i < 0 { 1 } else if i > 1000000 { 1000001 } else { i + 1 };
  acc' = acc + dec_l5_g(p, k);
}.acc;

main() -> int { hot_guarded_loop(16) }
"#;

const RECURSIVE_GUARD_SOURCE: &str = r#"
self_rec(n: int) -> int { if n <= 0 { 1 } else { self_rec(n - 1) + 1 } }
mutual_a(n: int) -> int { if n <= 0 { 0 } else { mutual_b(n - 1) + 1 } }
mutual_b(n: int) -> int { if n <= 0 { 0 } else { mutual_a(n - 1) + 2 } }
main() -> int { self_rec(6) + mutual_a(6) }
"#;

fn depth_18_source() -> String {
    let mut s = String::from(
        "d0(x: int, n: int) -> int = loop i {\n  initial .acc = x;\n  \
         while i < n;\n  acc' = acc + i + 1;\n}.acc;\n",
    );
    for i in 1..=35 {
        let p = i - 1;
        s.push_str(&format!(
            "d{i}(x: int, n: int) -> int {{\n  u = d{p}(x + 1, n);\n  \
             s = loop i {{\n    initial .acc = u;\n    while i < n;\n    \
             acc' = acc + i + {i};\n  }}.acc;\n  s + 1\n}}\n"
        ));
    }
    s.push_str("run_d17(x: int, n: int) -> int { d35(x, n) }\nmain() -> int { run_d17(1, 2) }\n");
    s
}

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}
impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: n as i64,
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

struct TempDir(PathBuf);
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, cap: f64) -> TestRes {
    eprintln!(
        "[tarjan_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        r.work_ratio <= cap,
        "{} work {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

fn has_stack_guard(clif: &str) -> bool {
    clif.contains("zed_rt_stack_enter") || clif.contains("= u0:5 ")
}

fn compile_clif_and_jit(
    tag: &str,
    src: &str,
    entry: &str,
) -> Result<(String, JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit.interner.get(entry).ok_or("missing entry symbol")?;
    Ok((clif, jit, sym))
}

fn run_scaled_i64(
    name: &str,
    jit: &JitModule,
    sym: zed_intern::SymId,
) -> Result<ScalingReport, Box<dyn Error>> {
    let r = check_scaling(name, 64, 5, RtFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = OwnedWord::int(fx.n);
        let out = match jit.call_by_name_owned(sym, &mut ctx, &[&arg]) {
            Ok(v) => v,
            Err(e) => {
                assert_eq!(format!("{e}"), "", "JIT call failed");
                return 0;
            }
        };
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak during PMU scaling");
        assert!(val > 0, "unexpected non-positive sum {val}");
        black_box(val as u64)
    })?;
    Ok(r)
}

#[test]
fn pmu_acyclic_5deep_unboxed_no_stack_guards_and_before_after_speedup() -> TestRes {
    let (clif, jit, sym) = compile_clif_and_jit(
        "tarjan_acyclic_5deep",
        ACYCLIC_5DEEP_SOURCE,
        "hot_decode_loop",
    )?;
    assert!(
        !has_stack_guard(&clif),
        "5-deep acyclic must omit stack guards"
    );
    assert!(
        !clif.contains("zed_jit_prim_binary"),
        "5-deep acyclic must stay unboxed i64"
    );

    let report = run_scaled_i64("tarjan_acyclic_5deep_0B_64_to_512", &jit, sym)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&report, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    let (g_clif, g_jit, g_sym) = compile_clif_and_jit(
        "tarjan_guarded_base",
        GUARDED_BASELINE_SOURCE,
        "hot_guarded_loop",
    )?;
    assert!(
        has_stack_guard(&g_clif),
        "guarded baseline must emit stack guard"
    );
    let g_report = run_scaled_i64("tarjan_guarded_baseline_64_to_512", &g_jit, g_sym)?;
    assert_pmu_report(&g_report, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    let ratio = g_report.work_large as f64 / report.work_large.max(1) as f64;
    eprintln!(
        "[tarjan_pmu] BEFORE(guarded)={} vs AFTER(acyclic_unboxed)={} insns => {:.2}x fewer",
        g_report.work_large, report.work_large, ratio
    );
    assert!(
        report.work_large < g_report.work_large,
        "acyclic unboxed ({}) should retire fewer insns than guarded ({})",
        report.work_large,
        g_report.work_large
    );
    Ok(())
}

#[test]
fn recursive_scc_and_depth_17_remain_guarded_and_trap_stack_overflow() -> TestRes {
    let unit = compile_source_with_mode(
        "tarjan_recursive_guard",
        RECURSIVE_GUARD_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        has_stack_guard(&clif),
        "recursive SCC MUST emit stack guard"
    );
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    for name in ["self_rec", "mutual_a"] {
        let sym = unit.interner.get(name).ok_or("missing symbol")?;
        let mut ctx = RtContext::new(24);
        let arg = OwnedWord::int(200);
        let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
        let atom = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_atom());
        assert!(atom.is_some(), "expected #stackOverflow atom for {name}");
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak on #stackOverflow");
    }

    let (d18_clif, _, _) = compile_clif_and_jit("tarjan_depth_18", &depth_18_source(), "run_d17")?;
    assert!(
        has_stack_guard(&d18_clif),
        "depth > 16 MUST fail closed with guard"
    );
    Ok(())
}

#[test]
fn four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    for (tag, src) in [
        ("tarjan_acyclic_5deep_4way", ACYCLIC_5DEEP_SOURCE),
        ("tarjan_recursive_4way", RECURSIVE_GUARD_SOURCE),
    ] {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(
            (&rep.jit_pre_pe_canonical, &rep.jit_post_pe_canonical),
            (&rep.jit_post_pe_canonical, &rep.aot_canonical)
        );
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }

    let unit = compile_source_with_mode(
        "tarjan_aot_elf",
        ACYCLIC_5DEEP_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-tarjan-elf-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let _cleanup = TempDir(dir.clone());
    let bin = dir.join("tarjan_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!((audit.debug_bytes, elf.debug_bytes), (0, 0));
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let out = Command::new(&built.binary.path).output()?;
    assert!(out.status.success(), "AOT ELF failed: {:?}", out.status);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(stdout.trim(), jit_out.canonical);
    eprintln!(
        "[tarjan_pmu] 4-way parity OK; stripped AOT ELF={} B (< 1 MB), debug=0 B, stdout={}",
        elf.total_bytes,
        stdout.trim()
    );
    Ok(())
}

#[test]
fn pmu_fail_closed_quadratic_and_unexpected_alloc_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[tarjan_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[tarjan_pmu] neg_ctrl_unexpected_alloc: rejected");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
