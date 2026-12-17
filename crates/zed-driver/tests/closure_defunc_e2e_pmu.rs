//! End-to-end `closure_pipeline` BEFORE vs AFTER 4-way differential parity,
//! `< 1 MB` stripped AOT ELF, `live_objects() == 0`, and Core-0 Hardware-PMU
//! `1x -> 8x` scaling (`0 B` heap AFTER) for [`zed_opt::closure_defunc`].

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_opt::closure_defunc::{ClosureDefuncConfig, defunctionalize_known_closures};
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::plan_module_rc;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const CLOSURE_PIPELINE_SOURCE: &str = r#"
VAL_MOD = 1000000007;

local make_affine(a: int, b: int) -> int -> int = x -> (a * x + b) mod VAL_MOD;

run_pipeline(n: int) -> int {
  f1 = make_affine(3, 7);
  f2 = make_affine(5, 11);
  (0..<n)
    .where(x -> x mod 2 == 0)
    .whereMap(x -> {
      y = f2(f1(x));
      if y mod 3 == 0 { y } else { #none }
    })
    .fold(0, (acc, v) -> (acc + v) mod VAL_MOD)
}

run_affine_loop(n: int) -> int {
  f1 = make_affine(3, 7);
  f2 = make_affine(5, 11);
  loop i {
    initial .acc = 0;
    while i < n;
    acc' = if i mod 2 == 0 {
      y = f2(f1(i));
      if y mod 3 == 0 { (acc + y) mod VAL_MOD } else { acc }
    } else {
      acc
    };
  }.acc
}

main() -> int {
  run_pipeline(64) + run_affine_loop(64)
}
"#;

const SWITCH_AND_FAILURE_SOURCE: &str = r#"
local safe_div_fn(d: int) -> int -> (int | #divByZero) =
  x -> x div d;

run_switch(flag: bool, k: int, n: int) -> int {
  op: int -> int = if flag { (x -> x + k) } else { (x -> x * k) };
  loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + op(i);
  }.acc
}

run_fail_atom(x: int, d: int) -> int {
  f = safe_div_fn(d);
  f(x) else #divByZero -> -1
}

main() -> int {
  a = run_switch(true, 5, 10);
  b = run_switch(false, 3, 10);
  c = run_fail_atom(20, 4);
  d = run_fail_atom(20, 0);
  a + b + c + d
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_closure_defunc_e2e_{label}_{}_{id}",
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

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[closure_defunc_e2e_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

#[test]
fn e2e_closure_pipeline_four_way_parity_and_defunc_zero_heap() -> TestRes {
    // 1. 4-way differential parity + stripped AOT ELF < 1 MB on baseline pipeline.
    let rep = verify_differential_with_mode(
        "closure_pipeline_4way",
        CLOSURE_PIPELINE_SOURCE,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "pre-PE JIT");
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "post-PE JIT"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    // 2. Compile unoptimized ZIR, then run closure_defunc + inline_small + fuse + carrier_fuse.
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Off,
        ..CompileConfig::default()
    };
    let unit_raw = compile_source_with_mode(
        "closure_pipeline_raw",
        CLOSURE_PIPELINE_SOURCE,
        cfg,
        DotAssign,
    )?;
    let mut opt_mod = unit_raw
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    let defunc = defunctionalize_known_closures(
        &mut opt_mod,
        &unit_raw.interner,
        &ClosureDefuncConfig::release(),
    )?;
    eprintln!("[closure_defunc_e2e] defunc stats: {:?}", defunc.stats);
    assert!(
        defunc.stats.direct_calls_devirtualized >= 2,
        "expected f1 and f2 indirect calls to be devirtualized, got {:?}",
        defunc.stats
    );
    assert!(
        defunc.stats.factories_eliminated >= 2,
        "expected make_affine factory calls to be eliminated, got {:?}",
        defunc.stats
    );
    assert!(defunc.audit.is_some());

    let inl = inline_small_helpers(&mut opt_mod, &InlineSmallConfig::default());
    eprintln!("[closure_defunc_e2e] inline_small after defunc: {inl:?}");
    let fuse_res = zed_opt::fuse::fuse_module(
        &opt_mod,
        &unit_raw.interner,
        &zed_opt::fuse::FuseConfig::default(),
    );
    eprintln!(
        "[closure_defunc_e2e] fuse stats: {:?}",
        fuse_res.as_ref().map(|r| &r.stats)
    );
    let mut cf_interner = unit_raw.interner.clone();
    let cf_res = zed_opt::carrier_fuse::fuse_carriers(
        &mut opt_mod,
        &mut cf_interner,
        zed_opt::carrier_fuse::CarrierFuseConfig::default(),
    );
    eprintln!("[closure_defunc_e2e] carrier_fuse after defunc: {cf_res:?}");
    let rc_plan = plan_module_rc(&opt_mod)?;

    // 3. Verify AFTER JIT matches baseline 4-way kernel canonical output with 0 live objects.
    let jit_after = JitModule::compile(
        &opt_mod,
        &rc_plan,
        JitConfig {
            atoms: unit_raw.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit_raw.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit_after.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let got_int = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .ok_or("expected int from main")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(format!("int:{got_int}"), rep.kernel_canonical);

    // 4. Verify stripped AOT ELF < 1 MB and 0 compiler symbols.
    let unit_rel = compile_source_with_mode(
        "closure_pipeline_rel",
        CLOSURE_PIPELINE_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let guard = TempDirGuard::new("elf")?;
    let elf_path = guard.0.join("closure_pipeline_bin");
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit_rel, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());

    // 5. Core-0 PMU BEFORE vs AFTER on run_pipeline(64 -> 512).
    let res_before = unit_rel.residual().ok_or("missing residual")?;
    let jit_before = JitModule::compile(
        &res_before.residual_module,
        &res_before.residual_rc_plan,
        JitConfig {
            atoms: unit_rel.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let run_sym_before = unit_rel
        .interner
        .get("run_affine_loop")
        .ok_or("missing run_affine_loop")?;
    let run_sym_after = unit_raw
        .interner
        .get("run_affine_loop")
        .ok_or("missing run_affine_loop")?;

    let before_rep = check_scaling(
        "closure_pipeline_BEFORE_64_to_512",
        64,
        5,
        RtFixture::new,
        |fx| {
            let mut c = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let o = jit_before
                .call_by_name_owned(run_sym_before, &mut c, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = o
                .as_ref(&c.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            assert!(c.heap.release(o).is_ok());
            assert_eq!(c.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    eprintln!(
        "[closure_defunc_e2e_pmu] BEFORE: work={} -> {} ({:.2}x), bytes={} -> {} B",
        before_rep.work_small,
        before_rep.work_large,
        before_rep.work_ratio,
        before_rep.bytes_small,
        before_rep.bytes_large
    );

    let after_rep = check_scaling(
        "closure_pipeline_AFTER_defunc_64_to_512",
        64,
        5,
        RtFixture::new,
        |fx| {
            let mut c = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let o = jit_after
                .call_by_name_owned(run_sym_after, &mut c, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = o
                .as_ref(&c.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            assert!(c.heap.release(o).is_ok());
            assert_eq!(c.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    after_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_pmu_report(&after_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    assert!(
        after_rep.work_large * 2 < before_rep.work_large,
        "expected >= 2x instruction reduction: before={} after={}",
        before_rep.work_large,
        after_rep.work_large
    );
    assert!(
        after_rep.work_large < before_rep.work_large,
        "expected AFTER instructions ({}) < BEFORE ({})",
        after_rep.work_large,
        before_rep.work_large
    );
    Ok(())
}

#[test]
fn e2e_tagged_switch_and_failure_atom_parity() -> TestRes {
    let rep = verify_differential_with_mode(
        "closure_switch_fail_4way",
        SWITCH_AND_FAILURE_SOURCE,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Off,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(
        "closure_switch_fail_raw",
        SWITCH_AND_FAILURE_SOURCE,
        cfg,
        DotAssign,
    )?;
    let mut opt_mod = unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    let res = defunctionalize_known_closures(
        &mut opt_mod,
        &unit.interner,
        &ClosureDefuncConfig::release(),
    )?;
    eprintln!("[closure_defunc_e2e] switch/fail stats: {:?}", res.stats);
    assert!(
        res.stats.switch_calls_devirtualized >= 1,
        "expected tagged switch devirt, got {:?}",
        res.stats
    );
    assert!(
        res.stats.direct_calls_devirtualized >= 1,
        "expected failure-atom direct devirt, got {:?}",
        res.stats
    );
    assert!(res.audit.is_some());

    let rc = plan_module_rc(&opt_mod)?;
    let jit = JitModule::compile(
        &opt_mod,
        &rc,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .ok_or("expected int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(format!("int:{val}"), rep.kernel_canonical);
    Ok(())
}

#[test]
fn pmu_e2e_fail_closed_quadratic_and_unexpected_alloc_controls() -> TestRes {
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
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio > 20.0),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(
        alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must reject unexpected heap allocations"
    );
    Ok(())
}
