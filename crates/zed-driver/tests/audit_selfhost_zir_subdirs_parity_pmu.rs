//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler/debug/RPATH symbols, `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative-control audit for `zed/selfhost/zir/*/` subdirectories (Slice Z1).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_workspace_file, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_zir_z1_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_workspace_four_way_and_aot(rel_entry: &str, tag: &str, expected: i64) -> TestRes {
    let entry = repo_root().join(rel_entry);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics found"
    );

    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(
        out.as_ref(&ctx.heap)?.as_word().as_int(),
        Some(expected),
        "[{tag}] JIT result mismatch"
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let elf_path = temp_elf_path(tag);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[zir_z1_4way] {tag}: 4-way=int:{expected}, stripped_elf={} B (< 1 MB), live_objects=0",
        elf_bytes.len()
    );
    Ok(())
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

struct DimFixture {
    ctx: RefCell<RtContext>,
    dim: Option<OwnedWord>,
    expected_len: i64,
}

impl Drop for DimFixture {
    fn drop(&mut self) {
        if let Some(w) = self.dim.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0, "DimFixture drop leaked heap");
        }
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[zir_z1_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "work ratio {:.2}x exceeded 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    Ok(())
}

/// 1. 4-way differential parity + stripped AOT ELF `< 1 MB` + `0` compiler/debug/RPATH symbols +
///    `live_objects == 0` across `audit_zir_subdirs_parity.zed` (`ad_jvp`, `ad_vjp`, `layout`,
///    `patch_eval`, `rc_reuse`, `rc_verify`, `validate_ports`), `audit_zir_subdirs_pmu.zed`, and
///    `audit_zir_parity_test.zed` (`hash`, `tree_shake`, `patch_hash`).
#[test]
fn zir_subdirs_four_way_parity_and_aot_elf_audit() -> TestRes {
    audit_workspace_four_way_and_aot(
        "zed/selfhost/zir/tests/audit_zir_subdirs_parity.zed",
        "zir_subdirs_z1",
        111111,
    )?;
    audit_workspace_four_way_and_aot(
        "zed/selfhost/zir/tests/audit_zir_subdirs_pmu.zed",
        "zir_subdirs_pmu",
        100,
    )?;
    audit_workspace_four_way_and_aot(
        "zed/selfhost/zir/tests/audit_zir_parity_test.zed",
        "zir_parity_suite",
        7,
    )?;
    Ok(())
}

/// 2. Core-0 Hardware-PMU `1x -> 8x` linear scaling proving `layout_dim_show` (upgraded from
///    `O(n^2)` `++` to `O(n)` `StrJoin` `.concat("*")`) scales linearly with
///    `BytesExpectation::MustAllocate` and `live_objects == 0`, with zero setup noise inside the
///    measured closure.
#[test]
fn pmu_scaling_layout_dim_show_linear() -> TestRes {
    let entry = repo_root().join("zed/selfhost/zir/tests/audit_zir_subdirs_pmu.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let make_sym = unit
        .interner
        .get("make_sym_dim")
        .ok_or("missing make_sym_dim")?;
    let bench_fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_layout_dim_show_only"))
        .map(|(id, _)| id)
        .ok_or("missing bench_layout_dim_show_only")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "zir_z1_layout_dim_show_linear",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_arg = OwnedWord::int(n as i64);
            let dim = jit
                .call_by_name_owned(make_sym, &mut ctx, &[&n_arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            // `"2*"` (2) + `n` copies of `"dX"` (2n) + `n - 1` copies of `"*"` (n - 1) = 3n + 1
            let expected_len = (3 * n + 1) as i64;
            DimFixture {
                ctx: RefCell::new(ctx),
                dim: Some(dim),
                expected_len,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let arg = fx.dim.as_ref().expect("dim initialized");
            let out = jit
                .call_func_owned(bench_fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(val, fx.expected_len);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

/// 3. Core-0 Hardware-PMU `1x -> 8x` scaling proving `PATCH_EVAL_ATOM` constant-map lookups +
///    `swizzle_spec_eq` allocate `0 B` (`BytesExpectation::ExpectZero`) and scale linearly.
#[test]
fn pmu_scaling_patch_eval_const_map_zero_alloc() -> TestRes {
    let entry = repo_root().join("zed/selfhost/zir/tests/audit_zir_subdirs_pmu.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| {
            unit.interner.resolve(f.name) == Some("bench_patch_eval_const_map_zero_alloc")
        })
        .map(|(id, _)| id)
        .ok_or("missing bench_patch_eval_const_map_zero_alloc")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "zir_z1_patch_eval_const_map_zero_alloc",
        2048,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let out = jit
                .call_func_owned(fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::ExpectZero)
}

/// 4. Fail-closed negative controls proving `UnexpectedAllocation` and `WorkLimitExceeded` catch
///    regressions.
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let alloc_rep = check_scaling(
        "zir_z1_neg_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "zir_z1_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
