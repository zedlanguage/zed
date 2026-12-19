//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler/debug/RPATH symbols, `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative-control audit for `zed/selfhost/zir/` Part B.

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
const PART_B_ENTRY: &str = "zed/selfhost/zir/tests/audit_zir_part_b_parity_pmu.zed";
const EXPECTED_PARITY: i64 = 11_111_111;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_zir_part_b_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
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

struct CertFixture {
    ctx: RefCell<RtContext>,
    cert: Option<OwnedWord>,
}

impl Drop for CertFixture {
    fn drop(&mut self) {
        if let Some(w) = self.cert.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0, "CertFixture drop leaked heap");
        }
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[zir_part_b_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

/// 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
///    `0` compiler/debug/RPATH symbols, `live_objects() == 0`) across `tree_shake`, `share`,
///    `theta_lower`, `reuse_loop_plan`, `scan`, `stream_ir`, `validate`, `remap`, and `remap_text`.
#[test]
fn zir_part_b_four_way_parity_and_aot_elf_audit() -> TestRes {
    let entry = repo_root().join(PART_B_ENTRY);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[zir_part_b] unexpected diagnostics"
    );

    let rep = verify_unit_differential("zir_part_b", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{EXPECTED_PARITY}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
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
        Some(EXPECTED_PARITY)
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT heap leak");
    drop(jit);

    let elf_path = temp_elf_path("4way");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[zir_part_b_4way] 4-way=int:{EXPECTED_PARITY}, stripped_elf={} B (< 1 MB), live_objects=0",
        elf_bytes.len()
    );
    Ok(())
}

/// Core-0 Hardware-PMU `1x -> 8x` scaling proving upgraded `remap_text.zed` (`write_cert_text_iter`
/// and `#permutation` `StrJoin`) scales linearly (`MustAllocate`, zero setup noise inside measured
/// closure, `live_objects == 0`), plus linear Part B pipeline work and `O(1)` `ExpectZero` probe.
#[test]
fn zir_part_b_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    let entry = repo_root().join(PART_B_ENTRY);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let make_sym = unit
        .interner
        .get("make_perm_cert")
        .ok_or("missing make_perm_cert")?;
    let find_fid = |name: &str| {
        res.residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| unit.interner.resolve(f.name) == Some(name))
            .map(|(id, _)| id)
    };
    let cert_fid =
        find_fid("bench_remap_cert_text_only").ok_or("missing bench_remap_cert_text_only")?;
    let lin_fid = find_fid("bench_part_b_linear").ok_or("missing bench_part_b_linear")?;
    let o1_fid = find_fid("bench_part_b_o1_probe").ok_or("missing bench_part_b_o1_probe")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let rep_remap = check_scaling(
        "zir_part_b_remap_cert_text_linear",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_arg = OwnedWord::int(n as i64);
            let cert = jit
                .call_by_name_owned(make_sym, &mut ctx, &[&n_arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            CertFixture {
                ctx: RefCell::new(ctx),
                cert: Some(cert),
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let Some(arg) = fx.cert.as_ref() else {
                return -1;
            };
            let out = jit
                .call_func_owned(cert_fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep_remap, BytesExpectation::MustAllocate)?;

    let rep_lin = check_scaling(
        "zir_part_b_catalog_stream_linear",
        256,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_func_owned(lin_fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep_lin, BytesExpectation::MustAllocate)?;

    let rep_o1 = check_scaling(
        "zir_part_b_o1_probe_zero_alloc",
        256,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_func_owned(o1_fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    eprintln!(
        "[zir_part_b_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes=({}->{})",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_small,
        rep_o1.bytes_large,
    );
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // Fail-closed negative controls: superlinear O(n^2) work, unexpected alloc, missing alloc.
    let neg_quad = check_scaling(
        "neg_control_quadratic",
        64,
        5,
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
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_control_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_no_alloc = check_scaling(
        "neg_control_missing_alloc",
        64,
        5,
        |n| n,
        |&n| black_box(n.wrapping_mul(3)),
    )?;
    assert!(matches!(
        neg_no_alloc.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    Ok(())
}
