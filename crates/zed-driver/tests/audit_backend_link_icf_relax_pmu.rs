//! Pure-Zed linker ICF (`MergeFunctions`) & `MachBuffer` short-branch relaxation (§6.1) audit:
//! 4-way differential parity, measurable ELF64 size shrinkage, `@cryptosafe` & exported
//! address-taken isolation, and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative
//! controls for `zed/backend/link/icf_relax.zed`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_icf_relax_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

fn link_dir_source(tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join("zed/backend/link");
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }

    let entry_path = tmp.path().join("_icf_relax_driver.zed");
    fs::write(&entry_path, driver_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_staged_jit(
    tag: &str,
    driver_src: &str,
    fns: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let linked = link_dir_source(tag, driver_src)?;
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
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
    let mut syms = Vec::with_capacity(fns.len());
    for name in fns {
        syms.push(
            unit.interner
                .get(name)
                .ok_or_else(|| format!("missing fn `{name}`"))?,
        );
    }
    Ok((jit, syms))
}

fn verify_four_way(tag: &str, driver_src: &str, expected: i64) -> TestRes {
    let linked = link_dir_source(tag, driver_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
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
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "[{tag}] unique poison trip"
    );

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_icf_relax_aot_{tag}_{}_{seq}",
        std::process::id()
    ));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_icf_relax_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work {:.2}x > {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!("{} bytes {:.2}x > {:.1}x", rep.name, br, PREFERRED_RATIO).into());
    }
    Ok(())
}

fn run_staged_scaling(
    tag: &str,
    bench_name: &str,
    driver: &str,
    build_fn: &str,
    bench_fn: &str,
    small: usize,
    large: usize,
) -> TestRes {
    let (jit, syms) = compile_staged_jit(tag, driver, &[build_fn, bench_fn])?;
    let (build_sym, bench_sym) = (syms[0], syms[1]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let built: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::new());
    let rep = check_scaling(
        bench_name,
        small,
        large,
        |n| {
            let mut c = ctx.borrow_mut();
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let img = jit
                .call_by_name_owned(build_sym, &mut c, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let mut inputs = built.borrow_mut();
            let idx = inputs.len();
            inputs.push(img);
            idx
        },
        |&idx| {
            let mut c = ctx.borrow_mut();
            let inputs = built.borrow();
            let out = jit
                .call_by_name_owned(bench_sym, &mut c, &[&inputs[idx]])
                .ok();
            let v = out
                .as_ref()
                .and_then(|w| w.as_ref(&c.heap).ok())
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            if let Some(w) = out {
                let _ = c.heap.release(w);
            }
            black_box(v);
        },
    )?;
    {
        let mut c = ctx.borrow_mut();
        for w in built.into_inner() {
            c.heap.release(w)?;
        }
        assert_eq!(c.heap.live_objects(), 0, "[{tag}] leaked objects");
        assert_eq!(
            c.heap.unique_poison_trips(),
            0,
            "[{tag}] unique poison trip"
        );
    }
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
/// `0` compiler symbols, `live_objects() == 0`, `unique_poison_trips() == 0`) proving
/// `MergeFunctions` ICF (`@cryptosafe` & exported address-taken isolation, ELF64 size shrinkage)
/// and x86-64 + ARM64 `MachBuffer` short-branch relaxation.
#[test]
fn audit_icf_relax_01_four_way_parity_and_elf_shrinkage() -> TestRes {
    let icf_driver = r#"
import icf_relax_tests.{test_icf_cryptosafe_and_exported_addr_taken_isolation, test_icf_merge_functions_and_elf_shrinkage};
main() -> int {
  if test_icf_merge_functions_and_elf_shrinkage()
    && test_icf_cryptosafe_and_exported_addr_taken_isolation()
  then 101 else 0
}
"#;
    verify_four_way("icf_merge_4way", icf_driver, 101)?;

    let x64_driver = r#"
import icf_relax_tests.{test_x64_relax_boundaries_cascade_and_elf};
main() -> int = if test_x64_relax_boundaries_cascade_and_elf() then 102 else 0;
"#;
    verify_four_way("x64_relax_4way", x64_driver, 102)?;

    let a64_driver = r#"
import icf_relax_tests.{test_a64_relax_bcond_cbz_b_exact_boundaries, test_a64_relax_emit_verify_and_elf64_shrink};
main() -> int {
  if test_a64_relax_bcond_cbz_b_exact_boundaries()
    && test_a64_relax_emit_verify_and_elf64_shrink()
  then 103 else 0
}
"#;
    verify_four_way("a64_relax_4way", a64_driver, 103)
}

/// Core-0 hardware-PMU `1x -> 8x` scaling of `icf_relax::merge_functions_icf` over `64 -> 512`
/// functions mixing foldable duplicates, `@cryptosafe` functions, and exported address-taken symbols.
#[test]
fn audit_icf_relax_02_pmu_merge_functions_scaling() -> TestRes {
    let driver = r#"
import icf_relax.{icf_policy_new, merge_functions_icf};
import unit_image.{UI_RELOC, UI_SEC, UI_TGT, UnitImage, ui_add_atom, ui_add_reloc, ui_set_entry, unit_image_new};
build_img(n: int) -> UnitImage {
  entry = loop i { initial .b: [int] = []; while i < n; b' = b.push(0xE8).push(0).push(0).push(0).push(0); }.b.push(0xC3);
  e0 = ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], entry, 16, 0);
  leaf = [0xB8, 42, 0, 0, 0, 0xC3];
  st = loop i {
    initial .img = e0;
    while i < n;
    a_id = i + 1;
    i1 = ui_add_atom(img, "fn_dup", UI_SEC[#text], leaf, 16, 0);
    img' = ui_add_reloc(i1, 0, i * 5 + 1, UI_RELOC[#x64Pc32], a_id, UI_TGT[#atom], -4);
  }.img;
  ui_set_entry(st, 0)
}
bench_icf(img: UnitImage) -> int {
  pol = icf_policy_new([], [1, 2], [3]);
  match merge_functions_icf(img, pol) { #invalidImage -> -1, r -> r.folded_count }
}
main() -> int = bench_icf(build_img(8));
"#;
    run_staged_scaling(
        "pmu_merge_fns",
        "icf_merge_functions_cryptosafe",
        driver,
        "build_img",
        "bench_icf",
        64,
        512,
    )
}

/// Core-0 hardware-PMU `1x -> 8x` scaling of x86-64 `icf_relax::relax_x64` + `verify_x64_relax`
/// over `128 -> 1024` repeating hot-loop + long-branch blocks.
#[test]
fn audit_icf_relax_03_pmu_x64_relax_scaling() -> TestRes {
    let driver = r#"
import icf_relax.{relax_x64, verify_x64_relax};
import mach_buffer.{MachBuffer, mach_buf_jcc, mach_buf_jmp, mach_buf_label, mach_buf_new, mach_buf_nops};
build_x64(n: int) -> MachBuffer = loop i {
  initial .b = mach_buf_new(n * 2);
  while i < n;
  l0 = i * 2;
  l1 = l0 + 1;
  b1 = mach_buf_label(b, l0);
  b2 = mach_buf_jcc(b1, 5, l1);
  b3 = mach_buf_nops(b2, 16);
  b4 = mach_buf_jmp(b3, l0);
  b' = mach_buf_label(b4, l1);
}.b;
bench_x64(b: MachBuffer) -> int = match relax_x64(b) {
  #invalidBranch -> -1,
  r -> if verify_x64_relax(b, r) then r.bytes_saved else -2,
};
main() -> int = bench_x64(build_x64(8));
"#;
    run_staged_scaling(
        "pmu_x64_relax",
        "mach_buffer_x64_relax",
        driver,
        "build_x64",
        "bench_x64",
        128,
        1024,
    )
}

/// Core-0 hardware-PMU `1x -> 8x` scaling of ARM64 `icf_relax::a64_buf_relax` + `a64_buf_verify`
/// over `128 -> 1024` repeating `B.cond`/`CBZ`/`CBNZ`/`B` blocks.
#[test]
fn audit_icf_relax_04_pmu_a64_relax_scaling() -> TestRes {
    let driver = r#"
import icf_relax.{A64MachBuffer, a64_buf_b, a64_buf_bcond, a64_buf_cbnz, a64_buf_cbz, a64_buf_label, a64_buf_new, a64_buf_nops, a64_buf_relax, a64_buf_verify};
build_a64(n: int) -> A64MachBuffer = loop i {
  initial .b = a64_buf_new(n * 2);
  while i < n;
  l0 = i * 2;
  l1 = l0 + 1;
  b1 = a64_buf_label(b, l0);
  b2 = a64_buf_bcond(b1, 0, l1);
  b3 = a64_buf_cbz(b2, 0, l1);
  b4 = a64_buf_nops(b3, 4);
  b5 = a64_buf_cbnz(b4, 1, l0);
  b6 = a64_buf_b(b5, l0);
  b' = a64_buf_label(b6, l1);
}.b;
bench_a64(b: A64MachBuffer) -> int = match a64_buf_relax(b) {
  #invalidBranch -> -1,
  r -> if a64_buf_verify(b, r) then r.bytes_saved else -2,
};
main() -> int = bench_a64(build_a64(8));
"#;
    run_staged_scaling(
        "pmu_a64_relax",
        "mach_buffer_a64_relax",
        driver,
        "build_a64",
        "bench_a64",
        128,
        1024,
    )
}

/// Fail-closed negative controls proving `WorkExpectation::Linear`, `BytesExpectation::ExpectZero`,
/// and `BytesExpectation::MustAllocate` reject quadratic, unexpected-alloc, and zero-alloc inputs.
#[test]
fn audit_icf_relax_05_pmu_negative_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    let err_w = quad.and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {err_w:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let err_b = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(err_b, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control did not fail closed: {err_b:?}"
    );

    let zero_rep = check_scaling(
        "neg_ctrl_missing_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(i);
            }
            black_box(s);
        },
    )?;
    let err_m = zero_rep.assert_bytes(BytesExpectation::MustAllocate);
    assert!(
        err_m.is_err(),
        "MustAllocate negative control did not fail closed: {err_m:?}"
    );
    Ok(())
}
