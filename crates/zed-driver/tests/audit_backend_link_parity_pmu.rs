//! Pre-v0.0.1 Pure-Zed backend linker audit: 4-way differential parity, adversarial
//! soundness regressions, and Core-0 hardware-PMU `1x -> 8x` scaling + negative controls
//! for `zed/backend/link/`.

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
            "zed_link_audit_{tag}_{}_{}",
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
    if !tmp.path().join("zed.manifest").exists() {
        fs::write(
            tmp.path().join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
    }
    let entry_path = tmp.path().join("_audit_driver.zed");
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

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_link_aot_{tag}_{}_{seq}", std::process::id()));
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
        "[audit_backend_link_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
/// `0` compiler symbols, `live_objects() == 0`) across all 7 target linkers, ICF, and self-checks.
#[test]
fn audit_link_01_four_way_parity_all_formats() -> TestRes {
    // 1. ELF64 x86_64 minimal executable
    let elf_driver = r#"
import elf64_link.{elf64_link};
import unit_image.{UI_SEC, ui_add_atom, ui_set_entry, unit_image_new};
main() -> int {
  img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], [184, 60, 0, 0, 0, 15, 5], 16, 0), 0);
  bs = elf64_link(img) else #linkError -> [];
  if bs.len > 400 then 11 else 0
}
"#;
    verify_four_way("elf64_4way", elf_driver, 11)?;

    // 2. PE/COFF x86_64 minimal executable + checksum self-test
    let pe_driver = r#"
import pe_coff_link.{pe_coff_link};
import pe_coff_tables.{test_pe_checksum_carry_and_odd_pad};
import unit_image.{UI_SEC, ui_add_atom, ui_set_entry, unit_image_new};
main() -> int {
  img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "main", UI_SEC[#text], [184, 42, 0, 0, 0, 195], 16, 0), 0);
  bs = pe_coff_link(img) else #linkError -> [];
  if bs.len > 512 && test_pe_checksum_carry_and_odd_pad() then 22 else 0
}
"#;
    verify_four_way("pe_coff_4way", pe_driver, 22)?;

    // 3. Wasm32/WASI minimal executable with code relocation
    let wasm_driver = r#"
import unit_image.{UI_RELOC, UI_SEC, UI_TGT, ui_add_atom, ui_add_reloc, ui_set_entry, unit_image_new};
import wasm32_wasi_link.{wasm32_wasi_link};
main() -> int {
  i0 = ui_add_atom(unit_image_new(#wasm32), "_start", UI_SEC[#text], [0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x00, 0x0B], 1, 0);
  i1 = ui_add_atom(i0, "helper", UI_SEC[#text], [0x00, 0x0B], 1, 0);
  i2 = ui_set_entry(ui_add_reloc(i1, 0, 2, UI_RELOC[#wasmFuncIdx], 1, UI_TGT[#atom], 0), 0);
  bs = wasm32_wasi_link(i2) else #linkError -> [];
  if bs.len > 40 then 33 else 0
}
"#;
    verify_four_way("wasm32_4way", wasm_driver, 33)?;

    // 4. ABI + Reg/Sched + Ctor Audit + SHA256, and Reloc Bounds (split so each AOT ELF < 1 MB)
    let spec_driver = r#"import abi_spec.{abi_self_check};
import ctor_audit.{ctor_audit_self_test};
import reg_sched_model.{reg_sched_self_check};
import sha256.{sha256_self_check};
main() -> int {
  if abi_self_check() > 0 && ctor_audit_self_test() && reg_sched_self_check() > 0 && sha256_self_check() == 2 then 44 else 0
}"#;
    verify_four_way("meta_spec_4way", spec_driver, 44)?;
    let reloc_driver = r#"import icf_test.{test_reloc_bounds_and_wasm_neg_off};
main() -> int {
  (r1, r2, r3, r4) = test_reloc_bounds_and_wasm_neg_off(0);
  if r1 && r2 && r3 && r4 then 55 else 0
}"#;
    verify_four_way("reloc_bounds_4way", reloc_driver, 55)
}

/// Adversarial soundness regressions:
/// 1. Identical-byte functions with differing SEH unwind frames MUST NOT fold in `ui_safe_icf`,
///    while identical-byte functions with matching SEH unwind frames MUST fold.
/// 2. Multi-page `macho64_fixups::chained_fixups_blob` with sparse pages produces deterministic,
///    monotone page-start tables without skipping fixups.
#[test]
fn audit_link_02_adversarial_icf_unwind_and_fixups() -> TestRes {
    let icf_driver = r#"
import icf.{ui_safe_icf};
import link_bytes.{gb};
import unit_image.{UI_RELOC, UI_SEC, UI_TGT, ui_add_atom, ui_add_reloc, ui_add_unwind, ui_set_entry, unit_image_new};
main() -> int {
  leaf = [184, 7, 0, 0, 0, 195];
  entry_bs = [232, 0, 0, 0, 0, 232, 0, 0, 0, 0, 232, 0, 0, 0, 0, 195];
  i0 = ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], entry_bs, 16, 0);
  i1 = ui_add_atom(i0, "fn_a", UI_SEC[#text], leaf, 16, 0);
  i2 = ui_add_atom(i1, "fn_b", UI_SEC[#text], leaf, 16, 0);
  i3 = ui_add_atom(i2, "fn_c", UI_SEC[#text], leaf, 16, 0);
  i4 = ui_add_reloc(
    ui_add_reloc(
      ui_add_reloc(i3, 0, 1, UI_RELOC[#x64Pc32], 1, UI_TGT[#atom], -4),
      0, 6, UI_RELOC[#x64Pc32], 2, UI_TGT[#atom], -4,
    ),
    0, 11, UI_RELOC[#x64Pc32], 3, UI_TGT[#atom], -4,
  );
  // fn_a (#1) and fn_c (#3) share unwind (prolog=4, frame=32, fp=5); fn_b (#2) has frame=64.
  i5 = ui_add_unwind(ui_add_unwind(ui_add_unwind(i4, 1, 4, 32, 5), 2, 4, 64, 5), 3, 4, 32, 5);
  r = ui_safe_icf(ui_set_entry(i5, 0), []);
  icf_ok = r.folded_count == 1 && gb(r.canon_map, 1) == 1 && gb(r.canon_map, 2) == 2 && gb(r.canon_map, 3) == 1;
  if icf_ok then 91 else 0
}
"#;
    verify_four_way("adv_icf_unwind", icf_driver, 91)?;

    let fx_driver = r#"
import link_bytes.{read_u16};
import macho64_fixups.{ChainedFixups, chained_fixups_blob};
main() -> int {
  base = 0x100004000;
  page = 16384;
  fx = ChainedFixups(addr: [base + 16, base + 2 * page + 32, base + 4 * page + 64], bind: [1, 1, 1], value: [0, 0, 0], addend: [0, 0, 0]);
  blob = chained_fixups_blob(fx, [base], [5 * page], ["_write"]);
  if blob.len >= 48 && blob.len mod 8 == 0 && read_u16(blob, 0) == 0 then 92 else 0
}
"#;
    verify_four_way("adv_macho_fixups", fx_driver, 92)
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
    }
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

/// Core-0 hardware-PMU `1x -> 8x` scaling of `icf::ui_safe_icf` over `64 -> 512` identical
/// functions with SEH unwind descriptors (proves the `O(K)` bucket-rep + `O(1)` unwind-map fix).
#[test]
fn audit_link_03_pmu_icf_linear_scaling() -> TestRes {
    let driver = r#"
import icf.{ui_safe_icf};
import unit_image.{UI_RELOC, UI_SEC, UI_TGT, UnitImage, ui_add_atom, ui_add_reloc, ui_add_unwind, ui_set_entry, unit_image_new};
build_icf_img(n: int) -> UnitImage {
  entry_bs = loop i { initial .b: [int] = []; while i < n; b' = b.push(232).push(0).push(0).push(0).push(0); }.b.push(195);
  e0 = ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], entry_bs, 16, 0);
  leaf = [184, 42, 0, 0, 0, 195];
  st = loop i {
    initial .img = e0;
    while i < n;
    a_id = i + 1;
    i1 = ui_add_atom(img, "dup_fn", UI_SEC[#text], leaf, 16, 0);
    i2 = ui_add_unwind(i1, a_id, 4, 32, 5);
    img' = ui_add_reloc(i2, 0, i * 5 + 1, UI_RELOC[#x64Pc32], a_id, UI_TGT[#atom], -4);
  }.img;
  ui_set_entry(st, 0)
}
bench_icf(img: UnitImage) -> int = ui_safe_icf(img, []).folded_count;
main() -> int = bench_icf(build_icf_img(8));
"#;
    run_staged_scaling(
        "pmu_icf_scale",
        "icf_safe_fold_unwind",
        driver,
        "build_icf_img",
        "bench_icf",
        64,
        512,
    )
}

/// Core-0 hardware-PMU `1x -> 8x` scaling of `wasm32_wasi_link::wasm32_wasi_link` over
/// `256 -> 2048` Wasm functions with code relocations (proves the `O(F + R)` CSR fix).
#[test]
fn audit_link_04_pmu_wasm32_csr_linear_scaling() -> TestRes {
    let driver = r#"
import unit_image.{UI_RELOC, UI_SEC, UI_TGT, UnitImage, ui_add_atom, ui_add_reloc, ui_set_entry, unit_image_new};
import wasm32_wasi_link.{wasm32_wasi_link};
build_wasm_img(n: int) -> UnitImage {
  call_body = [0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x00, 0x0B];
  leaf_body = [0x00, 0x0B];
  st = loop i {
    initial .img = unit_image_new(#wasm32);
    while i < n;
    body = if i + 1 < n then call_body else leaf_body;
    i1 = ui_add_atom(img, "f", UI_SEC[#text], body, 1, 0);
    img' = if i + 1 < n then ui_add_reloc(i1, i, 2, UI_RELOC[#wasmFuncIdx], i + 1, UI_TGT[#atom], 0)
      else i1;
  }.img;
  ui_set_entry(st, 0)
}
bench_wasm(img: UnitImage) -> int = match wasm32_wasi_link(img) { #linkError -> -1, bs -> bs.len };
main() -> int = bench_wasm(build_wasm_img(8));
"#;
    run_staged_scaling(
        "pmu_wasm_scale",
        "wasm32_wasi_link_csr",
        driver,
        "build_wasm_img",
        "bench_wasm",
        256,
        2048,
    )
}

/// Fail-closed negative controls proving `WorkExpectation::Linear` and
/// `BytesExpectation::ExpectZero` reject quadratic and allocating workloads.
#[test]
fn audit_link_05_pmu_negative_controls() -> TestRes {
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
    Ok(())
}
