//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `debug_bytes == 0`, `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative controls for audited top-level `zed/selfhost/zir/*.zed` modules.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = concat!(
    "version = \"0.1.0\";\n",
    "compiler = \"0.1.0\";\n",
    "cprefix = \"selfhost\";\n",
    "options = \"bootstrap, deterministic\";\n",
);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_selfhost_zir_top_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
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
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let p = entry.path();
        let d = dst.join(entry.file_name());
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "zir"] {
        copy_zed_tree(&selfhost.join(lib), &tmp.path().join(lib))?;
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg_cfg)?;
    if ws.has_errors() {
        let diags = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        return Err(diags.into());
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_entry(
    tag: &str,
    entry_src: &str,
    fn_name: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, entry_src)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode(tag, &linked, cfg, SyntaxMode::DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}` in `{tag}`"))?;
    let fid = jit
        .func_by_name(sym)
        .ok_or_else(|| format!("compiled module missing `{fn_name}`"))?;
    Ok((jit, fid))
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "{}: hardware PMU RetiredInstructions required",
        rep.name
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x exceeded {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep
            .bytes_ratio
            .ok_or("MustAllocate report missing bytes_ratio")?;
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x exceeded {:.2}x",
            rep.name,
            br,
            max_bytes
        );
    }
    Ok(())
}

const PARITY_ENTRY_SRC: &str = r#"
import zir.bytes.{byte_list_to_str, str_to_byte_list};
import zir.codec_bin_wire.{
  BINARY_FLAGS_KEYPATHS,
  BINARY_FLAGS_PAR_FORK,
  BINARY_HEADER,
  BINARY_VERSION,
  checked_u32,
};
import zir.codec_text_lit.{format_escaped_str, format_hex_bytes};
import zir.keypath_text_write.{write_transform_text};

/// Verifies audited top-level `zed/selfhost/zir/*.zed` functions and returns `42` on pass.
main() -> int {
  hdr_ok = BINARY_VERSION == BINARY_HEADER[#version]
    && BINARY_FLAGS_KEYPATHS == 2
    && BINARY_FLAGS_PAR_FORK == 128;
  u32_ok = match checked_u32(1024, "pool") { #err(_) -> false, v -> v == 1024 };
  src_s = "hello-zir-top";
  rt_s = byte_list_to_str(str_to_byte_list(src_s)) else #badEncoding -> "";
  esc_s = format_escaped_str("a\nb\"c");
  hex_s = format_hex_bytes([0x0A, 0xBC, 0x00, 0xFF]);
  tr_s = write_transform_text(#repack([2, 0, 1]));
  if hdr_ok
    && u32_ok
    && rt_s == src_s
    && esc_s == "\"a\\nb\\\"c\""
    && hex_s == "0abc00ff"
    && tr_s == "(transform (repack 2 0 1))" then 42 else 0
}
"#;

const PMU_ENTRY_SRC: &str = r#"
import zir.bytes.{byte_list_to_str};
import zir.codec_bin_wire.{BINARY_HEADER, checked_u32};
import zir.codec_text_lit.{format_hex_bytes};

/// Zero-alloc (`0 B` heap) loop exercising `BINARY_HEADER` constant map + `checked_u32`.
bench_header_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = match checked_u32(i + BINARY_HEADER[#flagsParFork], "p") { #err(_) -> 0, x -> x };
  acc' = acc + bitAnd(v + BINARY_HEADER[#version], 255);
}.acc;

/// Linear `O(n)` `format_hex_bytes` benchmark backed by single-pass `PrimOp::StrJoin`.
bench_hex_bytes_linear(n: int) -> int {
  bs = for i in 0..<n { bitAnd(i * 13 + 7, 255) };
  s = format_hex_bytes(bs);
  s.byte_len
}

/// Linear `byte_list_to_str` benchmark backed by pairwise `join_bytes`.
bench_byte_list_to_str_linear(n: int) -> int {
  bs = for i in 0..<n { 65 + (i mod 26) };
  s = byte_list_to_str(bs) else #badEncoding -> "";
  s.byte_len
}

main() -> int = bench_header_zero_alloc(8);
"#;

#[test]
fn selfhost_zir_toplevel_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("zir_top_4way", PARITY_ENTRY_SRC)?;
    let rep = verify_differential_with_mode(
        "zir_top_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        outs.iter().all(|o| *o == "int:42"),
        "4-way mismatch: {outs:?}"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode("zir_top_elf", &linked, cfg, SyntaxMode::DotAssign)?;
    let tmp = TempDirGuard::new("zir_top_aot")?;
    let exe_path = tmp.path().join("zir_top_aot");
    let built = build_aot(&unit, &BuildConfig::new(&exe_path))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug bytes");
    assert!(
        extract_elf_rpaths(&elf)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );
    eprintln!(
        "[4way+elf] selfhost_zir_toplevel: canonical={} stripped={} B (< 1 MB), debug={} B, 0 syms",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn selfhost_zir_toplevel_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Zero-alloc (0 B heap) BINARY_HEADER + checked_u32 loop.
    let (jit_hdr, fid_hdr) =
        compile_jit_entry("zir_pmu_hdr", PMU_ENTRY_SRC, "bench_header_zero_alloc")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_zero = check_scaling(
        "zir_top_header_zero_alloc",
        500,
        5,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let out = jit_hdr.call_func_owned(fid_hdr, &mut ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. Linear O(n) format_hex_bytes (single-pass PrimOp::StrJoin).
    let (jit_hex, fid_hex) =
        compile_jit_entry("zir_pmu_hex", PMU_ENTRY_SRC, "bench_hex_bytes_linear")?;
    let r_hex = check_scaling_allocating(
        "zir_top_format_hex_bytes_linear",
        128,
        5,
        |n| n as i64,
        |&n| {
            let mut call_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let out = jit_hex.call_func_owned(fid_hex, &mut call_ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = call_ctx.heap.release(w);
            }
            assert_eq!(call_ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_hex,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 3. Linear byte_list_to_str (pairwise join_bytes).
    let (jit_bs, fid_bs) =
        compile_jit_entry("zir_pmu_bs", PMU_ENTRY_SRC, "bench_byte_list_to_str_linear")?;
    let r_bs = check_scaling_allocating(
        "zir_top_byte_list_to_str_linear",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut call_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let out = jit_bs.call_func_owned(fid_bs, &mut call_ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = call_ctx.heap.release(w);
            }
            assert_eq!(call_ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_bs,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 4. Negative control #1: synthetic O(n^2) workload MUST fail closed.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {neg_quad:?}"
    );

    // 5. Negative control #2 & #3: BytesExpectation direction checks.
    assert!(
        r_hex.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "MustAllocate workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "ExpectZero workload unexpectedly passed MustAllocate"
    );
    Ok(())
}
