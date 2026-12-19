//! Pre-v0.0.1 pure-Zed selfhost closure audit for `zed/selfhost/resolve/` (122 files),
//! `zed/selfhost/zedc/` (91 files, including MCP `2024-11-05` mirrors), and
//! `zed/selfhost/tests/` (16 files) — 229 files total:
//! - Full 229-file hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt(DotAssign)` drift).
//! - 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`) across `resolve.scope_graph_foreign`, `resolve.grants_caps_base`,
//!   `resolve.pins`, `zedc.core.json_writer`, and `zedc.mcp_schemas` (MCP `2024-11-05`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + all 3 fail-closed
//!   negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = concat!(
    "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    "cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_sh_rz_{tag}_{}_{seq}", std::process::id()));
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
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
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in [
        "diag", "ds", "hash", "intern", "num", "resolve", "span", "syntax", "zedc",
    ] {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, src)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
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
    let mut fids = Vec::with_capacity(names.len());
    for &fn_name in names {
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        fids.push(
            jit.func_by_name(sym)
                .ok_or_else(|| format!("compiled missing `{fn_name}`"))?,
        );
    }
    Ok((jit, fids))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let arg = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(out.is_ok(), "JIT call failed: {out:?}");
    if let Ok(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_w: f64,
    max_b: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        "{}: PMU required",
        rep.name
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

const PARITY_ENTRY_SRC: &str = r#"
import resolve.grants_caps_base.{builtin_call_capability, port_member_capability};
import resolve.pins.{pin_file_format_canonical, pin_file_new};
import resolve.scope_graph_foreign.{
  foreign_abi_kind_from_label, foreign_abi_kind_infer_from_library,
};
import zedc.core.json_writer.{jw_begin_obj, jw_end_obj, jw_finish, jw_new};
import zedc.mcp_schemas.{
  MCP_PROTOCOL_VERSION, URI_AUTHORING_PROMPT, URI_SKILLS_INDEX, write_mcp_initialize_result,
  write_mcp_prompts_list_result, write_mcp_resources_list_result, write_mcp_tools_list_result,
};

main() -> int {
  abi_ok = match foreign_abi_kind_from_label("WASI") { #some(#abiWasm) -> true, _ -> false }
    && foreign_abi_kind_infer_from_library("CUDA_MATH") == #abiGpu;
  cap_ok = match port_member_capability("stdout") { #capNamed("stdio") -> true, _ -> false }
    && match builtin_call_capability("print") { #capNamed("stdio") -> true, _ -> false };
  pin_ok = pin_file_format_canonical(pin_file_new()).byte_len == 0;
  ver_ok = MCP_PROTOCOL_VERSION == "2024-11-05"
    && URI_AUTHORING_PROMPT == "zed://prompt/authoring"
    && URI_SKILLS_INDEX == "zed://skills/index";
  init_j = jw_finish(jw_end_obj(write_mcp_initialize_result(jw_begin_obj(jw_new()))));
  tools_j = jw_finish(jw_end_obj(write_mcp_tools_list_result(jw_begin_obj(jw_new()))));
  res_j = jw_finish(jw_end_obj(write_mcp_resources_list_result(jw_begin_obj(jw_new()))));
  prompts_j = jw_finish(jw_end_obj(write_mcp_prompts_list_result(jw_begin_obj(jw_new()))));
  mcp_ok = init_j.byte_len > 40 && tools_j.byte_len > 200 && res_j.byte_len > 40
    && prompts_j.byte_len > 40;
  (if abi_ok then 1 else 0) + (if cap_ok then 2 else 0) + (if pin_ok then 4 else 0)
    + (if ver_ok then 8 else 0) + (if mcp_ok then 16 else 0)
}
"#;

const PMU_ENTRY_SRC: &str = r#"
import resolve.grants_caps_base.{builtin_call_capability, port_member_capability};
import resolve.scope_graph_foreign.{foreign_abi_kind_infer_from_library};
import zedc.core.json_writer.{jw_begin_obj, jw_end_obj, jw_finish, jw_new};
import zedc.mcp_schemas.{
  write_mcp_initialize_result, write_mcp_prompts_list_result, write_mcp_resources_list_result,
  write_mcp_tools_list_result,
};

bench_resolve_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  p = match port_member_capability("stdout") { #capNamed(_) -> 1, _ -> 0 };
  b = match builtin_call_capability("print") { #capNamed(_) -> 2, _ -> 0 };
  acc' = acc + bitAnd(p + b + i, 255);
}.acc;

prep_foreign_lib(n: int) -> Utf8String = "CUDA_" ++ for _ in 0..<n { "X" }.concat("");

bench_foreign_ascii_lower_linear(lib: Utf8String) -> int = match foreign_abi_kind_infer_from_library(lib) {
  #abiGpu -> lib.byte_len,
  _ -> 0,
};

bench_mcp_schemas_linear(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  s0 = jw_finish(jw_end_obj(write_mcp_initialize_result(jw_begin_obj(jw_new()))));
  s1 = jw_finish(jw_end_obj(write_mcp_resources_list_result(jw_begin_obj(jw_new()))));
  s2 = jw_finish(jw_end_obj(write_mcp_prompts_list_result(jw_begin_obj(jw_new()))));
  s3 = jw_finish(jw_end_obj(write_mcp_tools_list_result(jw_begin_obj(jw_new()))));
  acc' = acc + s0.byte_len + s1.byte_len + s2.byte_len + s3.byte_len;
}.acc;

main() -> int = bench_resolve_zero_alloc(8);
"#;

#[test]
fn selfhost_resolve_zedc_tests_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    for sub in [
        "zed/selfhost/resolve",
        "zed/selfhost/zedc",
        "zed/selfhost/tests",
    ] {
        collect_zed_files(&root.join(sub), &mut files)?;
    }
    assert_eq!(
        files.len(),
        229,
        "expected 229 files (122 resolve + 91 zedc + 16 tests), found {}",
        files.len()
    );
    let (mut over_500, mut over_110, mut stale_filter, mut fmt_drift) = (0, 0, 0, 0);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        assert!(!text.trim().is_empty(), "empty file: {}", rel.display());
        let lines: Vec<&str> = text.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
        }
        for (idx, line) in lines.iter().enumerate() {
            if line.chars().count() > 110 {
                over_110 += 1;
            }
            if line.contains(".filter(") {
                stale_filter += 1;
            }
            let lower = line.to_ascii_lowercase();
            assert!(
                !lower.contains(concat!("zed", "lang")) || lower.contains("@zedlang"),
                "{}:{idx}",
                rel.display()
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "{}:{idx}",
                rel.display()
            );
        }
        if format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?.formatted
            != text
        {
            fmt_drift += 1;
        }
    }
    assert_eq!((over_500, over_110, stale_filter, fmt_drift), (0, 0, 0, 0));
    eprintln!(
        "[resolve_zedc_tests_hygiene] {} files verified: 0 issues",
        files.len()
    );
    Ok(())
}

#[test]
fn selfhost_resolve_zedc_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("resolve_zedc_4way", PARITY_ENTRY_SRC)?;
    let mut unit = compile_source_with_mode(
        "resolve_zedc_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("resolve_zedc_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == "int:31"), "mismatch: {outs:?}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after main()");

    let tmp = TempDirGuard::new("resolve_zedc_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("resolve_zedc_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "unexpected RPATH");
    eprintln!(
        "[4way+elf] selfhost_resolve_zedc: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_resolve_zedc_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "resolve_zedc_pmu",
        PMU_ENTRY_SRC,
        &[
            "bench_resolve_zero_alloc",
            "prep_foreign_lib",
            "bench_foreign_ascii_lower_linear",
            "bench_mcp_schemas_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "resolve_zedc_zero_alloc",
        500,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[0], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let r_foreign = check_scaling_fresh(
        "resolve_foreign_ascii_lower_linear",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let nw = OwnedWord::int(n as i64);
            let lib = jit
                .call_func_owned(fids[1], &mut ctx, &[&nw])
                .expect("prep");
            (ctx, lib)
        },
        |(mut rt, lib)| {
            let base = rt.heap.live_objects();
            let out = jit.call_func_owned(fids[2], &mut rt, &[&lib]).expect("run");
            let v = out.as_int().unwrap_or(0);
            let _ = rt.heap.release(out);
            assert_eq!(rt.heap.live_objects(), base);
            let _ = rt.heap.release(lib);
            assert_eq!(rt.heap.live_objects(), 0);
            let _ = black_box(v);
        },
    )?;
    let (ma, hl) = (BytesExpectation::MustAllocate, HARD_LIMIT_RATIO);
    assert_pmu_report(&r_foreign, ma, hl, hl)?;

    let r_mcp = check_scaling_allocating(
        "zedc_mcp_schemas_linear",
        8,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| call_jit_i64(&jit, fids[3], &mut ctx.borrow_mut(), *n),
    )?;
    assert_pmu_report(&r_mcp, ma, hl, hl)?;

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
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..(n as u64).min(64) {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1);
            }
            let _ = black_box(s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(
        r_foreign
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    assert!(r_zero.assert_bytes(ma).is_err());
    Ok(())
}
