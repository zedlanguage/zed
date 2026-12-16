//! Wave SH-STUB-2 hygiene, canonical format, and 4-way differential parity + stripped AOT ELF
//! (`< 1 MB`, `0` compiler symbols, `0` RPATH, `0` DWARF bytes, `live_objects() == 0`) tests.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SELFHOST_PKGS: [&str; 20] = [
    "driver",
    "codegen",
    "opt",
    "verify",
    "zir",
    "rt",
    "span",
    "hash",
    "ds",
    "intern",
    "num",
    "types",
    "domains",
    "syntax",
    "resolve",
    "check",
    "diag",
    "kernel",
    "stage",
    "libzed_rebind",
];

const TARGET_FILES: [&str; 39] = [
    "zed/selfhost/driver/gardel/trace_replay_codec.zed",
    "zed/selfhost/driver/gardel/trace_replay.zed",
    "zed/selfhost/driver/gardel/compat_diff_types.zed",
    "zed/selfhost/driver/gardel/compat_diff_extract.zed",
    "zed/selfhost/driver/gardel/compat_diff_decls.zed",
    "zed/selfhost/driver/gardel/black_box.zed",
    "zed/selfhost/driver/gardel/cursor.zed",
    "zed/selfhost/driver/lsp_session/completion.zed",
    "zed/selfhost/driver/lsp_session/completion_dot.zed",
    "zed/selfhost/driver/dirty_cone/selective.zed",
    "zed/selfhost/driver/incremental_session_symbol.zed",
    "zed/selfhost/driver/pure_zed_be/fixpoint.zed",
    "zed/selfhost/driver/agent_edit_member.zed",
    "zed/selfhost/codegen/wavefront_tiled/unswitch.zed",
    "zed/selfhost/codegen/wavefront_tiled/extract_norm.zed",
    "zed/selfhost/codegen/wavefront_tiled/extract_body_ops.zed",
    "zed/selfhost/codegen/wavefront_tiled/extract_body.zed",
    "zed/selfhost/codegen/wavefront_tiled/extract.zed",
    "zed/selfhost/codegen/proof_opts_bce.zed",
    "zed/selfhost/codegen/proof_niche_pair.zed",
    "zed/selfhost/codegen/leaf_inline_restitute.zed",
    "zed/selfhost/codegen/leaf_inline.zed",
    "zed/selfhost/codegen/wasm/closure.zed",
    "zed/selfhost/codegen/rt_archive_prune.zed",
    "zed/selfhost/codegen/rt_low_float.zed",
    "zed/selfhost/codegen/linalg/ml_types.zed",
    "zed/selfhost/codegen/linalg/ml_view_cg.zed",
    "zed/selfhost/codegen/linalg/ml_match_dense_util.zed",
    "zed/selfhost/codegen/linalg/ml_match_dense.zed",
    "zed/selfhost/codegen/linalg/ml_match_scalar_expr.zed",
    "zed/selfhost/codegen/linalg/ml_match_scalar.zed",
    "zed/selfhost/codegen/linalg/ml_match_adamw.zed",
    "zed/selfhost/codegen/linalg/ml_match_attn.zed",
    "zed/selfhost/codegen/linalg/ml_match_q4.zed",
    "zed/selfhost/codegen/linalg/ml_match.zed",
    "zed/selfhost/codegen/ssa_slp/plan_deps.zed",
    "zed/selfhost/codegen/ssa_slp/plan.zed",
    "zed/selfhost/codegen/ffi_call/ctor_audit_formats.zed",
    "zed/selfhost/codegen/ffi_call/ctor_audit.zed",
];

const FOURWAY_PROBE: &str = r#"//! 4-way parity probe across Wave SH-STUB-2 driver & codegen mirrors.
import codegen.ffi_call.ctor_audit.{is_forbidden_ctor_section};
import codegen.ffi_export.c_lib_build.{is_static_library_path, mri_safe_path};
import codegen.jit_move.{count_moved_jit_args};
import driver.gardel.black_box.{BlackBoxDecl, BlackBoxRef, audit_black_box_unit};
import driver.gardel.compat_diff_types.{compat_range_is_subtype, fixed_int_bounds};
import driver.gardel.cursor.{
  AstDeclSlot, ast_cursor_child, ast_cursor_from_slots, ast_cursor_next_sibling,
};
import driver.gardel.trace_replay.{CanonicalTrace, TraceEventRecord, compute_trace_digest};
import driver.gardel.trace_replay_codec.{verify_trace_integrity};

/// Comprehensive deterministic parity checksum across Wave SH-STUB-2 driver & codegen modules.
main() -> int {
  c1 = if is_forbidden_ctor_section(".init_array") then 1 else 0;
  c2 = if !is_forbidden_ctor_section(".text") then 2 else 0;
  c3 = count_moved_jit_args([#move, #borrow, #move]) * 10;
  c4 = if is_static_library_path("libfoo.a") then 100 else 0;
  c5 = match mri_safe_path("out/libfoo.a") { #ok(_) -> 200, #err(_) -> 0 };
  c6 = match mri_safe_path("bad\npath.a") { #ok(_) -> 0, #err(_) -> 400 };
  bb = audit_black_box_unit(
    [BlackBoxDecl(name: "secret", is_local: true, is_test: false)],
    [BlackBoxRef(test_name: "t1", target_symbol: "secret", line: 5, col: 1)],
  );
  c7 = if bb.violations.len == 1 then 1000 else 0;
  cur = ast_cursor_from_slots(
    "m",
    [
      AstDeclSlot(name: "a", kind: "fn", is_local: false, summary: "a()"),
      AstDeclSlot(name: "b", kind: "fn", is_local: false, summary: "b()"),
    ],
    true,
  );
  c8 = match ast_cursor_child(cur, 0) {
    #none -> 0,
    ch -> match ast_cursor_next_sibling(ch) { #none -> 0, _ -> 2000 },
  };
  r_ok = match fixed_int_bounds("i8") {
    #none -> 0,
    i8r -> match fixed_int_bounds("i32") {
      #none -> 0,
      i32r -> if compat_range_is_subtype(i8r, i32r) then 4000 else 0,
    },
  };
  tr0 = CanonicalTrace(
    source_hash: "aa",
    has_initial_mono: false,
    initial_monotonic_ns: 0,
    return_surface: "0",
    return_canonical: "0",
    stdout_text: "",
    stderr_text: "",
    live_objects: 0,
    merkle_root: "00",
    chain_tip: "00",
    events: [TraceEventRecord(seq: 0, port: "clock", op: "now", detail: "ok", step_hash: "aa")],
    trace_digest: "",
  );
  tr = tr0 with { trace_digest = compute_trace_digest(tr0) };
  tr_ok = if verify_trace_integrity(tr).ok then 8000 else 0;
  c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + r_ok + tr_ok
}
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..Default::default()
    }
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed_tree(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(p.strip_prefix(base)?);
            if let Some(par) = dst.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&p, &dst)?;
        }
    }
    Ok(())
}

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-sh-stub2-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = repo_root().join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            let src = selfhost.join(pkg);
            if src.exists() {
                copy_zed_tree(&src, &selfhost, &root)?;
            }
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[test]
fn wave_sh_stub2_hygiene_and_canonical_format() -> TestRes {
    let repo = repo_root();
    for (idx, rel) in TARGET_FILES.iter().enumerate() {
        let src = fs::read_to_string(repo.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} LOC > 500", lines.len());
        for (i, ln) in lines.iter().enumerate() {
            assert!(ln.len() <= 110, "{rel}:{}: >110 cols", i + 1);
            assert!(!ln.contains('\t'), "{rel}:{}: tab", i + 1);
            assert!(!ln.contains("else _ ->"), "{rel}:{}: else _ ->", i + 1);
        }
        let fid = FileId(idx as u32);
        let fmt1 = format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{rel}: CanonFmt failed: {e:?}"))?;
        assert_eq!(src, fmt1.formatted, "{rel}: not canonically formatted");
        let mut int1 = Interner::new();
        let p1 = parse_module_with_mode(fid, &src, &mut int1, DotAssign);
        let mut int2 = Interner::new();
        let p2 = parse_module_with_mode(fid, &fmt1.formatted, &mut int2, DotAssign);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p2.arena,
            &int2,
            &p2.top_decls,
            DotAssign,
        )
        .map_err(|e| format!("{rel}: AST mismatch: {e:?}"))?;
    }
    Ok(())
}

#[test]
fn wave_sh_stub2_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let ws = StagedWs::new("fourway")?;
    let entry = ws.root.join("probe_stub2.zed");
    fs::write(&entry, FOURWAY_PROBE)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        loaded.diagnostics.is_empty(),
        "ws diags: {:?}",
        loaded.diagnostics
    );
    let linked_src = link_workspace_to_source(&loaded);
    let expected = format!(
        "int:{}",
        1 + 2 + 20 + 100 + 200 + 400 + 1000 + 2000 + 4000 + 8000
    );

    let report = verify_differential_with_mode(
        "wave_sh_stub2_four_way",
        &linked_src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, expected);
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);

    let compiled = compile_source_with_mode(
        "wave_sh_stub2_four_way.zed",
        &linked_src,
        CompileConfig::default(),
        DotAssign,
    )?;
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "JIT leaked heap objects");
    assert_eq!(jit_out.canonical, expected);

    let bin_path = ws.root.join("probe_stub2_aot");
    let mut bcfg = BuildConfig::new(bin_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    let built = build_aot(&compiled, &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    eprintln!(
        "[AOT] stripped ELF = {} bytes (< {} limit), debug = {} B",
        summary.total_bytes, MAX_STANDALONE_AOT_BYTES, summary.debug_bytes
    );
    assert!(summary.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(summary.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty(), "RPATH leaked");
    let info = inspect_elf64(&elf_bytes)?;
    assert!(info.text_bytes > 0);
    assert_eq!(info.debug_bytes, 0);
    Ok(())
}
