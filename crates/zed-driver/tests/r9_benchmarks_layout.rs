//! End-to-end `DotAssign` + Pass-2 `ZedDoc` + 4-way differential parity verification
//! for all 6 pure-Zed benchmark and layout-engine modules:
//! - `zed/apps/benchmarks.zed`
//! - `zed/apps/benchmarks/autograd.zed`
//! - `zed/apps/benchmarks/codec_sim.zed`
//! - `zed/apps/benchmarks/graph_dbsp.zed`
//! - `zed/apps/layout_engine.zed`
//! - `zed/apps/layout_engine/blake3_digest.zed`
//!
//! Enforces `<= 500` LOC, `<= 110` cols, `<= 80` LOC/fn, zero `.concat(`, 0-drift
//! `CanonFmt(DotAssign)`, `CheckConfig::DOT_ASSIGN` with 0 errors and 0 warnings,
//! `ZedDoc --document-private --strict-links --dot-assign` with 0 errors, and
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//! AOT ELF < 1 MB`, `0` compiler symbols, `0` host RPATHs, `0` debug bytes,
//! `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, find_disallowed_symbols, link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, DocSiteConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, extract_doc_workspace, format_source_verified_with_mode,
    inspect_elf64, verify_differential_with_mode, verify_doc_workspace,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MODULES: [(&str, &str, &str); 6] = [
    ("bm_root", "zed/apps/benchmarks.zed", "int:151"),
    ("bm_autograd", "zed/apps/benchmarks/autograd.zed", "int:112"),
    (
        "bm_codec_sim",
        "zed/apps/benchmarks/codec_sim.zed",
        "int:11",
    ),
    (
        "bm_graph_dbsp",
        "zed/apps/benchmarks/graph_dbsp.zed",
        "int:11",
    ),
    ("lay_engine", "zed/apps/layout_engine.zed", "int:1108"),
    (
        "lay_blake3",
        "zed/apps/layout_engine/blake3_digest.zed",
        "int:1",
    ),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_bm_lay_{tag}_{}_{}",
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
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn check_max_fn_loc(label: &str, src: &str, max_loc: usize) {
    let mut in_fn = false;
    let mut depth = 0_i32;
    let mut start = 0_usize;
    let mut fname = "";
    for (idx, line) in src.lines().enumerate() {
        let ln = idx + 1;
        let t = line.trim_start();
        if !in_fn && !t.starts_with("//") {
            let head = t.strip_prefix("local ").unwrap_or(t);
            let is_fn_head = head.split_once('(').is_some_and(|(lhs, _)| {
                !lhs.is_empty()
                    && lhs.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && lhs.as_bytes()[0].is_ascii_lowercase()
            }) && !head.starts_with("if ")
                && !head.starts_with("while ");
            if is_fn_head {
                in_fn = true;
                start = ln;
                depth = 0;
                fname = t;
            }
        }
        if in_fn {
            let opens = line.bytes().filter(|&b| b == b'{').count() as i32;
            let closes = line.bytes().filter(|&b| b == b'}').count() as i32;
            depth += opens - closes;
            if (depth <= 0 && opens + closes > 0) || (depth == 0 && t.ends_with(';')) {
                let len = ln - start + 1;
                assert!(
                    len <= max_loc,
                    "[{label}:{start}] fn `{fname}` has {len} LOC > {max_loc}"
                );
                in_fn = false;
            }
        }
    }
}

fn verify_module(tag: &str, rel: &str, expected: &str) -> TestRes {
    let path = repo_root().join(rel);
    let src = fs::read_to_string(&path)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "[{rel}] {loc} LOC > 500");
    for (i, line) in src.lines().enumerate() {
        let cols = line.chars().count();
        assert!(cols <= 110, "[{rel}:{}] {cols} cols > 110", i + 1);
    }
    assert!(!src.contains(".concat("), "[{rel}] contains `.concat(`");
    check_max_fn_loc(rel, &src, 80);

    let mut pi = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut pi, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "[{rel}] parse errors: {:?}",
        parsed.errors
    );
    let fmt = format_source_verified_with_mode(rel, &src, SyntaxMode::DotAssign)?;
    assert!(!fmt.changed, "[{rel}] CanonFmt(DotAssign) drift detected");

    let mut ci = Interner::new();
    let (pc, rc, tc) =
        check_module_source_with_config(FileId(0), &src, &mut ci, CheckConfig::DOT_ASSIGN);
    assert!(
        pc.errors.is_empty()
            && rc.errors.is_empty()
            && tc.diags.error_count() == 0
            && tc.diags.warning_count() == 0,
        "[{rel}] check diagnostics: {:?} {:?} {:?}",
        pc.errors,
        rc.errors,
        tc.diags.as_slice()
    );

    let doc_cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: true,
        strict_links: true,
    };
    let doc_ws = extract_doc_workspace(&path, doc_cfg)?;
    let doc_rep = verify_doc_workspace(&doc_ws, SyntaxMode::DotAssign)?;
    assert!(
        doc_rep.errors.is_empty(),
        "[{rel}] ZedDoc errors: {:?}",
        doc_rep.errors
    );
    assert!(
        doc_rep.links_checked > 0,
        "[{rel}] expected checked ZedDoc cross-links"
    );

    let unit =
        compile_source_with_mode(rel, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{rel}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep =
        verify_differential_with_mode(tag, &src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(summary.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let info = inspect_elf64(&elf_bytes)?;
    assert_eq!(info.debug_bytes, 0, "[{rel}] stripped ELF kept debug bytes");
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for &bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{rel}] leaked symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{rel}] ELF exited non-zero");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);

    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(res)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{rel}] leaked RtHeap objects");
    eprintln!(
        "[r9_benchmarks_layout] {rel}: {loc} LOC, links={}, 4-way={expected}, ELF={} B",
        doc_rep.links_checked, summary.total_bytes
    );
    Ok(())
}

#[test]
fn r9_benchmarks_and_layout_engine_dot_assign_four_way_parity_and_doc() -> TestRes {
    for &(tag, rel, expected) in &MODULES {
        verify_module(tag, rel, expected)?;
    }
    Ok(())
}
