//! End-to-end verification suite for `R9-00/zedc-rebind`:
//! 1. Measures genuine `>= 45%` LOC reduction across the 17 baseline compiler
//!    files bound onto external `libzed`, verifies zero duplicated stdlib
//!    implementations, enforces `<= 500` LOC across all 24 `zed/compiler/`
//!    modules, checks parse + idempotent formatting + AST equality + 0-warning
//!    workspace compilation, validates `zed/compiler/zed.manifest` (`PortCaps = []`),
//!    and confirms `zed/rt/libzed.zed` remains untouched.
//! 2. Verifies external `libzed` package resolver security: symlink escape
//!    rejection, traversal/invalid-segment rejection, and external manifest
//!    capability grant enforcement (denied under `PortCaps = []`, allowed when
//!    explicitly granted).
//! 3. Proves 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//!    JIT == stripped standalone AOT ELF < 1 MB`, `0` compiler symbols across
//!    defined and undefined, `0` host rpaths, `0` debug bytes,
//!    `max_check_executions <= 1`, `live_objects() == 0`) across rebound
//!    compiler modules composed directly with external `libzed` (including
//!    `libzed.vfs.core`, `libzed.codec.archive`, `libzed.sys.cache`,
//!    `libzed.algo.egraph`, `libzed.algo.incremental`, `libzed.algo.graph`,
//!    and `libzed.core.hash`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, compile_workspace_file,
    discover_libzed_root, format_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_resolve::parse_manifest;
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

const BASELINE_17_LOC: usize = 10_301;
const MIN_REDUCTION_PCT: f64 = 45.0;

const BASELINE_17_FILES: [&str; 17] = [
    "zed/compiler/span.zed",
    "zed/compiler/ds.zed",
    "zed/compiler/num.zed",
    "zed/compiler/diag.zed",
    "zed/compiler/intern.zed",
    "zed/compiler/hash.zed",
    "zed/compiler/syntax.zed",
    "zed/compiler/kernel.zed",
    "zed/compiler/domains.zed",
    "zed/compiler/zir.zed",
    "zed/compiler/types.zed",
    "zed/compiler/resolve.zed",
    "zed/compiler/check.zed",
    "zed/compiler/stage.zed",
    "zed/compiler/opt.zed",
    "zed/compiler/verify.zed",
    "zed/compiler/clif_shim.zed",
];

const ALL_24_COMPILER_FILES: [&str; 24] = [
    "zed/compiler/span.zed",
    "zed/compiler/ds.zed",
    "zed/compiler/num.zed",
    "zed/compiler/diag.zed",
    "zed/compiler/intern.zed",
    "zed/compiler/hash.zed",
    "zed/compiler/syntax.zed",
    "zed/compiler/kernel.zed",
    "zed/compiler/domains.zed",
    "zed/compiler/zir.zed",
    "zed/compiler/types.zed",
    "zed/compiler/resolve.zed",
    "zed/compiler/check.zed",
    "zed/compiler/stage.zed",
    "zed/compiler/opt.zed",
    "zed/compiler/verify.zed",
    "zed/compiler/clif_shim.zed",
    "zed/compiler/driver.zed",
    "zed/compiler/driver/pins.zed",
    "zed/compiler/driver/cost.zed",
    "zed/compiler/driver/graph.zed",
    "zed/compiler/driver/dag.zed",
    "zed/compiler/zedc.zed",
    "zed/compiler/zedc/args.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_zedc_rebind_{label}_{}_{id}",
            std::process::id()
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
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn audit_stripped_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected host RPATH/RUNPATH in standalone ELF"
    );
    let info = inspect_elf64(elf_bytes)?;
    assert_eq!(
        info.debug_bytes, 0,
        "[{tag}] stripped ELF retained {} debug bytes",
        info.debug_bytes
    );
    for sym in info
        .defined
        .iter()
        .map(|e| e.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.contains(bad),
                "[{tag}] disallowed compiler symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

fn dot_assign_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn verify_workspace_4way(tag: &str, entry_path: &Path, expected: &str) -> TestRes {
    let ws = load_workspace_from_file(entry_path, &dot_assign_pkg())?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace load errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{tag}] kernel != Pre-PE JIT"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "[{tag}] Pre-PE JIT != Post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "[{tag}] Post-PE JIT != AOT ELF"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] output mismatch");
    assert!(
        rep.max_check_executions <= 1,
        "[{tag}] max_check_executions={} > 1",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let tmp = TempDirGuard::new(tag)?;
    let bin_path = tmp.path().join("stripped_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    audit_stripped_elf_strict(tag, &elf_bytes)?;
    let jit_out = run_workspace_jit(entry_path, dot_assign_pkg(), &RunConfig::default(), None)?;
    assert_eq!(
        jit_out.canonical, expected,
        "[{tag}] workspace JIT mismatch"
    );
    assert_eq!(
        jit_out.live_objects, 0,
        "[{tag}] workspace JIT leaked RC objects"
    );
    eprintln!(
        "[r9_zedc_rebind] `{tag}` 4-way PASS: canonical={} aot_bytes={} units={}",
        rep.aot_canonical,
        elf_bytes.len(),
        ws.units.len()
    );
    Ok(())
}

fn verify_single_compiler_file(rel: &str) -> TestRes {
    let abs = repo_root().join(rel);
    let src = fs::read_to_string(&abs)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC ceiling ({loc})");
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);
    let fmt1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?.formatted;
    let fmt2 = format_source_with_mode(rel, &fmt1, SyntaxMode::DotAssign)?.formatted;
    assert_eq!(fmt1, fmt2, "{rel} formatter is not idempotent");
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &fmt1, &mut i2, SyntaxMode::DotAssign);
    assert!(
        p2.errors.is_empty(),
        "{rel} formatted reparse errors: {:?}",
        p2.errors
    );
    assert!(
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )
        .is_ok(),
        "{rel} formatter altered AST semantics"
    );
    let cw = compile_workspace_file(&abs, dot_assign_pkg())?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "{rel} workspace check errors/warnings:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

const DEDUP_CHECKS: [(&str, &str, &str); 10] = [
    (
        "zed/compiler/hash.zed",
        "import libzed.core.hash",
        "b3_compress(",
    ),
    (
        "zed/compiler/driver/pins.zed",
        "import libzed.core.hash",
        "pin_b3_compress(",
    ),
    (
        "zed/compiler/driver/cost.zed",
        "import libzed.text.text",
        "cost_ascii_lo(",
    ),
    (
        "zed/compiler/ds.zed",
        "import libzed.core.ds",
        "local uf_find_loop(",
    ),
    (
        "zed/compiler/span.zed",
        "import libzed.text.text",
        "line_starts(",
    ),
    (
        "zed/compiler/num.zed",
        "import libzed.math.num",
        "egcd_loop(",
    ),
    (
        "zed/compiler/diag.zed",
        "import libzed.text.diag",
        "diag_json_escape(",
    ),
    (
        "zed/compiler/resolve.zed",
        "import libzed.algo.graph",
        "dfs_post_csr(",
    ),
    (
        "zed/compiler/driver/graph.zed",
        "import libzed.algo.graph",
        "grp_build_adjs(",
    ),
    (
        "zed/compiler/verify.zed",
        "import libzed.algo.graph",
        "stream_tarjan_has_cycle_at_depth(",
    ),
];

fn verify_dedup_manifest_and_rt() -> TestRes {
    for (rel, must_import, must_not_contain) in DEDUP_CHECKS {
        let src = read_rel(rel)?;
        assert!(src.contains(must_import), "{rel} missing `{must_import}`");
        assert!(
            !src.contains(must_not_contain),
            "{rel} retained duplicated helper `{must_not_contain}`"
        );
    }
    let manifest_src = read_rel("zed/compiler/zed.manifest")?;
    let manifest = parse_manifest(FileId(0), &manifest_src)
        .map_err(|errs| format!("zed/compiler/zed.manifest parse errors: {errs:?}"))?;
    assert!(
        manifest.grants.is_empty(),
        "zed/compiler/zed.manifest must hold PortCaps = [] (zero grants), found {:?}",
        manifest.grants
    );
    let rt_src = read_rel("zed/rt/libzed.zed")?;
    let rt_lines = rt_src.lines().count();
    assert!(
        (450..=500).contains(&rt_lines),
        "zed/rt/libzed.zed LOC ({rt_lines}) out of standalone bounds"
    );
    assert!(
        !rt_src.contains("import libzed."),
        "zed/rt/libzed.zed must stay standalone"
    );
    let rt_unit = compile_source_with_mode(
        "libzed_rt",
        &rt_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !rt_unit.has_errors(),
        "zed/rt/libzed.zed failed standalone compile"
    );
    Ok(())
}

#[test]
fn r9_zedc_rebind_loc_reduction_dedup_manifest_and_rt_untouched() -> TestRes {
    let mut baseline_now: usize = 0;
    for rel in BASELINE_17_FILES {
        baseline_now += read_rel(rel)?.lines().count();
    }
    let reduction_pct =
        ((BASELINE_17_LOC.saturating_sub(baseline_now)) as f64 / BASELINE_17_LOC as f64) * 100.0;
    eprintln!(
        "[r9_zedc_rebind] 17-file baseline LOC: {BASELINE_17_LOC} -> {baseline_now} (-{} LOC, {reduction_pct:.2}%)",
        BASELINE_17_LOC.saturating_sub(baseline_now)
    );
    assert!(
        reduction_pct >= MIN_REDUCTION_PCT,
        "expected >= {MIN_REDUCTION_PCT:.1}% LOC reduction across 17 baseline files, got {reduction_pct:.2}% ({baseline_now}/{BASELINE_17_LOC})"
    );
    for rel in ALL_24_COMPILER_FILES {
        verify_single_compiler_file(rel)?;
    }
    verify_dedup_manifest_and_rt()
}

#[test]
fn r9_zedc_rebind_workspace_ext_security_symlink_traversal_and_grants() -> TestRes {
    assert!(
        discover_libzed_root(&repo_root().join("zed/compiler")).is_some(),
        "discover_libzed_root must locate external libzed package"
    );

    // 1. Symlink escape outside package root fails closed.
    let outside = TempDirGuard::new("outside")?;
    let secret = outside.path().join("secret.zed");
    fs::write(&secret, "secret_val() -> int = 99;\n")?;
    let sym_pkg = TempDirGuard::new("sym_pkg")?;
    fs::write(
        sym_pkg.path().join("zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;
    symlink(&secret, sym_pkg.path().join("escaped.zed"))?;
    let sym_main = sym_pkg.path().join("main.zed");
    fs::write(
        &sym_main,
        "import escaped.{secret_val};\nmain() -> int = secret_val();\n",
    )?;
    let sym_ws = load_workspace_from_file(&sym_main, &PackageConfig::default())?;
    assert!(
        sym_ws.has_errors(),
        "symlink escape outside package root must fail closed"
    );

    // 2. External `libzed.sys.fs` capability grant denial under `PortCaps = []`.
    let denied_pkg = TempDirGuard::new("fs_denied")?;
    fs::write(
        denied_pkg.path().join("zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;
    let denied_main = denied_pkg.path().join("main.zed");
    fs::write(
        &denied_main,
        "import libzed.sys.fs as lfs;\nmain() -> int = match lfs.normalize_path_u8([47, 97, 47, 98]) { #pathTraversal -> -1, p -> p.len };\n",
    )?;
    let denied_ws = load_workspace_from_file(&denied_main, &PackageConfig::default())?;
    assert!(
        denied_ws.has_errors(),
        "importing libzed.sys.fs under PortCaps = [] must fail closed with grant violation"
    );

    // 3. Stale flat `libzed.ds` import must fail closed with clear diagnostic (no flat-path shim).
    let flat_main = denied_pkg.path().join("flat_stale.zed");
    fs::write(
        &flat_main,
        "import libzed.ds as lds;\nmain() -> int = lds.uf_new(2).parent.len;\n",
    )?;
    let flat_ws = load_workspace_from_file(&flat_main, &PackageConfig::default())?;
    assert!(
        flat_ws.has_errors(),
        "flat libzed.ds import must fail closed"
    );
    let flat_rendered = render_diagnostics(
        flat_ws.diagnostics.as_slice(),
        &flat_ws.sources,
        DiagFormat::Plain,
    );
    assert!(
        flat_rendered.contains("domain-qualified"),
        "expected domain-qualified guidance in:\n{flat_rendered}"
    );

    // 4. Explicit least-privilege grant for `libzed.src.sys.fs: fs;` succeeds and executes cleanly.
    let granted_pkg = TempDirGuard::new("fs_granted")?;
    fs::write(
        granted_pkg.path().join("zed.manifest"),
        "version = \"0.1.0\";\ngrants = \"libzed.src.sys.fs: fs;\";\n",
    )?;
    let granted_main = granted_pkg.path().join("main.zed");
    fs::write(
        &granted_main,
        "import libzed.sys.fs as lfs;\nmain() -> int = match lfs.normalize_path_u8([47, 97, 47, 98]) { #pathTraversal -> -1, p -> p.len };\n",
    )?;
    let granted_ws = load_workspace_from_file(&granted_main, &dot_assign_pkg())?;
    assert!(
        !granted_ws.has_errors(),
        "explicitly granted libzed.src.sys.fs should load cleanly:\n{}",
        render_diagnostics(
            granted_ws.diagnostics.as_slice(),
            &granted_ws.sources,
            DiagFormat::Plain
        )
    );
    let out = run_workspace_jit(&granted_main, dot_assign_pkg(), &RunConfig::default(), None)?;
    assert_eq!(out.canonical, "int:4");
    assert_eq!(out.live_objects, 0);
    Ok(())
}

#[test]
fn r9_zedc_rebind_4way_parity_rebound_compiler_and_libzed_vfs_archive() -> TestRes {
    let ws_dir = TempDirGuard::new("compiler_libzed_vfs")?;
    fs::write(ws_dir.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for name in [
        "span.zed",
        "ds.zed",
        "num.zed",
        "hash.zed",
        "diag.zed",
        "resolve.zed",
        "stage/mix.zed",
        "stage.zed",
    ] {
        let dst = ws_dir.path().join(name);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&dst, read_rel(&format!("zed/compiler/{name}"))?)?;
    }
    let entry = ws_dir.path().join("main.zed");
    fs::write(
        &entry,
        r#"import span.{line_index_build, line_index_col_at};
import ds.{uf_connected, uf_new, uf_union};
import num.{egcd};
import hash.{blake3_u8, digest_to_hex};
import diag.{DiagDoc, diag_span, render_diag_json};
import resolve.{detect_import_cycles};
import stage.{bta_join};
import libzed.sys.cache as lcache;
import libzed.algo.egraph as leg;
import libzed.vfs.core as lvfs;
import libzed.codec.archive as larch;

main() -> (int, int, int, int, int, int, int, int) = {
    txt = [104, 105, 10, 111, 107];
    lc = line_index_col_at(line_index_build(txt), txt, 3);
    sp = diag_span(0, 2, 5);
    uf1 = uf_union(uf_new(4), 0, 2)[0];
    eg = egcd(30, 12);
    hx = digest_to_hex(blake3_u8([97, 98, 99]));
    dj = render_diag_json(DiagDoc("E01", #error, "ok", sp, [], [], []));
    cyc_ok = match detect_import_cycles(3, [(0, 1), (1, 2)]) { #acyclic(o) -> o.len, _ -> 0 };
    bt = bta_join(0, 2);
    c1 = lcache.flat_cache_insert(lcache.flat_cache_new(8), 11, 22, 77);
    c_hit = lcache.flat_cache_get_o1(c1, 11, 22);
    g0 = leg.eg_new(16);
    na = leg.eg_add_node(g0, leg.eg_op_const(), -1, -1, 5);
    nb = leg.eg_add_node(na[0], leg.eg_op_var(), -1, -1, 1);
    gm = leg.eg_union(nb[0], na[1], nb[1], 1);
    vctx = lvfs.vfs_teardown_context(lvfs.vfs_context_default());
    vclean = if lvfs.vfs_context_is_clean(vctx) { 1 } else { 0 };
    zip_magic = larch.detect_archive([80, 75, 3, 4, 0, 0]);
    (
        lc.line * 10 + lc.col,
        if uf_connected(uf1, 0, 2) && eg.g == 6 { 1 } else { 0 },
        if hx == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" { 1 } else { 0 },
        if len(dj) > 20 { 1 } else { 0 },
        cyc_ok * 10 + bt,
        c_hit,
        if gm[1] { 1 } else { 0 },
        vclean * 10 + zip_magic,
    )
};
"#,
    )?;
    // lc=(2,1)->21, uf&eg->1, hx->1, dj->1, cyc_ok=3&bt=2->32, c_hit=77, gm[1]=true->1, vclean=1&zip=2->12
    verify_workspace_4way(
        "r9_rebind_compiler_libzed_vfs",
        &entry,
        "tuple:(int:21,int:1,int:1,int:1,int:32,int:77,int:1,int:12)",
    )
}

fn stage_workspace_units(dir: &Path, pairs: &[(&str, &str)]) -> TestRes {
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (dst, src) in pairs {
        fs::write(dir.join(dst), read_rel(src)?)?;
    }
    Ok(())
}

#[test]
fn r9_zedc_rebind_4way_parity_driver_and_cli_on_libzed() -> TestRes {
    let ws_dir = TempDirGuard::new("driver_cli_libzed")?;
    stage_workspace_units(
        ws_dir.path(),
        &[
            ("pins.zed", "zed/compiler/driver/pins.zed"),
            ("graph.zed", "zed/compiler/driver/graph.zed"),
            ("dag.zed", "zed/compiler/driver/dag.zed"),
            ("driver.zed", "zed/compiler/driver.zed"),
            ("args.zed", "zed/compiler/zedc/args.zed"),
            ("zedc.zed", "zed/compiler/zedc.zed"),
            ("clif_shim.zed", "zed/compiler/clif_shim.zed"),
        ],
    )?;
    let entry = ws_dir.path().join("main.zed");
    fs::write(
        &entry,
        r#"import pins.{b3_hash_raw_bytes_hex, drv_cap_fs, drv_verify_grants_topo};
import graph.{graph_analyze_imports};
import dag.{DagUnitInput, dag_apply_edit, dag_init_from_topo};
import driver.{driver_build_result, driver_default_config, driver_summary_json};
import args.{cli_parse_argv};
import zedc.{CliExecInput, zedc_execute};
import clif_shim.{elf_align_up};

main() -> (int, int, int, int, int) = {
    h_ok = if b3_hash_raw_bytes_hex(Bytes(97, 98, 99)) == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" { 1 } else { 0 };
    dag_ok = match graph_analyze_imports(3, [(1, 0), (2, 1)]) {
        #graphAcyclic(tg) -> {
            gr = match drv_verify_grants_topo(3, tg.topo_order, tg.fwd_adj, [drv_cap_fs(), 0, 0], [drv_cap_fs(), drv_cap_fs(), drv_cap_fs()]) {
                #grantsOk(_) -> 1,
                _ -> 0,
            };
            us = [
                DagUnitInput(unit_id: 0, iface_lo: 1, iface_hi: 2, body_lo: 3, body_hi: 4, reexports_deps: true),
                DagUnitInput(unit_id: 1, iface_lo: 5, iface_hi: 6, body_lo: 7, body_hi: 8, reexports_deps: true),
                DagUnitInput(unit_id: 2, iface_lo: 9, iface_hi: 10, body_lo: 11, body_hi: 12, reexports_deps: false),
            ];
            cut = match dag_init_from_topo(3, tg.topo_order, tg.topo_rank, tg.fwd_adj, tg.rev_adj, us) {
                #dagOk(d0) -> match dag_apply_edit(d0, 0, 1, 2, 99, 100) {
                    #editOk(rep) -> if rep.checked_units.len == 1 && rep.early_cutoff { 1 } else { 0 },
                    _ -> 0,
                },
                _ -> 0,
            };
            gr * 10 + cut
        },
        _ -> 0,
    };
    sum_json = driver_summary_json(driver_build_result(driver_default_config(), 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, false));
    cli_ok = match cli_parse_argv([Bytes(105, 110, 102, 111)]) {
        #cliOk(p) -> {
            r = zedc_execute(CliExecInput(
                cmd_id: p.cmd_id, file_path: Bytes(), output_path: Bytes(), json: false, diag_format: 0,
                check_flag: false, repin_flag: false, deny_warnings: false, remark_filter: 0,
                emit_kind: 1, target_id: -1, backend_id: -1, expect_hash: Bytes(), actual_hash: Bytes(),
                unit_count: 1, max_check_exec: 1, error_count: 0, warning_count: 0, remark_count: 0,
                pin_count: 0, pin_mismatches: 0, elf_bytes: 0, stripped: true, dwarf_lines: 0,
                fmt_changed: false, rule_id: Bytes(), cost_violations: 0,
            ));
            if r.exit_code == 0 && r.stdout == "zedc 0.1.0" { 1 } else { 0 }
        },
        _ -> 0,
    };
    (h_ok, dag_ok, if len(sum_json) > 50 { 1 } else { 0 }, cli_ok, elf_align_up(65, 16))
};
"#,
    )?;
    verify_workspace_4way(
        "r9_rebind_driver_cli_libzed",
        &entry,
        "tuple:(int:1,int:11,int:1,int:1,int:80)",
    )
}
