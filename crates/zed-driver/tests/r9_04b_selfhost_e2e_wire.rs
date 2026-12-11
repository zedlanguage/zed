//! End-to-end selfhost wiring verification suite for `R9-04b`:
//! (`tree-shake-selfhost`, `match-switch-lut-selfhost`, `target-intrinsics-selfhost`,
//! `interval-sets-selfhost`):
//! 1. Verifies hygiene (`<= 500` LOC, `<= 110` cols, zero `.concat(`, zero `else _ ->`),
//!    0-drift `CanonFmt(DotAssign)` idempotence + AST structural equality, `PortCaps = []`
//!    manifest, and Pass-2 `zedc doc --document-private --strict-links` `0` errors across
//!    `zed/selfhost/driver/r9_04b_pipeline.zed`, `zed/selfhost/driver/shard2.zed`, and
//!    `zed/selfhost/libzed_rebind/wire_{tree_shake,match_switch,intrinsics,interval_sets}.zed`.
//! 2. Verifies all four `R9-04b` subsystems execute LIVE across the real self-hosted compiler
//!    stack (`zed/selfhost/driver/` -> `stage/` -> `opt/` -> `codegen/` -> `rt/`) with exact
//!    Rust-vs-Zed differential parity and live `.zed` source mutation negative control.
//! 3. Verifies live Pure-Zed backend dispatch from shaken selfhost ZIR straight into
//!    `zed/backend/{x64_full,arm64_full,wasm_full}/`.
//! 4. Verifies full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped standalone AOT ELF < 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler symbols,
//!    `max_check_executions <= 1`, `live_objects() == 0`) across all four wired subsystems.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, DocSiteConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, extract_doc_workspace,
    format_doc_issue, inspect_elf64, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
    verify_doc_workspace, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::parse_manifest;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::{CanonicalIntervalSet, ClosedInterval};
use zed_zir::{
    CpuTierSpec, IntervalLoweringPlan, IntrinsicId, TargetArch, TestIntervalSetSpec, ZirInterval,
    apply_alias_facts, cpu_feat, plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

const WIRE_FILES: [&str; 6] = [
    "zed/selfhost/driver/r9_04b_pipeline.zed",
    "zed/selfhost/driver/shard2.zed",
    "zed/selfhost/libzed_rebind/wire_tree_shake.zed",
    "zed/selfhost/libzed_rebind/wire_match_switch.zed",
    "zed/selfhost/libzed_rebind/wire_intrinsics.zed",
    "zed/selfhost/libzed_rebind/wire_interval_sets.zed",
];

const SELFHOST_PKGS: [&str; 19] = [
    "libzed_rebind",
    "driver",
    "stage",
    "opt",
    "codegen",
    "verify",
    "zir",
    "syntax",
    "resolve",
    "types",
    "domains",
    "diag",
    "rt",
    "kernel",
    "num",
    "hash",
    "ds",
    "intern",
    "span",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_04b_e2e_{label}_{}_{id}",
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

fn selfhost_root() -> PathBuf {
    repo_root().join("zed/selfhost")
}

fn dot_assign_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let path = entry?.path();
        let target = dst.join(path.file_name().ok_or("missing file name")?);
        if path.is_dir() {
            copy_dir_recursive(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

fn stage_full_selfhost(
    label: &str,
    backend_sub: Option<&str>,
) -> Result<TempDirGuard, Box<dyn Error>> {
    let dir = TempDirGuard::new(label)?;
    fs::copy(
        selfhost_root().join("zed.manifest"),
        dir.path().join("zed.manifest"),
    )?;
    for pkg in SELFHOST_PKGS {
        let src = selfhost_root().join(pkg);
        if src.is_dir() {
            copy_dir_recursive(&src, &dir.path().join(pkg))?;
        }
    }
    if let Some(be) = backend_sub {
        let be_dir = repo_root().join("zed/backend").join(be);
        for ent in fs::read_dir(&be_dir)? {
            let p = ent?.path();
            if p.is_file() && p.extension().is_some_and(|e| e == "zed") {
                fs::copy(&p, dir.path().join(p.file_name().ok_or("missing name")?))?;
            }
        }
    }
    Ok(dir)
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

fn strip_pub_mangle(sym: &str) -> &str {
    sym.strip_prefix("__zed_u")
        .and_then(|r| {
            let d = r.bytes().take_while(u8::is_ascii_digit).count();
            (d > 0).then(|| r[d..].strip_prefix("_pub_")).flatten()
        })
        .unwrap_or(sym)
}

struct LiveSelfhostOracle {
    entry_syms: BTreeMap<String, SymId>,
    jit: JitModule,
    _ws: TempDirGuard,
}

impl LiveSelfhostOracle {
    fn compile_with_ws(
        tag: &str,
        ws: TempDirGuard,
        glue: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let entry_path = ws.path().join("_wire_entry.zed");
        fs::write(&entry_path, glue)?;
        let loaded = load_workspace_from_file(&entry_path, &dot_assign_pkg())?;
        assert!(
            !loaded.has_errors(),
            "[{tag}] workspace load errors:\n{}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            parsed.errors.is_empty(),
            "[{tag}] parse: {:?}",
            parsed.errors
        );
        assert!(
            resolved.errors.is_empty(),
            "[{tag}] resolve: {:?}",
            resolved.errors
        );
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "[{tag}] check diagnostics:\n{}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let mut entry_syms = BTreeMap::new();
        let mut extra_roots = Vec::new();
        for &raw_id in &parsed.top_decls {
            let inner = unwrap_decl(&parsed.arena, raw_id);
            if let Some(Decl::Function { name, .. }) = parsed.arena.decl(inner) {
                let raw_name = interner.resolve_or_empty(*name);
                let unmangled = strip_pub_mangle(raw_name);
                if entries.contains(&raw_name) || entries.contains(&unmangled) {
                    let key = if entries.contains(&raw_name) {
                        raw_name.to_owned()
                    } else {
                        unmangled.to_owned()
                    };
                    entry_syms.insert(key, *name);
                    if let Some(def_id) = resolved.decl_def(inner) {
                        extra_roots.push(def_id);
                    }
                }
            }
        }
        let reach = compute_live_top_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
            &ElabReachRoots::Explicit(extra_roots),
        );
        let live_decls: Vec<DeclId> = parsed
            .top_decls
            .iter()
            .copied()
            .filter(|&raw_id| {
                if reach.kept_all_fallback {
                    return true;
                }
                let inner = unwrap_decl(&parsed.arena, raw_id);
                match parsed.arena.decl(inner) {
                    Some(Decl::Function { .. } | Decl::Method { .. }) => resolved
                        .decl_def(inner)
                        .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                    _ => true,
                }
            })
            .collect();
        let (mut module, _) =
            lower_unit_to_zir(&parsed.arena, &live_decls, &resolved, &typed, &interner)?;
        validate_module(&module)?;
        let rc_plan = plan_module_rc(&module)?;
        apply_alias_facts(&mut module, &rc_plan);
        verify_rc_balance(&module, &rc_plan)?;
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                opt_level: if cfg!(debug_assertions) {
                    OptLevel::Fast
                } else {
                    OptLevel::Speed
                },
                atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            entry_syms,
            jit,
            _ws: ws,
        })
    }

    fn compile(
        tag: &str,
        backend_sub: Option<&str>,
        glue: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_ws(tag, stage_full_selfhost(tag, backend_sub)?, glue, entries)
    }

    fn call(&self, name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let &sym = self
            .entry_syms
            .get(name)
            .ok_or_else(|| format!("missing entry symbol `{name}`"))?;
        let mut rt = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut rt, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut rt, &refs)?;
        let val = word_to_kernel(&rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in `{name}`");
        Ok(val)
    }

    fn call_int(&self, name: &str, args: &[Value]) -> Result<i64, Box<dyn Error>> {
        match self.call(name, args)? {
            Value::Int(ref n) => n
                .as_small()
                .ok_or_else(|| format!("`{name}` int overflow: {n}").into()),
            other => Err(format!("`{name}` expected Int, got {other:?}").into()),
        }
    }

    fn call_int4(&self, name: &str, args: &[Value]) -> Result<[i64; 4], Box<dyn Error>> {
        match self.call(name, args)? {
            Value::Tuple(ref xs) if xs.len() == 4 => {
                let mut out = [0i64; 4];
                for (dst, v) in out.iter_mut().zip(xs.iter()) {
                    *dst = match v {
                        Value::Int(n) => n.as_small().ok_or("int overflow")?,
                        other => return Err(format!("expected Int in tuple, got {other:?}").into()),
                    };
                }
                Ok(out)
            }
            other => Err(format!("`{name}` expected 4-int tuple, got {other:?}").into()),
        }
    }
}

/// Prunes unreachable function/method decls from a linked single-file module so 4-way
/// differential (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
/// compiles cleanly within default PE budgets and yields a compact `< 1 MB` binary.
fn prune_linked_source_to_live_decls(tag: &str, linked: &str) -> Result<String, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), linked, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{tag}] resolve: {:?}",
        resolved.errors
    );
    assert_eq!(
        typed.diags.error_count(),
        0,
        "[{tag}] type errors during pruning"
    );
    let reach = compute_live_top_decls(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        &ElabReachRoots::EntryAndExplicitExports,
    );
    if reach.kept_all_fallback {
        return Ok(linked.to_owned());
    }
    let mut erased: Vec<(usize, usize)> = Vec::new();
    for &raw_id in &parsed.top_decls {
        let inner = unwrap_decl(&parsed.arena, raw_id);
        if matches!(
            parsed.arena.decl(inner),
            Some(Decl::Function { .. } | Decl::Method { .. })
        ) && let Some(def_id) = resolved.decl_def(inner)
            && !reach.live_defs.contains(&def_id)
            && let Some(sp) = parsed.arena.decl_span(raw_id)
        {
            erased.push((sp.start.as_usize(), sp.end.as_usize()));
        }
    }
    erased.sort_by_key(|&(s, e)| (s, e));
    let mut out = String::with_capacity(linked.len());
    let mut cursor = 0usize;
    for (s, e) in erased {
        if s >= cursor && e <= linked.len() {
            out.push_str(&linked[cursor..s]);
            cursor = e;
        }
    }
    out.push_str(&linked[cursor..]);
    Ok(out)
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
        "[{tag}] unexpected host RPATH/RUNPATH"
    );
    let info = inspect_elf64(elf_bytes)?;
    assert_eq!(
        info.debug_bytes, 0,
        "[{tag}] stripped ELF retained debug bytes"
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

fn verify_selfhost_4way_and_elf(
    tag: &str,
    glue: &str,
    expected: &str,
) -> Result<usize, Box<dyn Error>> {
    let ws_dir = stage_full_selfhost(tag, None)?;
    let entry = ws_dir.path().join("_fourway.zed");
    fs::write(&entry, glue)?;
    let loaded = load_workspace_from_file(&entry, &dot_assign_pkg())?;
    assert!(
        !loaded.has_errors(),
        "[{tag}] workspace load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let pruned = prune_linked_source_to_live_decls(tag, &linked)?;
    let rep = verify_differential_with_mode(
        tag,
        &pruned,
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
        "[{tag}] Post-PE JIT != stripped AOT ELF"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] 4-way output mismatch");
    assert!(
        rep.max_check_executions <= 1,
        "[{tag}] max_check_executions={} > 1",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source_with_mode(
        tag,
        &pruned,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out_dir = TempDirGuard::new(&format!("{tag}_elf"))?;
    let bin = out_dir.path().join("aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    audit_stripped_elf_strict(tag, &elf_bytes)?;
    eprintln!(
        "[r9_04b_selfhost_e2e_wire] `{tag}` 4-way PASS: canonical={} aot_bytes={}",
        rep.aot_canonical,
        elf_bytes.len()
    );
    Ok(elf_bytes.len())
}

fn verify_file_hygiene_and_fmt(rel: &str) -> TestRes {
    let abs = repo_root().join(rel);
    let src = fs::read_to_string(&abs)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC ceiling ({loc})");
    assert!(
        !src.contains(".concat("),
        "{rel} contains forbidden `.concat(`"
    );
    assert!(
        !src.contains("else _ ->"),
        "{rel} contains forbidden `else _ ->`"
    );
    for (idx, line) in src.lines().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "{rel}:{} exceeds 110 cols ({})",
            idx + 1,
            line.chars().count()
        );
    }
    let mode = SyntaxMode::DotAssign;
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, mode);
    assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), &src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(canon.formatted, again.formatted, "{rel} fmt not idempotent");
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut i2, mode);
    assert!(
        p2.errors.is_empty(),
        "{rel} formatted parse: {:?}",
        p2.errors
    );
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &i1,
        &p1.top_decls,
        &p2.arena,
        &i2,
        &p2.top_decls,
        mode,
    )
    .map_err(|m| format!("{rel} AST drift after CanonFmt: {m:?}"))?;
    assert!(!canon.changed, "{rel} CanonFmt(DotAssign) drift");
    Ok(())
}

#[test]
fn r9_04b_selfhost_wire_hygiene_fmt_strict_docs_and_manifest() -> TestRes {
    for rel in WIRE_FILES {
        verify_file_hygiene_and_fmt(rel)?;
    }
    let manifest = parse_manifest(
        FileId(0),
        &fs::read_to_string(selfhost_root().join("zed.manifest"))?,
    )
    .map_err(|e| format!("zed/selfhost/zed.manifest parse errors: {e:?}"))?;
    assert!(
        manifest.grants.is_empty(),
        "zed/selfhost/zed.manifest must hold PortCaps = []"
    );

    let doc_cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: true,
        strict_links: true,
    };
    for target in [
        selfhost_root().join("libzed_rebind"),
        selfhost_root().join("driver/r9_04b_pipeline.zed"),
    ] {
        let ws = extract_doc_workspace(&target, doc_cfg)?;
        let rep = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
        assert!(
            rep.errors.is_empty(),
            "{}: zedc doc --strict-links errors ({}):\n{}",
            target.display(),
            rep.errors.len(),
            rep.errors
                .iter()
                .map(format_doc_issue)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    Ok(())
}

#[test]
fn r9_04b_selfhost_e2e_rust_vs_zed_differential_parity_all_4_subsystems() -> TestRes {
    // 1. Tree-shake (`driver.r9_04b_pipeline` -> `driver.oracle.tree_shake_bridge` -> `stage.tree_shake` -> `codegen.tree_shake_cg`).
    let ts_oracle = LiveSelfhostOracle::compile(
        "e2e_ts",
        None,
        "//! Tree-shake E2E oracle.\n\
         import libzed_rebind.wire_tree_shake.{e2e_wire_tree_shake};\n\
         probe_ts(dead_n: int) -> (int, int, int, int) = e2e_wire_tree_shake(dead_n);\n\
         main() -> int = 1;\n",
        &["probe_ts"],
    )?;
    for dead_n in [0_i64, 1, 5, 12] {
        let got = ts_oracle.call_int4("probe_ts", &[Value::Int(Int::from(dead_n))])?;
        assert_eq!(
            got,
            [dead_n, 2, dead_n, 0],
            "tree-shake E2E parity mismatch for dead_n={dead_n}"
        );
    }

    // 2. Match-switch-lut (`driver.r9_04b_pipeline` -> `codegen.{match_plan,match_gen,lut,lut_emit}`).
    let ms_oracle = LiveSelfhostOracle::compile(
        "e2e_ms",
        None,
        "//! Match-switch-lut E2E oracle.\n\
         import libzed_rebind.wire_match_switch.{e2e_wire_match_switch_lut};\n\
         probe_ms(cnt: int) -> (int, int, int, int) = e2e_wire_match_switch_lut(cnt);\n\
         main() -> int = 1;\n",
        &["probe_ms"],
    )?;
    for cnt in [2_i64, 3, 6, 12] {
        let [plans, arms, lut_kind, clif_len] =
            ms_oracle.call_int4("probe_ms", &[Value::Int(Int::from(cnt))])?;
        let expected_lut = if cnt >= 3 { 1 } else { 0 };
        assert_eq!(plans, 1, "expected 1 recognized switch plan for cnt={cnt}");
        assert_eq!(arms, cnt, "arm count mismatch for cnt={cnt}");
        assert_eq!(
            lut_kind, expected_lut,
            "LUT kind mismatch for cnt={cnt} (min_lut_cases=3)"
        );
        assert!(clif_len > 100, "CLIF dump unexpectedly short: {clif_len}");
    }

    // 3. Target intrinsics (`driver.intrinsics_driver` -> `stage.intrinsics_stage` -> `opt.intrinsic_vec` -> `codegen.pure_zed_dispatch`).
    let ti_oracle = LiveSelfhostOracle::compile(
        "e2e_ti",
        None,
        "//! Target-intrinsics E2E oracle.\n\
         import libzed_rebind.wire_intrinsics.{e2e_wire_target_intrinsics};\n\
         probe_ti(spec: Utf8String, mask: int) -> (int, int, int, int) = e2e_wire_target_intrinsics(spec, mask);\n\
         main() -> int = 1;\n",
        &["probe_ti"],
    )?;
    for (spec_str, mask, exp_tiers) in [
        ("baseline,v3", cpu_feat::X86_V3_PLUS, 2_i64),
        ("baseline,v3,v4", cpu_feat::X86_V4, 3_i64),
    ] {
        let rust_tiers = CpuTierSpec::parse_tier_list(spec_str, TargetArch::X86_64)?;
        assert_eq!(rust_tiers.len() as i64, exp_tiers);
        let rust_v3 = CpuTierSpec::from_host_mask(TargetArch::X86_64, mask);
        assert!(rust_v3.supports_intrinsic(IntrinsicId::BitPopcount));
        let got = ti_oracle.call_int4(
            "probe_ti",
            &[
                Value::Str(spec_str.to_owned()),
                Value::Int(Int::from(i64::try_from(mask)?)),
            ],
        )?;
        assert_eq!(
            got,
            [1, exp_tiers, exp_tiers, 11],
            "target-intrinsics E2E parity mismatch for `{spec_str}`"
        );
    }

    // 4. Interval sets (`driver` -> `stage.interval_set_pe` -> `codegen.match_gen.interval_set` -> `rt.interval_set` -> `codegen.pure_zed_dispatch`).
    let is_oracle = LiveSelfhostOracle::compile(
        "e2e_is",
        None,
        "//! Interval-sets E2E oracle.\n\
         import libzed_rebind.wire_interval_sets.{e2e_wire_interval_sets};\n\
         probe_is(xs: [int], ct: bool) -> (int, int, int, int) = e2e_wire_interval_sets(xs, ct);\n\
         main() -> int = 1;\n",
        &["probe_is"],
    )?;
    let rust_set = CanonicalIntervalSet::from_intervals([
        ClosedInterval::new(0, 31).ok_or("bad interval")?,
        ClosedInterval::new(60, 61).ok_or("bad interval")?,
        ClosedInterval::singleton(92),
        ClosedInterval::new(110, 111).ok_or("bad interval")?,
        ClosedInterval::new(127, 159).ok_or("bad interval")?,
    ]);
    let rust_spec = TestIntervalSetSpec::new(
        vec![
            ZirInterval::new(0, 31).ok_or("bad zir interval")?,
            ZirInterval::new(60, 61).ok_or("bad zir interval")?,
            ZirInterval::new(92, 92).ok_or("bad zir interval")?,
            ZirInterval::new(110, 111).ok_or("bad zir interval")?,
            ZirInterval::new(127, 159).ok_or("bad zir interval")?,
        ],
        false,
    );
    let rust_ro_bytes = match rust_spec.classify_strategy() {
        IntervalLoweringPlan::RodataBitset { bytes, .. } => i64::try_from(bytes.len())?,
        other => return Err(format!("expected RodataBitset, got {other:?}").into()),
    };
    let probes: Vec<i64> = (-10..=200).collect();
    let expected_hits = probes.iter().filter(|&&x| rust_set.contains(x)).count() as i64;
    let probe_val = Value::Tuple(probes.iter().map(|&x| Value::Int(Int::from(x))).collect());
    let got_fast = is_oracle.call_int4("probe_is", &[probe_val.clone(), Value::Bool(false)])?;
    assert_eq!(
        got_fast[0], 1,
        "expected 1 PE rewrite from fold_static_interval_sets"
    );
    assert_eq!(
        got_fast[1], rust_ro_bytes,
        "rodata bitset byte length mismatch vs Rust"
    );
    assert_eq!(
        got_fast[2], 0,
        "codegen vs RT interval_set mismatch count != 0"
    );
    assert_eq!(
        got_fast[3], expected_hits,
        "interval_set hit count mismatch vs Rust"
    );

    let got_ct = is_oracle.call_int4("probe_is", &[probe_val, Value::Bool(true)])?;
    assert_eq!(got_ct[0], 1, "expected 1 PE rewrite in CT mode");
    assert_eq!(
        got_ct[1], 0,
        "CT branchless lowering must emit 0 .rodata bytes"
    );
    assert_eq!(
        got_ct[2], 0,
        "CT codegen vs RT interval_set mismatch count != 0"
    );
    assert_eq!(
        got_ct[3], expected_hits,
        "CT interval_set hit count mismatch vs Rust"
    );

    // 5. Live `.zed` mutation negative control on `zed/selfhost/driver/r9_04b_pipeline.zed`.
    let mut_ws = stage_full_selfhost("e2e_mut_neg", None)?;
    let pipe_path = mut_ws.path().join("driver/r9_04b_pipeline.zed");
    let orig = fs::read_to_string(&pipe_path)?;
    let mutated = orig.replacen("while i < dead_count;", "while i < dead_count + 1;", 1);
    assert_ne!(
        orig, mutated,
        "mutation site must exist in r9_04b_pipeline.zed"
    );
    fs::write(&pipe_path, mutated)?;
    let mut_oracle = LiveSelfhostOracle::compile_with_ws(
        "e2e_mut_neg",
        mut_ws,
        "//! Mutation negative control.\n\
         import libzed_rebind.wire_tree_shake.{e2e_wire_tree_shake};\n\
         probe_ts(dead_n: int) -> (int, int, int, int) = e2e_wire_tree_shake(dead_n);\n\
         main() -> int = 1;\n",
        &["probe_ts"],
    )?;
    let mut_got = mut_oracle.call_int4("probe_ts", &[Value::Int(Int::from(5))])?;
    assert_ne!(
        mut_got,
        [5, 2, 5, 0],
        "live mutation in driver/r9_04b_pipeline.zed must be caught by differential parity"
    );
    Ok(())
}

#[test]
fn r9_04b_selfhost_e2e_live_backend_dispatch_x64_arm64_wasm() -> TestRes {
    // Wire `driver.r9_04b_pipeline` -> `stage.tree_shake` -> `codegen.pure_zed_dispatch` -> `zed/backend/{x64_full,arm64_full,wasm_full}/`.
    let x64_glue = r#"//! Live `driver` -> `stage.tree_shake` -> `codegen.pure_zed_dispatch` -> `x64_full`.
import codegen.pure_zed_bridge.{X64BridgeIrFunc};
import codegen.pure_zed_dispatch.{dispatch_pure_zed_x64, prepare_pure_zed_dispatch, pure_zed_default_x64_mask};
import driver.r9_04b_pipeline.{r9_04b_build_shaken_sample_zir};
import ir.{IrFunc};
import pipeline.{compile_cfg_to_elf_len};
import stage.tree_shake.{shake_residual_module_default};
import zir.interval_set.{TestIntervalSetSpec};
import zir.interval_set_ops.{ZirInterval};
import zir.intrinsics_tiers.{cpu_tier_from_host_mask};
local to_x64_fn(bf: X64BridgeIrFunc) -> IrFunc = IrFunc(
  cryptosafe: bf.cryptosafe, host_features: bf.host_features, num_blocks: bf.num_blocks, block_start: bf.block_start, block_len: bf.block_len,
  ops: bf.ops, types: bf.types, a0: bf.a0, a1: bf.a1, a2: bf.a2, imm: bf.imm, secret: bf.secret, call_args: bf.call_args, phi_dsts: bf.phi_dsts, phi_srcs: bf.phi_srcs,
);
main() -> int {
  raw = r9_04b_build_shaken_sample_zir(3);
  mask = pure_zed_default_x64_mask();
  spec = TestIntervalSetSpec(intervals: [ZirInterval(lo: 0, hi: 31), ZirInterval(lo: 60, hi: 61), ZirInterval(lo: 92, hi: 92), ZirInterval(lo: 110, hi: 111), ZirInterval(lo: 127, hi: 159)], negated: false, constant_time: false);
  match shake_residual_module_default(raw) {
    #err(_) -> 0,
    #ok((shaken, rc, _)) -> {
      p_ok = match prepare_pure_zed_dispatch(shaken, rc, #x64Full, cpu_tier_from_host_mask(#x86_64, mask), spec) {
        #ok((rep, _)) -> if rep.native_popcount && rep.interval_rodata_bytes > 0 then 1 else 0,
        #err(_) -> 0,
      };
      x_ok = match dispatch_pure_zed_x64(shaken, 0, mask, false, (bf: X64BridgeIrFunc) -> {
        n = compile_cfg_to_elf_len(to_x64_fn(bf));
        if n > 64 { #ok([n]) } else { #err("x64") }
      }) { #ok(_) -> 1, #err(_) -> 0 };
      p_ok * 10 + x_ok
    },
  }
}
"#;
    let x64_oracle =
        LiveSelfhostOracle::compile("e2e_be_x64", Some("x64_full"), x64_glue, &["main"])?;
    assert_eq!(x64_oracle.call_int("main", &[])?, 11);

    let arm64_glue = r#"//! Live `driver` -> `stage.tree_shake` -> `codegen.pure_zed_dispatch` -> `arm64_full`.
import codegen.pure_zed_bridge.{Arm64BridgeIrFunc};
import codegen.pure_zed_dispatch.{dispatch_pure_zed_arm64};
import driver.r9_04b_pipeline.{r9_04b_build_shaken_sample_zir};
import ir.{IrFunc};
import lower.{arm64_compile_cfg_fn};
import stage.tree_shake.{shake_residual_module_default};
local to_arm64_fn(bf: Arm64BridgeIrFunc) -> IrFunc = IrFunc(
  num_blocks: bf.num_blocks, ops: bf.ops, vty: bf.vty, blk: bf.blk, a0: bf.a0, a1: bf.a1, a2: bf.a2, imm: bf.imm, aux: bf.aux, is_secret: bf.is_secret,
  call_args: bf.call_args, edge_start: bf.edge_start, edge_len: bf.edge_len, edge_dsts: bf.edge_dsts, edge_srcs: bf.edge_srcs,
  switch_targets: bf.switch_targets, rodata_words: bf.rodata_words, cryptosafe: bf.cryptosafe, host_feats: bf.host_feats, max_gpr: bf.max_gpr, max_fp: bf.max_fp,
);
main() -> int = match shake_residual_module_default(r9_04b_build_shaken_sample_zir(3)) {
  #err(_) -> 0,
  #ok((shaken, _, _)) -> match dispatch_pure_zed_arm64(shaken, 0, 0, false, (bf: Arm64BridgeIrFunc) -> {
    img = arm64_compile_cfg_fn(to_arm64_fn(bf));
    if img.status == 0 && img.code.len > 0 { #ok(img.code) } else { #err("arm64") }
  }) { #ok(_) -> 1, #err(_) -> 0 },
};
"#;
    let arm64_oracle =
        LiveSelfhostOracle::compile("e2e_be_arm64", Some("arm64_full"), arm64_glue, &["main"])?;
    assert_eq!(arm64_oracle.call_int("main", &[])?, 1);

    let wasm_glue = r#"//! Live `driver` -> `stage.tree_shake` -> `codegen.pure_zed_dispatch` -> `wasm_full`.
import codegen.pure_zed_bridge.{WasmBridgeModule};
import codegen.pure_zed_dispatch.{dispatch_pure_zed_wasm};
import driver.r9_04b_pipeline.{r9_04b_build_shaken_sample_zir};
import facade.{wf_validate_core};
import lower.{lower_zir_module};
import lower_ir as wir;
import stage.tree_shake.{shake_residual_module_default};
local to_wasm_mod(bm: WasmBridgeModule) -> wir.ZirModule {
  fs = loop i {
    initial .out: [wir.ZirFunc] = []; while i < bm.funcs.len;
    out' = match bm.funcs[i] {
      #outOfBounds -> out,
      f -> out.push(wir.ZirFunc(export_name: f.export_name, param_types: f.param_types, ret_type: f.ret_type, local_types: f.local_types, ops: f.ops, arg0: f.arg0, arg1: f.arg1)),
    };
  }.out;
  wir.ZirModule(funcs: fs, use_gc: bm.use_gc, mem_pages: bm.mem_pages, data_bytes: bm.data_bytes, br_tables: bm.br_tables, is_cryptosafe: bm.is_cryptosafe)
}
main() -> int = match shake_residual_module_default(r9_04b_build_shaken_sample_zir(3)) {
  #err(_) -> 0,
  #ok((shaken, _, _)) -> match dispatch_pure_zed_wasm(shaken, 0, "live", false, (bm: WasmBridgeModule) -> match lower_zir_module(to_wasm_mod(bm)) {
    #cryptosafeViolation -> #err("cs"), #wasmGcRequired -> #err("gc"), #wasmInvalidBrTable -> #err("br"), #wasmInvalidZirOp -> #err("op"),
    bs -> match wf_validate_core(bs) {
      #wasmBadHeader -> #err("h"), #wasmBadSection -> #err("s"), #wasmBadOrder -> #err("o"), #wasmTruncated -> #err("t"), #wasmFuncCodeMismatch -> #err("f"),
      n -> if n > 0 && (bs[0] else #outOfBounds -> -1) == 0 && (bs[1] else #outOfBounds -> -1) == 97 { #ok(bs) } else { #err("hdr") },
    },
  }) { #ok(_) -> 1, #err(_) -> 0 },
};
"#;
    let wasm_oracle =
        LiveSelfhostOracle::compile("e2e_be_wasm", Some("wasm_full"), wasm_glue, &["main"])?;
    assert_eq!(wasm_oracle.call_int("main", &[])?, 1);
    Ok(())
}

#[test]
fn r9_04b_selfhost_e2e_4way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    // Verify 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
    // `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`) across all four `R9-04b`
    // subsystems wired directly inside `zed/selfhost/{driver,stage,opt,codegen,rt,zir}/`.
    let glue = r#"//! 4-way differential + `< 1 MB` stripped AOT ELF probe spanning all four `R9-04b` selfhost subsystems.
import codegen.intrinsics.{effective_intrinsic_lowering};
import codegen.match_gen.{emit_switch_dispatch, should_use_br_table};
import codegen.match_gen.interval_set.{eval_interval_set_plan};
import codegen.match_gen.lut.{max_lut_span, min_lut_cases, sort_cases};
import codegen.s2_core.clif.{clif_func_new};
import codegen.tree_shake_cg.{invert_func_remap};
import driver.oracle.tree_shake_bridge.{build_func_remap_from_reach};
import opt.intrinsic_vec.{tier_wrapper_tile_and_unroll};
import rt.heap.{heap_new};
import rt.heap_coll.{RtInterval};
import rt.interval_set.{
  coalesce_rt_intervals,
  heap_alloc_interval_set,
  heap_interval_set_contains,
  heap_interval_set_contains_ct,
};
import stage.intrinsics_stage.{tier_lowers_intrinsic_natively};
import stage.tree_shake.{compose_func_remap};
import zir.interval_set.{TestIntervalSetSpec, test_interval_set_classify_strategy, test_interval_set_encode};
import zir.interval_set_ops.{ZirInterval};
import zir.intrinsics.{cpu_feat_x86_v3_plus};
import zir.intrinsics_tiers.{cpu_tier_from_host_mask, cpu_tier_parse_tier_list};

/// Executes all four `R9-04b` selfhost wiring paths (`tree_shake`, `match_switch_lut`, `intrinsics`, `interval_sets`).
main() -> (int, int, int, int) {
  // 1. `tree-shake-selfhost`: `driver.oracle.tree_shake_bridge` -> `stage.tree_shake` -> `codegen.tree_shake_cg`.
  rm1 = build_func_remap_from_reach([true, false, true, false, true]);
  rm2 = build_func_remap_from_reach([true, false, true]);
  comp = compose_func_remap(rm1.func_remap, rm2.func_remap);
  inv = invert_func_remap(comp, 2);
  ts_code = rm1.funcs_removed * 100 + inv.len * 10 + (inv[1] else #outOfBounds -> 0);

  // 2. `match-switch-lut-selfhost`: `codegen.match_gen` + `codegen.match_gen.lut`.
  sorted = sort_cases([(3, 30), (0, 10), (2, 25), (1, 15)]);
  br_ok = match should_use_br_table(sorted) { #some(_) -> 1, #none -> 0 };
  clif_fn = emit_switch_dispatch(clif_func_new("sw", ["i64"], ["i64"]), "v0", sorted, "block_def");
  ms_code = br_ok * 1000 + (if clif_fn.lines.len > 4 then 100 else 0) + min_lut_cases() * 10
    + (if max_lut_span() == 4096 then 1 else 0);

  // 3. `target-intrinsics-selfhost`: `zir.intrinsics_tiers` -> `stage.intrinsics_stage` -> `opt.intrinsic_vec` -> `codegen.intrinsics`.
  v3 = cpu_tier_from_host_mask(#x86_64, cpu_feat_x86_v3_plus());
  t_cnt = match cpu_tier_parse_tier_list("baseline,v3", #x86_64) { #err(_) -> 0, ts -> ts.len };
  st_nat = if tier_lowers_intrinsic_natively(v3, #bitPopcount, false) then 1 else 0;
  cg_nat = match effective_intrinsic_lowering(#x86_64, v3, #bitPopcount, false) {
    #nativeInst(_) -> 1,
    #fallbackToZedBody -> 0,
  };
  tu = tier_wrapper_tile_and_unroll(v3);
  ti_code = t_cnt * 1000 + st_nat * 100 + cg_nat * 10 + (if tu.tile_bytes == 32 then 1 else 0);

  // 4. `interval-sets-selfhost`: `zir.interval_set` -> `codegen.match_gen.interval_set` -> `rt.interval_set`.
  spec = TestIntervalSetSpec(
    intervals: [
      ZirInterval(lo: 0, hi: 31),
      ZirInterval(lo: 60, hi: 61),
      ZirInterval(lo: 92, hi: 92),
      ZirInterval(lo: 110, hi: 111),
      ZirInterval(lo: 127, hi: 159),
    ],
    negated: false,
    constant_time: false,
  );
  enc_ok = if test_interval_set_encode(spec).len > 8 then 1 else 0;
  strat_ok = match test_interval_set_classify_strategy(spec) { #rodataBitset(_, _, _, _) -> 1, _ -> 0 };
  cg_ok = if eval_interval_set_plan(spec, 92) && !eval_interval_set_plan(spec, 65) then 1 else 0;
  rt_ivs = coalesce_rt_intervals(
    [
      RtInterval(lo: 0, hi: 31),
      RtInterval(lo: 60, hi: 61),
      RtInterval(lo: 92, hi: 92),
      RtInterval(lo: 110, hi: 111),
      RtInterval(lo: 127, hi: 159),
    ],
  );
  rt_ok = match heap_alloc_interval_set(heap_new(), rt_ivs) {
    #rtErr(_) -> 0,
    (h1, w) -> match heap_interval_set_contains(h1, w, 92) {
      #rtErr(_) -> 0,
      b1 -> match heap_interval_set_contains_ct(h1, w, 65) {
        #rtErr(_) -> 0,
        b2 -> if b1 && !b2 then 1 else 0,
      },
    },
  };
  is_code = enc_ok * 1000 + strat_ok * 100 + cg_ok * 10 + rt_ok;
  (ts_code, ms_code, ti_code, is_code)
}
"#;
    let bytes = verify_selfhost_4way_and_elf(
        "r9_04b_selfhost_all4_4way",
        glue,
        "tuple:(int:224,int:1131,int:2111,int:1111)",
    )?;
    assert!(u64::try_from(bytes)? < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
