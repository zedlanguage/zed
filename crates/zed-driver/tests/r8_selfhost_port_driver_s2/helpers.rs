//! Shared staging, JIT oracle, hygiene, typecheck, and 4-way stripped AOT ELF helpers for the
//! `zed/selfhost/driver/` Shard 2 port tests (`r8_selfhost_port_driver_s2*.rs`).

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
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

/// Fallible test result type.
pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// All self-hosted compiler packages copied into staged workspaces for `zed/selfhost/driver/`.
const PKGS: [&str; 14] = [
    "driver", "diag", "domains", "ds", "hash", "intern", "kernel", "num", "resolve", "rt", "span",
    "syntax", "types", "verify",
];

/// Additional sibling packages (`zir`, `codegen`, `check`, `opt`) staged alongside `PKGS`.
const EXTRA_PKGS: [&str; 4] = ["zir", "codegen", "check", "opt"];

/// Exact 63 Shard 2 Rust source files under `crates/zed-driver/src/`.
pub const SHARD2_RUST_FILES: [&str; 63] = [
    "live_patch.rs",
    "live_patch/code_table.rs",
    "live_patch/diff.rs",
    "live_patch/digest.rs",
    "live_patch/engine.rs",
    "live_patch/migrate.rs",
    "live_patch/reconcile.rs",
    "live_patch/reconcile_handles.rs",
    "live_patch/recovery.rs",
    "live_patch/stack_osr.rs",
    "live_patch/txn.rs",
    "live_patch/types.rs",
    "live_patch/zir_extract.rs",
    "live_patch/zir_hash.rs",
    "middle_end.rs",
    "oracle.rs",
    "oracle/errs_norm.rs",
    "oracle/fuel_bridge.rs",
    "oracle/tree_shake_bridge.rs",
    "oracle/wire_norm.rs",
    "oracle_cli.rs",
    "oracle_opt.rs",
    "oracle_port.rs",
    "pin_ops.rs",
    "pin_workflow.rs",
    "pipeline.rs",
    "port_replay.rs",
    "port_replay/exec.rs",
    "prelude.rs",
    "prelude_scan.rs",
    "proof_discharge.rs",
    "proof_discharge/callsites.rs",
    "proof_discharge/linear_ast.rs",
    "proof_discharge/solver.rs",
    "remarks.rs",
    "replay_host.rs",
    "rpc_split.rs",
    "rpc_split/bus.rs",
    "rpc_split/codegen.rs",
    "rpc_split/corpus30.rs",
    "rpc_split/frame.rs",
    "rpc_split/plan.rs",
    "rpc_split/sanitize.rs",
    "rpc_split/types.rs",
    "rpc_split/validate.rs",
    "rt_compile_jit.rs",
    "rt_compile_jit/invoke.rs",
    "rt_compile_jit/surface.rs",
    "skills.rs",
    "test_runner.rs",
    "unit_link.rs",
    "unit_link/frontier.rs",
    "unit_link/interp.rs",
    "unit_link_map.rs",
    "unit_link_shims.rs",
    "unit_link_ufcs.rs",
    "value_codec.rs",
    "value_codec_typed.rs",
    "workspace_atomic.rs",
    "workspace_diags.rs",
    "workspace_ext.rs",
    "workspace_fs.rs",
    "workspace_loader.rs",
];

/// Self-cleaning temporary Zed package holding copies of the live self-hosted packages.
pub struct StagedWorkspace {
    pub root: PathBuf,
}

impl StagedWorkspace {
    /// Creates an isolated workspace containing copies of all live selfhost packages.
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-driver-s2-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in PKGS.iter().chain(EXTRA_PKGS.iter()) {
            let pkg_dir = selfhost.join(pkg);
            if !pkg_dir.is_dir() {
                continue;
            }
            for src in zed_files(&pkg_dir)? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        let member_res = selfhost.join("check/member_res.zed");
        if member_res.is_file() {
            let dst = root.join("check/member_res.zed");
            fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
            fs::copy(&member_res, &dst)?;
        }
        Ok(Self { root })
    }

    /// Writes an entry `.zed` file into the staged workspace root.
    pub fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }

    /// Replaces the unique occurrence of `from` with `to` in the staged copy of `driver/<rel>`.
    pub fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("driver").join(rel);
        let src = fs::read_to_string(&path)?;
        assert_eq!(
            src.matches(from).count(),
            1,
            "{rel}: mutation site must be unique"
        );
        fs::write(&path, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Returns `zed/selfhost` directory path.
pub fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

/// Returns `zed/selfhost/driver` directory path.
pub fn driver_dir() -> PathBuf {
    selfhost_dir().join("driver")
}

/// Returns every `.zed` file under `dir`, recursively, in sorted order.
pub fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

/// Returns all Shard 2 `.zed` files under `zed/selfhost/driver/`.
pub fn shard2_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let base = driver_dir();
    let mut out = Vec::new();
    for rel in SHARD2_RUST_FILES {
        let p = base.join(rel).with_extension("zed");
        if p.is_file() {
            out.push(p);
        }
    }
    for sub in ["s2_core", "tests_s2"] {
        let dir = base.join(sub);
        if dir.is_dir() {
            out.extend(zed_files(&dir)?);
        }
    }
    let umbrella = base.join("shard2.zed");
    if umbrella.is_file() {
        out.push(umbrella);
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// Returns the dotted module path (`driver.a.b`) of a file under `zed/selfhost/driver/`.
pub fn driver_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(driver_dir())?.with_extension("");
    Ok(format!(
        "driver.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

/// Default `PackageConfig` configured for `SyntaxMode::DotAssign`.
pub fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

/// Converts raw bytes into a Zed `[int]` kernel value.
pub fn bytes_val(bytes: &[u8]) -> Value {
    Value::Tuple(
        bytes
            .iter()
            .map(|&b| Value::Int(Int::from(i64::from(b))))
            .collect(),
    )
}

/// Runs `entry_src` under JIT against live staged sources and asserts `live_objects == 0`.
pub fn run_staged_jit(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.write_entry("driver_s2_entry.zed", entry_src)?;
    let out = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak in `{tag}`");
    Ok(out.surface)
}

/// Runs `entry_src` against a staged copy where `driver/<rel>` replaces `from` with `to`.
pub fn run_mutated_jit(
    tag: &str,
    entry_src: &str,
    rel: &str,
    from: &str,
    to: &str,
) -> Result<String, Box<dyn Error>> {
    let ws = StagedWorkspace::new(tag)?;
    ws.mutate(rel, from, to)?;
    let entry = ws.write_entry("driver_s2_mut.zed", entry_src)?;
    let out = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak in `{tag}`");
    Ok(out.surface)
}

/// Typechecks one workspace importing every module in `files` with zero errors and zero warnings.
pub fn typecheck_modules(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Multi-unit check entry importing Shard 2 driver modules.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", driver_module(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("check_s2.zed", &src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{tag}: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &linked, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
    if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
        let mut sm = SourceMap::new();
        let _ = sm.add_file_raw(tag, &linked);
        return Err(format!(
            "{tag}: {}",
            render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
        )
        .into());
    }
    Ok(())
}

/// Asserts 4-way differential parity (`kernel == Pre-PE == Post-PE == AOT`), `live_objects == 0`,
/// and audits the stripped standalone ELF (`< 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler syms).
pub fn assert_4way_and_elf(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.write_entry("four_way_s2.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{tag}: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1, "{tag}: check re-ran");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected, "{tag}: Rust != JIT");
    assert_eq!(jit_out.canonical, rep.aot_canonical);
    assert_eq!(jit_out.live_objects, 0, "{tag}: Perceus RC leak");
    let built = build_aot(&unit, &BuildConfig::new(ws.root.join("driver_s2_aot")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped AOT ELF has debug bytes"
    );
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let crates = ["zed_syntax", "zed_check", "cranelift"];
    let bad: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| crates.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad.is_empty(), "{tag}: compiler symbols: {bad:?}");
    Ok(())
}

/// Checks per-file LOC, function LOC, column width, comments, and `DotAssign` hygiene.
pub fn check_file_hygiene(rel: &str, src: &str) {
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    assert!(!src.contains('\t'), "{rel}: contains tab");
    for banned in ["TO~DO", "FIX~ME", "/ho~me/", "else _~ ->"] {
        let needle = banned.replace('~', "");
        assert!(!src.contains(&needle), "{rel}: banned substring `{needle}`");
    }
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        let nested_local = line.starts_with(' ') && line.trim_start().starts_with("local ");
        assert!(!nested_local, "{at}: in-block `local` declaration");
        let decl = !line.starts_with([' ', '/', ')', '}', ']']) && !line.is_empty();
        let import = line.starts_with("import ");
        let documented = prev.starts_with("///") || prev.starts_with('@');
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !import && !cont {
            assert!(documented, "{at}: top-level decl without `///` doc");
        }
        prev = line;
    }
    assert!(src.starts_with("//!"), "{rel}: missing `//!` header");
    check_max_fn_loc(rel, src);
}

fn check_max_fn_loc(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    let is_decl = |i: usize| -> bool {
        let l = lines[i];
        if l.is_empty() || l.starts_with([' ', '/', ')', '}', ']']) || l.starts_with("import ") {
            return false;
        }
        let prev = i.checked_sub(1).map_or("", |p| lines[p]);
        !(prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{'))
    };
    let is_fn = |l: &str| {
        let body = l.strip_prefix("local ").unwrap_or(l);
        let first = body.split(' ').next();
        let kw = matches!(first, Some("import" | "struct" | "type"));
        !kw && l.contains('(') && !body.split('=').next().is_some_and(|lhs| !lhs.contains('('))
    };
    let pad = |l: &str| l.trim().is_empty() || l.starts_with("///");
    let decls: Vec<usize> = (0..lines.len()).filter(|&i| is_decl(i)).collect();
    for (pos, &start) in decls.iter().enumerate() {
        if !is_fn(lines[start]) {
            continue;
        }
        let mut end = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && pad(lines[end - 1]) {
            end -= 1;
        }
        assert!(
            end - start <= 80,
            "{rel}:{}: function over 80 LOC",
            start + 1
        );
    }
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

fn matches_entry_name(symbol: &str, entry: &str) -> bool {
    if symbol == entry {
        return true;
    }
    let Some(rest) = symbol.strip_prefix("__zed_u") else {
        return false;
    };
    let Some((digits, tail)) = rest.split_once("_pub_") else {
        return false;
    };
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) && tail == entry
}

/// Compiled JIT harness exposing explicit entry functions for differential and PMU scaling probes.
pub struct DriverOracle {
    entry_syms: BTreeMap<String, SymId>,
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl DriverOracle {
    /// Compiles `glue` with explicit reachability `entries` and optional residual staging.
    pub fn compile(
        tag: &str,
        glue: &str,
        entries: &[&str],
        stage_residual: bool,
    ) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("s2_oracle_glue.zed", glue)?;
        let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(
            !loaded.has_errors(),
            "{tag}: {}",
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
        assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "{tag}: {}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let mut roots = Vec::with_capacity(entries.len());
        let mut entry_syms = BTreeMap::new();
        for &entry_name in entries {
            let matches: Vec<_> = resolved
                .defs
                .iter_enumerated()
                .filter_map(|(id, d)| {
                    (d.is_top && matches_entry_name(interner.resolve_or_empty(d.name), entry_name))
                        .then_some((id, d.name))
                })
                .collect();
            assert_eq!(
                matches.len(),
                1,
                "{tag}: expected unique entry root for `{entry_name}`, found {}",
                matches.len()
            );
            roots.push(matches[0].0);
            entry_syms.insert(entry_name.to_owned(), matches[0].1);
        }
        let reach = compute_live_top_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
            &ElabReachRoots::Explicit(roots),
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
        let opt_level = if !stage_residual && cfg!(debug_assertions) {
            OptLevel::Fast
        } else {
            OptLevel::Speed
        };
        let config = JitConfig {
            opt_level,
            atoms,
            ..JitConfig::default()
        };
        let jit = if stage_residual {
            let res = zed_stage::build_residual_zir(&module, &Default::default(), &interner)?;
            JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?
        } else {
            JitModule::compile(&module, &rc_plan, config)?
        };
        Ok(Self {
            entry_syms,
            interner,
            jit,
            _ws: ws,
        })
    }

    /// Resolves a compiled function symbol ID by name.
    pub fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        if let Some(&sym) = self.entry_syms.get(name) {
            return Ok(sym);
        }
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    /// Invokes a pre-resolved symbol with borrowed `OwnedWord` arguments.
    pub fn call_sym_owned(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }

    /// Invokes `name` with borrowed `OwnedWord` arguments.
    pub fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        self.call_sym_owned(self.sym(name)?, rt, args)
    }

    /// Invokes `fn_name` with kernel `Value`s and asserts `live_objects() == 0`.
    pub fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self.sym(fn_name)?;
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
        assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in `{fn_name}`");
        Ok(val)
    }

    /// Invokes `fn_name` expecting a UTF-8 string result.
    pub fn call_str(&self, fn_name: &str, args: &[Value]) -> Result<String, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Str(ref s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` expected Str, got {other:?}").into()),
        }
    }

    /// Invokes `fn_name` expecting an exact `i64` integer result.
    pub fn call_int(&self, fn_name: &str, args: &[Value]) -> Result<i64, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Int(ref n) => n
                .as_small()
                .ok_or_else(|| format!("`{fn_name}` int overflow: {n}").into()),
            other => Err(format!("`{fn_name}` expected Int, got {other:?}").into()),
        }
    }

    /// Invokes `fn_name` expecting a `[int]` result.
    pub fn call_ints(&self, fn_name: &str, args: &[Value]) -> Result<Vec<i64>, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Tuple(ref xs) => xs
                .iter()
                .map(|v| match v {
                    Value::Int(n) => n
                        .as_small()
                        .ok_or_else(|| format!("int overflow: {n}").into()),
                    other => Err(format!("expected Int, got {other:?}").into()),
                })
                .collect(),
            other => Err(format!("`{fn_name}` expected Array/Tuple, got {other:?}").into()),
        }
    }
}
