//! Shared staging, JIT oracle, hygiene, typecheck, and 4-way stripped AOT ELF helpers for the
//! `zed/selfhost/zedc/` port verification and scaling test suites.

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
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// The `zedc` package and every pure self-hosted package in its transitive import closure.
const PKGS: [&str; 12] = [
    "zedc", "verify", "zir", "kernel", "syntax", "diag", "domains", "span", "hash", "ds", "intern",
    "num",
];

/// Self-cleaning temporary Zed workspace staging live copies of `zed/selfhost/{zedc,...}`.
pub struct StagedWorkspace {
    pub root: PathBuf,
}

impl StagedWorkspace {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-selfhost-zedc-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n";
        fs::write(root.join("zed.manifest"), manifest)?;
        let selfhost = selfhost_dir();
        for pkg in PKGS {
            for src in zed_files(&selfhost.join(pkg))? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    pub fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }

    /// Replaces the unique occurrence of `from` with `to` in the staged copy of `zedc/<rel>`.
    pub fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("zedc").join(rel);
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

pub fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

pub fn zedc_dir() -> PathBuf {
    selfhost_dir().join("zedc")
}

pub fn zedc_src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zedc/src")
}

/// Returns every `.zed` file under `dir`, recursively, in deterministic sorted order.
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

/// Returns the dotted module path (`zedc.a.b`) of a file under `zed/selfhost/zedc/`.
pub fn zedc_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(zedc_dir())?.with_extension("");
    Ok(format!(
        "zedc.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

pub fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

/// Wraps imports and probe definitions into a complete `DotAssign` glue module.
pub fn wrap_glue(imports: &str, defs: &str) -> String {
    format!(
        "//! Differential verification probe glue.\n{imports}\n{defs}\n\
         /// Entry point required by the workspace loader.\nmain() -> int {{\n  1\n}}\n"
    )
}

/// Converts a slice of `&str` into a Zed `[Utf8String]` kernel value.
pub fn strs_val(items: &[&str]) -> Value {
    Value::Tuple(items.iter().map(|s| Value::Str((*s).to_owned())).collect())
}

/// A staged Zed harness compiled once with explicit reachability roots and JIT-called many times.
pub struct Oracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl Oracle {
    pub fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, StagedWorkspace::new(tag)?, glue, entries, false)
    }

    pub fn compile_staged(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, StagedWorkspace::new(tag)?, glue, entries, true)
    }

    pub fn compile_with_ws(
        tag: &str,
        ws: StagedWorkspace,
        glue: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, ws, glue, entries, false)
    }

    fn compile_inner(
        tag: &str,
        ws: StagedWorkspace,
        glue: &str,
        entries: &[&str],
        stage_residual: bool,
    ) -> Result<Self, Box<dyn Error>> {
        let entry = ws.write_entry("oracle_glue.zed", glue)?;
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
        let roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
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
            interner,
            jit,
            _ws: ws,
        })
    }

    pub fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    pub fn call_sym_owned(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }

    pub fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        self.call_sym_owned(self.sym(name)?, rt, args)
    }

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

    pub fn call_str_with_str_array(
        &self,
        fn_name: &str,
        items: &[&str],
    ) -> Result<String, Box<dyn Error>> {
        let mut rt = RtContext::default();
        let mut elems: Vec<OwnedWord> = Vec::with_capacity(items.len());
        for s in items {
            elems.push(kernel_to_word(&mut rt, &Value::Str((*s).to_owned()))?);
        }
        let elem_refs: Vec<&OwnedWord> = elems.iter().collect();
        let arr = rt
            .heap
            .alloc_array_owned(&elem_refs)
            .map_err(|e| format!("{e:?}"))?;
        let out = self.call_owned(&mut rt, fn_name, &[&arr])?;
        let val = word_to_kernel(&rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        rt.heap.release(arr).map_err(|e| format!("{e:?}"))?;
        for w in elems {
            rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in `{fn_name}`");
        match val {
            Value::Str(ref s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` expected Str, got {other:?}").into()),
        }
    }

    pub fn call_str(&self, fn_name: &str, args: &[Value]) -> Result<String, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Str(ref s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` expected Str, got {other:?}").into()),
        }
    }

    pub fn call_int(&self, fn_name: &str, args: &[Value]) -> Result<i64, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Int(ref v) => v
                .as_small()
                .ok_or_else(|| format!("`{fn_name}` int overflow: {v}").into()),
            other => Err(format!("`{fn_name}` expected Int, got {other:?}").into()),
        }
    }
}

/// Typechecks one workspace importing every module in `files` with zero errors or warnings.
pub fn typecheck_modules(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Multi-unit check entry importing a batch of ported modules.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", zedc_module(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("check_all.zed", &src)?;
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

/// Asserts 4-way differential parity and audits the stripped standalone AOT ELF (< 1 MB, 0 debug
/// bytes, 0 RPATH, 0 compiler symbols, `live_objects() == 0`).
pub fn assert_4way_and_elf(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.write_entry("four_way_entry.zed", entry_src)?;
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
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre != post PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: JIT != AOT"
    );
    assert!(rep.max_check_executions <= 1, "{tag}: check re-ran");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT >= 1 MB"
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
    assert_eq!(
        jit_out.canonical, rep.aot_canonical,
        "{tag}: JIT != AOT canonical"
    );
    assert_eq!(jit_out.live_objects, 0, "{tag}: Perceus RC leak");
    let bin_path = ws.root.join("zedc_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(
        elf.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= 1 MB"
    );
    assert_eq!(elf.debug_bytes, 0, "{tag}: debug bytes != 0");
    assert_eq!(audit.debug_bytes, 0, "{tag}: audit debug bytes != 0");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "{tag}: unexpected RPATH"
    );
    let crates = ["zed_syntax", "zed_check", "cranelift"];
    let bad: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| crates.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad.is_empty(), "{tag}: compiler symbols leaked: {bad:?}");
    Ok(())
}

/// Checks per-file hygiene: `//!`, `Mirrors: crates/zedc/src/`, `<= 500` LOC, `<= 80` LOC/fn,
/// `<= 110` cols, zero in-block `local`, zero banned substrings, and `///` docs on top decls.
pub fn check_file_hygiene(rel: &str, src: &str) {
    let banned_sub = [
        concat!("TO", "DO"),
        concat!("FIX", "ME"),
        concat!("/ho", "me/"),
        concat!("else _", " ->"),
    ];
    for sub in banned_sub {
        assert!(!src.contains(sub), "{rel}: banned substring `{sub}`");
    }
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    assert!(src.starts_with("//!"), "{rel}: missing `//!` module header");
    let has_mirrors = src
        .lines()
        .take_while(|l| l.starts_with("//!"))
        .any(|l| l.contains("Mirrors: crates/zedc/src/"));
    assert!(
        has_mirrors,
        "{rel}: missing `Mirrors: crates/zedc/src/...` header"
    );
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        assert!(!line.contains('\t'), "{at}: tab character");
        assert!(
            !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
            "{at}: in-block `local`"
        );
        let decl = !line.starts_with([' ', '/', ')', '}', ']']) && !line.is_empty();
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !line.starts_with("import ") && !cont {
            assert!(
                prev.starts_with("///") || prev.starts_with("#["),
                "{at}: missing `///` doc"
            );
        }
        prev = line;
    }
    check_max_fn_loc(rel, src);
}

fn check_max_fn_loc(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    let is_decl = |i: usize| {
        let l = lines[i];
        if l.is_empty() || l.starts_with([' ', '/', ')', '}', ']']) || l.starts_with("import ") {
            return false;
        }
        let prev = i.checked_sub(1).map_or("", |p| lines[p]);
        !(prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{'))
    };
    let is_fn = |l: &str| {
        let body = l.strip_prefix("local ").unwrap_or(l);
        let kw = matches!(body.split(' ').next(), Some("import" | "struct" | "type"));
        !kw && l.contains('(') && !body.split('=').next().is_some_and(|lhs| !lhs.contains('('))
    };
    let decls: Vec<usize> = (0..lines.len()).filter(|&i| is_decl(i)).collect();
    for (pos, &start) in decls.iter().enumerate() {
        if !is_fn(lines[start]) {
            continue;
        }
        let mut end = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && (lines[end - 1].trim().is_empty() || lines[end - 1].starts_with("///"))
        {
            end -= 1;
        }
        assert!(
            end - start <= 80,
            "{rel}:{}: function over 80 LOC",
            start + 1
        );
    }
}
