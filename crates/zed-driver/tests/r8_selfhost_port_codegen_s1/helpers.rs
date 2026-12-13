//! Shared staging, JIT oracle, hygiene, CanonFmt, and typecheck helpers for
//! `crates/zed-driver/tests/r8_selfhost_port_codegen_s1.rs`.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PKGS: [&str; 10] = [
    "codegen", "domains", "types", "zir", "rt", "span", "hash", "ds", "intern", "num",
];

pub struct StagedWorkspace {
    pub root: PathBuf,
}

impl StagedWorkspace {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-cg-s1-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in PKGS {
            for src in zed_files(&selfhost.join(pkg))? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    pub fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.root.join(name);
        fs::write(&p, src)?;
        Ok(p)
    }

    pub fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let p = self.root.join("codegen").join(rel);
        let src = fs::read_to_string(&p)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation site");
        fs::write(&p, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

pub fn codegen_dir() -> PathBuf {
    selfhost_dir().join("codegen")
}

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

pub fn codegen_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(codegen_dir())?.with_extension("");
    Ok(format!(
        "codegen.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

pub fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

pub fn hex_bytes(bs: &[u8]) -> String {
    bs.iter().map(|b| format!("{b:02x}")).collect()
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

pub struct Oracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl Oracle {
    pub fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("oracle_s1.zed", glue)?;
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
        let config = JitConfig {
            opt_level: if cfg!(debug_assertions) {
                OptLevel::Fast
            } else {
                OptLevel::Speed
            },
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&module, &rc_plan, config)?;
        Ok(Self {
            interner,
            jit,
            _ws: ws,
        })
    }

    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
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

pub fn check_canon_fmt(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(canon.formatted, again.formatted, "{rel}: not idempotent");
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &int1,
        &p1.top_decls,
        &p2.arena,
        &int2,
        &p2.top_decls,
        mode,
    )
    .map_err(|m| format!("{rel}: AST drift: {m:?}"))?;
    assert!(!canon.changed, "{rel}: CanonFmt drift");
    Ok(())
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
        !matches!(first, Some("import" | "struct" | "type"))
            && l.contains('(')
            && !body.split('=').next().is_some_and(|lhs| !lhs.contains('('))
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
        assert!(end - start <= 80, "{rel}:{}: fn > 80 LOC", start + 1);
    }
}

const BANNED_SUBS: [&str; 6] = ["TO~DO", "FIX~ME", "/ho~me/", "/Use~rs/", "else _~ ->", "\t"];

pub fn check_file_hygiene(rel: &str, src: &str) {
    assert!(src.starts_with("//!"), "{rel}: missing //! header");
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    for sub in BANNED_SUBS.map(|s| s.replace('~', "")) {
        assert!(!src.contains(&sub), "{rel}: banned substring `{sub}`");
    }
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        assert!(
            !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
            "{at}: in-block local"
        );
        let decl = !line.starts_with([' ', '/', ')', '}', ']']) && !line.is_empty();
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !line.starts_with("import ") && !cont {
            assert!(prev.starts_with("///"), "{at}: missing /// doc");
        }
        prev = line;
    }
    check_max_fn_loc(rel, src);
}

pub fn typecheck_batch(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Typecheck batch for codegen Shard 1.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", codegen_module(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("tc.zed", &src)?;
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
