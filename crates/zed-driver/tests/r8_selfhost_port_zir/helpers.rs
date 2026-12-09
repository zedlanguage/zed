//! Shared staging, JIT, hygiene, typecheck, and 4-way stripped AOT ELF helpers for the
//! `zed/selfhost/zir/` port tests.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::{FileId, SourceMap};

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// The `zir` package and every live package it imports.
const PKGS: [&str; 6] = ["zir", "span", "hash", "ds", "intern", "num"];

/// Self-cleaning temporary Zed package holding copies of `zed/selfhost/{zir,span,hash,ds,intern,num}/`.
pub struct StagedWorkspace {
    pub root: PathBuf,
}

impl StagedWorkspace {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-zir-{tag}-{}-{seq}", std::process::id());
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

    /// Replaces the single occurrence of `from` with `to` in the staged copy of `zir/<rel>`.
    pub fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("zir").join(rel);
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

pub fn zir_dir() -> PathBuf {
    selfhost_dir().join("zir")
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

/// Returns the dotted module path (`zir.a.b`) of a file under `zed/selfhost/zir/`.
pub fn zir_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(zir_dir())?.with_extension("");
    Ok(format!(
        "zir.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

pub fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn run_in(ws: &StagedWorkspace, tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let entry = ws.write_entry("driver.zed", entry_src)?;
    let out = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak in `{tag}`");
    Ok(out.surface)
}

/// Runs `entry_src` under the JIT against the live sources and returns the surface value.
pub fn run_staged_jit(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    run_in(&StagedWorkspace::new(tag)?, tag, entry_src)
}

/// Runs `entry_src` against a staged copy where `zir/<rel>` has `from` replaced by `to`.
pub fn run_mutated_jit(
    tag: &str,
    entry_src: &str,
    rel: &str,
    from: &str,
    to: &str,
) -> Result<String, Box<dyn Error>> {
    let ws = StagedWorkspace::new(tag)?;
    ws.mutate(rel, from, to)?;
    run_in(&ws, tag, entry_src)
}

/// Typechecks one workspace whose entry imports every module in `files`, with zero diagnostics.
pub fn typecheck_modules(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Multi-unit check entry importing a batch of ported modules.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", zir_module(path)?));
    }
    src.push_str("\nmain() -> int {\n  1\n}\n");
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

/// Asserts Rust == kernel == pre-PE JIT == post-PE JIT == AOT, `live_objects() == 0`, and audits
/// the stripped standalone ELF (< 1 MB, no debug bytes, no RPATH, no compiler symbols).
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
    let oracle = OracleConfig::default();
    let rep = verify_differential_with_mode(tag, &linked, &oracle, SyntaxMode::DotAssign)?;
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
    let aot = rep.aot_size_bytes;
    assert!(
        aot < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {aot} B >= 1 MB"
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
    let bin_path = ws.root.join("zir_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    let total = elf.total_bytes;
    eprintln!(
        "[r8_selfhost_port_zir_elf] {tag}: aot={aot} B stripped={total} B debug={} B",
        audit.debug_bytes
    );
    assert!(
        total < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF {total} B >= 1 MB"
    );
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped AOT ELF has debug bytes"
    );
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "{tag}: unexpected RPATH/RUNPATH"
    );
    let crates = ["zed_syntax", "zed_check", "cranelift"];
    let compiler = |n: &&str| crates.iter().any(|c| n.contains(c));
    let names = elf.defined.iter().map(|s| s.name.as_str());
    let bad_syms: Vec<&str> = names.filter(compiler).collect();
    assert!(bad_syms.is_empty(), "{tag}: compiler symbols: {bad_syms:?}");
    Ok(())
}

/// Asserts no function in `src` spans more than 80 lines.
pub fn check_max_fn_loc(rel: &str, src: &str) {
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
        // The span ends before the next top-level declaration's blank lines and `///` doc block.
        let mut end = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && pad(lines[end - 1]) {
            end -= 1;
        }
        let at = start + 1;
        assert!(end - start <= 80, "{rel}:{at}: function over 80 LOC");
    }
}

/// Words banned from the ported sources: prose terms, port-process terms, vendor and model
/// names, then the removed `posi~tional` keyword. A `~` splits each word so that this test file
/// does not contain it.
const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders sha~rd sha~rds open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot \
    posi~tional posi~tionally";

/// Substrings banned anywhere in the ported sources (case-sensitive), split by `~` as above.
const BANNED_SUBSTRINGS: [&str; 7] = [
    "TO~DO",
    "FIX~ME",
    "s1~_",
    "s2~_core",
    "s3~_core",
    "/ho~me/",
    "else _~ ->",
];

/// Checks the per-file rules: header, `Mirrors:` line, size, columns, banned words, docs.
pub fn check_file_hygiene(rel: &str, src: &str) {
    let lower = src.to_ascii_lowercase();
    let banned = BANNED_WORDS.replace('~', "");
    let words: Vec<&str> = banned.split_whitespace().collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        assert!(!words.contains(&tok), "{rel}: banned word `{tok}`");
    }
    for sub in BANNED_SUBSTRINGS.map(|s| s.replace('~', "")) {
        assert!(!src.contains(&sub), "{rel}: banned substring `{sub}`");
    }
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        let nested_local = line.starts_with(' ') && line.trim_start().starts_with("local ");
        assert!(!nested_local, "{at}: in-block `local` declaration");
        let decl = !line.starts_with([' ', '/', ')', '}', ']']) && !line.is_empty();
        let import = line.starts_with("import ");
        let documented = prev.starts_with("///") || prev.starts_with("#[");
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !import && !cont {
            assert!(documented, "{at}: top-level declaration without `///` doc");
        }
        prev = line;
    }
    assert!(src.starts_with("//!"), "{rel}: missing `//!` module header");
    let mirrors = src.lines().take_while(|l| l.starts_with("//!"));
    let has_mirrors = mirrors
        .into_iter()
        .any(|l| l.contains("Mirrors: crates/zed-zir/src/"));
    assert!(
        has_mirrors,
        "{rel}: missing `Mirrors: crates/zed-zir/src/...` header line"
    );
    check_max_fn_loc(rel, src);
}
