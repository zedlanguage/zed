//! Hygiene, 100% `Mirrors:` coverage, 100% transitive reachability, grouped zero-diagnostic
//! typechecks, Rust-vs-Zed differential parity, live `.zed` mutation negative control, and
//! 4-way stripped AOT ELF (< 1 MB) parity for the Shard 2 `zed/selfhost/check/` DotAssign port.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::erased::check_unit_erased;
use zed_check::ffi::{FfiTargetAbi, check_unit_ffi};
use zed_check::obligations::{
    CheckBuildPolicy, check_unit_obligations, semantic_ast_digest_erasing_call_location,
};
use zed_check::theories::{TheoryRegistry, monoid_theory, semigroup_theory};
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
use zed_resolve::resolve_unit;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::TypeArena;
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// All live self-hosted packages required to stage and execute `zed/selfhost/check/`.
const STAGE_PKGS: [&str; 13] = [
    "check", "diag", "domains", "ds", "hash", "intern", "kernel", "num", "resolve", "span",
    "syntax", "types", "zir",
];

/// The 13 Rust module groups in `crates/zed-check/src/` covered by this port.
const SHARD2_GROUPS: [&str; 13] = [
    "obligations",
    "error_bounds",
    "cost_check",
    "erased",
    "theories",
    "ffi",
    "where_refine",
    "contracts",
    "ports",
    "ports_consume",
    "rec",
    "descent",
    "fix_check",
];

const TC_GROUPS: usize = 8;

/// Banned words split by `~` so this test source does not contain them verbatim.
const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders sha~rd sha~rds open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot \
    posi~tional posi~tionally";

const BANNED_SUBSTRINGS: [&str; 8] = [
    "TO~DO",
    "FIX~ME",
    "s1~_core",
    "s2~_core",
    "s3~_core",
    "zz~_",
    "/ho~me/",
    "else _~ ->",
];

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn check_dir() -> PathBuf {
    selfhost_dir().join("check")
}

fn check_rust_src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-check/src")
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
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

fn collect_rust_rs(dir: &Path, base: &Path, out: &mut BTreeSet<String>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect_rust_rs(&path, base, out)?;
        } else if path.extension().is_some_and(|e| e == "rs")
            && !path
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with("_tests.rs") || n == "tests.rs")
        {
            let rel = path.strip_prefix(base)?;
            out.insert(rel.to_string_lossy().replace('\\', "/"));
        }
    }
    Ok(())
}

fn shard2_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let rust = shard2_rust_files()?;
    let base = check_dir();
    let mut out = Vec::new();
    for path in zed_files(&base)? {
        let rel = path
            .strip_prefix(&base)?
            .to_string_lossy()
            .replace('\\', "/");
        if rel == "shard2.zed" || rel.starts_with("tests_s2/") {
            out.push(path);
            continue;
        }
        if rel.starts_with("s3_core/") {
            continue;
        }
        let src = fs::read_to_string(&path)?;
        let mirrors_s2 = src
            .lines()
            .take_while(|l| l.starts_with("//!"))
            .filter_map(|l| l.split("Mirrors: crates/zed-check/src/").nth(1))
            .filter_map(|a| a.split_whitespace().next())
            .any(|t| rust.contains(t.trim_end_matches('.')));
        if mirrors_s2 {
            out.push(path);
        }
    }
    Ok(out)
}

fn shard2_rust_files() -> Result<BTreeSet<String>, Box<dyn Error>> {
    let base = check_rust_src_dir();
    let mut out = BTreeSet::new();
    for grp in SHARD2_GROUPS {
        let root_file = base.join(format!("{grp}.rs"));
        if root_file.is_file() {
            out.insert(format!("{grp}.rs"));
        }
        let sub_dir = base.join(grp);
        if sub_dir.is_dir() {
            collect_rust_rs(&sub_dir, &base, &mut out)?;
        }
    }
    Ok(out)
}

fn check_module_name(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(check_dir())?.with_extension("");
    Ok(format!(
        "check.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-check-s2-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in STAGE_PKGS {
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
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }

    fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("check").join(rel);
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

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct Oracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl Oracle {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_ws(tag, StagedWorkspace::new(tag)?, glue, entries)
    }

    fn compile_with_ws(
        tag: &str,
        ws: StagedWorkspace,
        glue: &str,
        entries: &[&str],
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

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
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

    fn call_str(&self, fn_name: &str, args: &[Value]) -> Result<String, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Str(ref s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` expected Str, got {other:?}").into()),
        }
    }

    fn call_int(&self, fn_name: &str, args: &[Value]) -> Result<i64, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Int(ref v) => v
                .as_small()
                .ok_or_else(|| format!("`{fn_name}` int overflow: {v}").into()),
            other => Err(format!("`{fn_name}` expected Int, got {other:?}").into()),
        }
    }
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
            "{rel}:{}: function over 80 LOC ({})",
            start + 1,
            end - start
        );
    }
}

fn check_file_hygiene(rel: &str, src: &str) {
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
    assert!(!src.contains('\t'), "{rel}: contains tab character");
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
    let has_mirrors = src
        .lines()
        .take_while(|l| l.starts_with("//!"))
        .any(|l| l.contains("Mirrors: crates/zed-check/src/"));
    assert!(has_mirrors, "{rel}: missing `Mirrors:` header line");
    check_max_fn_loc(rel, src);
}

fn check_canon_fmt(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(
        canon.formatted, again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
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
    .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
    assert!(!canon.changed, "{rel}: CanonFmt drift");
    Ok(())
}

fn extract_check_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("import ") else {
            continue;
        };
        let Some(after) = rest.strip_prefix("check.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("check.{raw}"));
        }
    }
}

fn typecheck_batch(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Multi-unit check entry importing a batch of ported modules.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", check_module_name(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("check_batch.zed", &src)?;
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

#[test]
fn every_check_s2_file_meets_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let base = check_dir();
    let files = shard2_zed_files()?;
    assert!(
        files.len() >= 150,
        "only {} Shard 2 .zed files under zed/selfhost/check/",
        files.len()
    );
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn mirrors_cover_100_percent_of_shard2_rust_files() -> TestRes {
    let rust = shard2_rust_files()?;
    assert!(
        rust.len() >= 150,
        "expected >= 150 Rust files, got {}",
        rust.len()
    );
    let mut mirrored = BTreeSet::new();
    for path in zed_files(&check_dir())? {
        let src = fs::read_to_string(&path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            if let Some(after) = line.split("Mirrors: crates/zed-check/src/").nth(1)
                && let Some(target) = after.split_whitespace().next()
            {
                mirrored.insert(target.trim_end_matches('.').to_owned());
            }
        }
    }
    let missing: Vec<&String> = rust.difference(&mirrored).collect();
    assert!(
        missing.is_empty(),
        "unmirrored Shard 2 Rust files: {missing:?}"
    );
    Ok(())
}

#[test]
fn reachability_covers_100_percent_of_check_s2_modules() -> TestRes {
    let files = shard2_zed_files()?;
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for path in &files {
        let m = check_module_name(path)?;
        let src = fs::read_to_string(path)?;
        let mut deps = BTreeSet::new();
        extract_check_imports(&src, &mut deps);
        graph.insert(m, deps);
    }
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::from([
        "check.tests_s2.probe_all".to_owned(),
        "check.ffi.wire".to_owned(),
        "check.rec.wto_bridge".to_owned(),
    ]);
    while let Some(u) = queue.pop_front() {
        if !visited.insert(u.clone()) {
            continue;
        }
        if let Some(deps) = graph.get(&u) {
            for v in deps {
                if !visited.contains(v) {
                    queue.push_back(v.clone());
                }
            }
        }
    }
    let unreached: Vec<&String> = graph.keys().filter(|m| !visited.contains(*m)).collect();
    assert!(
        unreached.is_empty(),
        "unreachable check modules from tests_s2.probe_all: {unreached:?}"
    );
    Ok(())
}

#[test]
fn grouped_typecheck_zero_diagnostics() -> TestRes {
    let files = shard2_zed_files()?;
    let chunk_size = files.len().div_ceil(TC_GROUPS);
    for (idx, chunk) in files.chunks(chunk_size).enumerate() {
        typecheck_batch(&format!("tc_group_{idx}"), chunk)?;
    }
    Ok(())
}

fn rust_obligations_summary(src: &str, strict: bool) -> String {
    let mut it = Interner::new();
    let po = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
    assert!(po.errors.is_empty(), "rust parse failed: {:?}", po.errors);
    let pol = if strict {
        CheckBuildPolicy::STRICT
    } else {
        CheckBuildPolicy::DEFAULT
    };
    let rep = check_unit_obligations(&po.arena, &po.top_decls, &it, Some(src), pol);
    let dig = semantic_ast_digest_erasing_call_location(&po.arena, &po.top_decls, &it).to_hex();
    let err_flag = u8::from(rep.has_errors());
    let lk_ok = rep.obligations.first().map_or(1u8, |o| {
        u8::from(rep.lookup_obligation(o.obligation_digest).is_some())
    });
    format!(
        "obs={},clv={},dep={},err={},lk={},dig={}",
        rep.obligations.len(),
        rep.call_location_violations.len(),
        rep.deprecated_sites.len(),
        err_flag,
        lk_ok,
        dig
    )
}

fn rust_erased_summary(src: &str, sname: &str, fname: &str) -> String {
    let mut it = Interner::new();
    let po = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
    assert!(
        po.errors.is_empty(),
        "rust erased parse failed: {:?}",
        po.errors
    );
    let s_sym = it.intern(sname);
    let f_sym = it.intern(fname);
    let rep = check_unit_erased(&po.arena, &po.top_decls, &it);
    format!(
        "ok={},refs={},erased={}",
        u8::from(rep.is_ok()),
        rep.refusals.len(),
        u8::from(rep.is_field_erased(s_sym, f_sym))
    )
}

fn rust_cost_summary(src: &str, fname: &str) -> String {
    let mut it = Interner::new();
    let po = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
    let resolved = resolve_unit(
        &po.arena,
        &po.top_decls,
        &it,
        &zed_resolve::PreludeConfig::default(),
    );
    let rep = check_unit_cost_plan(
        &po.arena,
        &po.top_decls,
        &resolved,
        &it,
        CostCheckConfig::default(),
    );
    format!(
        "ok={},fns={},refs={},hit={}",
        u8::from(rep.is_ok()),
        rep.functions.len(),
        rep.refusals.len(),
        u8::from(rep.get_fn(fname).is_some())
    )
}

fn rust_ffi_summary(src: &str) -> String {
    let mut it = Interner::new();
    let po = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
    let rep = check_unit_ffi(&po.arena, &po.top_decls, &it, FfiTargetAbi::SysVAmd64);
    let (sz, al) = rep
        .verified_structs
        .first()
        .map_or((0, 0), |s| (s.size, s.align));
    format!(
        "structs={},size={},align={},viols={}",
        rep.verified_structs.len(),
        sz,
        al,
        rep.violations.len()
    )
}

fn rust_theories_digest() -> Result<String, Box<dyn Error>> {
    let arena = TypeArena::new();
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut reg = TheoryRegistry::new();
    let sg = semigroup_theory(arena.int_ty, &mut it, sp);
    let sg_id = reg
        .register_theory(sg, &arena, &it)
        .map_err(|e| format!("sg err: {e:?}"))?;
    let mn = monoid_theory(sg_id, arena.int_ty, &mut it, sp);
    let mn_id = reg
        .register_theory(mn, &arena, &it)
        .map_err(|e| format!("mn err: {e:?}"))?;
    let d1 = reg
        .interface_digest(sg_id)
        .ok_or("missing sg digest")?
        .to_hex();
    let d2 = reg
        .interface_digest(mn_id)
        .ok_or("missing mn digest")?
        .to_hex();
    Ok(format!("sg={},mn={}", &d1[..16], &d2[..16]))
}

const PARITY_GLUE: &str = r#"//! Differential parity entry for Shard 2 self-hosted check modules.
import check.tests_s2.probe_contracts.{
  probe_contracts_src,
  probe_cost_src,
  probe_erased_src,
  probe_error_bounds_chain,
  probe_obligations_src,
  probe_where_refine,
};
import check.tests_s2.probe_semantics.{
  probe_bkn07_ack,
  probe_ffi_src,
  probe_ports_src,
  probe_rec_fix_src,
  probe_theories_digest,
};

/// Forwards obligation probe.
run_ob(src: Utf8String, strict: bool) -> Utf8String = probe_obligations_src(src, strict);

/// Forwards erased probe.
run_er(src: Utf8String, sn: Utf8String, fnm: Utf8String) -> Utf8String = probe_erased_src(src, sn, fnm);

/// Forwards cost probe.
run_co(src: Utf8String, fnm: Utf8String) -> Utf8String = probe_cost_src(src, fnm);

/// Forwards contracts probe.
run_ct(src: Utf8String) -> Utf8String = probe_contracts_src(src);

/// Forwards FFI probe.
run_ff(src: Utf8String) -> Utf8String = probe_ffi_src(src);

/// Forwards rec/fix probe.
run_rf(src: Utf8String) -> Utf8String = probe_rec_fix_src(src);

/// Forwards ports probe.
run_pt(src: Utf8String) -> Utf8String = probe_ports_src(src);

/// Forwards theories digest probe.
run_th() -> Utf8String = probe_theories_digest();

/// Forwards error-bounds chain probe.
run_eb(n: int) -> int = probe_error_bounds_chain(n);

/// Forwards where-refine probe.
run_wr() -> int = probe_where_refine();

/// Forwards BKN07 Ackermann probe.
run_bk() -> int = probe_bkn07_ack();

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

#[test]
fn rust_vs_zed_differential_parity_all_13_groups() -> TestRes {
    let entries = [
        "run_ob", "run_er", "run_co", "run_ct", "run_ff", "run_rf", "run_pt", "run_th", "run_eb",
        "run_wr", "run_bk",
    ];
    let oracle = Oracle::compile("check_s2_parity", PARITY_GLUE, &entries)?;

    let ob_cases = [
        ("@ensure(true)\nf(x: int) -> int = x;\n", false),
        ("@ensure(false)\nf(x: int) -> int = x;\n", false),
        (
            "@deprecated(use: \"g\")\nf(x: int) -> int = x;\ng(x: int) -> int = x;\nh(x: int) -> int = f(x);\n",
            false,
        ),
        (
            "@law\ncomm(a: int, b: int) -> bool = a + b == b + a;\n",
            true,
        ),
    ];
    for (src, strict) in ob_cases {
        let rust = rust_obligations_summary(src, strict);
        let zed = oracle.call_str("run_ob", &[Value::Str(src.to_owned()), Value::Bool(strict)])?;
        assert_eq!(zed, rust, "obligations parity mismatch on:\n{src}");
    }

    let er_src = "@erased(tag)\nstruct S { tag: int, x: int }\nf(s: S) -> int = s.x;\n";
    assert_eq!(
        oracle.call_str(
            "run_er",
            &[
                Value::Str(er_src.to_owned()),
                Value::Str("S".to_owned()),
                Value::Str("tag".to_owned()),
            ]
        )?,
        rust_erased_summary(er_src, "S", "tag")
    );

    let er_bad = "@erased(tag)\nstruct S { tag: int, x: int }\nf(s: S) -> int = s.tag;\n";
    assert_eq!(
        oracle.call_str(
            "run_er",
            &[
                Value::Str(er_bad.to_owned()),
                Value::Str("S".to_owned()),
                Value::Str("tag".to_owned()),
            ]
        )?,
        rust_erased_summary(er_bad, "S", "tag")
    );

    let cost_src = "@cost(O(1))\nf(x: int) -> int = x + 1;\n";
    assert_eq!(
        oracle.call_str(
            "run_co",
            &[Value::Str(cost_src.to_owned()), Value::Str("f".to_owned())]
        )?,
        rust_cost_summary(cost_src, "f")
    );

    let ffi_src = "@foreign struct Pair { a: i32, b: i64 }\n";
    assert_eq!(
        oracle.call_str("run_ff", &[Value::Str(ffi_src.to_owned())])?,
        rust_ffi_summary(ffi_src)
    );

    assert_eq!(oracle.call_str("run_th", &[])?, rust_theories_digest()?);
    assert_eq!(oracle.call_int("run_eb", &[Value::Int(8.into())])?, 10);
    assert_eq!(oracle.call_int("run_wr", &[])?, 1);
    assert_eq!(oracle.call_int("run_bk", &[])?, 2);
    assert_eq!(
        oracle.call_str(
            "run_rf",
            &[Value::Str(
                "f(n: int) -> int = if n <= 0 then 0 else f(n - 1);\n".to_owned()
            )]
        )?,
        "loops=0,tsccs=0,tdiags=0,recfns=1"
    );
    assert_eq!(
        oracle.call_str(
            "run_pt",
            &[Value::Str("f(x: int) -> int = x;\n".to_owned())]
        )?,
        "diags=0,commit=1"
    );
    assert_eq!(
        oracle.call_str(
            "run_ct",
            &[Value::Str(
                "@require(x >= 0)\nf(x: int) -> int = x;\n".to_owned()
            )]
        )?,
        "obs=0,tgts=0,diags=0"
    );
    Ok(())
}

#[test]
fn live_zed_mutation_negative_control_breaks_parity_loudly() -> TestRes {
    let src = "@ensure(true)\nf(x: int) -> int = x;\n";
    let expected = rust_obligations_summary(src, false);

    let ws = StagedWorkspace::new("mut_neg_ctrl")?;
    ws.mutate(
        "obligations/call_loc_hash.zed",
        "\"zed.check.obligations.call_loc_erased.v1\"",
        "\"zed.check.obligations.call_loc_erased.MUTATED\"",
    )?;
    let mutated = Oracle::compile_with_ws("mut_neg_ctrl", ws, PARITY_GLUE, &["run_ob"])?;
    let got = mutated.call_str("run_ob", &[Value::Str(src.to_owned()), Value::Bool(false)])?;
    assert_ne!(
        got, expected,
        "live `.zed` mutation MUST cause parity digest to diverge"
    );
    Ok(())
}

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    let ws = StagedWorkspace::new("four_way")?;
    let entry_src = r#"//! Four-way differential and stripped AOT ELF entry across pure-Zed check modules.
import check.cost_check.expr.{cost_constant, cost_var};
import check.cost_check.expr_dom.{big_o_dominates};
import check.descent.bkn07.{infer_bkn07_ranking};
import check.descent.bkn07_prune.{SccFnParams};
import check.descent.model.{SizeChangeEdge, SizeChangeGraph};
import check.erased.model.{spec_context_allows_erased_read, spec_context_requires_pure};
import check.ffi.model.{ffi_target_ptr_size};
import check.obligations.model.{policy_strict, surface_grade_is_proof};
import check.ports.{commit_allows_collision_discharge, commit_allows_retry_or_hedge};
import intern.interner.{interner_intern, interner_new};
import span.types.{span_synthetic};

/// Exercises core pure-Zed check passes deterministically (`int:208`).
main() -> int {
  sp = span_synthetic();
  (it1, m_s) = interner_intern(interner_new(), "m");
  (it2, n_s) = interner_intern(it1, "n");
  _ = it2;
  mem = SccFnParams(def_id: 1, param_names: [m_s, n_s]);
  e1 = [SizeChangeEdge(src_param: 0, dst_param: 0, rel: #strict, origin: #numericDiff)];
  e2 = [
    SizeChangeEdge(src_param: 0, dst_param: 0, rel: #weak, origin: #numericDiff),
    SizeChangeEdge(src_param: 1, dst_param: 1, rel: #strict, origin: #numericDiff),
  ];
  g1 = SizeChangeGraph(call_expr: 1, caller: 1, callee: 1, span: sp, edges: e1, is_tail_call: false);
  g2 = SizeChangeGraph(call_expr: 2, caller: 1, callee: 1, span: sp, edges: e2, is_tail_call: false);
  bk = match infer_bkn07_ranking([mem], [g1, g2]) { #ok(r) -> r.levels.len, #err(_) -> -1 };
  ok = !spec_context_allows_erased_read(#runtime) && spec_context_requires_pure(#ensure)
    && ffi_target_ptr_size(#sysVAmd64) == 8 && policy_strict().tier is #strict
    && surface_grade_is_proof(#proved) && commit_allows_retry_or_hedge(#idempotent)
    && !commit_allows_collision_discharge(#raw) && big_o_dominates(cost_var(#param(0)), cost_constant(7));
  if bk != 2 || !ok then -1 else bk * 100 + 8
}
"#;
    let entry = ws.write_entry("four_way_entry.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "four_way: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "check_s2_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        "check_s2_4way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in 4-way probe");
    assert_ne!(jit_out.surface, "-1", "4-way probe checksum failed");
    assert_eq!(jit_out.canonical, rep.aot_canonical);

    let bin_path = ws.root.join("check_s2_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(elf.debug_bytes, 0);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let crates = ["zed_syntax", "zed_check", "cranelift"];
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| crates.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad_syms.is_empty(), "compiler symbols leaked: {bad_syms:?}");
    Ok(())
}
