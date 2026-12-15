//! Hygiene, `CanonFmt(DotAssign)` stability, 100% 64-file `Mirrors:` coverage, 100% transitive
//! reachability, zero-diagnostic grouped typechecks, live Rust-vs-Zed differential parity, live `.zed`
//! mutation negative control, and 4-way `< 1 MB` stripped AOT ELF audit for the pure-Zed Shard 1 port
//! of `crates/zed-driver/src/` in `zed/selfhost/driver/`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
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
    BuildConfig, CompileConfig, ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DiagFormat,
    DirtyConeEngine, DirtyConeGraph, DocSiteConfig, EvalCap, JsonWriter, MAX_STANDALONE_AOT_BYTES,
    NodeMode, OracleConfig, PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_to_zir,
    compile_source_with_mode, extract_doc_module_source, hash_source_hex, inspect_elf64,
    interpret_zir, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    parse_commonmark, render_diagnostics, render_latex_to_mathml, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{FactDomain, FactHasher, OwnedWord, RtContext, RtHeap};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_zir::{VersionRank, apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// All 64 non-test Rust production files in `crates/zed-driver/src/` covered by Shard 1.
const SHARD1_RUST_FILES: &str = "\
    agent_ast_walk.rs agent_dev.rs agent_edit.rs agent_edit_ops.rs agent_edit_param.rs \
    agent_edit_sel.rs agent_edit_sib.rs agent_edit_verify.rs agent_edit_ws.rs agent_elf.rs \
    agent_explain.rs agent_handles.rs agent_json.rs agent_mem.rs agent_query.rs \
    agent_query_render.rs agent_query_ws.rs agent_size.rs agent_size_chains.rs agent_targets.rs \
    agent_view.rs codec_eval.rs ddg_emit.rs ddg_emit_rec.rs diag_bridge.rs dirty_cone.rs \
    dirty_cone/engine.rs dirty_cone/evict.rs dirty_cone/graph.rs dirty_cone/replay.rs \
    dirty_cone/stage.rs doc_site.rs doc_site/assets.rs doc_site/code_fmt.rs doc_site/discover.rs \
    doc_site/extract.rs doc_site/extract_sig.rs doc_site/latex.rs doc_site/latex_tables.rs \
    doc_site/links.rs doc_site/markdown.rs doc_site/md_inline.rs doc_site/parse_doc.rs \
    doc_site/render.rs doc_site/render_html.rs doc_site/verify.rs format_tree.rs \
    interleave_rt.rs interleave_rt/dirty_bridge.rs intrinsics_driver.rs lib.rs live_eval.rs \
    live_eval/cap.rs live_eval/interp.rs live_eval/interp_cast_str.rs live_eval/interp_ctrl.rs \
    live_eval/interp_prim.rs live_eval/interp_topo.rs live_eval/sig_hash.rs live_eval/table.rs \
    live_eval/table/promote.rs live_eval/types.rs live_eval/verify.rs live_eval/wx_page.rs";

/// Self-hosted packages staged alongside `driver`.
const STAGE_PKGS: [&str; 18] = [
    "check", "codegen", "driver", "opt", "verify", "zir", "syntax", "resolve", "types", "domains",
    "diag", "rt", "kernel", "num", "hash", "ds", "intern", "span",
];

const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net hai~ku g~pt copi~lot";

const BANNED_SUBSTRINGS: [&str; 4] = ["TO~DO", "FIX~ME", "/ho~me/", "else _~ ->"];

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-driver-s1-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = selfhost_dir();
        for pkg in STAGE_PKGS {
            let pkg_dir = sh.join(pkg);
            if !pkg_dir.exists() {
                continue;
            }
            for src in zed_files(&pkg_dir)? {
                let dst = root.join(src.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.root.join(name);
        fs::write(&p, src)?;
        Ok(p)
    }

    fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let p = self.root.join("driver").join(rel);
        let src = fs::read_to_string(&p)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation site");
        fs::write(&p, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn driver_dir() -> PathBuf {
    selfhost_dir().join("driver")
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

fn driver_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(driver_dir())?.with_extension("");
    Ok(format!(
        "driver.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

fn dot_pkg_config() -> PackageConfig {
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

fn alloc_int_array(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let items: Vec<OwnedWord> = bytes
        .iter()
        .map(|&b| OwnedWord::int(i64::from(b)))
        .collect();
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let arr = rt
        .heap
        .alloc_array_owned(&refs)
        .map_err(|e| format!("{e:?}"))?;
    for w in items {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    Ok(arr)
}

fn strip_pub_mangle(sym: &str) -> &str {
    sym.strip_prefix("__zed_u")
        .and_then(|r| {
            let d = r.bytes().take_while(u8::is_ascii_digit).count();
            (d > 0).then(|| r[d..].strip_prefix("_pub_")).flatten()
        })
        .unwrap_or(sym)
}

type CheckedEntry = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
    AtomTable,
);

fn load_and_check_entry(tag: &str, entry: &Path) -> Result<CheckedEntry, Box<dyn Error>> {
    let loaded = load_workspace_from_file(entry, &dot_pkg_config())?;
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
    Ok((parsed, resolved, typed, interner, atoms))
}

struct DriverOracle {
    entry_syms: BTreeMap<String, SymId>,
    jit: JitModule,
    _ws: StagedWs,
}

impl DriverOracle {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_ws(tag, StagedWs::new(tag)?, glue, entries)
    }

    fn compile_with_ws(
        tag: &str,
        ws: StagedWs,
        glue: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let entry = ws.write_entry("oracle_glue.zed", glue)?;
        let (parsed, resolved, typed, interner, atoms) = load_and_check_entry(tag, &entry)?;
        let mut entry_syms = BTreeMap::new();
        let mut roots = Vec::new();
        for (id, d) in resolved.defs.iter_enumerated() {
            if !d.is_top {
                continue;
            }
            let raw = interner.resolve_or_empty(d.name);
            let logical = strip_pub_mangle(raw);
            if let Some(&want) = entries.iter().find(|&&e| raw == e || logical == e) {
                entry_syms.insert(want.to_owned(), d.name);
                roots.push(id);
            }
        }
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
        let opt_level = if cfg!(debug_assertions) {
            OptLevel::Fast
        } else {
            OptLevel::Speed
        };
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                opt_level,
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

    fn call_owned(
        &self,
        fn_name: &str,
        mut rt: RtContext,
        owned: Vec<OwnedWord>,
    ) -> Result<Value, Box<dyn Error>> {
        let sym = *self
            .entry_syms
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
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

    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let mut rt = RtContext::default();
        let mut owned = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut rt, arg)?);
        }
        self.call_owned(fn_name, rt, owned)
    }

    fn call_str(&self, fn_name: &str, args: &[Value]) -> Result<String, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Str(ref s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` expected Str, got {other:?}").into()),
        }
    }

    fn call_str_with_int_array(
        &self,
        fn_name: &str,
        bytes: &[u8],
        extra: &[Value],
    ) -> Result<String, Box<dyn Error>> {
        let mut rt = RtContext::default();
        let mut owned = Vec::with_capacity(1 + extra.len());
        owned.push(alloc_int_array(&mut rt, bytes)?);
        for arg in extra {
            owned.push(kernel_to_word(&mut rt, arg)?);
        }
        match self.call_owned(fn_name, rt, owned)? {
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
        assert!(end - start <= 80, "{rel}:{}: fn > 80 LOC", start + 1);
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
    assert!(src.starts_with("//!"), "{rel}: missing `//!` module doc");
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(
            !line.contains('\t') && line.chars().count() <= 110,
            "{at}: tab or >110 cols"
        );
        assert!(
            !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
            "{at}: in-block `local`"
        );
        let decl = !line.starts_with([' ', '/', ')', '}', ']']) && !line.is_empty();
        let documented = prev.starts_with("///") || prev.starts_with("@");
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !line.starts_with("import ") && !cont {
            assert!(documented, "{at}: top-level decl without `///` doc");
        }
        prev = line;
    }
    check_max_fn_loc(rel, src);
}

fn extract_driver_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let Some(after) = line
            .trim()
            .trim_start_matches('"')
            .strip_prefix("import driver.")
        else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("driver.{raw}"));
        }
    }
}

/// Builds a minimal valid little-endian ELF64 image with `.text`, `.rodata`, `.shstrtab`, `.strtab`,
/// and `.symtab` (`main` = 32 B in `.text`, `zed_fn_0` = 16 B in `.text`, `zed_aot_run` undef).
fn build_synthetic_elf64() -> Vec<u8> {
    let mut symtab = Vec::new();
    for (o, i, s, sz) in [
        (0u32, 0u8, 0u16, 0u64),
        (1, 0x12, 1, 32),
        (6, 0x12, 1, 16),
        (15, 0x12, 0, 0),
    ] {
        symtab.extend_from_slice(&o.to_le_bytes());
        symtab.extend_from_slice(&[i, 0]);
        symtab.extend_from_slice(&s.to_le_bytes());
        symtab.extend_from_slice(&0u64.to_le_bytes());
        symtab.extend_from_slice(&sz.to_le_bytes());
    }
    let mut img = vec![0u8; 64];
    img[0..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    let secs: [&[u8]; 5] = [
        &[0x90; 48],
        &[0x01; 16],
        &symtab,
        b"\0main\0zed_fn_0\0zed_aot_run\0",
        b"\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0",
    ];
    let mut offs = [0u64; 5];
    for (slot, sec) in offs.iter_mut().zip(secs) {
        *slot = img.len() as u64;
        img.extend_from_slice(sec);
    }
    let shoff = img.len() as u64;
    let hdrs = [
        (0u32, 0u32, 0u64, 0u64, 0u64, 0u32, 0u64),
        (1, 1, 0x6, offs[0], 48, 0, 0),
        (7, 1, 0x2, offs[1], 16, 0, 0),
        (15, 2, 0, offs[2], symtab.len() as u64, 4, 24),
        (23, 3, 0, offs[3], secs[3].len() as u64, 0, 0),
        (31, 3, 0, offs[4], secs[4].len() as u64, 0, 0),
    ];
    for (nm, ty, fl, off, sz, lk, es) in hdrs {
        img.extend_from_slice(&nm.to_le_bytes());
        img.extend_from_slice(&ty.to_le_bytes());
        img.extend_from_slice(&fl.to_le_bytes());
        img.extend_from_slice(&0u64.to_le_bytes());
        img.extend_from_slice(&off.to_le_bytes());
        img.extend_from_slice(&sz.to_le_bytes());
        img.extend_from_slice(&lk.to_le_bytes());
        img.extend_from_slice(&0u32.to_le_bytes());
        img.extend_from_slice(&8u64.to_le_bytes());
        img.extend_from_slice(&es.to_le_bytes());
    }
    img[40..48].copy_from_slice(&shoff.to_le_bytes());
    img[58..64].copy_from_slice(&[64, 0, 6, 0, 5, 0]);
    img
}

#[test]
fn hygiene_canon_fmt_mirrors_and_reachability_all_64_shard1_files() -> TestRes {
    let base = driver_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 68,
        "expected >= 68 .zed files under zed/selfhost/driver/, got {}",
        files.len()
    );
    let expected: BTreeSet<String> = SHARD1_RUST_FILES
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    assert_eq!(expected.len(), 64, "expected exactly 64 Shard 1 files");
    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    let mut s1_mods = BTreeSet::new();
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        let m = driver_module(path)?;
        let mut is_s1_mirror = false;
        let header = src.lines().take_while(|l| l.starts_with("//!"));
        for line in header {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(mrel) = tok.strip_prefix("crates/zed-driver/src/") {
                    let clean = mrel.trim_end_matches('.').to_owned();
                    if expected.contains(&clean) {
                        is_s1_mirror = true;
                    }
                    mirrored.insert(clean);
                }
            }
        }
        let in_shard1 = is_s1_mirror
            || m == "driver.shard1"
            || m.starts_with("driver.s1_core.")
            || m.starts_with("driver.tests_s1.");
        if in_shard1 {
            check_file_hygiene(&rel, &src);
            check_canon_fmt(&rel, &src)?;
            s1_mods.insert(m.clone());
        }
        let mut imps = BTreeSet::new();
        extract_driver_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }
    assert!(
        expected.difference(&mirrored).next().is_none(),
        "unmirrored: {:?}",
        expected.difference(&mirrored).collect::<Vec<_>>()
    );
    assert!(
        s1_mods.len() >= 87,
        "expected >= 87 shard1 driver modules, got {}",
        s1_mods.len()
    );

    let roots = [
        "driver.shard1",
        "driver.tests_s1.probe_agent",
        "driver.tests_s1.probe_dirty_cone",
        "driver.tests_s1.probe_doc_site",
        "driver.tests_s1.probe_live_eval",
    ];
    let mut visited: BTreeSet<String> = roots
        .iter()
        .map(|&r| r.to_owned())
        .filter(|r| s1_mods.contains(r))
        .collect();
    let mut queue: VecDeque<String> = visited.iter().cloned().collect();
    while let Some(cur) = queue.pop_front() {
        for nxt in edges.get(&cur).into_iter().flatten() {
            if all_mods.contains(nxt) && visited.insert(nxt.clone()) {
                queue.push_back(nxt.clone());
            }
        }
    }
    assert!(
        s1_mods.difference(&visited).next().is_none(),
        "unreached: {:?}",
        s1_mods.difference(&visited).collect::<Vec<_>>()
    );
    Ok(())
}

#[test]
fn grouped_zero_diagnostic_typechecks_all_shard1_modules() -> TestRes {
    let files = zed_files(&driver_dir())?;
    let groups = 4usize;
    let per = files.len().div_ceil(groups);
    for g in 0..groups {
        let lo = (g * per).min(files.len());
        let hi = ((g + 1) * per).min(files.len());
        if lo >= hi {
            continue;
        }
        let ws = StagedWs::new(&format!("tc{g}"))?;
        let mut src = String::from("//! Typecheck batch for zed/selfhost/driver Shard 1.\n");
        for (i, p) in files[lo..hi].iter().enumerate() {
            src.push_str(&format!("import {} as m{i};\n", driver_module(p)?));
        }
        src.push_str("\n/// Entry.\nmain() -> int {\n  1\n}\n");
        let entry = ws.write_entry("tc_entry.zed", &src)?;
        let _ = load_and_check_entry(&format!("tc{g}"), &entry)?;
    }
    Ok(())
}

fn probe_glue(import_stmt: &str) -> String {
    format!("//! Shard 1 probe entry.\n{import_stmt}\n\n/// Entry.\nmain() -> int {{\n  1\n}}\n")
}

#[test]
fn differential_parity_agent_json_elf_dirty_cone_doc_site_and_live_eval() -> TestRes {
    let glue_agent = probe_glue(
        "import driver.tests_s1.probe_agent.{probe_agent_and_core_all, probe_agent_elf, probe_agent_json};",
    );
    let oracle_agent = DriverOracle::compile(
        "s1_diff_agent",
        &glue_agent,
        &[
            "probe_agent_json",
            "probe_agent_elf",
            "probe_agent_and_core_all",
        ],
    )?;

    // 1. `agent_json` parity against live `zed_driver::{hash_source_hex, JsonWriter}`.
    let (sample_src, sample_text) = ("f(x: int) -> int = x + 1;\n", "line1\n\"quoted\"\\t\t\x08");
    let mut jw = JsonWriter::with_capacity(128);
    jw.begin_obj();
    jw.field_str("hash", &hash_source_hex(sample_src));
    jw.field_str("label", "demo");
    jw.field_opt_str("opt", None);
    jw.field_bool("ok", true);
    jw.field_usize("count", 42);
    jw.begin_field_arr("items");
    jw.str_val(sample_text);
    jw.end_arr();
    jw.end_obj();
    let json_args = [
        Value::Str(sample_src.to_owned()),
        Value::Str("demo".to_owned()),
        Value::Str(sample_text.to_owned()),
        Value::Int(Int::from(42)),
    ];
    assert_eq!(
        oracle_agent.call_str("probe_agent_json", &json_args)?,
        jw.finish()
    );

    // 2. `agent_elf` parity against live `zed_driver::inspect_elf64`.
    let elf_bytes = build_synthetic_elf64();
    let re = inspect_elf64(&elf_bytes)?;
    let rdefs: Vec<_> = re
        .defined
        .iter()
        .map(|s| format!("{}:{}@{}", s.name, s.size, s.section))
        .collect();
    let exp_elf = format!(
        "ok|{}|{}|{}|{}|{}|{}",
        re.total_bytes,
        re.text_bytes,
        re.rodata_bytes,
        re.data_bytes,
        re.debug_bytes,
        rdefs.join(",")
    );
    assert_eq!(
        oracle_agent.call_str_with_int_array("probe_agent_elf", &elf_bytes, &[])?,
        exp_elf
    );
    assert_eq!(
        oracle_agent.call_str_with_int_array("probe_agent_elf", &[0, 1, 2, 3], &[])?,
        "err"
    );
    assert_eq!(oracle_agent.call_int("probe_agent_and_core_all", &[])?, 1);
    drop(oracle_agent);

    // 3. `dirty_cone` graph digest + multi-wave early-cutoff + eviction parity against Rust.
    let glue_dc = probe_glue(
        "import driver.tests_s1.probe_dirty_cone.{probe_dirty_cone_parity, probe_interleave_rt};",
    );
    let oracle_dc = DriverOracle::compile(
        "s1_diff_dc",
        &glue_dc,
        &["probe_dirty_cone_parity", "probe_interleave_rt"],
    )?;
    let mk_node = |id: u32, mode: NodeMode| {
        let mut h = FactHasher::new(FactDomain::FactAddr);
        h.write_u64(u64::from(id) + 1);
        ConeNodeSpec {
            id: ConeNodeId(id),
            fact_addr: h.finish(),
            rank: VersionRank::new(0, u64::from(id)),
            mode,
            zir_value: None,
        }
    };
    let dc_nodes = [
        NodeMode::Monotone,
        NodeMode::Monotone,
        NodeMode::Monotone,
        NodeMode::CalmBarrier,
    ]
    .into_iter()
    .enumerate()
    .map(|(i, m)| mk_node(i as u32, m))
    .collect();
    let dc_edges = [(0, 1), (0, 2), (1, 3), (2, 3)]
        .into_iter()
        .map(|(s, d)| ConeEdgeSpec {
            src: ConeNodeId(s),
            dst: ConeNodeId(d),
        })
        .collect();
    let dc_g = DirtyConeGraph::new(dc_nodes, dc_edges)?;
    let rust_gd_hex: String = dc_g
        .graph_digest()
        .as_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let (mut heap, mut eng) = (RtHeap::new(), DirtyConeEngine::new(dc_g));
    let eval_rust = |id: ConeNodeId, p: &[OwnedWord], _: &mut RtHeap| {
        let s: i64 = p.iter().filter_map(OwnedWord::as_int).sum();
        Ok(OwnedWord::int(match id.0 {
            1 => s.clamp(0, 10),
            2 => s + 1,
            _ => s,
        }))
    };
    let r1 = eng.commit_wave(
        &mut heap,
        1,
        vec![(ConeNodeId(0), OwnedWord::int(15))],
        eval_rust,
    )?;
    let r2 = eng.commit_wave(
        &mut heap,
        2,
        vec![(ConeNodeId(0), OwnedWord::int(20))],
        eval_rust,
    )?;
    let ev_cnt = eng.evict_older_than(&mut heap, 2)?;
    let sink_v = eng
        .get_value(&heap, ConeNodeId(3))?
        .and_then(|(w, _)| w.as_int())
        .unwrap_or(-999);
    let rel = eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    let expected_dc = format!(
        "{rust_gd_hex}|{}|{}|{}|{ev_cnt}|{sink_v}|{rel}|rep_ok",
        r1.evaluated_nodes.len(),
        r2.evaluated_nodes.len(),
        r2.cutoff_nodes.len()
    );
    let dc_args = [Value::Int(Int::from(15)), Value::Int(Int::from(20))];
    assert_eq!(
        oracle_dc.call_str("probe_dirty_cone_parity", &dc_args)?,
        expected_dc
    );
    assert_eq!(oracle_dc.call_int("probe_interleave_rt", &[])?, 1);
    drop(oracle_dc);

    // 4. `doc_site` LaTeX-to-MathML + CommonMark parity against live `zed_driver::*`.
    let glue_doc = probe_glue(
        "import driver.tests_s1.probe_doc_site.{probe_doc_site_all, probe_latex_mathml, probe_markdown_html};",
    );
    let oracle_doc = DriverOracle::compile(
        "s1_diff_doc",
        &glue_doc,
        &[
            "probe_latex_mathml",
            "probe_markdown_html",
            "probe_doc_site_all",
        ],
    )?;
    for (expr, disp) in [
        (r"\frac{\alpha + \beta}{\sqrt{x^2 + y^2}}", false),
        (r"\sum_{i=1}^{n} \binom{n}{i} \cdot \mathbb{R}", true),
        (r"\begin{pmatrix} a & b \\ c & d \end{pmatrix}", true),
    ] {
        let got = oracle_doc.call_str(
            "probe_latex_mathml",
            &[Value::Str(expr.to_owned()), Value::Bool(disp)],
        )?;
        assert_eq!(
            got,
            render_latex_to_mathml(expr, disp),
            "LaTeX mismatch on `{expr}`"
        );
    }
    let md_sample =
        "# Title\n\nHello **world** with $\\alpha^2$.\n\n| A | B |\n| :--- | ---: |\n| 1 | 2 |\n";
    assert_eq!(parse_commonmark(md_sample).len(), 3);
    let rendered_md =
        oracle_doc.call_str("probe_markdown_html", &[Value::Str(md_sample.to_owned())])?;
    for needle in [
        "<h1>Title</h1>",
        "<strong>world</strong>",
        "style=\"text-align:right\"",
        &render_latex_to_mathml(r"\alpha^2", false),
    ] {
        assert!(rendered_md.contains(needle));
    }
    let doc_src = "/// Adds [a] and [b].\nadd(a: int, b: int) -> int = a + b;\n";
    let dcfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..DocSiteConfig::default()
    };
    assert_eq!(
        extract_doc_module_source("p", "m", "m.zed", doc_src, dcfg)?
            .items
            .len(),
        1
    );
    assert_eq!(oracle_doc.call_int("probe_doc_site_all", &[])?, 1);
    drop(oracle_doc);

    // 5. `live_eval` ZIR binary envelope + M3 interpreter parity against live `zed_driver::*`.
    let glue_live = probe_glue(
        "import driver.tests_s1.probe_live_eval.{probe_live_eval_all, probe_live_eval_binary};",
    );
    let oracle_live = DriverOracle::compile(
        "s1_diff_live",
        &glue_live,
        &["probe_live_eval_binary", "probe_live_eval_all"],
    )?;
    let cap = EvalCap::pure(1, "rust-diff");
    let art = compile_source_to_zir(&cap, "main(x: int) -> int = x * 3 + 5;\n")?;
    let rust_int = match interpret_zir(&cap, &art, &[Value::Int(Int::from(10))])? {
        Value::Int(ref n) => n.as_small().ok_or("int overflow")?,
        other => return Err(format!("unexpected live_eval value: {other:?}").into()),
    };
    let mut bin = art.to_binary_bytes()?;
    let ten = [Value::Int(Int::from(10))];
    assert_eq!(
        oracle_live.call_str_with_int_array("probe_live_eval_binary", &bin, &ten)?,
        format!("int:{rust_int}")
    );
    let last = bin.len().saturating_sub(1);
    bin[last] ^= 0xFF;
    assert_eq!(
        oracle_live.call_str_with_int_array("probe_live_eval_binary", &bin, &ten)?,
        "ver_err:#invalidZir"
    );
    assert_eq!(oracle_live.call_int("probe_live_eval_all", &[])?, 1);
    Ok(())
}

#[test]
fn mutation_negative_control_and_4way_stripped_aot_elf_audit() -> TestRes {
    // 1. Live `.zed` mutation negative control on `zed/selfhost/driver/doc_site/latex_tables.zed`.
    let glue = probe_glue("import driver.tests_s1.probe_doc_site.{probe_latex_mathml};");
    let expected_mathml = render_latex_to_mathml(r"\alpha", false);
    let alpha_args = [Value::Str(r"\alpha".to_owned()), Value::Bool(false)];
    let clean = DriverOracle::compile("s1_mut_clean", &glue, &["probe_latex_mathml"])?;
    assert_eq!(
        clean.call_str("probe_latex_mathml", &alpha_args)?,
        expected_mathml
    );
    let ws_mut = StagedWs::new("s1_mut_bad")?;
    ws_mut.mutate(
        "doc_site/latex_tables.zed",
        "\"alpha\" -> \"α\",",
        "\"alpha\" -> \"β\",",
    )?;
    let mutated =
        DriverOracle::compile_with_ws("s1_mut_bad", ws_mut, &glue, &["probe_latex_mathml"])?;
    assert_ne!(
        mutated.call_str("probe_latex_mathml", &alpha_args)?,
        expected_mathml,
        "mutation in latex_tables.zed must alter MathML output"
    );

    // 2. 4-Way Differential Parity + Stripped Standalone AOT ELF (< 1 MB, 0 debug, 0 RPATH, 0 compiler syms).
    let entry_4way = r#"//! 4-way differential entry exercising agent_json, doc_site LaTeX, and dirty_cone.
import driver.agent_json.{hash_source_hex};
import driver.doc_site.latex.{render_latex_to_mathml};
import driver.dirty_cone.{check_edge_version_rank};
import zir.ddg_rank.{version_rank_new};

/// Computes deterministic digest + MathML + rank check across all 4 backends.
main() -> Utf8String {
  h = hash_source_hex("main() -> int = 42;\n");
  m = render_latex_to_mathml("\\frac{\\alpha}{2}", false);
  r = if check_edge_version_rank(version_rank_new(0, 1), version_rank_new(0, 2)) then "1" else "0";
  h ++ "|" ++ m ++ "|" ++ r
}
"#;
    let expected_raw = format!(
        "{}|{}|1",
        hash_source_hex("main() -> int = 42;\n"),
        render_latex_to_mathml(r"\frac{\alpha}{2}", false)
    );
    let expected_str = format!("\"{}\"", expected_raw.replace('"', "\\\""));
    let ws = StagedWs::new("s1_4way")?;
    let entry = ws.write_entry("four_way.zed", entry_4way)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(!loaded.has_errors());
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "r8_selfhost_port_driver_s1_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        rep.kernel_canonical == rep.jit_pre_pe_canonical
            && rep.jit_pre_pe_canonical == rep.jit_post_pe_canonical
            && rep.jit_post_pe_canonical == rep.aot_canonical
    );
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "r8_selfhost_port_driver_s1_4way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected_str);
    assert_eq!(jit_out.canonical, rep.aot_canonical);
    assert_eq!(jit_out.live_objects, 0);

    let built = build_aot(&unit, &BuildConfig::new(ws.root.join("driver_s1_aot_bin")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    eprintln!(
        "[r8_selfhost_port_driver_s1] 4way stripped AOT ELF size = {} bytes ({:.1} KB)",
        elf.total_bytes,
        elf.total_bytes as f64 / 1024.0
    );
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| {
            ["zed_syntax", "zed_check", "cranelift"]
                .iter()
                .any(|c| n.contains(c))
        })
        .collect();
    assert!(bad_syms.is_empty(), "compiler symbols leaked: {bad_syms:?}");
    Ok(())
}
