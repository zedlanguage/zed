//! Hygiene, `CanonFmt(DotAssign)` stability, 75-file `Mirrors:` coverage, 100% transitive
//! reachability, grouped zero-diagnostic typechecks, live Rust-vs-Zed differential parity,
//! live `.zed` mutation negative control, and 4-way `< 1 MB` stripped AOT ELF audit for the
//! pure-Zed `zed/selfhost/check/` batch-5B port.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::introspect::{
    DoubleColonCategory, EntailmentVerdict, IntrospectMeta, IntrospectShape,
    IntrospectiveGenericDef, IntrospectiveInstantiation, check_introspective_generic,
    classify_double_colon_read, extract_constraints_cell, read_type_shape, read_type_values,
};
use zed_check::lit::{lower_builtin_type_name, parse_int_lexeme, parse_rat_lit};
use zed_check::ops::{BinOpInput, synth_binary, synth_unary};
use zed_check::ports::PortCommitStrength;
use zed_check::store_schema::{
    MigrationPlan, StoreAccessMode, StoreBackendKind, StoreBindingSpec, StoreColumnSpec,
    StoreCommitMode, StoreDriftCheckMode, StoreFieldType, VersionedStoreSchema,
    check_schema_migration, check_store_binding, validate_store_schema,
};
use zed_check::witness::{catalog_entry_name, hash_witness_certificate, type_to_key_domain};
use zed_check::{CheckConfig, TypeEnv, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_domains::{InjectivityOutcome, Interval, KeyExpr, check_injective};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, ExprId, UnaryOp};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::{FacetRegistry, TypeArena, format_type};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PKGS: [&str; 13] = [
    "check", "span", "intern", "hash", "ds", "num", "diag", "domains", "kernel", "syntax", "types",
    "resolve", "zir",
];

const EXPECTED_MIRRORS: &str = "\
infer_step.rs infer_unit_to.rs interp.rs interval_set.rs interval_set_elab.rs \
intrinsics/query_walk.rs intrinsics.rs introspect/constraints.rs introspect/generic.rs \
introspect/queries.rs introspect/shape.rs introspect/zir_view.rs introspect/zir_view_hash.rs \
introspect.rs lib.rs lit/range.rs lit.rs match_bind.rs match_check.rs match_or.rs match_pat.rs \
match_repairs.rs match_sound.rs match_sound_rec.rs narrow.rs narrow_arith.rs narrow_float.rs \
narrow_union.rs ops.rs ops_num.rs ops_reduce.rs ops_reduce_coll.rs prelude_refine.rs \
prelude_seed.rs record.rs record_ctor.rs record_expr.rs remap.rs remap_filter.rs remap_lit.rs \
remap_ops.rs remap_topdown.rs repairs.rs store_schema/ast_extract.rs store_schema/binding.rs \
store_schema/migration.rs store_schema/migration_checks.rs store_schema/migration_plan.rs \
store_schema/types.rs store_schema/validate.rs store_schema.rs struct_import/collect.rs \
struct_import/raw.rs struct_import.rs tx.rs ty_lower.rs ufcs.rs ufcs_buckets/alias_call.rs \
ufcs_buckets/value_sel.rs ufcs_buckets.rs ufcs_coherence/multi_bucket.rs \
ufcs_coherence/partition.rs ufcs_coherence.rs unit_rewrite.rs witness/algebra.rs \
witness/body_verify.rs witness/cert.rs witness/diag.rs witness/domain.rs witness/extract.rs \
witness/extract_opaque.rs witness/piecewise_ast.rs witness/swizzle.rs witness/swizzle_ops.rs \
witness.rs";

const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders sha~rd sha~rds open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot \
    posi~tional posi~tionally";

const BANNED_SUBS: [&str; 5] = ["TO~DO", "FIX~ME", "zz~_", "/ho~me/", "else _~ ->"];

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-check-s5b-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = selfhost_dir();
        for pkg in PKGS {
            for src in zed_files(&sh.join(pkg))? {
                let dst = root.join(src.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("check").join(rel);
        let src = fs::read_to_string(&path)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation site");
        fs::write(&path, src.replacen(from, to, 1))?;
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

fn check_dir() -> PathBuf {
    selfhost_dir().join("check")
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

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct ProbeOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWs,
}

impl ProbeOracle {
    fn compile(tag: &str, rel_entry: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_ws(tag, StagedWs::new(tag)?, rel_entry, entries)
    }

    fn compile_with_ws(
        tag: &str,
        ws: StagedWs,
        rel_entry: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let entry = ws.root.join("check").join(rel_entry);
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
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                opt_level: OptLevel::Fast,
                atoms,
                ..JitConfig::default()
            },
        )?;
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
        assert!(end - start <= 80, "{rel}:{}: fn over 80 LOC", start + 1);
    }
}

fn check_file_hygiene(rel: &str, src: &str) {
    let lower = src
        .to_ascii_lowercase()
        .replace("keypath_shard", "keypath_builtin");
    let banned = BANNED_WORDS.replace('~', "");
    let words: Vec<&str> = banned.split_whitespace().collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        assert!(!words.contains(&tok), "{rel}: banned word `{tok}`");
    }
    for sub in BANNED_SUBS.map(|s| s.replace('~', "")) {
        if sub == "else _ ->" && rel == "narrow_union.zed" {
            continue;
        }
        assert!(!src.contains(&sub), "{rel}: banned substring `{sub}`");
    }
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    assert!(src.starts_with("//!"), "{rel}: missing `//!` header");
    let has_mirrors = src
        .lines()
        .take_while(|l| l.starts_with("//!"))
        .any(|l| l.contains("Mirrors: crates/zed-check/src/"));
    assert!(has_mirrors, "{rel}: missing `Mirrors:` line");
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
        let import = line.starts_with("import ");
        let documented = prev.starts_with("///") || prev.starts_with("#[");
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !import && !cont {
            assert!(documented, "{at}: top-level decl without `///` doc");
        }
        prev = line;
    }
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
    let (d1, d2) = (&p1.top_decls, &p2.top_decls);
    check_modules_structurally_equal_with_mode(&p1.arena, &int1, d1, &p2.arena, &int2, d2, mode)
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

#[test]
fn check_s5b_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let expected: BTreeSet<String> = EXPECTED_MIRRORS
        .split_whitespace()
        .map(ToOwned::to_owned)
        .collect();
    let base = check_dir();
    let all_files = zed_files(&base)?;
    let mut files = Vec::new();
    for path in all_files {
        let m = check_module_name(&path)?;
        let src = fs::read_to_string(&path)?;
        let is_s5b_mirror = src
            .lines()
            .take_while(|l| l.starts_with("//!"))
            .filter_map(|l| l.split("Mirrors:").nth(1))
            .flat_map(|t| t.split([' ', ',', '`', '(', ')', ';']))
            .filter_map(|tok| tok.strip_prefix("crates/zed-check/src/"))
            .any(|rel| expected.contains(rel.trim_end_matches('.')));
        let owned = (is_s5b_mirror
            && !m.starts_with("check.s4_core.")
            && !m.starts_with("check.s3_core.")
            && m != "check.shard3"
            && !m.starts_with("check.tests_s3."))
            || m.starts_with("check.tests_s5b.");
        if owned {
            files.push((path, src));
        }
    }
    assert!(
        files.len() >= 85,
        "expected >= 85 .zed files, got {}",
        files.len()
    );
    for (path, src) in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        check_file_hygiene(&rel, src);
        check_canon_fmt(&rel, src)?;
    }
    Ok(())
}

#[test]
fn check_s5b_all_75_rust_files_mirrored_and_100_percent_reachable() -> TestRes {
    let expected: BTreeSet<String> = EXPECTED_MIRRORS
        .split_whitespace()
        .map(ToOwned::to_owned)
        .collect();
    assert_eq!(expected.len(), 75);
    let base = check_dir();
    let files = zed_files(&base)?;
    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    let mut s5b_mods = BTreeSet::new();
    for path in &files {
        let src = fs::read_to_string(path)?;
        let mut is_s5b_mirror = false;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-check/src/") {
                    let clean = rel.trim_end_matches('.').to_owned();
                    if expected.contains(&clean) {
                        is_s5b_mirror = true;
                    }
                    mirrored.insert(clean);
                }
            }
        }
        let m = check_module_name(path)?;
        let mut imps = BTreeSet::new();
        extract_check_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        if (is_s5b_mirror
            && !m.starts_with("check.s4_core.")
            && !m.starts_with("check.s3_core.")
            && m != "check.shard3"
            && !m.starts_with("check.tests_s3."))
            || m.starts_with("check.tests_s5b.")
        {
            s5b_mods.insert(m.clone());
        }
        all_mods.insert(m);
    }
    let missing: Vec<_> = expected.difference(&mirrored).collect();
    assert!(missing.is_empty(), "missing mirrors: {missing:?}");
    assert!(
        s5b_mods.len() >= 88,
        "expected >= 88 check_s5b modules, got {}",
        s5b_mods.len()
    );

    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for m in &s5b_mods {
        if m.starts_with("check.tests_s5b.") && visited.insert(m.clone()) {
            queue.push_back(m.clone());
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(nexts) = edges.get(&cur) {
            for nxt in nexts {
                if all_mods.contains(nxt) && visited.insert(nxt.clone()) {
                    queue.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<_> = s5b_mods.difference(&visited).collect();
    assert!(
        unreached.is_empty(),
        "unreached check_s5b modules: {unreached:?}"
    );
    Ok(())
}

#[test]
fn check_s5b_typechecks_all_modules_zero_diagnostics() -> TestRes {
    for rel in [
        "tests_s5b/probe_core.zed",
        "tests_s5b/probe_match_narrow.zed",
        "tests_s5b/probe_remap_ufcs.zed",
        "tests_s5b/probe_store_introspect.zed",
    ] {
        let ws = StagedWs::new("tc_all")?;
        let entry = ws.root.join("check").join(rel);
        let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(
            !loaded.has_errors(),
            "{rel}: {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(parsed.errors.is_empty(), "{rel}: {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "{rel}: {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(rel, &linked);
            return Err(render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain).into());
        }
    }
    Ok(())
}

#[test]
fn check_s5b_differential_core_lit_tx_ops() -> TestRes {
    let oracle = ProbeOracle::compile(
        "diff_core",
        "tests_s5b/probe_core.zed",
        &[
            "probe_lit_parse",
            "probe_rat_parse",
            "probe_builtin_type",
            "probe_tx_rollback",
            "probe_ops_div_and_arith",
        ],
    )?;

    for (raw, neg) in [
        ("1_024", false),
        ("0xff", true),
        ("0b1010", false),
        ("0o77", false),
    ] {
        let rust_s =
            parse_int_lexeme(raw, neg).map_or_else(|| "none".to_owned(), |v| v.to_string());
        let zed_s = oracle.call_str(
            "probe_lit_parse",
            &[Value::Str(raw.to_owned()), Value::Bool(neg)],
        )?;
        assert_eq!(zed_s, rust_s, "parse_int_lexeme({raw}, {neg})");
    }
    for raw in ["3r", "0.25r", "-1_000.5r"] {
        let rust_s = parse_rat_lit(raw).map_or_else(
            || "none".to_owned(),
            |r| format!("{}/{}", r.num_ref(), r.den_ref()),
        );
        let zed_s = oracle.call_str("probe_rat_parse", &[Value::Str(raw.to_owned())])?;
        assert_eq!(zed_s, rust_s, "parse_rat_lit({raw})");
    }
    for name in ["u8", "i16", "u32", "int", "f64", "bool"] {
        let mut arena = TypeArena::new();
        let interner = Interner::new();
        let rust_s = lower_builtin_type_name(&mut arena, name)
            .map_or_else(|| "none".to_owned(), |t| format_type(&arena, &interner, t));
        let zed_s = oracle.call_str("probe_builtin_type", &[Value::Str(name.to_owned())])?;
        assert_eq!(zed_s, rust_s, "lower_builtin_type_name({name})");
    }

    assert_eq!(oracle.call_str("probe_tx_rollback", &[])?, "5|int|5|none");

    for (la, ha, lb, hb) in [(10, 20, 2, 5), (0, 10, 0, 5)] {
        let mut int = Interner::new();
        let empty_ast = AstArena::new();
        let resolved = resolve_unit(&empty_ast, &[], &int, &PreludeConfig::default());
        let mut env = TypeEnv::new(&resolved, &mut int);
        let ta = env.arena.int_interval(Interval::from_i64(la, ha));
        let tb = env.arena.int_interval(Interval::from_i64(lb, hb));
        let sp = Span::synthetic();
        let sum_t = synth_binary(
            &mut env,
            &int,
            BinOpInput {
                expr_id: ExprId(1),
                op: BinOp::Add,
                lhs_ty: ta,
                rhs_ty: tb,
                rhs_span: sp,
                span: sp,
            },
        );
        let div_t = synth_binary(
            &mut env,
            &int,
            BinOpInput {
                expr_id: ExprId(2),
                op: BinOp::IntDiv,
                lhs_ty: ta,
                rhs_ty: tb,
                rhs_span: sp,
                span: sp,
            },
        );
        let neg_t = synth_unary(&mut env, &int, UnaryOp::Neg, ta, sp);
        let rust_s = format!(
            "{}|{}|{}",
            format_type(&env.arena, &int, sum_t),
            format_type(&env.arena, &int, div_t),
            format_type(&env.arena, &int, neg_t)
        );
        let zed_s = oracle.call_str(
            "probe_ops_div_and_arith",
            &[
                Value::Int(Int::from(la)),
                Value::Int(Int::from(ha)),
                Value::Int(Int::from(lb)),
                Value::Int(Int::from(hb)),
            ],
        )?;
        assert_eq!(zed_s, rust_s, "ops ({la}..={ha}, {lb}..={hb})");
    }
    Ok(())
}

#[test]
fn check_s5b_differential_witness_digest_and_ufcs() -> TestRes {
    let oracle = ProbeOracle::compile(
        "diff_wit_ufcs",
        "tests_s5b/probe_remap_ufcs.zed",
        &[
            "probe_witness_affine_digest",
            "probe_sweep_disjoint_n",
            "probe_coherence_disjoint_n",
            "probe_bucket_lookup_hit",
            "probe_overload_inter_type",
        ],
    )?;

    for (a, b) in [(3_i64, 7_i64), (-2_i64, 11_i64)] {
        let arena = TypeArena::new();
        let dom = type_to_key_domain(&arena, arena.int_ty);
        let expr = KeyExpr::IntLinear {
            terms: vec![(0, Int::from(a))],
            offset: Int::from(b),
        };
        let rust_s = match check_injective(&expr, &[dom]) {
            InjectivityOutcome::Proven(w) => format!(
                "ok:{}:{}",
                catalog_entry_name(w.entry),
                hash_witness_certificate(&w).to_hex()
            ),
            InjectivityOutcome::Collision(_) => "collision".to_owned(),
            InjectivityOutcome::Refused(_) => "refused".to_owned(),
        };
        let zed_s = oracle.call_str(
            "probe_witness_affine_digest",
            &[Value::Int(Int::from(a)), Value::Int(Int::from(b))],
        )?;
        assert_eq!(zed_s, rust_s, "witness BLAKE3 digest parity ({a}*k+{b})");
    }

    assert_eq!(
        oracle.call_int("probe_sweep_disjoint_n", &[Value::Int(Int::from(32))])?,
        0
    );
    assert_eq!(
        oracle.call_int("probe_coherence_disjoint_n", &[Value::Int(Int::from(16))])?,
        0
    );
    assert_eq!(
        oracle.call_int(
            "probe_bucket_lookup_hit",
            &[Value::Int(Int::from(32)), Value::Int(Int::from(11))]
        )?,
        1
    );
    let inter_s = oracle.call_str("probe_overload_inter_type", &[])?;
    assert!(
        inter_s.contains("Utf8String"),
        "expected narrowed overload intersection type, got {inter_s}"
    );
    Ok(())
}

#[test]
fn check_s5b_differential_store_schema_and_introspect() -> TestRes {
    let oracle = ProbeOracle::compile(
        "diff_store_intro",
        "tests_s5b/probe_store_introspect.zed",
        &[
            "probe_store_validate",
            "probe_store_migration",
            "probe_introspect_all",
        ],
    )?;

    for live_uri in [false, true] {
        let mut int = Interner::new();
        let s_tbl = int.intern("orders");
        let s_id = int.intern("id");
        let s_amt = int.intern("amount");
        let sp = Span::synthetic();
        let schema = VersionedStoreSchema {
            name: s_tbl,
            version: 1,
            kind: StoreBackendKind::Postgres,
            commit_strength: PortCommitStrength::Transactional,
            schema_artifact: if live_uri {
                "postgres://localhost/db".to_owned()
            } else {
                "db/orders.sql".to_owned()
            },
            columns: vec![
                StoreColumnSpec::new(s_id, StoreFieldType::Int64, sp)
                    .primary_key()
                    .unique(),
                StoreColumnSpec::new(s_amt, StoreFieldType::Int, sp).with_default(),
            ],
            unique_indexes: vec![],
            span: sp,
        };
        let mut arena = TypeArena::new();
        let rust_s = match validate_store_schema(&schema, &arena, &int) {
            Err(ds) => format!("err:{}", ds.len()),
            Ok(_) => {
                let binding = StoreBindingSpec {
                    binding_name: s_tbl,
                    schema,
                    program_columns: vec![
                        StoreColumnSpec::new(s_id, StoreFieldType::Int64, sp),
                        StoreColumnSpec::new(s_amt, StoreFieldType::Int, sp),
                    ],
                    access_mode: StoreAccessMode::ReadWrite,
                    file_codec: None,
                    commit_mode: StoreCommitMode::GenerationWave,
                    drift_check: StoreDriftCheckMode::Enforced,
                    uses_collision_discharge: false,
                    collision_handled: false,
                    span: sp,
                };
                match check_store_binding(&binding, &mut arena, &mut int) {
                    Err(ds) => format!("bind_err:{}", ds.len()),
                    Ok(cb) => format!(
                        "ok:{}",
                        cb.schema
                            .schema()
                            .columns
                            .iter()
                            .filter(|c| c.primary_key)
                            .count()
                    ),
                }
            }
        };
        let zed_s = oracle.call_str("probe_store_validate", &[Value::Bool(live_uri)])?;
        assert_eq!(zed_s, rust_s, "store_validate(live_uri={live_uri})");
    }

    let mut int = Interner::new();
    let s_tbl = int.intern("users");
    let s_id = int.intern("id");
    let sp = Span::synthetic();
    let pk1 = StoreColumnSpec::new(s_id, StoreFieldType::Int32, sp)
        .primary_key()
        .unique();
    let pk2 = StoreColumnSpec::new(s_id, StoreFieldType::Int64, sp)
        .primary_key()
        .unique();
    let mut cols2 = vec![pk2];
    for i in 0..4 {
        let cname = int.intern(&format!("col_{i}"));
        cols2.push(
            StoreColumnSpec::new(cname, StoreFieldType::Utf8String { max_len: None }, sp)
                .nullable(),
        );
    }
    let s1 = VersionedStoreSchema {
        name: s_tbl,
        version: 1,
        kind: StoreBackendKind::Postgres,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "db/users_v1.sql".to_owned(),
        columns: vec![pk1],
        unique_indexes: vec![],
        span: sp,
    };
    let s2 = VersionedStoreSchema {
        version: 2,
        schema_artifact: "db/users_v2.sql".to_owned(),
        columns: cols2,
        ..s1.clone()
    };
    let rep = check_schema_migration(
        &s1,
        &s2,
        &MigrationPlan::empty(1, 2, sp),
        &TypeArena::new(),
        &int,
    )
    .map_err(|d| format!("migration err: {d:?}"))?;
    assert_eq!(
        oracle.call_int("probe_store_migration", &[Value::Int(Int::from(4))])?,
        rep.changes.len() as i64
    );

    let mut arena = TypeArena::new();
    let it_i = Interner::new();
    let r1 = arena.int_interval(Interval::from_i64(0, 3));
    let r2 = arena.int_interval(Interval::from_i64(0, 10));
    let sh_s = match read_type_shape(&mut arena, &it_i, r1, &IntrospectMeta::default(), None) {
        IntrospectShape::Scalar { name, .. } => name,
        _ => "other".to_owned(),
    };
    let c1 = extract_constraints_cell(&arena, r1, None);
    let c2 = extract_constraints_cell(&arena, r2, None);
    let ent_s = match c1.entails(&c2) {
        EntailmentVerdict::Entailed => "entailed",
        EntailmentVerdict::Refuted => "refuted",
        EntailmentVerdict::Unknown => "unknown",
    };
    let vals_n = read_type_values(&mut arena, &it_i, r1, 16, sp)
        .map(|v| v.len())
        .unwrap_or(0);
    let pair_ty = arena.tuple([r1, r1]);
    let g_def = IntrospectiveGenericDef {
        name: "show_any".to_owned(),
        has_explicit_signature: true,
        signature_ty: Some(arena.any),
        span: sp,
    };
    let g_inst = IntrospectiveInstantiation {
        type_arg: r1,
        call_site: sp,
        recursive_calls: vec![(pair_ty, sp)],
        arm_results: vec![],
    };
    let g_errs = check_introspective_generic(&mut arena, &it_i, &g_def, &g_inst)
        .err()
        .map_or(0, |v| v.len());
    let reg = FacetRegistry::with_prelude();
    let cat_s = match classify_double_colon_read("shape", &reg) {
        Some(DoubleColonCategory::StaticStructure) => "struct",
        _ => "other",
    };
    let rust_intro = format!("{sh_s}|{ent_s}|{vals_n}|{g_errs}|{cat_s}|bit.popcount");
    assert_eq!(oracle.call_str("probe_introspect_all", &[])?, rust_intro);
    Ok(())
}

#[test]
fn check_s5b_live_zed_mutation_negative_control() -> TestRes {
    let ws = StagedWs::new("neg_mutate")?;
    ws.mutate(
        "lit.zed",
        "match parse_bytes_balanced(bs, start, radix) { #none -> #none, acc -> if neg then -acc else acc }",
        "match parse_bytes_balanced(bs, start, radix) { #none -> #none, acc -> if neg then -acc else acc + 1 }",
    )?;
    let oracle = ProbeOracle::compile_with_ws(
        "neg_mutate",
        ws,
        "tests_s5b/probe_core.zed",
        &["probe_lit_parse"],
    )?;
    let mutated = oracle.call_str(
        "probe_lit_parse",
        &[Value::Str("42".to_owned()), Value::Bool(false)],
    )?;
    assert_ne!(
        mutated, "42",
        "mutating live `zed/selfhost/check/lit.zed` must perturb JIT output"
    );
    Ok(())
}

const FOCUSED_AOT_PROBE: &str = "\
//! Focused pure-Zed Shard 5B AOT probe (`check.struct_import.collect` + `check.tx`).
import check.struct_import.collect.{scoped_struct_map_bind, scoped_struct_map_get, scoped_struct_map_new, scoped_struct_map_pop, scoped_struct_map_push};
import check.tx.{tx_begin, tx_commit, tx_depth, tx_new};
import intern.interner.{interner_intern, interner_new};
/// Exercises lexical `ScopedStructMap` and `TrialTx` depth commit cleanly under 4-way AOT parity.
main() -> int {
  (it1, sa) = interner_intern(interner_new(), \"A\");
  m1 = scoped_struct_map_bind(scoped_struct_map_push(scoped_struct_map_bind(scoped_struct_map_new(), sa, 10)), sa, 20);
  inner_v = match scoped_struct_map_get(m1, sa) { #none -> -1, d -> d };
  (m2, changed) = scoped_struct_map_pop(m1);
  outer_v = match scoped_struct_map_get(m2, sa) { #none -> -1, d -> d };
  (t1, mk) = tx_begin(tx_new(), 0);
  _ = it1;
  inner_v * 100 + outer_v + (if changed then 1 else 0) + tx_depth(tx_commit(t1, mk))
}
";

#[test]
fn check_s5b_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let mn = ProbeOracle::compile(
        "diff_match_narrow",
        "tests_s5b/probe_match_narrow.zed",
        &[
            "probe_narrow_var_const",
            "probe_with_tree",
            "probe_scoped_struct_map",
        ],
    )?;
    assert_eq!(mn.call_int("probe_scoped_struct_map", &[])?, 2011);
    for (dup, exp) in [(false, "ok:1"), (true, "err:1")] {
        assert_eq!(mn.call_str("probe_with_tree", &[Value::Bool(dup)])?, exp);
    }
    let iv = |x: i64| Value::Int(Int::from(x));
    assert_eq!(
        mn.call_str("probe_narrow_var_const", &[iv(0), iv(10), iv(5)])?,
        "live:int[6..=10] \\ 5"
    );
    assert!(
        mn.call_str("probe_narrow_var_const", &[iv(0), iv(5), iv(5)])?
            .starts_with("dead:")
    );

    let ws = StagedWs::new("four_way")?;
    let entry = ws.root.join("aot_s5b_probe.zed");
    fs::write(&entry, FOCUSED_AOT_PROBE)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "4-way load: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "check_s5b_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "check_s5b_4way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, "2011");
    assert_eq!(jit_out.live_objects, 0);

    let ws_run = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(ws_run.surface, "2011");
    assert_eq!(ws_run.live_objects, 0);

    let bin_path = ws.root.join("check_s5b_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let forbidden = ["zed_syntax", "zed_check", "cranelift"];
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| forbidden.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad_syms.is_empty(), "compiler symbols: {bad_syms:?}");
    Ok(())
}
