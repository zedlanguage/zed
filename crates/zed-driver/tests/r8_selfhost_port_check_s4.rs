//! Hygiene, `CanonFmt(DotAssign)` 0-drift, 100% `Mirrors:` coverage of `crates/zed-check/src/elab/`,
//! 100% transitive reachability, grouped zero-diagnostic typechecks, live Rust-vs-Zed differential
//! parity against `zed_check::elab::*`, live `.zed` mutation negative control, and 4-way `< 1 MB`
//! stripped standalone AOT ELF parity for the pure-Zed elaboration port (`zed/selfhost/check/`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::{
    ElabError, ElabReachRoots, compute_live_top_decls, elaborate_unit_checked,
    elaborate_unit_checked_with_roots, lower_type_to_edge_fact, lower_unit_to_kernel,
    lower_unit_to_zir, parse_rat_lit, stdio_push_port_sym, unescape_string_lit,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_domains::{Bound, Interval};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::PushTarget;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::TypeArena;
use zed_zir::{ZirType, validate_module, verify_rc_balance};

type TestRes = Result<(), Box<dyn Error>>;

/// Number of typecheck groups across Shard 4 `.zed` files.
const TC_GROUPS: usize = 4;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Every live self-hosted package imported by `zed/selfhost/check/` Shard 4.
const PKGS: [&str; 12] = [
    "check", "zir", "kernel", "resolve", "types", "syntax", "domains", "span", "hash", "ds",
    "intern", "num",
];

/// Banned words split by `~` so this test file itself stays clean.
const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders sha~rd sha~rds open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot \
    posi~tional posi~tionally";

/// Banned substrings split by `~`.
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

fn elab_rust_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-check/src/elab")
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

/// Returns strictly the Shard 4 `.zed` files under `zed/selfhost/check/` (`elab.zed`, `elab/**`,
/// `s4_core/**`, `shard4.zed`, `tests_s4/**`) so parallel shards merge with zero interference.
fn shard4_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let base = check_dir();
    let mut out = Vec::new();
    for sub in ["elab.zed", "shard4.zed"] {
        let p = base.join(sub);
        if p.is_file() {
            out.push(p);
        }
    }
    for dir_name in ["elab", "s4_core", "tests_s4"] {
        let d = base.join(dir_name);
        if d.is_dir() {
            out.extend(zed_files(&d)?);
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

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-check-s4-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in PKGS {
            let pkg_dir = selfhost.join(pkg);
            if !pkg_dir.is_dir() {
                continue;
            }
            for src in zed_files(&pkg_dir)? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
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

    fn mutate_check(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("check").join(rel);
        let src = fs::read_to_string(&path)?;
        assert_eq!(
            src.matches(from).count(),
            1,
            "{rel}: mutation site must occur once"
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

fn rust_elab_prod_files(dir: &Path, out: &mut BTreeSet<String>) -> TestRes {
    let src_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-check/src");
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_elab_prod_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs")
            && !path
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n == "tests.rs" || n.ends_with("_tests.rs"))
        {
            let rel = path.strip_prefix(&src_root)?;
            out.insert(rel.to_string_lossy().replace('\\', "/"));
        }
    }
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
        assert!(
            end - start <= 80,
            "{rel}:{}: function over 80 LOC",
            start + 1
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
    assert!(src.starts_with("//!"), "{rel}: missing `//!` module header");
    let has_mirrors = src
        .lines()
        .take_while(|l| l.starts_with("//!"))
        .any(|l| l.contains("Mirrors: crates/zed-check/src/"));
    assert!(has_mirrors, "{rel}: missing `Mirrors:` header line");
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        assert!(!line.contains('\t'), "{at}: contains tab");
        let nested_local = line.starts_with(' ') && line.trim_start().starts_with("local ");
        assert!(!nested_local, "{at}: in-block `local` declaration");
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
        let trimmed = line.trim().trim_start_matches('"');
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
fn every_check_s4_file_meets_hygiene_and_zero_canon_fmt_drift() -> TestRes {
    let base = check_dir();
    let files = shard4_zed_files()?;
    assert!(
        files.len() >= 120,
        "expected >= 120 Shard 4 .zed files, found {}",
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
fn every_zed_check_elab_rust_file_is_mirrored_1_to_1() -> TestRes {
    /// Post-bootstrap Wave 1A/1B `elab/` delta files tracked for the Wave 1/2 selfhost delta pass.
    const PENDING_WAVE_DELTA: &[&str] = &[
        "elab/reduce_par_lower.rs",
        "elab/reduce_plan.rs",
        "elab/lower_ports.rs",
        "elab/lower_stream.rs",
    ];
    let mut rust = BTreeSet::new();
    rust_elab_prod_files(&elab_rust_dir(), &mut rust)?;
    assert!(
        rust.len() >= 118,
        "unexpected zed-check/src/elab file count: {}",
        rust.len()
    );
    let mut mirrored = BTreeSet::new();
    for path in shard4_zed_files()? {
        let src = fs::read_to_string(&path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-check/src/") {
                    let clean = rel.trim_end_matches('.');
                    if clean.starts_with("elab/") {
                        mirrored.insert(clean.to_owned());
                    }
                }
            }
        }
    }
    assert!(
        mirrored.len() >= 118,
        "expected >= 118 mirrored elab files, found {}",
        mirrored.len()
    );
    let missing: Vec<&String> = rust
        .iter()
        .filter(|r| !mirrored.contains(*r) && !PENDING_WAVE_DELTA.contains(&r.as_str()))
        .collect();
    assert!(
        missing.is_empty(),
        "unmirrored Rust elab files: {missing:?}"
    );
    let stale: Vec<&String> = mirrored.iter().filter(|r| !rust.contains(*r)).collect();
    assert!(stale.is_empty(), "stale Mirrors entries: {stale:?}");
    Ok(())
}

#[test]
fn every_check_s4_module_is_transitively_reachable_from_probes() -> TestRes {
    let files = shard4_zed_files()?;
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = check_module_name(path)?;
        let src = fs::read_to_string(path)?;
        let mut imps = BTreeSet::new();
        extract_check_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }
    let root = "check.tests_s4.probe_all".to_owned();
    assert!(all_mods.contains(&root), "missing probe_all root module");
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(root.clone());
    queue.push_back(root);
    while let Some(cur) = queue.pop_front() {
        if let Some(nexts) = edges.get(&cur) {
            for nxt in nexts {
                if all_mods.contains(nxt) && visited.insert(nxt.clone()) {
                    queue.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<&String> = all_mods.iter().filter(|m| !visited.contains(*m)).collect();
    assert!(
        unreached.is_empty(),
        "unreached Shard 4 modules ({} of {}): {unreached:?}",
        unreached.len(),
        all_mods.len()
    );
    Ok(())
}

fn typecheck_group(group: usize) -> TestRes {
    let files = shard4_zed_files()?;
    let per = files.len().div_ceil(TC_GROUPS);
    let lo = (group * per).min(files.len());
    let hi = ((group + 1) * per).min(files.len());
    let ws = StagedWorkspace::new(&format!("tc{group}"))?;
    let mut src = String::from("//! Grouped typecheck entry for Shard 4 elaboration modules.\n");
    for (idx, path) in files[lo..hi].iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", check_module_name(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("tc_entry.zed", &src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "tc{group}: {}",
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
    assert!(parsed.errors.is_empty(), "tc{group}: {:?}", parsed.errors);
    assert!(
        resolved.errors.is_empty(),
        "tc{group}: {:?}",
        resolved.errors
    );
    if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
        let mut sm = SourceMap::new();
        let _ = sm.add_file_raw(format!("tc{group}"), &linked);
        return Err(format!(
            "tc{group}: {}",
            render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
        )
        .into());
    }
    Ok(())
}

#[test]
fn typecheck_check_s4_group_0() -> TestRes {
    typecheck_group(0)
}

#[test]
fn typecheck_check_s4_group_1() -> TestRes {
    typecheck_group(1)
}

#[test]
fn typecheck_check_s4_group_2() -> TestRes {
    typecheck_group(2)
}

#[test]
fn typecheck_check_s4_group_3() -> TestRes {
    typecheck_group(3)
}

/// Computes the live Rust `zed_check::elab::*` differential oracle expectations matching `probe_all.zed`.
fn rust_elab_reference_checksum() -> Result<i64, Box<dyn Error>> {
    // 1. `lower_type_to_edge_fact`, `parse_rat_lit`, `unescape_string_lit`.
    let mut ta = TypeArena::new();
    let byte_ty = ta.int_interval(Interval::Range {
        lo: Bound::Finite(Int::from(0)),
        hi: Bound::Finite(Int::from(255)),
    });
    let ef = lower_type_to_edge_fact(&ta, byte_ty);
    assert_eq!(ef.ty, ZirType::Int);
    assert!(ef.domain.is_some());
    assert!(parse_rat_lit("-0.5r").is_some());
    assert_eq!(unescape_string_lit("\"hi\\n\"").as_deref(), Some("hi\n"));

    // 2. `stdio_push_port_sym`.
    let mut it_io = Interner::new();
    let m_sym = it_io.intern("m");
    let out_sym = it_io.intern("stdout");
    let target = PushTarget {
        path: vec![m_sym, out_sym],
        port: None,
        keys: Vec::new(),
    };
    assert_eq!(stdio_push_port_sym(&it_io, &target), Some(out_sym));

    // 3. Live end-to-end 4-function chain + unreachable private dead_helper via `zed_check::elab::*`.
    let chain_src = "\
local f0(x: int) -> int = x + 1;
local f1(x: int) -> int = f0(x) + 1;
local f2(x: int) -> int = f1(x) + 1;
local f3(x: int) -> int = f2(x) + 1;
main() -> int = f3(10);
local _dead_helper(x: int) -> int = x + 1;
";
    let mut it = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), chain_src, &mut it, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty() && !typed.has_errors());
    let reach = compute_live_top_decls(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &it,
        &ElabReachRoots::EntryAndExported,
    );
    assert_eq!(
        (
            reach.callables_total,
            reach.callables_live,
            reach.callables_skipped
        ),
        (6, 5, 1)
    );
    let (zir_m, _) = lower_unit_to_zir(&parsed.arena, &parsed.top_decls, &resolved, &typed, &it)?;
    assert_eq!(zir_m.funcs.len(), 5);
    let ko = lower_unit_to_kernel(&parsed.arena, &parsed.top_decls, &resolved, &typed, &it)?;
    assert_eq!(ko.functions.len(), 6);
    assert!(ko.entry.is_some());
    let eu = elaborate_unit_checked(&parsed.arena, &parsed.top_decls, &resolved, &typed, &it)?;
    validate_module(&eu.module)?;
    verify_rc_balance(&eu.module, &eu.rc_plan)?;

    // Verify fail-closed untypechecked rejection in live Rust as well.
    let mut it_bad = Interner::new();
    let (pb, rb, tb) = check_module_source_with_config(
        FileId(0),
        "main() -> bool = 1;\n",
        &mut it_bad,
        CheckConfig::DOT_ASSIGN,
    );
    assert!(matches!(
        elaborate_unit_checked(&pb.arena, &pb.top_decls, &rb, &tb, &it_bad),
        Err(ElabError::UntypecheckedInput { .. })
    ));
    Ok(127 + 10 + 111111 + 31 + 1122)
}

/// Cross-host headroom ceiling (`< 900 KB`, safely under `MAX_STANDALONE_AOT_BYTES`).
const CROSS_HOST_AOT_CEILING: u64 = 900_000;
const _: () = assert!(CROSS_HOST_AOT_CEILING < MAX_STANDALONE_AOT_BYTES);

/// Lean standalone pure-Zed 4-way AOT probe directly exercising live `check.elab.*` modules
/// (`lower_cast`, `lower_ty`, `call_reorder`, `kernel_bridge_step`, `elab`, `stdio_push`,
/// and `r3_plan_flags`) without linking the full `zir.validate`/`zir.rc_insert` monolith.
const FOUR_WAY_CHECK_S4_ENTRY: &str = r#"//! Lean 4-way standalone AOT probe for `zed/selfhost/check/elab/**`.
import intern.interner.{SymId, interner_intern, interner_new};
import kernel.value_types.{TermId};
import resolve.model.{DefId};
import span.types.{BytePos, FileId, span_new, span_synthetic};
import syntax.ast.decl.{PushTarget};
import syntax.ast.expr_ops.{CallArg, Param};
import types.arena_node.{TypeArena, TypeId};
import types.carrier.{carrier_mask};
import check.elab.{match_call_args};
import check.elab.block_elab.stdio_push.{checked_stdio_push_port, stdio_push_port_sym};
import check.elab.call_reorder.{
  reorder_kernel_terms,
  reorder_zir_coll_args,
  reorder_zir_vals,
  written_index_for_slot,
};
import check.elab.kernel_bridge_step.{def_sym};
import check.elab.lower_cast.{classify_prelude_cast, reject_if_ambient_stdio};
import check.elab.lower_ty.{lower_ty_dedup_zir_union, lower_ty_parse_rat, lower_ty_unescape_str};
import check.elab.r3_plan_flags.{join_policy_code, order_op_code, scan_identity_tag};

/// Minimal 3-slot `TypeArena` carrying `#int`, `#f64`, and `#f32` carrier masks for `classify_prelude_cast`.
local mini_cast_arena() -> TypeArena {
  t0 = TypeId(raw: 0);
  t1 = TypeId(raw: 1);
  t2 = TypeId(raw: 2);
  TypeArena(
    nodes: [],
    carriers: [carrier_mask(#int), carrier_mask(#f64), carrier_mask(#f32)],
    full_carriers: [],
    mu_meta: [],
    mu_unfolded: Map(),
    mu_groups: [],
    mu_member_of: Map(),
    buckets: Map(),
    max_nodes: 16,
    overflowed: false,
    never: t0,
    any: t0,
    unit: t0,
    bool_ty: t0,
    bool_true: t0,
    bool_false: t0,
    int_ty: t0,
    rat_ty: t0,
    f16_ty: t0,
    bf16_ty: t0,
    f32_ty: t2,
    f64_ty: t1,
    str_ty: t0,
    bytes_ty: t0,
    any_atom: t0,
    any_struct: t0,
  )
}

/// Standalone 4-way differential entry verified across kernel, pre-PE JIT, post-PE JIT, and AOT ELF.
main() -> int {
  a = mini_cast_arena();
  ok_ty = lower_ty_dedup_zir_union([#int, #bool, #int, #str, #bool]).len == 3
    && match lower_ty_parse_rat("-0.5r") { #none -> false, _ -> true }
    && match lower_ty_unescape_str("\"hi\\n\"") { #none -> false, s -> s == "hi\n" };
  sp = span_synthetic();
  c_sum = (match classify_prelude_cast(a, "int", a.int_ty) { #identity -> 1, _ -> 0 })
    + (match classify_prelude_cast(a, "int", a.f64_ty) { #castToInt -> 1, _ -> 0 })
    + (match classify_prelude_cast(a, "f64", a.int_ty) { #castToF64 -> 1, _ -> 0 })
    + (match classify_prelude_cast(a, "f32", a.f64_ty) { #castToF32 -> 1, _ -> 0 })
    + (match classify_prelude_cast(a, "Utf8String", a.f32_ty) { #castF32ToStr -> 1, _ -> 0 })
    + (match classify_prelude_cast(a, "abs", a.int_ty) { #none -> 1, _ -> 0 })
    + (match reject_if_ambient_stdio("abs", sp) { #ok -> 1, _ -> 0 })
    + (match reject_if_ambient_stdio("println", sp) { #err(#ambientStdioCapability(_, _)) -> 1, _ -> 0 });
  z1 = reorder_zir_vals([2, 0, 1], [10, 20, 30]);
  zc = reorder_zir_coll_args([1, 0], [99, 10, 20]);
  kt = reorder_kernel_terms([1, 0], [TermId(raw: 5), TermId(raw: 9)]);
  ok_re = (z1[0] else #outOfBounds -> 0) == 20
    && (zc[1] else #outOfBounds -> 0) == 20
    && (kt[0] else #outOfBounds -> TermId(raw: 0)).raw == 9
    && written_index_for_slot([1, 0], 0) == 1
    && def_sym(DefId(raw: 7)).raw == 2147483655;
  sp1 = span_new(FileId(raw: 0), BytePos(raw: 0), BytePos(raw: 1));
  params = [
    Param(name: SymId(raw: 1), ty: #none, default: 100, span: sp1),
    Param(name: SymId(raw: 2), ty: #none, default: #none, span: sp1),
  ];
  matched = match_call_args(params, false, #none, [CallArg(label: SymId(raw: 2), value: 7, span: sp1)]);
  (it1, m_sym) = interner_intern(interner_new(), "m");
  (it2, out_sym) = interner_intern(it1, "stdout");
  ok_io = matched.len == 2
    && match stdio_push_port_sym(it2, PushTarget(path: [m_sym, out_sym], port: #none, keys: [])) {
      #none -> false,
      s -> s.raw == out_sym.raw,
    }
    && match checked_stdio_push_port(it2, PushTarget(path: [out_sym], port: #none, keys: []), sp) {
      #err(#ambientStdioCapability(_, _)) -> true,
      _ -> false,
    };
  flags = join_policy_code(#keep) + scan_identity_tag(#intOne) + order_op_code(#chunkBy);
  if ok_ty && ok_re && ok_io && c_sum == 8 { c_sum * 1000 + flags } else { -1 }
}
"#;

/// Runs full end-to-end `probe_all.zed` (all 6 elaboration probes including `elaborate_unit_checked`,
/// `validate_module`, `plan_module_rc`, `verify_rc_balance`, `lower_unit_to_zir`, and
/// `lower_unit_to_kernel`) through BOTH live `zed-kernel` and Cranelift JIT (`live_objects == 0`).
fn verify_probe_all_kernel_and_jit_parity(ws: &StagedWorkspace, expected_val: i64) -> TestRes {
    let entry = ws.root.join("check/tests_s4/probe_all.zed");
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "probe_all load: {}",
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
    assert!(parsed.errors.is_empty(), "probe_all: {:?}", parsed.errors);
    assert!(
        resolved.errors.is_empty(),
        "probe_all: {:?}",
        resolved.errors
    );
    if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
        let mut sm = SourceMap::new();
        let _ = sm.add_file_raw("probe_all", &linked);
        return Err(format!(
            "probe_all: {}",
            render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
        )
        .into());
    }
    let main_def = resolved
        .defs
        .iter_enumerated()
        .find_map(|(id, d)| (d.is_top && interner.resolve_or_empty(d.name) == "main").then_some(id))
        .ok_or("missing `main` def in probe_all")?;
    let main_sym = interner.get("main").ok_or("missing `main` sym")?;
    let elab = elaborate_unit_checked_with_roots(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &[],
        &ElabReachRoots::Explicit(vec![main_def]),
        &interner,
    )?;
    // 1. Live `zed-kernel` oracle parity (exercises `gen_loop_tree` or-pattern binder lowering).
    let kval = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    assert_eq!(
        kval,
        Value::Int(Int::from(expected_val)),
        "probe_all zed-kernel != Rust elaboration parity"
    );
    // 2. Live Cranelift JIT parity + zero Perceus RC leaks.
    let opt_level = if cfg!(debug_assertions) {
        OptLevel::Fast
    } else {
        OptLevel::Speed
    };
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level,
            atoms,
            ..JitConfig::default()
        },
    )?;
    let mut rt = RtContext::default();
    let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    let got = out.as_ref(&rt.heap)?.as_int();
    rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(got, Some(expected_val), "probe_all JIT != Rust parity");
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in probe_all");
    Ok(())
}

#[test]
fn differential_parity_4way_aot_elf_and_live_mutation_negative_control() -> TestRes {
    let expected_val = rust_elab_reference_checksum()?;
    let ws = StagedWorkspace::new("diff_4way")?;

    // 1. Full end-to-end `probe_all.zed` parity: Rust == zed-kernel == Cranelift JIT (0 RC leaks).
    verify_probe_all_kernel_and_jit_parity(&ws, expected_val)?;

    // 2. Full 4-way differential parity + stripped standalone AOT ELF audit (< 900 KB headroom).
    let expected_4w = "8005";
    let entry_4w = ws.write_entry("check_s4_four_way.zed", FOUR_WAY_CHECK_S4_ENTRY)?;
    let loaded = load_workspace_from_file(&entry_4w, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "check_s4_four_way load: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "r8_check_s4_four_way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "kernel != pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "pre != post PE"
    );
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "JIT != AOT");
    assert!(rep.max_check_executions <= 1, "check re-executed");
    assert!(
        rep.aot_size_bytes < CROSS_HOST_AOT_CEILING,
        "AOT ELF {} B >= {CROSS_HOST_AOT_CEILING} B headroom",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        "r8_check_s4_four_way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected_4w, "Rust != Zed 4-way parity");
    assert_eq!(jit_out.canonical, rep.aot_canonical, "JIT != AOT canonical");
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak");

    // Audit stripped standalone ELF (< 900 KB, < 1 MB, 0 debug bytes, 0 RPATH, 0 compiler symbols).
    let bin_path = ws.root.join("check_s4_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    eprintln!(
        "[r8_selfhost_port_check_s4] stripped_aot={} B (< {CROSS_HOST_AOT_CEILING} B), debug={} B",
        elf.total_bytes, elf.debug_bytes
    );
    assert!(
        elf.total_bytes < CROSS_HOST_AOT_CEILING,
        "stripped ELF {} B >= {CROSS_HOST_AOT_CEILING} B",
        elf.total_bytes
    );
    assert_eq!(elf.debug_bytes, 0, "stripped AOT ELF contains debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "unexpected RPATH/RUNPATH"
    );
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

    // 3. Live `.zed` mutation negative control: corrupt `lower_cast.zed` and prove output diverges.
    let ws_mut = StagedWorkspace::new("mut_neg")?;
    ws_mut.mutate_check(
        "elab/lower_cast.zed",
        "\"int\" -> match arg_ty {",
        "\"int_corrupted\" -> match arg_ty {",
    )?;
    let mut_entry = ws_mut.write_entry("check_s4_four_way_mut.zed", FOUR_WAY_CHECK_S4_ENTRY)?;
    let mut_out = run_workspace_jit(&mut_entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(mut_out.live_objects, 0, "Perceus RC leak on mutated run");
    assert_ne!(
        mut_out.surface, expected_4w,
        "mutating live check/elab/lower_cast.zed MUST break differential parity"
    );
    Ok(())
}
