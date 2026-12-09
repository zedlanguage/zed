//! Parse, `CanonFmt` (`SyntaxMode::DotAssign`), typecheck, Rust-vs-Zed differential and 4-way
//! `< 1 MB` stripped AOT ELF tests for the self-hosted type solver port
//! (`zed/selfhost/types/**` vs the `coll_*`, `dnf*`, `empty*`, `mu*`, `print*`, `subtype` and
//! `union*` modules of `crates/zed-types`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::{SubtypeChecker, TypeArena, TypeId, TypeRefusal};

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Returns every ported file as a repo-relative path, sorted.
fn collect_type_files() -> Result<Vec<String>, Box<dyn Error>> {
    let root = repo_root();
    let mut out = Vec::new();
    let mut stack = vec![root.join("zed/selfhost/types")];
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir)? {
            let path = ent?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
                let rel = path.strip_prefix(root.join("zed/selfhost/types"))?;
                let family = rel
                    .to_str()
                    .ok_or("invalid module path")?
                    .split(['/', '_', '.'])
                    .next()
                    .ok_or("missing module family")?;
                if rel.starts_with("tests")
                    && rel
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .is_some_and(|s| s.starts_with("solver_"))
                    || matches!(
                        family,
                        "coll" | "dnf" | "empty" | "mu" | "print" | "subtype" | "union" | "value"
                    )
                {
                    out.push(path.strip_prefix(&root)?.to_string_lossy().into_owned());
                }
            }
        }
    }
    out.sort();
    assert!(!out.is_empty());
    Ok(out)
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_port_ty_solve_{label}_{}_{id}",
            std::process::id()
        ));
        fs::create_dir(&dir)?;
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

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

/// Copies the live package so entry imports stay within the temporary package root.
fn stage_workspace(
    label: &str,
    entry_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let src = repo_root().join("zed/selfhost");
    let mut dirs = vec![src.clone()];
    while let Some(dir) = dirs.pop() {
        for item in fs::read_dir(dir)? {
            let path = item?.path();
            let dst = tmp.path().join(path.strip_prefix(&src)?);
            if path.is_dir() {
                fs::create_dir_all(&dst)?;
                dirs.push(path);
            } else {
                fs::copy(path, dst)?;
            }
        }
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

fn link_staged_entry(label: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let (_tmp, entry) = stage_workspace(label, entry_src)?;
    link_entry(&entry)
}

fn link_entry(entry: &Path) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &dot_pkg_config())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

// Hygiene: parse, CanonFmt, size limits, docs.

/// Banned marker and path prefix, spelled in pieces so this file does not contain them.
const TASK_MARK: &str = concat!("TO", "DO");
const HOME_PREFIX: &str = concat!("/", "home", "/");

/// Returns `true` when `line` opens a top-level function declaration.
fn is_fn_start(line: &str) -> bool {
    let body = line.strip_prefix("local ").unwrap_or(line);
    let ident_len = body
        .bytes()
        .take_while(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'_')
        .count();
    ident_len > 0 && body.as_bytes()[0].is_ascii_lowercase() && body[ident_len..].starts_with('(')
}

/// Returns `true` when `line` opens a top-level `struct` or `type` declaration.
fn is_type_start(line: &str) -> bool {
    let body = line.strip_prefix("local ").unwrap_or(line);
    body.starts_with("struct ") || body.starts_with("type ")
}

/// Checks the per-file size and documentation rules of the port standards.
fn check_file_rules(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "[{rel}] {} LOC > 500", lines.len());
    assert!(
        lines.first().is_some_and(|l| l.starts_with("//!")),
        "[{rel}] missing //! module doc"
    );
    let module_doc: String = lines
        .iter()
        .filter(|l| l.starts_with("//!"))
        .map(|l| l.trim_start_matches("//!"))
        .collect::<Vec<_>>()
        .join(" ");
    assert!(
        module_doc.contains("Mirrors ") && module_doc.contains("`crates/zed-"),
        "[{rel}] module doc has no `Mirrors` line"
    );
    for (i, line) in lines.iter().enumerate() {
        let at = format!("{rel}:{}", i + 1);
        assert!(line.chars().count() <= 110, "[{at}] > 110 cols");
        assert!(!line.contains(TASK_MARK), "[{at}] {TASK_MARK} marker");
        assert!(!line.contains(HOME_PREFIX), "[{at}] absolute home path");
        let code = line.trim_start();
        assert!(
            code.starts_with("//") || !code.contains("positional"),
            "[{at}] `positional`"
        );
    }
    let starts: Vec<usize> = (0..lines.len())
        .filter(|&i| is_fn_start(lines[i]) || is_type_start(lines[i]))
        .collect();
    for (k, &s) in starts.iter().enumerate() {
        assert!(
            s > 0 && lines[s - 1].starts_with("///"),
            "[{rel}:{}] decl without ///",
            s + 1
        );
        if !is_fn_start(lines[s]) {
            continue;
        }
        let mut end = starts.get(k + 1).copied().unwrap_or(lines.len()) - 1;
        while end > s && (lines[end].trim().is_empty() || lines[end].starts_with("//")) {
            end -= 1;
        }
        assert!(
            end - s < 80,
            "[{rel}:{}] function spans {} lines > 80",
            s + 1,
            end - s + 1
        );
    }
}

#[test]
fn all_solver_files_parse_canon_fmt_and_follow_port_rules() -> TestRes {
    for (idx, rel) in collect_type_files()?.iter().enumerate() {
        let src = fs::read_to_string(repo_root().join(rel))?;
        let fid = FileId(u32::try_from(idx)?);
        let (mut i1, mut i2) = (Interner::new(), Interner::new());
        let p1 = parse_module_with_mode(fid, &src, &mut i1, SyntaxMode::DotAssign);
        assert!(
            p1.errors.is_empty(),
            "[{rel}] parse errors: {:?}",
            p1.errors
        );
        let fmt1 = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("[{rel}] CanonFmt failed: {e:?}"))?;
        assert_eq!(fmt1.formatted, src, "[{rel}] CanonFmt drift");
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, SyntaxMode::DotAssign)
            .map_err(|e| format!("[{rel}] CanonFmt re-run: {e:?}"))?;
        assert_eq!(
            fmt2.formatted, fmt1.formatted,
            "[{rel}] CanonFmt not idempotent"
        );
        let p2 = parse_module_with_mode(fid, &fmt1.formatted, &mut i2, SyntaxMode::DotAssign);
        assert!(p2.errors.is_empty(), "[{rel}] reparse errors");
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )
        .map_err(|e| format!("[{rel}] AST diff: {e:?}"))?;
        check_file_rules(rel, &src);
    }
    Ok(())
}

// Aggregate typecheck of every unit.

#[test]
fn aggregate_typecheck_all_units_zero_errors_zero_warnings() -> TestRes {
    let root = fs::canonicalize(repo_root())?;
    let entry = root.join(PROBE_PATH);
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !ws.has_errors() && ws.diagnostics.warning_count() == 0,
        "{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    check_linked(
        &link_workspace_to_source(&ws),
        &mut Interner::new(),
        "aggregate",
    );
    reach::check_reachability(&ws, &root)
}

#[path = "port_ty_solve/reach.rs"]
mod reach;

// Only entries invoked and checked by the differential tests below are roots.
const PROBE_ENTRIES: &[&str] = &[
    "run_ids",
    "run_fmt",
    "group_ids",
    "table_status",
    "run_rel",
    "run_components",
    "run_helpers",
    "string_witness",
    "numeric_witness",
    "run_alts",
    "run_tracker",
    "run_collections",
    "run_witnesses",
    "run_subtype_facade",
    "run_print_facade",
    "run_lookup",
    "run_mu_facade",
    "run_refusals",
];

#[path = "port_ty_solve/facades.rs"]
mod facades;

const PROBE_PATH: &str = "zed/selfhost/types/tests/solver_probe.zed";

#[path = "port_ty_solve/oracle.rs"]
mod oracle;
use oracle::*;

struct JitHarness {
    interner: Interner,
    jit: JitModule,
}

fn check_linked(
    linked: &str,
    interner: &mut Interner,
    tag: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
) {
    let (parsed, resolved, typed) = zed_check::check_module_source_with_config(
        FileId(0),
        linked,
        interner,
        zed_check::CheckConfig::DOT_ASSIGN,
    );
    assert!(parsed.errors.is_empty(), "[{tag}] {:?}", parsed.errors);
    assert!(
        typed.diags.error_count() == 0 && typed.diags.warning_count() == 0,
        "[{tag}] {:?}",
        typed.diags
    );
    assert!(resolved.errors.is_empty(), "[{tag}] {:?}", resolved.errors);
    (parsed, resolved, typed)
}

impl JitHarness {
    fn compile_entries(
        tag: &str,
        linked: &str,
        entries: &[&str],
        opt_level: OptLevel,
    ) -> Result<Self, Box<dyn Error>> {
        use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};

        let mut interner = Interner::new();
        let atoms = zed_codegen::AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_linked(linked, &mut interner, tag);
        let roots = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect::<Vec<_>>();
        assert_eq!(roots.len(), entries.len());
        let elab = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::Explicit(roots),
            &interner,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level,
                atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { interner, jit })
    }

    /// Calls `fn_name` and checks that the runtime heap is empty afterward.
    fn call_str(&self, fn_name: &str, args: &[Value]) -> Result<String, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
        let mut ctx = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut ctx, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "[{fn_name}] leaked RtHeap objects"
        );
        let Value::Str(ref s) = val else {
            return Err(format!("[{fn_name}] expected Str, got {val:?}").into());
        };
        Ok(s.as_str().to_owned())
    }
}

fn probe(entries: &[&str]) -> Result<JitHarness, Box<dyn Error>> {
    JitHarness::compile_entries(
        "ty_solve_diff",
        &link_entry(&repo_root().join(PROBE_PATH))?,
        entries,
        OptLevel::Fast,
    )
}

#[test]
fn differential_ids_and_format() -> TestRes {
    let t = rust_table()?;
    let j = probe(&["table_status", "group_ids", "run_ids", "run_fmt"])?;
    assert_eq!(
        j.call_str("table_status", &[])?,
        "ok",
        "recursive list construction"
    );

    let mut arena = TypeArena::new();
    let v0 = arena.mu_var(0);
    let v1 = arena.mu_var(1);
    let a = arena.atom_payload(t.interner.get("ok").ok_or("ok")?, v1);
    let b = arena.atom_payload(t.interner.get("err").ok_or("err")?, v0);
    let mut groups = String::new();
    for _ in 0..2 {
        let g = arena
            .mu_group(&[(None, a), (None, b)])
            .map_err(|e| format!("{e:?}"))?;
        let len = |gid| {
            arena
                .mu_group_len(gid)
                .map_or_else(|| "-".to_owned(), |n| n.to_string())
        };
        groups += &format!("{},{}:{}:{};", g[0].0, g[1].0, len(0), len(1));
    }
    assert_eq!(j.call_str("group_ids", &[])?, groups);
    let want_ids: String = t.ids.iter().map(|id| format!("{},", id.0)).collect();
    assert_eq!(j.call_str("run_ids", &[])?, want_ids, "TypeId table");

    let want_fmt: String = t
        .ids
        .iter()
        .map(|&id| format!("{}\n", zed_types::format_type(&t.arena, &t.interner, id)))
        .collect();
    assert_eq!(j.call_str("run_fmt", &[])?, want_fmt, "format_type");

    Ok(())
}

#[test]
fn differential_components() -> TestRes {
    let t = rust_table()?;
    let j = probe(&["run_components"])?;
    assert_eq!(j.call_str("run_components", &[])?, rust_components(&t)?);
    Ok(())
}

#[test]
fn differential_tracker() -> TestRes {
    let t = rust_table()?;
    let j = probe(&["run_tracker"])?;
    let cases = [
        (10, 8),
        (4, 3),
        (29, 39),
        (35, 31),
        (19, 20),
        (28, 28),
        (14, 3),
        (11, 3),
        (36, 36),
    ];
    for (k, pk) in cases {
        let args = [k, pk].map(|n| Value::Int(Int::from(n as i64)));
        assert_eq!(
            j.call_str("run_tracker", &args)?,
            rust_tracker(&t, k, pk)?,
            "tracker {k}/{pk}"
        );
    }
    Ok(())
}

#[test]
fn numeric_witness_patterns_typecheck_as_match_arms() -> TestRes {
    use zed_types::FloatKind::{Bf16, F16, F32, F64};
    use zed_types::{TypeWitness, format_witness};
    let arena = TypeArena::new();
    let mut interner = Interner::new();
    let mut check = |ty: &str, witness| {
        let pattern = format_witness(&arena, &interner, &witness);
        let source = format!("f(x: {ty} | bool) -> int = match x {{ {pattern} -> 1, _ -> 0 }};");
        check_linked(&source, &mut interner, &pattern);
    };
    for kind in [F16, Bf16, F32, F64] {
        check(
            kind.name(),
            TypeWitness::Float {
                kind,
                text: "1.5".into(),
            },
        );
    }
    for (n, d) in [(1, 2), (-1, 40), (3, 1), (1, 3)] {
        let rat = zed_num::Rat::new(n.into(), d.into())?;
        check("rat", TypeWitness::Rat(rat));
    }
    Ok(())
}

#[test]
fn differential_alternatives_and_string_witnesses() -> TestRes {
    let t = rust_table()?;
    let j = probe(&["run_alts", "string_witness", "numeric_witness"])?;
    for text in ["λ界🙂\n\"\\", "\0\u{7}\u{1b}\u{7f}"] {
        let oracle = zed_types::format_witness(
            &t.arena,
            &t.interner,
            &zed_types::TypeWitness::Str(text.into()),
        );
        assert_eq!(
            j.call_str("string_witness", &[Value::Str(text.into())])?,
            oracle
        );
    }
    for (n, d) in [(1, 2), (-1, 40), (23, 20), (7, 3)] {
        let r = zed_num::Rat::new(Int::from(n), Int::from(d))?;
        let rat = zed_types::TypeWitness::Rat(r);
        let float = zed_types::TypeWitness::Float {
            kind: zed_types::FloatKind::Bf16,
            text: "1.5".to_owned(),
        };
        let fmt = |w| zed_types::format_witness(&t.arena, &t.interner, w);
        let args = [n, d].map(|v| Value::Int(Int::from(v)));
        assert_eq!(
            j.call_str("numeric_witness", &args)?,
            format!("{}|{}", fmt(&rat), fmt(&float))
        );
    }
    for nested in [false, true] {
        assert_eq!(
            j.call_str("run_alts", &[Value::Bool(nested)])?,
            rust_alts(&t, nested)?
        );
    }

    Ok(())
}

fn compare_relation(op: i64) -> TestRes {
    let t = rust_table()?;
    let j = probe(&["run_rel"])?;
    let got = j.call_str("run_rel", &[Value::Int(Int::from(op))])?;
    let want = rust_rel(&t, op);
    assert_eq!(got.len(), want.len(), "relation {op} length");
    for (k, (g, w)) in got.chars().zip(want.chars()).enumerate() {
        let n = t.ids.len();
        assert_eq!(
            g,
            w,
            "relation {op} mismatch at pair ({}, {})",
            k / n,
            k % n
        );
    }
    assert!(
        !want.contains('R'),
        "relation {op}: unexpected Rust refusal"
    );
    Ok(())
}

#[test]
fn differential_subtyping() -> TestRes {
    compare_relation(0)
}

#[test]
fn differential_equivalence() -> TestRes {
    compare_relation(1)
}

#[test]
fn differential_disjointness() -> TestRes {
    compare_relation(2)
}

#[test]
fn differential_inhabitation() -> TestRes {
    compare_relation(3)
}

#[test]
fn differential_collections() -> TestRes {
    let mut t = rust_table()?;
    let open_items = t.arena.array(t.ids[19]);
    t.ids.push(open_items);
    let rows = t
        .ids
        .iter()
        .map(|&id| facades::collection_row(&t, id))
        .collect();
    compare_rows("run_collections", rows)
}

#[test]
fn differential_witnesses() -> TestRes {
    let t = rust_table()?;
    let rows = t
        .ids
        .iter()
        .map(|&id| facades::witness_row(&t, id))
        .collect::<Result<Vec<_>, _>>()?;
    compare_rows("run_witnesses", rows)
}

fn compare_rows(entry: &str, rows: Vec<String>) -> TestRes {
    assert_eq!(
        probe(&[entry])?.call_str(entry, &[])?,
        rows.join("\n") + "\n",
        "{entry}"
    );
    Ok(())
}

#[test]
fn differential_subtype_facade() -> TestRes {
    let t = rust_table()?;
    compare_rows(
        "run_subtype_facade",
        t.ids
            .iter()
            .map(|&id| facades::subtype_row(&t, id))
            .collect(),
    )
}

#[test]
fn differential_print_facade() -> TestRes {
    let t = rust_table()?;
    let j = probe(&["run_print_facade", "run_refusals"])?;
    let rows: Vec<_> = t.ids.iter().map(|&id| facades::print_row(&t, id)).collect();
    assert_eq!(j.call_str("run_print_facade", &[])?, rows.join("\n") + "\n");
    assert_eq!(j.call_str("run_refusals", &[])?, facades::refusals());
    Ok(())
}

#[test]
fn differential_lookup() -> TestRes {
    assert_eq!(
        probe(&["run_lookup"])?.call_str("run_lookup", &[])?,
        rust_lookup(&rust_table()?)
    );
    Ok(())
}

#[test]
fn differential_recursive_facades() -> TestRes {
    let j = probe(&["run_mu_facade"])?;
    assert_eq!(
        j.call_str("run_mu_facade", &[])?,
        facades::mu(&rust_table()?)?
    );
    Ok(())
}

#[test]
fn differential_solver_helpers() -> TestRes {
    let j = probe(&["run_helpers"])?;
    let t = rust_table()?;
    assert_eq!(
        j.call_str("run_helpers", &[])?,
        format!(
            "{}\n{}",
            facades::helpers(&t, t.arena.never)?,
            facades::helpers(&t, t.ids[4])?
        )
    );
    Ok(())
}

// Run the counting allocator in an isolated process even under the default parallel test runner.
#[global_allocator]
static ALLOCATOR: zed_benchkit::CountingAllocator = zed_benchkit::CountingAllocator;

const FORMAT_SCALE: &str = r#"
import intern.interner.{interner_new};
import types.arena_ctors.{arena_tuple};
import types.arena_intern.{arena_new};
import types.arena_node.{ArenaId};
import types.print.{format_type};

nested(depth: int) -> ArenaId {
  a = arena_new();
  leaf = a.int_ty;
  loop i {
    while i < depth;
    initial .r = ArenaId(arena: a, id: leaf);
    r' = arena_tuple(r.arena, [leaf, r.id]);
  }.r
}
printed_bytes(r: ArenaId) -> int = format_type(r.arena, interner_new(), r.id.raw).byte_len;
main() -> int = 0;
"#;

#[test]
fn nested_tuple_format_scaling() -> TestRes {
    use std::time::Instant;
    use zed_benchkit::{BytesExpectation, WorkExpectation, check_scaling};
    const CHILD: &str = "ZED_SOLVER_SCALE_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let status = std::process::Command::new("/proc/self/exe")
            .args([
                "--exact",
                "nested_tuple_format_scaling",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CHILD, "1")
            .status()?;
        assert!(status.success(), "isolated scaling test failed");
        return Ok(());
    }
    let j = JitHarness::compile_entries(
        "nested",
        &link_staged_entry("nested", FORMAT_SCALE)?,
        &["nested", "printed_bytes"],
        OptLevel::Speed,
    )?;
    let build = j.interner.get("nested").ok_or("missing fixture builder")?;
    let print = j.interner.get("printed_bytes").ok_or("missing formatter")?;
    let mut ctx = RtContext::default();
    let mut fixtures = Vec::new();
    const N: usize = 256;
    for depth in [N, N * 8] {
        let arg = OwnedWord::from_scalar(zed_rt::Word::int(i64::try_from(depth)?))?;
        fixtures.push(j.jit.call_by_name_owned(build, &mut ctx, &[&arg])?);
        ctx.heap.release(arg)?;
    }
    let mut run = |idx: usize| j.jit.call_by_name_owned(print, &mut ctx, &[&fixtures[idx]]);
    for (idx, depth) in [N, N * 8].into_iter().enumerate() {
        let mut times = Vec::new();
        for _ in 0..5 {
            let start = Instant::now();
            let bytes = run(idx)?;
            times.push(start.elapsed());
            assert_eq!(
                bytes.as_raw_word().as_int(),
                Some(i64::try_from(7 * depth + 3)?)
            );
        }
        times.sort();
        eprintln!("format_type depth={depth} run-only median={:?}", times[2]);
    }
    let mut measurement_failed = false;
    let report = check_scaling(
        "right-nested tuple format_type",
        N,
        3,
        |depth| usize::from(depth > N),
        |&idx| {
            let output = run(idx);
            measurement_failed |= output.is_err();
            output
        },
    )?;
    assert!(!measurement_failed);
    eprintln!("{report:?}");
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    for fixture in fixtures {
        ctx.heap.release(fixture)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

// 4-way Kernel == pre-PE JIT == post-PE JIT == stripped AOT ELF.

fn audit_stripped_elf(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] non-zero debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected RPATHs"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(&bad.to_ascii_lowercase()),
                "[{tag}] symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

const FOUR_WAY_ENTRY: &str = r#"
//! 4-way probe: exact integer-set Boolean algebra (union, complement, intersection).
import domains.congruence.{cong_top};

import domains.interval.{iv_closed};

import domains.product.{IntDomain};

import types.dnf.domain_parts.{int_domain_empty_fallback, int_domain_reduce};

import types.dnf_scalar.{int_set_complement, int_set_from_domain, int_set_inter, int_set_union};

import types.int_set.{IntSpan};

import types.value_stack.{pop_ids};

dom(lo: int, hi: int) -> IntDomain = match int_domain_reduce(
  iv_closed(#finite(lo), #finite(hi)),
  cong_top(),
  false,
  [],
) {
  #empty -> int_domain_empty_fallback(),
  d -> d,
};

span_code(s: IntSpan) -> int = match (s.lo, s.hi) {
  (#finite(l), #finite(h)) -> 100 * l + h,
  _ -> 99999,
};

main() -> int {
  u = int_set_union(int_set_from_domain(dom(1, 3)), int_set_from_domain(dom(5, 9)));
  match int_set_complement(u) {
    #ok(c) -> match int_set_inter(c, int_set_from_domain(dom(0, 10))) {
      #ok(#pure(spans)) -> {
        stack = loop i {
          while i < spans.len;
          initial .codes = [spans.len];
          sp = spans[i] else #outOfBounds -> IntSpan(lo: #negInf, hi: #posInf);
          codes' = codes.push(span_code(sp));
        }.codes;
        (prefix, codes) = pop_ids(stack, spans.len);
        loop i {
          while i < codes.len;
          initial .acc = prefix[0] else #outOfBounds -> -1;
          acc' = acc * 10000 + (codes[i] else #outOfBounds -> -1);
        }.acc
      },
      #ok(#general(_)) -> -3,
      #refusal(_) -> -2,
    },
    #refusal(_) -> -1,
  }
}
"#;

/// Builds the union of the integer singletons `lo..=hi` in `a`.
fn int_range(a: &mut TypeArena, lo: i64, hi: i64) -> TypeId {
    let ids: Vec<TypeId> = (lo..=hi).map(|n| a.int_singleton(Int::from(n))).collect();
    a.union(ids)
}

/// Rust-side value of `FOUR_WAY_ENTRY`: the members of `{0..10} \ ({1..3} | {5..9})` are found
/// with the Rust subtype checker, grouped into maximal runs and encoded the way the Zed entry
/// encodes its `#pure` spans (`acc = len; acc = acc * 10000 + 100 * lo + hi` per span).
fn rust_four_way_expected() -> Result<String, Box<dyn Error>> {
    let mut a = TypeArena::new();
    let whole = int_range(&mut a, 0, 10);
    let p = int_range(&mut a, 1, 3);
    let q = int_range(&mut a, 5, 9);
    let pq = a.union([p, q]);
    let d = a.diff(whole, pq);
    let mut members = Vec::new();
    for n in -1i64..=11 {
        let s = a.int_singleton(Int::from(n));
        if zed_types::is_subtype(&a, s, d)? {
            members.push(n);
        }
    }
    let mut spans: Vec<(i64, i64)> = Vec::new();
    for n in members {
        match spans.last_mut() {
            Some(last) if last.1 + 1 == n => last.1 = n,
            _ => spans.push((n, n)),
        }
    }
    let mut acc = i64::try_from(spans.len())?;
    for (lo, hi) in spans {
        acc = acc * 10000 + 100 * lo + hi;
    }
    Ok(format!("int:{acc}"))
}

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    let tag = "r8_ty_solve_4way";
    let t0 = std::time::Instant::now();
    let expected = rust_four_way_expected()?;
    let linked = link_staged_entry(tag, FOUR_WAY_ENTRY)?;
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    compare_rust_output(&expected, &rep.aot_canonical)?;
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[4way] {tag}: {} B (< 1 MB), out={}, at {:?}",
        rep.aot_size_bytes,
        rep.aot_canonical,
        t0.elapsed()
    );
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0);
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf(tag, &fs::read(&built.binary.path)?)
}

fn compare_rust_output(expected: &str, actual: &str) -> TestRes {
    if expected != actual {
        return Err(format!("Rust expected {expected}, Zed produced {actual}").into());
    }
    Ok(())
}

#[test]
fn differential_rejects_mutated_solver() -> TestRes {
    let tag = "ty_solve_mutant";
    let (tmp, entry) = stage_workspace(tag, FOUR_WAY_ENTRY)?;
    let solver = tmp.path().join("types/dnf_scalar.zed");
    let original = fs::read_to_string(&solver)?;
    let site = "int_set_union_many([a, b]);";
    assert_eq!(original.matches(site).count(), 1, "mutation site changed");
    fs::write(
        solver,
        original.replace(site, "int_set_union_many([a, a]);"),
    )?;
    let linked = link_entry(&entry)?;
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let error = compare_rust_output(&rust_four_way_expected()?, &rep.aot_canonical)
        .err()
        .ok_or("dropping the right operand must break the Rust differential")?;
    eprintln!("negative control rejected solver mutation: {error}");
    Ok(())
}
