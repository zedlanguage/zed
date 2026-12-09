//! Parse, `CanonFmt` (`SyntaxMode::DotAssign`), hygiene, reachability, Rust-vs-Zed differential,
//! mutation and 4-way `< 1 MB` stripped AOT ELF tests for the self-hosted syntax core
//! (`zed/selfhost/syntax/**` vs the lexer, AST, `ast_eq`, parser, PEG and top-level modules of
//! `crates/zed-syntax`). Each differential feeds the same text to the live Rust crate and to a
//! JIT-compiled probe in `zed/selfhost/syntax/tests/probe.zed`, and compares one-line-per-item
//! dumps built by the helpers in `port_syntax_core/`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OptLevel, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::DEFAULT_STACK_LIMIT;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

/// Package directory of the port, relative to the repository root.
const SYNTAX_ROOT: &str = "zed/selfhost/syntax";

/// In-tree probe whose entries the differential tests call.
const PROBE_PATH: &str = "zed/selfhost/syntax/tests/probe.zed";

/// Banned substrings, separated by `|`, spelled in pieces so this file does not contain them.
const BANNED_SUBSTRINGS: &str = concat!(
    "gol",
    "den|se",
    "am|lev",
    "erag|guard",
    "rail|single source of tr",
    "uth|rus",
    "sian doll|to",
    "do|fix",
    "me|unimple",
    "mented|/ho",
    "me/|cla",
    "ude|anthro",
    "pic|open",
    "ai|gem",
    "ini|cod",
    "ex"
);

/// Banned whole words (checked case-insensitively at identifier boundaries).
const BANNED_WORDS: &str = concat!(
    "ga",
    "te ga",
    "tes ga",
    "ted st",
    "ub st",
    "ubs place",
    "holder pos",
    "itional g",
    "pt x",
    "xx"
);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Returns every `.zed` file of the port as a repo-relative path, sorted.
fn syntax_files() -> Result<Vec<String>, Box<dyn Error>> {
    let files: Vec<String> = inputs::zed_sources(SYNTAX_ROOT)?
        .into_iter()
        .map(|(rel, _)| rel)
        .collect();
    Ok(files)
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed_r8_port_syntax_{label}_{}_{id}", std::process::id());
        let dir = std::env::temp_dir().join(name);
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

/// Copies the live syntax package and its lower-layer dependencies into a temporary package root.
fn stage_workspace(
    label: &str,
    entry_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let src = repo_root().join("zed/selfhost");
    let manifest = src.join("zed.manifest");
    if manifest.exists() {
        fs::copy(&manifest, tmp.path().join("zed.manifest"))?;
    }
    let mut dirs: Vec<PathBuf> = ["span", "intern", "hash", "ds", "syntax"]
        .into_iter()
        .map(|sub| src.join(sub))
        .collect();
    while let Some(dir) = dirs.pop() {
        let dst_dir = tmp.path().join(dir.strip_prefix(&src)?);
        fs::create_dir_all(&dst_dir)?;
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

fn link_entry(entry: &Path) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &dot_pkg_config())?;
    if ws.has_errors() {
        let diags = ws.diagnostics.as_slice();
        return Err(render_diagnostics(diags, &ws.sources, DiagFormat::Plain).into());
    }
    Ok(link_workspace_to_source(&ws))
}

// Hygiene: parse, CanonFmt, size limits, docs, wording.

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

/// Checks one line's width and wording.
fn check_line(at: &str, line: &str) {
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let low = line.to_ascii_lowercase();
    assert!(line.chars().count() <= 110, "[{at}] > 110 columns");
    let words: Vec<&str> = low.split(|c| !ident(c)).collect();
    let bad = BANNED_SUBSTRINGS.split('|').find(|b| low.contains(b));
    let bad = bad.or_else(|| BANNED_WORDS.split(' ').find(|b| words.contains(b)));
    assert!(bad.is_none(), "[{at}] contains banned {bad:?}");
    let sq = line.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(!sq.contains("else _ ->"), "[{at}] `else _ ->`");
    assert!(
        !sq.starts_with("local ") || !line.starts_with(' '),
        "[{at}] `local` in a block"
    );
}

/// Checks the per-file size, `Mirrors:` header, documentation and wording rules.
fn check_file_rules(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "[{rel}] {} LOC > 500", lines.len());
    assert!(src.starts_with("//!"), "[{rel}] missing //! module doc");
    let header: Vec<&str> = lines
        .iter()
        .take_while(|l| l.starts_with("//!"))
        .copied()
        .collect();
    assert!(
        header
            .iter()
            .any(|l| l.contains("Mirrors: crates/zed-syntax/src/")),
        "[{rel}] module doc has no `Mirrors: crates/zed-syntax/src/` line"
    );
    for (i, line) in lines.iter().enumerate() {
        check_line(&format!("{rel}:{}", i + 1), line);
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
fn all_syntax_files_parse_canon_fmt_and_follow_port_rules() -> TestRes {
    let files = syntax_files()?;
    assert!(files.len() > 60, "port file set too small: {}", files.len());
    for (idx, rel) in files.iter().enumerate() {
        let src = fs::read_to_string(repo_root().join(rel))?;
        let fid = FileId(u32::try_from(idx)?);
        let (mut i1, mut i2) = (Interner::new(), Interner::new());
        let p1 = parse_module_with_mode(fid, &src, &mut i1, SyntaxMode::DotAssign);
        assert!(
            p1.errors.is_empty(),
            "[{rel}] parse errors: {:?}",
            p1.errors
        );
        let fmt = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("[{rel}] CanonFmt failed: {e:?}"))?;
        assert_eq!(fmt.formatted, src, "[{rel}] CanonFmt drift");
        let p2 = parse_module_with_mode(fid, &fmt.formatted, &mut i2, SyntaxMode::DotAssign);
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

/// The port must import the live lower layers and never copy them.
#[test]
fn imports_are_live_and_acyclic_without_shadow_copies() -> TestRes {
    let live = ["span.", "intern.", "hash.", "ds.", "syntax."];
    for rel in syntax_files()? {
        let src = fs::read_to_string(repo_root().join(&rel))?;
        for line in src.lines().filter(|l| l.starts_with("import ")) {
            let path = &line["import ".len()..];
            assert!(
                live.iter().any(|p| path.starts_with(p)),
                "[{rel}] import `{path}`"
            );
            assert!(!path.starts_with("resolve."), "[{rel}] imports resolve");
        }
    }
    for dir in ["span", "intern", "hash", "ds"] {
        assert!(
            !repo_root().join(SYNTAX_ROOT).join(dir).exists(),
            "shadow copy of {dir}"
        );
    }
    Ok(())
}

// Aggregate typecheck and reachability.

#[test]
fn aggregate_typecheck_all_units_zero_errors_zero_warnings_full_reachability() -> TestRes {
    let root = fs::canonicalize(repo_root())?;
    let mut units = Vec::new();
    for &(path, entries) in PROBE_UNITS {
        let ws = load_workspace_from_file(&root.join(path), &dot_pkg_config())?;
        assert!(
            !ws.has_errors() && ws.diagnostics.warning_count() == 0,
            "{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        units.push((ws, entries));
    }
    let combined = format!(
        "//! Aggregate typecheck driver over all probe units.\n\
         import syntax.tests.probe.{{{}}};\n\
         import syntax.tests.checksum.{{probe_checksum}};\n\
         import syntax.tests.probe_diag.{{{}}};\n\
         import syntax.tests.probe_api.{{{}}};\n\
         \n\
         aggregate_tag() -> int = 0;\n",
        PROBE_ENTRIES.join(", "),
        api::DIAG_ENTRIES.join(", "),
        api::API_ENTRIES.join(", "),
    );
    let (_tmp, entry) = stage_workspace("aggregate_check", &combined)?;
    check_linked(&link_entry(&entry)?, &mut Interner::new(), "aggregate");
    reach::check_reachability(&units, &root)
}

#[path = "port_syntax_core/reach.rs"]
mod reach;

#[path = "port_syntax_core/inputs.rs"]
mod inputs;

#[path = "port_syntax_core/canon.rs"]
mod canon;

#[path = "port_syntax_core/rust_side.rs"]
mod rust_side;

#[path = "port_syntax_core/rust_diag.rs"]
mod rust_diag;

#[path = "port_syntax_core/api.rs"]
mod api;

#[path = "port_syntax_core/harness.rs"]
mod harness;

use harness::{DEEP_FRAME_LIMIT, check_linked, shared_probe};

/// Every probe file with the entries its differential tests call; reachability starts from these.
const PROBE_UNITS: &[(&str, &[&str])] = &[
    (PROBE_PATH, PROBE_ENTRIES),
    (CHECKSUM_PATH, &["probe_checksum"]),
    (api::DIAG_PATH, api::DIAG_ENTRIES),
    (api::API_PATH, api::API_ENTRIES),
];

/// Probe entries; every one is called and checked by a differential test below.
const PROBE_ENTRIES: &[&str] = &[
    "probe_lex",
    "probe_lex_recovering",
    "probe_decode",
    "probe_parse",
    "probe_parse_expr",
    "probe_parse_type",
    "probe_parse_pat",
    "probe_loop_syntax",
    "probe_ast_eq",
    "probe_peg_parse",
    "probe_peg_verify",
    "probe_peg_runs",
];

/// Entry file of the 4-way test; it imports only the parser.
const CHECKSUM_PATH: &str = "zed/selfhost/syntax/tests/checksum.zed";

fn probe(_entries: &[&str]) -> Result<&'static harness::SharedProbe, Box<dyn Error>> {
    shared_probe()
}

fn s(text: &str) -> Value {
    Value::Str(text.to_owned())
}

/// Compares a probe result with the `Debug` text of the Rust call, line by line, so a mismatch names
/// the first differing node.
fn same(tag: &str, got: &canon::Canon, rust_debug: &str) -> TestRes {
    let want = canon::from_debug(rust_debug, rust_names())
        .map_err(|e| format!("[{tag}] Rust side: {e}"))?;
    let (mut g, mut w) = (String::new(), String::new());
    canon::lines(got, "out", 4, &mut g);
    canon::lines(&want, "out", 4, &mut w);
    if g == w {
        return Ok(());
    }
    let (g, w): (Vec<&str>, Vec<&str>) = (g.lines().collect(), w.lines().collect());
    let at = g
        .iter()
        .zip(&w)
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| g.len().min(w.len()));
    Err(format!(
        "[{tag}] differs at line {}:\n  zed  {}\n  rust {}\n({} vs {} lines)",
        at + 1,
        g.get(at).unwrap_or(&"<end>"),
        w.get(at).unwrap_or(&"<end>"),
        g.len(),
        w.len()
    )
    .into())
}

/// Rust struct names that the canonical form needs, scanned once per test binary.
fn rust_names() -> &'static canon::RustNames {
    static NAMES: std::sync::OnceLock<canon::RustNames> = std::sync::OnceLock::new();
    NAMES.get_or_init(|| canon::RustNames::scan(&repo_root()))
}

const MODES: [(SyntaxMode, bool); 2] = [(SyntaxMode::Legacy, false), (SyntaxMode::DotAssign, true)];

// Lexer differential.

#[test]
fn differential_lex_tokens_and_errors_over_real_files() -> TestRes {
    let j = probe(&["probe_lex", "probe_lex_recovering"])?;
    let mut texts = inputs::budget(inputs::all_sources()?, 16_000, usize::MAX);
    texts.extend(
        inputs::BAD_MODULES
            .iter()
            .map(|m| ((*m).to_owned(), (*m).to_owned())),
    );
    for (tag, src) in &texts {
        same(
            tag,
            &j.call("probe_lex", &[s(src)])?,
            &rust_side::lex_text(src),
        )?;
        let want = rust_side::lex_recovering_text(src);
        same(tag, &j.call("probe_lex_recovering", &[s(src)])?, &want)?;
    }
    eprintln!("lex differential: {} inputs", texts.len());
    Ok(())
}

#[test]
fn differential_decode_string_literals() -> TestRes {
    let j = probe(&["probe_decode"])?;
    for lit in inputs::STRING_LITERALS {
        same(
            lit,
            &j.call("probe_decode", &[s(lit)])?,
            &rust_side::decode_text(lit),
        )?;
    }
    Ok(())
}

// Parser differential: AST dump plus every syntax error, in both modes.

/// Debug-build input bytes for one parser differential; release builds parse every file.
const PARSE_DEBUG_BYTES: usize = 12_000;

fn parse_differential(dirs: &[&str], include_bad: bool) -> TestRes {
    let j = probe(&["probe_parse"])?;
    let mut all = Vec::new();
    for dir in dirs {
        all.extend(inputs::zed_sources(dir)?);
    }
    let mut texts = inputs::budget(all, PARSE_DEBUG_BYTES, usize::MAX);
    if include_bad {
        texts.extend(
            inputs::BAD_MODULES
                .iter()
                .map(|m| ((*m).to_owned(), (*m).to_owned())),
        );
    }
    for (tag, src) in &texts {
        for (mode, dot) in MODES {
            let got = j.call("probe_parse", &[s(src), Value::Bool(dot)])?;
            same(
                &format!("{tag} {mode:?}"),
                &got,
                &rust_side::parse_text(src, mode),
            )?;
        }
    }
    eprintln!(
        "parse differential {dirs:?}: {} inputs x 2 modes",
        texts.len()
    );
    Ok(())
}

#[test]
fn differential_parse_corpus_both_modes() -> TestRes {
    parse_differential(&["zed/corpus"], true)
}

#[test]
fn differential_parse_selfhost_lower_layers_both_modes() -> TestRes {
    parse_differential(
        &[
            "zed/selfhost/span",
            "zed/selfhost/intern",
            "zed/selfhost/hash",
            "zed/selfhost/ds",
        ],
        false,
    )
}

#[test]
fn differential_parse_selfhost_resolve_both_modes() -> TestRes {
    parse_differential(&["zed/selfhost/resolve"], false)
}

#[test]
fn differential_parse_selfhost_types_both_modes() -> TestRes {
    parse_differential(&["zed/selfhost/types"], false)
}

#[test]
fn differential_parse_selfhost_syntax_both_modes() -> TestRes {
    parse_differential(&[SYNTAX_ROOT], false)
}

/// Nesting past the parser's depth limit, in both modes. Runs on the shared probe worker thread
/// (which already has a 512 MB native stack) with a raised frame limit and prints the peak depth.
#[test]
fn differential_parse_depth_limit_both_modes() -> TestRes {
    let j = probe(&["probe_parse"])?;
    let src = inputs::deep_parens(500);
    for (mode, dot) in MODES {
        let args = [s(&src), Value::Bool(dot)];
        let (got, peak) = j.call_limited("probe_parse", &args, DEEP_FRAME_LIMIT)?;
        same(
            &format!("deep {mode:?}"),
            &got,
            &rust_side::parse_text(&src, mode),
        )?;
        eprintln!("deep {mode:?}: peak {peak} frames (default limit {DEFAULT_STACK_LIMIT})");
    }
    Ok(())
}

#[test]
fn differential_parse_expr_type_pat_entries() -> TestRes {
    let j = probe(&["probe_parse_expr", "probe_parse_type", "probe_parse_pat"])?;
    for src in inputs::EXPRS {
        for (mode, dot) in MODES {
            let got = j.call("probe_parse_expr", &[s(src), Value::Bool(dot)])?;
            same(src, &got, &rust_side::parse_expr_text(src, mode))?;
        }
    }
    for src in inputs::TYPES {
        same(
            src,
            &j.call("probe_parse_type", &[s(src)])?,
            &rust_side::parse_type_text(src),
        )?;
    }
    for src in inputs::PATS {
        same(
            src,
            &j.call("probe_parse_pat", &[s(src)])?,
            &rust_side::parse_pat_text(src),
        )?;
    }
    Ok(())
}

#[test]
fn differential_loop_syntax_analysis() -> TestRes {
    let j = probe(&["probe_loop_syntax"])?;
    let mut texts = inputs::zed_sources("zed/corpus")?;
    texts.extend(inputs::zed_sources(SYNTAX_ROOT)?);
    for (tag, src) in &inputs::budget(texts, PARSE_DEBUG_BYTES, usize::MAX) {
        for (mode, dot) in MODES {
            let got = j.call("probe_loop_syntax", &[s(src), Value::Bool(dot)])?;
            same(tag, &got, &rust_side::loop_syntax_text(src, mode))?;
        }
    }
    Ok(())
}

// Structural equality and PEG.

#[test]
fn differential_ast_structural_equality() -> TestRes {
    let j = probe(&["probe_ast_eq"])?;
    for (a, b) in inputs::eq_pairs()? {
        for (mode, dot) in MODES {
            let got = j.call("probe_ast_eq", &[s(&a), s(&b), Value::Bool(dot)])?;
            same(
                &format!("{a:.40} / {b:.40}"),
                &got,
                &rust_side::ast_eq_text(&a, &b, mode),
            )?;
        }
    }
    Ok(())
}

#[test]
fn differential_peg_grammar_parse() -> TestRes {
    let j = probe(&["probe_peg_parse"])?;
    for (name, g) in inputs::grammars()? {
        same(
            &name,
            &j.call("probe_peg_parse", &[s(&g)])?,
            &rust_side::peg_parse_text(&g),
        )?;
    }
    Ok(())
}

#[test]
fn differential_peg_grammar_verify() -> TestRes {
    let j = probe(&["probe_peg_verify"])?;
    for (name, g) in inputs::grammars()? {
        for lexical in [false, true] {
            let got = j.call("probe_peg_verify", &[s(&g), Value::Bool(lexical)])?;
            same(&name, &got, &rust_side::peg_verify_text(&g, lexical))?;
        }
    }
    Ok(())
}

#[test]
fn differential_peg_compile_and_run() -> TestRes {
    let j = probe(&["probe_peg_runs"])?;
    for (tag, g, top, texts) in inputs::peg_runs()? {
        let list = Value::Tuple(texts.iter().map(|t| s(t)).collect());
        let got = j.call("probe_peg_runs", &[s(&g), s(&top), list])?;
        same(&tag, &got, &rust_side::peg_runs_text(&g, &top, &texts))?;
    }
    Ok(())
}

#[test]
fn differential_syntax_diags_repairs_and_compat_arena() -> TestRes {
    let j = probe(api::DIAG_ENTRIES)?;
    for src in inputs::BAD_MODULES {
        for (mode, dot) in MODES {
            let got = j.call("probe_diags", &[s(src), Value::Bool(dot)])?;
            same(
                &format!("diags {mode:?}: {src:.40}"),
                &got,
                &rust_diag::diags_text(src, mode),
            )?;
        }
    }
    for (x, y, k) in [(3i64, 5i64, 0u32), (9, 2, 1), (-4, 7, 2), (10, 10, 3)] {
        let args = [
            Value::Int(x.into()),
            Value::Int(y.into()),
            Value::Int(i64::from(k).into()),
        ];
        let got = j.call("probe_compat", &args)?;
        same(
            &format!("compat({x},{y},{k})"),
            &got,
            &rust_diag::compat_text(x, y, k),
        )?;
    }
    Ok(())
}

#[test]
fn differential_public_api_helpers() -> TestRes {
    let j = probe(api::API_ENTRIES)?;
    let lexemes = [
        "1.0bf16", "1.0f16", "1.0f32", "1.0f64", "1.0", "1e5f32", "bf16", "",
    ];
    let lex_arg = Value::Tuple(lexemes.iter().map(|t| s(t)).collect());
    same(
        "api_tokens",
        &j.call("probe_api_tokens", &[lex_arg])?,
        &api::tokens_text(&lexemes),
    )?;
    same(
        "api_enums",
        &j.call("probe_api_enums", &[])?,
        &api::enums_text(),
    )?;
    let arena_srcs = [
        "f(@erased p: int, x: int) -> int { .y = x; g(1, ...xs); loop { initial a[0] = 0; a[i in 0..<2] = i; } }",
        "f(x: int) -> int { .ack = port <- x; x }\nack2 = p <- 1;",
    ];
    for src in arena_srcs {
        for dot in [false, true] {
            let got = j.call("probe_api_arena", &[s(src), Value::Bool(dot)])?;
            same(
                &format!("api_arena({dot})"),
                &got,
                &api::arena_text(src, dot),
            )?;
        }
    }
    let loop_src = "f() -> int { loop t { initial .x = 0; initial y = 1; while x < 5; until y > 9; if x == 3 { break; }; x' = x + 1; local y' = y + 1; }.x }";
    for dot in [false, true] {
        let got = j.call("probe_api_loop", &[s(loop_src), Value::Bool(dot)])?;
        same(
            &format!("api_loop({dot})"),
            &got,
            &api::loop_text(loop_src, dot),
        )?;
    }
    for (a, b, ea, eb) in [
        (
            "f(x: int) -> int = x;",
            "f(x: int) -> int = x;\n",
            "1 + 2",
            "1 + 2",
        ),
        (
            "f(x: int) -> int = x;",
            "f(x: int) -> int = 1;",
            "1 + 2",
            "1 - 2",
        ),
    ] {
        let got = j.call("probe_api_ast_eq", &[s(a), s(b), s(ea), s(eb)])?;
        same("api_ast_eq", &got, &api::ast_eq_text(a, b, ea, eb))?;
    }
    for (g, top, inp) in [
        ("S = 'a'+ 'b'\nT = ~S", "T", "aab"),
        ("S = 'a'", "Missing", "a"),
        ("S = U", "S", "a"),
        ("S = 'a'\nS = 'b'", "S", "a"),
        ("S = [z-a]", "S", "a"),
        ("S = 'a' |", "S", "a"),
    ] {
        let got = j.call("probe_api_peg", &[s(g), s(top), s(inp)])?;
        same(
            &format!("api_peg:{g:.20}"),
            &got,
            &api::peg_text(g, top, inp),
        )?;
    }
    for (name, g) in inputs::grammars()? {
        for lexical in [false, true] {
            let got = j.call("probe_api_peg_verify_msgs", &[s(&g), Value::Bool(lexical)])?;
            same(
                &format!("api_peg_verify:{name}"),
                &got,
                &api::peg_verify_msgs_text(&g, lexical),
            )?;
        }
    }
    let user_part = "f(x: int) -> int { .y = x + 1; y }\n";
    let prelude_part = "g(z: int) -> int { local t = z; t }\n";
    let combined_src = format!("{user_part}{prelude_part}");
    let split_off = i64::try_from(user_part.len())?;
    for (off, dot) in [(-1, false), (-1, true), (split_off, true), (0, true)] {
        let got = j.call(
            "probe_api_prelude",
            &[s(&combined_src), Value::Int(off.into()), Value::Bool(dot)],
        )?;
        same(
            &format!("api_prelude({off},{dot})"),
            &got,
            &api::prelude_text(&combined_src, off, dot),
        )?;
    }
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
    let names = info.defined.iter().map(|s| s.name.as_str());
    for sym in names.chain(info.undefined.iter().map(String::as_str)) {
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

/// Program for the 4-way run: parse a fixed module in `DotAssign` mode and fold every node span,
/// the node counts, the error count and the symbol count into one integer (`probe_checksum`).
const FOUR_WAY_SRC: &str = "f(x: int) -> int = if x > 0 then x * 2 else -x;\n";

const FOUR_WAY_ENTRY: &str = r#"
//! 4-way probe: parse one module and fold its spans and counts into an integer.
import syntax.tests.checksum.{probe_checksum};

main() -> int = probe_checksum("f(x: int) -> int = if x > 0 then x * 2 else -x;\n");
"#;

/// Rust value of `FOUR_WAY_ENTRY`: the same fold over the Rust parse.
fn rust_four_way_expected() -> String {
    format!("int:{}", rust_side::checksum(FOUR_WAY_SRC))
}

fn compare_rust_output(expected: &str, actual: &str) -> TestRes {
    if expected != actual {
        return Err(format!("Rust expected {expected}, Zed produced {actual}").into());
    }
    Ok(())
}

const FOUR_WAY_LEX_LIT: &str = r#""tab\tnl\n\u{1F600}""#;
const FOUR_WAY_LEX_ENTRY: &str = r#"
//! 4-way lexer + string-decoder probe.
import syntax.tests.four_way_lex.{four_way_lex_checksum};

main() -> int = four_way_lex_checksum(
  "f(x: int) -> int = if x > 0 then x * 2 else -x;\n",
  "\"tab\\tnl\\n\\u{1F600}\"",
);
"#;

const FOUR_WAY_PEG_GRAMMAR: &str = "S = 'a'+ 'b'\nT = ~S S?";
const FOUR_WAY_PEG_ENTRY: &str = r#"
//! 4-way PEG parse/verify probe.
import syntax.tests.four_way_peg.{four_way_peg_checksum};

main() -> int = four_way_peg_checksum("S = 'a'+ 'b'\nT = ~S S?");
"#;

const FOUR_WAY_DIAG_SRC: &str = "f(x: int) = x";
const FOUR_WAY_DIAG_ENTRY: &str = r#"
//! 4-way diagnostics + repair apply + compat arena probe.
import syntax.tests.four_way_diag.{four_way_diag_checksum};

main() -> int = four_way_diag_checksum("f(x: int) = x");
"#;

fn run_four_way_and_audit(
    tag: &str,
    entry_src: &str,
    expected: &str,
    explicit_elf_audit: bool,
) -> TestRes {
    let (_tmp, entry) = stage_workspace(tag, entry_src)?;
    let linked = link_entry(&entry)?;
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    compare_rust_output(expected, &rep.aot_canonical)?;
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[4way] {tag}: {} B (< 1 MB), out={}",
        rep.aot_size_bytes, rep.aot_canonical
    );
    if !explicit_elf_audit {
        return Ok(());
    }
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let fast_run = RunConfig {
        opt_level: OptLevel::Fast,
        ..RunConfig::default()
    };
    let jit_out = run_jit(&unit, &fast_run, None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0);
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf(tag, &fs::read(&built.binary.path)?)
}

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    run_four_way_and_audit(
        "r8_syntax_4way_lex",
        FOUR_WAY_LEX_ENTRY,
        &format!(
            "int:{}",
            rust_side::lex_checksum(FOUR_WAY_SRC, FOUR_WAY_LEX_LIT)
        ),
        false,
    )?;
    run_four_way_and_audit(
        "r8_syntax_4way_peg",
        FOUR_WAY_PEG_ENTRY,
        &format!("int:{}", rust_side::peg_checksum(FOUR_WAY_PEG_GRAMMAR)),
        false,
    )?;
    run_four_way_and_audit(
        "r8_syntax_4way_diag",
        FOUR_WAY_DIAG_ENTRY,
        &format!("int:{}", rust_diag::diag_compat_checksum(FOUR_WAY_DIAG_SRC)),
        true,
    )?;
    // Also verify the full-parser checksum entry cleanly under JIT with zero heap leaks.
    let (_tmp, entry) = stage_workspace("r8_syntax_parser_checksum", FOUR_WAY_ENTRY)?;
    let linked = link_entry(&entry)?;
    let unit = compile_source_with_mode(
        "r8_syntax_parser_checksum",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let fast_run = RunConfig {
        opt_level: OptLevel::Fast,
        ..RunConfig::default()
    };
    let jit_out = run_jit(&unit, &fast_run, None)?;
    compare_rust_output(&rust_four_way_expected(), &jit_out.canonical)?;
    assert_eq!(jit_out.live_objects, 0);
    Ok(())
}

/// Negative control: a one-token change in the staged parser must break the Rust comparison.
#[test]
fn differential_rejects_mutated_parser() -> TestRes {
    let tag = "syntax_mutant";
    let (tmp, entry) = stage_workspace(tag, FOUR_WAY_ENTRY)?;
    let file = tmp.path().join(MUTATION_FILE);
    let original = fs::read_to_string(&file)?;
    assert_eq!(
        original.matches(MUTATION_SITE).count(),
        1,
        "mutation site changed"
    );
    fs::write(&file, original.replace(MUTATION_SITE, MUTATION_REPLACEMENT))?;
    let linked = link_entry(&entry)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "mutant must still compile");
    let fast_run = RunConfig {
        opt_level: OptLevel::Fast,
        ..RunConfig::default()
    };
    let out = run_jit(&unit, &fast_run, None)?;
    let error = compare_rust_output(&rust_four_way_expected(), &out.canonical)
        .err()
        .ok_or("the mutation must break the Rust differential")?;
    eprintln!("negative control rejected parser mutation: {error}");
    Ok(())
}

/// Staged file, unique source text and replacement for the mutation control: a plain binary node keeps
/// only its first token's span, which changes the spans of `x > 0` and `x * 2` in the checksum.
const MUTATION_FILE: &str = "syntax/parser/expr_pratt.zed";
const MUTATION_SITE: &str =
    "#binary(ExprBinary(op:, lhs: st.lhs, rhs:)), start.merge(prev_span(p)))";
const MUTATION_REPLACEMENT: &str = "#binary(ExprBinary(op:, lhs: st.lhs, rhs:)), start)";
