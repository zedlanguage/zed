//! Parse, `CanonFmt` (`SyntaxMode::DotAssign`), hygiene, 100% reachability, Rust-vs-Zed
//! differential, mutation negative control, and 4-way `< 1 MB` stripped AOT ELF tests for the
//! pure-Zed user-grammar port (`zed/selfhost/syntax/user_grammar.zed` and
//! `zed/selfhost/syntax/user_grammar/**` vs `crates/zed-syntax/src/user_grammar{,.rs}`).

#![forbid(unsafe_code)]

#[path = "port_syntax_user_grammar/cases.rs"]
mod cases;
#[path = "port_syntax_user_grammar/harness.rs"]
mod harness;
#[path = "port_syntax_user_grammar/reach.rs"]
mod reach;
#[path = "port_syntax_user_grammar/rust_oracle.rs"]
mod rust_oracle;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OptLevel, OracleConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

use harness::{
    TempDirGuard, check_linked, dot_pkg_config, link_entry, shared_probe, stage_workspace,
};

type TestRes = Result<(), Box<dyn Error>>;

const PROBE_PATH: &str = "zed/selfhost/syntax/tests/user_grammar_probe.zed";
const FOUR_WAY_PATH: &str = "zed/selfhost/syntax/tests/four_way_user_grammar.zed";
const FOUR_WAY_PARSE_PATH: &str = "zed/selfhost/syntax/tests/four_way_ug_parse.zed";
const FOUR_WAY_TEXT_PATH: &str = "zed/selfhost/syntax/tests/four_way_ug_text.zed";
const FOUR_WAY_PRINT_PATH: &str = "zed/selfhost/syntax/tests/four_way_ug_print.zed";
const FOUR_WAY_BIN_PATH: &str = "zed/selfhost/syntax/tests/four_way_ug_binary.zed";
const BENCH_PATH: &str = "zed/selfhost/syntax/tests/bench_user_grammar.zed";

const PROBE_ENTRIES: &[&str] = &[
    "probe_ug_parse_spec",
    "probe_ug_verify",
    "probe_ug_compile_info",
    "probe_ug_text_roundtrip",
    "probe_ug_text_recover",
    "probe_ug_corpus_suite",
    "probe_ug_binary_roundtrip",
    "probe_ug_binary_lookup_tag",
    "probe_ug_scalars_and_helpers",
];

const FOUR_WAY_ENTRIES: &[&str] = &["four_way_ug_text_checksum", "four_way_ug_binary_checksum"];

const BENCH_ENTRIES: &[&str] = &[
    "bench_ug_compile_json",
    "bench_ug_compile_spec",
    "bench_ug_parse_spec",
    "bench_ug_text_roundtrip",
    "bench_ug_text_recover",
    "bench_ug_verify_spec",
    "bench_ug_validate_bytes",
    "bench_ug_lookup_tagged",
    "bench_ug_bsearch_tag_zero_alloc",
];

const USER_GRAMMAR_PROBE_UNITS: &[(&str, &[&str])] = &[
    (PROBE_PATH, PROBE_ENTRIES),
    (FOUR_WAY_PATH, FOUR_WAY_ENTRIES),
    (FOUR_WAY_PARSE_PATH, &["four_way_ug_parse_checksum"]),
    (FOUR_WAY_TEXT_PATH, &["four_way_ug_text_lr_checksum"]),
    (FOUR_WAY_PRINT_PATH, &["four_way_ug_print_checksum"]),
    (FOUR_WAY_BIN_PATH, &["four_way_ug_binary_only_checksum"]),
    (BENCH_PATH, BENCH_ENTRIES),
];

/// Banned substrings, separated by `|`, assembled with `concat!` so this file avoids them.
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

fn collect_zed_files(root: &Path, dir: &Path, out: &mut Vec<String>) -> Result<(), Box<dyn Error>> {
    if !dir.exists() {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect_zed_files(root, &path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            let rel = path
                .strip_prefix(root)?
                .to_string_lossy()
                .replace('\\', "/");
            out.push(rel);
        }
    }
    Ok(())
}

/// Returns every `.zed` file of the `user_grammar` port (excluding `tests/`), sorted.
fn user_grammar_files() -> Result<Vec<String>, Box<dyn Error>> {
    let root = repo_root();
    let mut files = vec!["zed/selfhost/syntax/user_grammar.zed".to_owned()];
    collect_zed_files(
        &root,
        &root.join("zed/selfhost/syntax/user_grammar"),
        &mut files,
    )?;
    files.sort();
    Ok(files)
}

/// Returns all `user_grammar` files plus the user-grammar test probe files, sorted.
fn user_grammar_and_test_files() -> Result<Vec<String>, Box<dyn Error>> {
    let mut files = user_grammar_files()?;
    files.extend([
        "zed/selfhost/syntax/tests/user_grammar_probe_fmt.zed".to_owned(),
        PROBE_PATH.to_owned(),
        FOUR_WAY_PATH.to_owned(),
        FOUR_WAY_PARSE_PATH.to_owned(),
        FOUR_WAY_TEXT_PATH.to_owned(),
        FOUR_WAY_PRINT_PATH.to_owned(),
        FOUR_WAY_BIN_PATH.to_owned(),
        BENCH_PATH.to_owned(),
    ]);
    files.sort();
    Ok(files)
}

fn is_fn_start(line: &str) -> bool {
    let body = line.strip_prefix("local ").unwrap_or(line);
    let ident_len = body
        .bytes()
        .take_while(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'_')
        .count();
    ident_len > 0 && body.as_bytes()[0].is_ascii_lowercase() && body[ident_len..].starts_with('(')
}

fn is_type_start(line: &str) -> bool {
    let body = line.strip_prefix("local ").unwrap_or(line);
    body.starts_with("struct ") || body.starts_with("type ")
}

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
            .any(|l| l.contains("Mirrors: crates/zed-syntax/")),
        "[{rel}] module doc has no `Mirrors: crates/zed-syntax/` line"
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

fn s(text: &str) -> Value {
    Value::Str(text.to_owned())
}

fn bytes_val(bs: &[u8]) -> Value {
    Value::Tuple(
        bs.iter()
            .map(|&b| Value::Int(i64::from(b).into()))
            .collect(),
    )
}

fn u64s_val(xs: &[u64]) -> Value {
    Value::Tuple(xs.iter().map(|&v| Value::Int(v.into())).collect())
}

fn u32s_val(xs: &[u32]) -> Value {
    Value::Tuple(
        xs.iter()
            .map(|&v| Value::Int(u64::from(v).into()))
            .collect(),
    )
}

#[test]
fn all_user_grammar_files_parse_canon_fmt_and_follow_port_rules() -> TestRes {
    let files = user_grammar_and_test_files()?;
    assert!(
        files.len() >= 50,
        "expected >= 50 user_grammar files, got {}",
        files.len()
    );
    let live = ["span.", "intern.", "hash.", "ds.", "syntax."];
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
        for line in src.lines().filter(|l| l.starts_with("import ")) {
            let path = &line["import ".len()..];
            assert!(
                live.iter().any(|p| path.starts_with(p)),
                "[{rel}] import `{path}`"
            );
            assert!(!path.starts_with("resolve."), "[{rel}] imports resolve");
        }
    }
    Ok(())
}

#[test]
fn aggregate_typecheck_and_full_reachability_user_grammar() -> TestRes {
    let root = fs::canonicalize(repo_root())?;
    let mut units = Vec::new();
    for &(path, entries) in USER_GRAMMAR_PROBE_UNITS {
        let ws = load_workspace_from_file(&root.join(path), &dot_pkg_config())?;
        assert!(
            !ws.has_errors() && ws.diagnostics.warning_count() == 0,
            "{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        units.push((ws, entries));
    }
    let combined = format!(
        "//! Aggregate typecheck driver over all user_grammar probe units.\n\
         import syntax.tests.user_grammar_probe.{{{}}};\n\
         import syntax.tests.four_way_user_grammar.{{{}}};\n\
         import syntax.tests.bench_user_grammar.{{{}}};\n\
         \n\
         ug_aggregate_tag() -> int = 0;\n",
        PROBE_ENTRIES.join(", "),
        FOUR_WAY_ENTRIES.join(", "),
        BENCH_ENTRIES.join(", "),
    );
    let (_tmp, entry) = stage_workspace("ug_aggregate_check", &combined)?;
    check_linked(&link_entry(&entry)?, &mut Interner::new(), "ug_aggregate");
    reach::check_reachability(&units, &root)
}

#[test]
fn differential_parse_spec_and_errors() -> TestRes {
    let j = shared_probe()?;
    for &(tag, src) in cases::PARSE_SPEC_CASES {
        let got = j.call_str("probe_ug_parse_spec", &[s(src)])?;
        let want = rust_oracle::oracle_parse_spec(src);
        assert_eq!(got, want, "[parse_spec:{tag}] Zed vs Rust mismatch");
    }
    Ok(())
}

#[test]
fn differential_verify_valid_and_all_rejections() -> TestRes {
    let j = shared_probe()?;
    for &(tag, src) in cases::VERIFY_CASES {
        let got = j.call_str("probe_ug_verify", &[s(src)])?;
        let want = rust_oracle::oracle_verify(src);
        assert_eq!(got, want, "[verify:{tag}] Zed vs Rust mismatch");
        if tag.starts_with("err_") {
            assert!(
                got.starts_with("ERR:"),
                "[verify:{tag}] negative control expected ERR, got {got}"
            );
        } else {
            assert!(
                got.starts_with("OK:"),
                "[verify:{tag}] expected OK, got {got}"
            );
        }
        let c_got = j.call_str("probe_ug_compile_info", &[s(src)])?;
        let c_want = rust_oracle::oracle_compile_info(src);
        assert_eq!(c_got, c_want, "[compile_info:{tag}] Zed vs Rust mismatch");
    }
    Ok(())
}

#[test]
fn differential_compile_and_text_roundtrip_lr_deep_scalars() -> TestRes {
    let j = shared_probe()?;
    for &(tag, src, root, input) in cases::TEXT_ROUNDTRIP_CASES {
        let got = j.call_str("probe_ug_text_roundtrip", &[s(src), s(root), s(input)])?;
        let want = rust_oracle::oracle_text_roundtrip(src, root, input);
        assert_eq!(got, want, "[text:{tag}] Zed vs Rust mismatch");
    }
    // Deep iterative JSON nesting (300 levels) without recursion overflow.
    let json_src = zed_syntax::user_grammar::CORPUS_JSON_GRAMMAR_SOURCE;
    let deep = format!("{}0{}", "[".repeat(300), "]".repeat(300));
    let got_deep = j.call_str(
        "probe_ug_text_roundtrip",
        &[s(json_src), s("Json"), s(&deep)],
    )?;
    let want_deep = rust_oracle::oracle_text_roundtrip(json_src, "Json", &deep);
    assert_eq!(got_deep, want_deep, "[text:deep_300] Zed vs Rust mismatch");
    assert!(
        got_deep.starts_with("OK|"),
        "deep JSON must succeed: {got_deep}"
    );

    // Edge IEEE-754 f64 and f32 canonical formatting + NaN canonicalization.
    let f64_cases: &[u64] = &[
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7FF8_0000_0000_0001u64,
        0xFFF8_0000_0000_0042u64,
        1.0f64.to_bits(),
        (-42.5f64).to_bits(),
        1e-6f64.to_bits(),
        1e-7f64.to_bits(),
        1e20f64.to_bits(),
        1e21f64.to_bits(),
        f64::MIN_POSITIVE.to_bits(),
        1u64, // smallest subnormal 5e-324
        0.1f64.to_bits(),
        std::f64::consts::PI.to_bits(),
    ];
    let f32_cases: &[u32] = &[
        0.0f32.to_bits(),
        (-0.0f32).to_bits(),
        f32::INFINITY.to_bits(),
        f32::NEG_INFINITY.to_bits(),
        0x7FC0_0005u32,
        1.5f32.to_bits(),
        (-0.25f32).to_bits(),
        1u32, // smallest f32 subnormal
    ];
    let s_got = j.call_str(
        "probe_ug_scalars_and_helpers",
        &[u64s_val(f64_cases), u32s_val(f32_cases)],
    )?;
    let s_want = rust_oracle::oracle_scalars_and_helpers(f64_cases, f32_cases);
    assert_eq!(s_got, s_want, "[scalars_and_helpers] Zed vs Rust mismatch");
    Ok(())
}

#[test]
fn differential_text_recovery_and_corpus_json_rpc() -> TestRes {
    let j = shared_probe()?;
    let json_src = zed_syntax::user_grammar::CORPUS_JSON_GRAMMAR_SOURCE;
    let stream =
        "{\"a\": 1, \"b\": [true, false, null]}\r\n{\"bad\": }\n[1, 2, 3]\n{\"k\":\"hi\"}\n";
    let got = j.call_str(
        "probe_ug_text_recover",
        &[s(json_src), s("Json"), s(stream), Value::Int(10i64.into())],
    )?;
    let want = rust_oracle::oracle_text_recover(json_src, "Json", stream, b'\n');
    assert_eq!(got, want, "[recover:json_crlf] Zed vs Rust mismatch");

    // Non-ASCII sync delimiter negative control.
    let bad_delim = j.call_str(
        "probe_ug_text_recover",
        &[s(json_src), s("Json"), s("1\n"), Value::Int(0x80i64.into())],
    )?;
    let want_bad = rust_oracle::oracle_text_recover(json_src, "Json", "1\n", 0x80);
    assert_eq!(bad_delim, want_bad, "[recover:bad_delim] mismatch");
    assert!(bad_delim.starts_with("ERR|"), "expected bad delim error");

    // Corpus #7 JSON (.in file if present + mixed lines) and Corpus #30 RPC.
    let corpus_in = fs::read_to_string(repo_root().join("zed/corpus/07-json-parser/json.in"))
        .unwrap_or_else(|_| "{\"a\":1}\n[true,null]\n{\"bad\":}\n".to_owned());
    let rpc_req = "buy apple 42";
    let rpc_resp = "missing: pear";
    let c_got = j.call_str(
        "probe_ug_corpus_suite",
        &[s(&corpus_in), s(rpc_req), s(rpc_resp)],
    )?;
    let c_want = rust_oracle::oracle_corpus_suite(&corpus_in, rpc_req, rpc_resp);
    assert_eq!(c_got, c_want, "[corpus_suite] Zed vs Rust mismatch");
    Ok(())
}

#[test]
fn differential_binary_codec_validate_tagged_and_errors() -> TestRes {
    let j = shared_probe()?;
    for &(tag, src, root, wire) in cases::BINARY_CASES {
        let got = j.call_str(
            "probe_ug_binary_roundtrip",
            &[s(src), s(root), bytes_val(wire)],
        )?;
        let want = rust_oracle::oracle_binary_roundtrip(src, root, wire);
        assert_eq!(got, want, "[binary:{tag}] Zed vs Rust mismatch");
        if tag.starts_with("err_") {
            assert!(
                got.starts_with("ERR|"),
                "[binary:{tag}] expected ERR, got {got}"
            );
        } else {
            assert!(
                got.starts_with("OK|"),
                "[binary:{tag}] expected OK, got {got}"
            );
        }
    }
    let tagged_src = "struct Pkt grammar {\n\
        tag: u16 with endian(#big)\n\
        body: (u8 | u16 with endian(#big) | u32 with endian(#little)) with tagged(tag, 10, 20, 30)\n\
      }";
    for tag_val in [10i64, 20, 30, 0, 15, 99] {
        let got = j.call_int(
            "probe_ug_binary_lookup_tag",
            &[
                s(tagged_src),
                s("Pkt"),
                s("body"),
                Value::Int(tag_val.into()),
            ],
        )?;
        let want = rust_oracle::oracle_binary_lookup_tag(tagged_src, "Pkt", "body", tag_val);
        assert_eq!(got, want, "[lookup_tag:{tag_val}] Zed vs Rust mismatch");
    }
    Ok(())
}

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
    let names = info.defined.iter().map(|sym| sym.name.as_str());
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

fn run_four_way_and_audit(tag: &str, entry_src: &str, expected: &str) -> TestRes {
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
    assert_eq!(rep.aot_canonical, expected, "[{tag}] Zed vs Rust mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[4way] {tag}: {} B (< 1 MB), out={}",
        rep.aot_size_bytes, rep.aot_canonical
    );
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

const FOUR_WAY_TEXT_GRAM: &str = "type Num = Utf8String matching grammar { digit+ };\n\
struct Add grammar { lhs: Expr \"+\" rhs: Atom }\n\
struct Atom grammar { n: Num }\n\
type Expr = Add | Atom;";
const FOUR_WAY_TEXT_IN: &str = "1+2+3+4";
const FOUR_WAY_TEXT_STREAM: &str = "1+2\nbad!\n3+4\n";

const FOUR_WAY_TEXT_ENTRY: &str = r#"
//! 4-way text user-grammar probe (spec parse + verify + compile + LR parse + print + recovery).
import syntax.tests.four_way_user_grammar.{four_way_ug_text_checksum};

main() -> int = four_way_ug_text_checksum(
  "type Num = Utf8String matching grammar { digit+ };\nstruct Add grammar { lhs: Expr \"+\" rhs: Atom }\nstruct Atom grammar { n: Num }\ntype Expr = Add | Atom;",
  "Expr",
  "1+2+3+4",
  "1+2\nbad!\n3+4\n",
);
"#;

const FOUR_WAY_BIN_GRAM: &str = "struct Elem grammar { v: u16 with endian(#little) }\n\
struct Pkt grammar {\n\
  bytes(0x5A, 0x45) with at(0)\n\
  tag: u8\n\
  body: (u8 | u16 with endian(#big)) with tagged(tag, 10, 20)\n\
  n: u8\n\
  elems: Elem* with length(n)\n\
}";
const FOUR_WAY_BIN_WIRE: &[u8] = &[0x5A, 0x45, 20, 0xBE, 0xEF, 1, 0x34, 0x12];

const FOUR_WAY_BIN_ENTRY: &str = r#"
//! 4-way binary user-grammar probe (spec parse + verify + compile + validate + decode + encode).
import syntax.tests.four_way_user_grammar.{four_way_ug_binary_checksum};

main() -> int = four_way_ug_binary_checksum(
  "struct Elem grammar { v: u16 with endian(#little) }\nstruct Pkt grammar {\n  bytes(0x5A, 0x45) with at(0)\n  tag: u8\n  body: (u8 | u16 with endian(#big)) with tagged(tag, 10, 20)\n  n: u8\n  elems: Elem* with length(n)\n}",
  "Pkt",
  [90, 69, 20, 190, 239, 1, 52, 18],
  "body",
  20,
);
"#;

const FOUR_WAY_PARSE_ENTRY: &str = r#"
//! 4-way spec + facet parser probe (`< 1 MB` stripped AOT ELF).
import syntax.tests.four_way_ug_parse.{four_way_ug_parse_checksum};

main() -> int = four_way_ug_parse_checksum(
  "type Num = Utf8String matching grammar { digit+ };\nstruct Add grammar { lhs: Expr \"+\" rhs: Atom }\nstruct Atom grammar { n: Num }\ntype Expr = Add | Atom;",
  "struct Elem grammar { v: u16 with endian(#little) }\nstruct Pkt grammar {\n  bytes(0x5A, 0x45) with at(0)\n  tag: u8\n  body: (u8 | u16 with endian(#big)) with tagged(tag, 10, 20)\n  n: u8\n  elems: Elem* with length(n)\n}",
);
"#;

const FOUR_WAY_TEXT_LR_ENTRY: &str = r#"
//! 4-way Squirrel-LR text engine probe (`< 1 MB` stripped AOT ELF).
import syntax.tests.four_way_ug_text.{four_way_ug_text_lr_checksum};

main() -> int = four_way_ug_text_lr_checksum("1+2+3+4");
"#;

const FOUR_WAY_PRINT_ENTRY: &str = r#"
//! 4-way canonical text printer + Dragon4 float formatting probe (`< 1 MB` stripped AOT ELF).
import syntax.tests.four_way_ug_print.{four_way_ug_print_checksum};

main() -> int = four_way_ug_print_checksum();
"#;

const FOUR_WAY_BIN_ONLY_ENTRY: &str = r#"
//! 4-way binary validator + decoder + encoder + tagged lookup probe (`< 1 MB` stripped AOT ELF).
import syntax.tests.four_way_ug_binary.{four_way_ug_binary_only_checksum};

main() -> int = four_way_ug_binary_only_checksum([90, 69, 20, 190, 239, 1, 52, 18], 20);
"#;

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    let want_lr = format!(
        "int:{}",
        rust_oracle::oracle_four_way_text_lr_checksum(FOUR_WAY_TEXT_GRAM, "Expr", FOUR_WAY_TEXT_IN,)
    );
    run_four_way_and_audit("r8_ug_4way_text_lr", FOUR_WAY_TEXT_LR_ENTRY, &want_lr)?;

    let want_print = format!("int:{}", rust_oracle::oracle_four_way_print_checksum());
    run_four_way_and_audit("r8_ug_4way_print", FOUR_WAY_PRINT_ENTRY, &want_print)?;

    let want_bin = format!(
        "int:{}",
        rust_oracle::oracle_four_way_binary_checksum(
            FOUR_WAY_BIN_GRAM,
            "Pkt",
            FOUR_WAY_BIN_WIRE,
            "body",
            20,
        )
    );
    run_four_way_and_audit("r8_ug_4way_binary", FOUR_WAY_BIN_ONLY_ENTRY, &want_bin)?;

    // Also verify the lexer-backed spec parser and full monolithic parse->verify->compile->execute
    // pipelines under JIT with zero leaked RtHeap objects (`live_objects() == 0`).
    let want_parse = format!(
        "int:{}",
        rust_oracle::oracle_four_way_parse_checksum(FOUR_WAY_TEXT_GRAM, FOUR_WAY_BIN_GRAM)
    );
    let want_text = format!(
        "int:{}",
        rust_oracle::oracle_four_way_text_checksum(
            FOUR_WAY_TEXT_GRAM,
            "Expr",
            FOUR_WAY_TEXT_IN,
            FOUR_WAY_TEXT_STREAM,
        )
    );
    for (tag, entry_src, expected) in [
        ("r8_ug_jit_parse", FOUR_WAY_PARSE_ENTRY, &want_parse),
        ("r8_ug_mono_text", FOUR_WAY_TEXT_ENTRY, &want_text),
        ("r8_ug_mono_bin", FOUR_WAY_BIN_ENTRY, &want_bin),
    ] {
        let (_tmp, entry) = stage_workspace(tag, entry_src)?;
        let linked = link_entry(&entry)?;
        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
        let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit_out.canonical, *expected, "[{tag}] JIT vs Rust mismatch");
        assert_eq!(jit_out.live_objects, 0, "[{tag}] leaked RtHeap objects");
    }
    Ok(())
}

#[test]
fn differential_rejects_mutated_user_grammar() -> TestRes {
    // 1. Mutate binary endianness decode (`#little` shifted incorrectly) -> must break Rust parity.
    let (tmp_b, entry_b) = stage_workspace("ug_mutant_bin", FOUR_WAY_BIN_ENTRY)?;
    let file_b = tmp_b.path().join("syntax/user_grammar/binary_bits.zed");
    let orig_b = fs::read_to_string(&file_b)?;
    let site_b = "#little -> bitOr(acc, shl(b, i * 8))";
    let repl_b = "#little -> bitOr(acc, shl(b, 0))";
    assert_eq!(
        orig_b.matches(site_b).count(),
        1,
        "binary mutation site changed"
    );
    fs::write(&file_b, orig_b.replace(site_b, repl_b))?;
    let linked_b = link_entry(&entry_b)?;
    let unit_b = compile_source_with_mode(
        "ug_mutant_bin",
        &linked_b,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit_b.has_errors(), "binary mutant must still compile");
    let out_b = run_jit(&unit_b, &RunConfig::default(), None)?;
    let want_bin = format!(
        "int:{}",
        rust_oracle::oracle_four_way_binary_checksum(
            FOUR_WAY_BIN_GRAM,
            "Pkt",
            FOUR_WAY_BIN_WIRE,
            "body",
            20,
        )
    );
    assert_ne!(
        out_b.canonical, want_bin,
        "binary endianness mutation must break Rust differential parity"
    );

    // 2. Mutate text printer minimal space insertion -> must break text checksum parity.
    let (tmp_t, entry_t) = stage_workspace("ug_mutant_text", FOUR_WAY_TEXT_ENTRY)?;
    let file_t = tmp_t.path().join("syntax/user_grammar/engine_memo.zed");
    let orig_t = fs::read_to_string(&file_t)?;
    let site_t = "cycles_closed = vm.stats.cycles_closed + 1";
    let repl_t = "cycles_closed = vm.stats.cycles_closed + 2";
    assert_eq!(
        orig_t.matches(site_t).count(),
        1,
        "text mutation site changed"
    );
    fs::write(&file_t, orig_t.replace(site_t, repl_t))?;
    let linked_t = link_entry(&entry_t)?;
    let unit_t = compile_source_with_mode(
        "ug_mutant_text",
        &linked_t,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit_t.has_errors(), "text mutant must still compile");
    let out_t = run_jit(&unit_t, &RunConfig::default(), None)?;
    let want_text = format!(
        "int:{}",
        rust_oracle::oracle_four_way_text_checksum(
            FOUR_WAY_TEXT_GRAM,
            "Expr",
            FOUR_WAY_TEXT_IN,
            FOUR_WAY_TEXT_STREAM,
        )
    );
    assert_ne!(
        out_t.canonical, want_text,
        "Squirrel-LR telemetry mutation must break Rust differential parity"
    );
    Ok(())
}
