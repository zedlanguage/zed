//! Parse, `CanonFmt` (`SyntaxMode::DotAssign`), hygiene, 100% reachability, Rust-vs-Zed byte-for-byte
//! differential, idempotence, corpus parity, 4-way `< 1 MB` stripped AOT ELF, and mutation/negative-control
//! tests for the pure-Zed formatter and corpus port
//! (`zed/selfhost/syntax/{corpus.zed,format.zed,format/**}` vs `crates/zed-syntax/src/{corpus.rs,format/**}`).

#![forbid(unsafe_code)]

#[path = "port_syntax_format/harness.rs"]
mod harness;

#[path = "port_syntax_format/hygiene.rs"]
mod hygiene;

#[path = "port_syntax_format/inputs.rs"]
mod inputs;

#[path = "port_syntax_format/reach.rs"]
mod reach;

#[path = "port_syntax_format/rust_oracle.rs"]
mod rust_oracle;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OptLevel, OracleConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, load_workspace_from_file,
    render_diagnostics, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_span::FileId;
use zed_syntax::corpus::{CorpusError, load_corpus};
use zed_syntax::format::{reflow_comment_at_cursor, reflow_comment_block};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

use harness::{
    TempDirGuard, check_linked, dot_pkg_config, link_entry, shared_probe, stage_workspace,
};
use hygiene::{audit_stripped_elf, check_file_rules, is_fn_start};

type TestRes = Result<(), Box<dyn Error>>;

const PROBE_PATH: &str = "zed/selfhost/syntax/tests/format_probe.zed";
const FOUR_WAY_REFLOW_PATH: &str = "zed/selfhost/syntax/tests/four_way_reflow.zed";
const FOUR_WAY_CORPUS_PATH: &str = "zed/selfhost/syntax/tests/four_way_corpus.zed";
const FOUR_WAY_FORMAT_PATH: &str = "zed/selfhost/syntax/tests/four_way_format.zed";
const FOUR_WAY_FORMAT_AST_PATH: &str = "zed/selfhost/syntax/tests/four_way_format_ast.zed";
const BENCH_PATH: &str = "zed/selfhost/syntax/tests/format_bench.zed";

const PROBE_ENTRIES: &[&str] = &[
    "probe_format_module",
    "probe_format_module_with_mode",
    "probe_format_expr",
    "probe_format_expr_with_mode",
    "probe_format_type",
    "probe_format_pat",
    "probe_format_stmt",
    "probe_infix_operand_needs_parens",
    "probe_format_module_canonical",
    "probe_format_source_canonical",
    "probe_format_source_canonical_with_mode",
    "probe_format_source_canonical_with_options",
    "probe_verify_formatted_ast_equality",
    "probe_reflow_comment_block",
    "probe_reflow_comment_at_cursor",
    "probe_doc_render_sample",
    "probe_options_summary",
    "probe_trivia_summary",
    "probe_corpus_load_and_verify",
    "probe_corpus_helpers",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn s(text: &str) -> Value {
    Value::Str(text.to_owned())
}

fn str_array(items: &[&str]) -> Value {
    Value::Tuple(items.iter().map(|t| s(t)).collect())
}

fn string_vec_array(items: &[String]) -> Value {
    Value::Tuple(items.iter().map(|t| s(t)).collect())
}

/// Returns every `.zed` file belonging to the formatter+corpus port (including its probes), sorted.
fn format_and_corpus_files() -> Result<Vec<String>, Box<dyn Error>> {
    let mut files = vec![
        "zed/selfhost/syntax/corpus.zed".to_owned(),
        "zed/selfhost/syntax/format.zed".to_owned(),
        PROBE_PATH.to_owned(),
        BENCH_PATH.to_owned(),
        FOUR_WAY_REFLOW_PATH.to_owned(),
        FOUR_WAY_CORPUS_PATH.to_owned(),
        FOUR_WAY_FORMAT_PATH.to_owned(),
        FOUR_WAY_FORMAT_AST_PATH.to_owned(),
    ];
    for (rel, _) in inputs::zed_sources("zed/selfhost/syntax/format")? {
        files.push(rel);
    }
    files.sort();
    Ok(files)
}

#[test]
fn all_format_and_corpus_files_parse_canon_fmt_and_follow_port_rules() -> TestRes {
    let files = format_and_corpus_files()?;
    assert!(
        files.len() >= 40,
        "expected >= 40 files, got {}",
        files.len()
    );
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

#[test]
fn imports_are_live_and_acyclic_without_shadow_copies() -> TestRes {
    let live = ["span.", "intern.", "hash.", "ds.", "syntax."];
    for rel in format_and_corpus_files()? {
        let src = fs::read_to_string(repo_root().join(&rel))?;
        for line in src.lines().filter(|l| l.starts_with("import ")) {
            let path = &line["import ".len()..];
            assert!(
                live.iter().any(|p| path.starts_with(p)),
                "[{rel}] non-live import `{path}`"
            );
            assert!(!path.starts_with("resolve."), "[{rel}] imports resolve");
        }
    }
    Ok(())
}

#[test]
fn aggregate_typecheck_zero_errors_zero_warnings_and_100pct_reachability() -> TestRes {
    let root = fs::canonicalize(repo_root())?;
    let probe_specs: &[(&str, &[&str])] = &[
        (PROBE_PATH, PROBE_ENTRIES),
        (FOUR_WAY_REFLOW_PATH, &["four_way_reflow_checksum"]),
        (FOUR_WAY_CORPUS_PATH, &["four_way_corpus_checksum"]),
        (FOUR_WAY_FORMAT_PATH, &["four_way_format_checksum"]),
        (FOUR_WAY_FORMAT_AST_PATH, &["four_way_format_ast_checksum"]),
    ];
    let mut units = Vec::new();
    for &(path, entries) in probe_specs {
        let ws = load_workspace_from_file(&root.join(path), &dot_pkg_config())?;
        assert!(
            !ws.has_errors() && ws.diagnostics.warning_count() == 0,
            "{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        units.push((ws, entries));
    }
    let combined = format!(
        "//! Aggregate typecheck driver over all format+corpus probe units.\n\
         import syntax.tests.format_probe.{{{}}};\n\
         import syntax.tests.four_way_reflow.{{four_way_reflow_checksum}};\n\
         import syntax.tests.four_way_corpus.{{four_way_corpus_checksum}};\n\
         import syntax.tests.four_way_format.{{four_way_format_checksum}};\n\
         import syntax.tests.four_way_format_ast.{{four_way_format_ast_checksum}};\n\
         \n\
         aggregate_format_tag() -> int = 0;\n",
        PROBE_ENTRIES.join(", "),
    );
    let (_tmp, entry) = stage_workspace("aggregate_fmt_check", &combined)?;
    check_linked(&link_entry(&entry)?, &mut Interner::new(), "aggregate_fmt");
    reach::check_format_reachability(&units, &root)
}

#[test]
fn differential_standard_formatter_legacy_and_dot_assign() -> TestRes {
    let j = shared_probe()?;
    for src in inputs::LEGACY_MODULES {
        let got = j.call("probe_format_module", &[s(src)])?;
        assert_eq!(
            got.as_str()?,
            rust_oracle::rust_format_module(src, None),
            "format_module: {src}"
        );
        let got_m = j.call(
            "probe_format_module_with_mode",
            &[s(src), Value::Bool(false)],
        )?;
        assert_eq!(
            got_m.as_str()?,
            rust_oracle::rust_format_module(src, Some(SyntaxMode::Legacy)),
            "format_module_with_mode(Legacy): {src}"
        );
    }
    for src in inputs::DOT_ASSIGN_MODULES {
        let got = j.call(
            "probe_format_module_with_mode",
            &[s(src), Value::Bool(true)],
        )?;
        assert_eq!(
            got.as_str()?,
            rust_oracle::rust_format_module(src, Some(SyntaxMode::DotAssign)),
            "format_module_with_mode(DotAssign): {src}"
        );
    }
    for src in inputs::EXPRS {
        let g1 = j.call("probe_format_expr", &[s(src)])?;
        assert_eq!(
            g1.as_str()?,
            rust_oracle::rust_format_expr(src, None),
            "format_expr: {src}"
        );
        for (dot, mode) in [(false, SyntaxMode::Legacy), (true, SyntaxMode::DotAssign)] {
            let gm = j.call("probe_format_expr_with_mode", &[s(src), Value::Bool(dot)])?;
            assert_eq!(
                gm.as_str()?,
                rust_oracle::rust_format_expr(src, Some(mode)),
                "expr {mode:?}: {src}"
            );
        }
        for is_lhs in [true, false] {
            let gp = j.call(
                "probe_infix_operand_needs_parens",
                &[s(src), Value::Bool(is_lhs)],
            )?;
            assert_eq!(
                gp.as_bool()?,
                rust_oracle::rust_infix_operand_needs_parens(src, is_lhs),
                "infix_operand_needs_parens({is_lhs}): {src}"
            );
        }
    }
    for src in inputs::TYPES {
        let gt = j.call("probe_format_type", &[s(src)])?;
        assert_eq!(
            gt.as_str()?,
            rust_oracle::rust_format_type(src),
            "format_type: {src}"
        );
    }
    for src in inputs::PATS {
        let gp = j.call("probe_format_pat", &[s(src)])?;
        assert_eq!(
            gp.as_str()?,
            rust_oracle::rust_format_pat(src),
            "format_pat: {src}"
        );
    }
    for src in inputs::STMT_BLOCKS {
        for use_mode in [false, true] {
            for (dot, mode) in [(false, SyntaxMode::Legacy), (true, SyntaxMode::DotAssign)] {
                let gs = j.call(
                    "probe_format_stmt",
                    &[s(src), Value::Bool(use_mode), Value::Bool(dot)],
                )?;
                assert_eq!(
                    gs.as_str()?,
                    rust_oracle::rust_format_stmt(src, use_mode, mode),
                    "format_stmt({use_mode}, {mode:?}): {src}"
                );
            }
        }
    }
    Ok(())
}

fn unpack_canon_tuple(res: &harness::ProbeResult) -> Result<(bool, String, bool), Box<dyn Error>> {
    let xs = res.as_tuple()?;
    let (Some(Value::Bool(ok)), Some(Value::Str(text)), Some(Value::Bool(changed))) =
        (xs.first(), xs.get(1), xs.get(2))
    else {
        return Err(format!("unexpected canon tuple: {xs:?}").into());
    };
    Ok((*ok, text.clone(), *changed))
}

#[test]
fn differential_canonical_formatter_and_idempotence() -> TestRes {
    let j = shared_probe()?;
    let mut legacy_cases: Vec<(String, String)> = inputs::LEGACY_MODULES
        .iter()
        .enumerate()
        .map(|(i, t)| (format!("legacy_{i}"), (*t).to_owned()))
        .collect();
    legacy_cases.extend(inputs::budget(inputs::zed_sources("zed/corpus")?, 14_000));
    for (tag, src) in &legacy_cases {
        let z1 = unpack_canon_tuple(&j.call("probe_format_source_canonical", &[s(src)])?)?;
        let r1 = rust_oracle::rust_format_source_canonical(src, None, None);
        assert_eq!(z1, r1, "[{tag}] format_source_canonical mismatch");
        if z1.0 {
            let z2 = unpack_canon_tuple(&j.call("probe_format_source_canonical", &[s(&z1.1)])?)?;
            assert_eq!(
                z2,
                (true, z1.1.clone(), false),
                "[{tag}] legacy idempotence failed"
            );
        }
        let zm = j.call(
            "probe_format_module_canonical",
            &[s(src), Value::Bool(false), Value::Bool(false)],
        )?;
        assert_eq!(
            zm.as_str()?,
            rust_oracle::rust_format_module_canonical(src, SyntaxMode::Legacy, false),
            "[{tag}] format_module_canonical"
        );
    }

    let mut dot_cases: Vec<(String, String)> = inputs::DOT_ASSIGN_MODULES
        .iter()
        .enumerate()
        .map(|(i, t)| (format!("dot_{i}"), (*t).to_owned()))
        .collect();
    dot_cases.extend(inputs::budget(inputs::zed_sources("zed/corpus")?, 14_000));
    dot_cases.extend(inputs::budget(
        inputs::zed_sources("zed/selfhost/span")?,
        10_000,
    ));
    dot_cases.extend(inputs::budget(
        inputs::zed_sources("zed/selfhost/syntax/format")?,
        14_000,
    ));
    for (tag, src) in &dot_cases {
        let z1 = unpack_canon_tuple(&j.call(
            "probe_format_source_canonical_with_mode",
            &[s(src), Value::Bool(true)],
        )?)?;
        let r1 = rust_oracle::rust_format_source_canonical(src, Some(SyntaxMode::DotAssign), None);
        assert_eq!(
            z1, r1,
            "[{tag}] format_source_canonical_with_mode(DotAssign) mismatch"
        );
        if z1.0 {
            let z2 = unpack_canon_tuple(&j.call(
                "probe_format_source_canonical_with_mode",
                &[s(&z1.1), Value::Bool(true)],
            )?)?;
            assert_eq!(
                z2,
                (true, z1.1.clone(), false),
                "[{tag}] DotAssign idempotence failed"
            );
        }
        let zm = j.call(
            "probe_format_module_canonical",
            &[s(src), Value::Bool(true), Value::Bool(true)],
        )?;
        assert_eq!(
            zm.as_str()?,
            rust_oracle::rust_format_module_canonical(src, SyntaxMode::DotAssign, true),
            "[{tag}] format_module_canonical_with_mode"
        );
    }

    // Custom narrow width + error/verify cases.
    let narrow_src = inputs::DOT_ASSIGN_MODULES[9];
    let zn = unpack_canon_tuple(&j.call(
        "probe_format_source_canonical_with_options",
        &[s(narrow_src), Value::Bool(true), Value::Int(50i64.into())],
    )?)?;
    let rn = rust_oracle::rust_format_source_canonical(
        narrow_src,
        Some(SyntaxMode::DotAssign),
        Some(50),
    );
    assert_eq!(zn, rn, "narrow line_width=50 mismatch");

    let parse_err_src = "f(x: int) = +;";
    let zerr = unpack_canon_tuple(&j.call("probe_format_source_canonical", &[s(parse_err_src)])?)?;
    let rerr = rust_oracle::rust_format_source_canonical(parse_err_src, None, None);
    assert_eq!(zerr, rerr, "parse error canonical display mismatch");

    let verify_pairs = [
        ("f(x: int) -> int = x + 1;\n", "f(x: int) -> int = x + 1;\n"),
        ("f(x: int) = +;", "f(x: int) -> int = 1;\n"),
        ("f(x: int) -> int = 1;\n", "f(x: int) = +;"),
        ("f(x: int) -> int = x + 1;\n", "f(x: int) -> int = x + 2;\n"),
        (
            "// a\nf(x: int) -> int = x;\n",
            "f(x: int) -> int = x;\n// a\n",
        ),
    ];
    for (orig, cand) in verify_pairs {
        let got = j.call("probe_verify_formatted_ast_equality", &[s(orig), s(cand)])?;
        assert_eq!(
            got.as_str()?,
            rust_oracle::rust_verify_formatted_ast_equality(orig, cand),
            "verify_formatted_ast_equality({orig:?}, {cand:?})"
        );
    }
    eprintln!(
        "[format_diff] checked {} legacy + {} dotAssign canonical sources + idempotence",
        legacy_cases.len(),
        dot_cases.len()
    );
    Ok(())
}

#[test]
fn differential_comment_reflow_cursor_doc_and_trivia() -> TestRes {
    let j = shared_probe()?;
    for &(prefix, lines, indent, width) in inputs::REFLOW_BLOCK_CASES {
        let want = reflow_comment_block(prefix, lines, indent, width);
        let got = j.call(
            "probe_reflow_comment_block",
            &[
                s(prefix),
                str_array(lines),
                Value::Int(i64::try_from(indent)?.into()),
                Value::Int(i64::try_from(width)?.into()),
            ],
        )?;
        let got_lines: Vec<String> = got
            .as_tuple()?
            .iter()
            .map(|v| match v {
                Value::Str(t) => Ok(t.clone()),
                other => Err(format!("expected Str, got {other:?}")),
            })
            .collect::<Result<_, _>>()?;
        assert_eq!(
            got_lines, want,
            "reflow_comment_block({prefix}, {indent}, {width})"
        );
    }

    for &(src, line, col, width) in inputs::REFLOW_CURSOR_CASES {
        let want = reflow_comment_at_cursor(src, line, col, width);
        let got = j.call(
            "probe_reflow_comment_at_cursor",
            &[
                s(src),
                Value::Int(i64::try_from(line)?.into()),
                Value::Int(i64::try_from(col)?.into()),
                Value::Int(i64::try_from(width)?.into()),
            ],
        )?;
        match (&want, &got.val) {
            (None, Value::Atom { name, payload }) => {
                assert_eq!(got.sym_name(*name), "none");
                assert!(payload.is_empty());
            }
            (Some(w), Value::Record(rec)) => {
                let mut map = std::collections::BTreeMap::new();
                for (k, v) in rec {
                    map.insert(got.sym_name(*k), v);
                }
                assert_eq!(
                    map.get("replacement"),
                    Some(&&Value::Str(w.replacement.clone()))
                );
                assert_eq!(
                    map.get("start_line"),
                    Some(&&Value::Int(i64::try_from(w.start_line)?.into()))
                );
                assert_eq!(
                    map.get("end_line_exclusive"),
                    Some(&&Value::Int(i64::try_from(w.end_line_exclusive)?.into()))
                );
                assert_eq!(
                    map.get("new_cursor_line"),
                    Some(&&Value::Int(i64::try_from(w.new_cursor_line)?.into()))
                );
                assert_eq!(
                    map.get("new_cursor_col"),
                    Some(&&Value::Int(i64::try_from(w.new_cursor_col)?.into()))
                );
            }
            other => return Err(format!("cursor reflow mismatch: {other:?}").into()),
        }
    }

    for width in [0usize, 14, 110] {
        let got = j.call(
            "probe_doc_render_sample",
            &[Value::Int(i64::try_from(width)?.into())],
        )?;
        assert_eq!(got.as_str()?, rust_oracle::rust_doc_render_sample(width));
    }

    let opts = j.call("probe_options_summary", &[])?;
    assert_eq!(
        opts.as_tuple()?,
        &[
            Value::Int(110i64.into()),
            Value::Int(110i64.into()),
            Value::Int(110i64.into()),
        ]
    );

    let trivia_src = "// head\n\nf(x: int) -> int = x; // end\n";
    let triv = j.call(
        "probe_trivia_summary",
        &[
            s(trivia_src),
            Value::Int(7i64.into()),
            Value::Int(10i64.into()),
        ],
    )?;
    let txs = triv.as_tuple()?;
    assert_eq!(txs.first(), Some(&Value::Int(4i64.into())));
    assert_eq!(txs.get(1), Some(&Value::Bool(true)));
    assert_eq!(txs.get(2), Some(&Value::Bool(false)));
    Ok(())
}

#[test]
fn differential_corpus_live_snapshot_and_all_errors() -> TestRes {
    let j = shared_probe()?;
    let corpus_dir = repo_root().join("zed/corpus");
    let rust_m = load_corpus(&corpus_dir)?;
    let rust_lex = rust_m.smoke_lex_all()?;
    let mut parse_it = Interner::new();
    let rust_parse1 = rust_m.smoke_parse_entry(1, &mut parse_it)?;
    let snap = inputs::snapshot_disk_corpus(&corpus_dir, "corpus")?;

    let got = j.call(
        "probe_corpus_load_and_verify",
        &[
            s("corpus"),
            string_vec_array(&snap.dir_keys),
            string_vec_array(&snap.dir_vals),
            string_vec_array(&snap.file_keys),
            string_vec_array(&snap.file_vals),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            Value::Int(1i64.into()),
            s(rust_m.by_number(1).map(|e| e.slug.as_str()).unwrap_or("")),
            Value::Int(0i64.into()),
        ],
    )?;
    let xs = got.as_tuple()?;
    let slug1 = rust_m
        .by_number(1)
        .map(|e| e.slug.clone())
        .unwrap_or_default();
    let main1 = rust_m
        .get_slug(&slug1)
        .and_then(|e| e.layout.main_file().strip_prefix(&corpus_dir).ok())
        .map(|p| format!("corpus/{}", p.to_string_lossy().replace('\\', "/")))
        .unwrap_or_default();
    let l0_pkg = i64::try_from(rust_m.entries_at_layer(0).len())?
        + i64::try_from(rust_oracle::count_packages(&rust_m))? * 1000;
    assert_eq!(xs.first(), Some(&Value::Int(31i64.into())));
    assert_eq!(
        xs.get(1),
        Some(&Value::Int(i64::try_from(rust_m.entries.len())?.into()))
    );
    assert_eq!(
        xs.get(2),
        Some(&Value::Int(i64::try_from(rust_lex.file_count)?.into()))
    );
    assert_eq!(
        xs.get(3),
        Some(&Value::Int(i64::try_from(rust_lex.token_count)?.into()))
    );
    assert_eq!(xs.get(4), Some(&Value::Str(slug1)));
    assert_eq!(xs.get(5), Some(&Value::Str(main1)));
    assert_eq!(xs.get(6), Some(&Value::Int(l0_pkg.into())));
    assert_eq!(
        xs.get(7),
        Some(&Value::Int(i64::try_from(rust_parse1.errors.len())?.into()))
    );

    // Exercise all error variants against Rust `CorpusError::to_string()`.
    let err_io = j.call(
        "probe_corpus_load_and_verify",
        &[
            s("missing_dir"),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&["missing_dir"]),
            str_array(&["permission denied"]),
            Value::Int(1i64.into()),
            s("a"),
            Value::Int(0i64.into()),
        ],
    )?;
    assert_eq!(
        err_io.as_str()?,
        "failed to read corpus path `missing_dir`: permission denied"
    );

    let err_inc = j.call(
        "probe_corpus_load_and_verify",
        &[
            s("c"),
            str_array(&["c"]),
            str_array(&[""]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            Value::Int(1i64.into()),
            s("a"),
            Value::Int(0i64.into()),
        ],
    )?;
    assert_eq!(
        err_inc.as_str()?,
        CorpusError::IncompleteCorpus {
            expected: 31,
            found: 0
        }
        .to_string()
    );

    let err_dup = j.call(
        "probe_corpus_load_and_verify",
        &[
            s("c"),
            str_array(&["c"]),
            str_array(&["c/01-a.zed\nc/01-b.zed"]),
            str_array(&["c/01-a.zed", "c/01-b.zed"]),
            str_array(&["", ""]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            str_array(&[]),
            Value::Int(1i64.into()),
            s("a"),
            Value::Int(0i64.into()),
        ],
    )?;
    assert_eq!(
        err_dup.as_str()?,
        CorpusError::DuplicateNumber { number: 1 }.to_string()
    );

    let h = j.call(
        "probe_corpus_helpers",
        &[s("05-demo"), s("// bad header\n"), s("x.zed")],
    )?;
    let hxs = h.as_tuple()?;
    assert_eq!(hxs.first(), Some(&Value::Int((-95i64).into())));
    assert_eq!(
        hxs.get(1),
        Some(&Value::Str(
            CorpusError::InvalidLayerHeader {
                path: PathBuf::from("x.zed")
            }
            .to_string()
        ))
    );
    assert_eq!(hxs.get(2), Some(&Value::Int(2i64.into())));
    Ok(())
}

fn run_four_way_and_audit(tag: &str, entry_src: &str, expected: &str, full_audit: bool) -> TestRes {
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
    assert_eq!(
        rep.aot_canonical, expected,
        "[{tag}] Rust vs Zed 4-way mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[4way-fmt] {tag}: {} B (< 1 MB), out={}",
        rep.aot_size_bytes, rep.aot_canonical
    );
    if !full_audit {
        return Ok(());
    }
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(
        &unit,
        &RunConfig {
            opt_level: OptLevel::Fast,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0);
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf(tag, &fs::read(&built.binary.path)?)
}

const FOUR_WAY_REFLOW_BLOCK: &str =
    "This is a long doc paragraph that wraps cleanly across lines with `code` and [link](url).";
const FOUR_WAY_REFLOW_QUOTE: &str = "> Quoted commentary inside a blockquote that reflows smoothly at fifty columns.\n> Second quoted line.";
const FOUR_WAY_FORMAT_SRC: &str = "// doc comment\nf(x: int, y: int) -> int {\n  .a = x + y * 2;\n  if a > 0 { a } else { -a }\n}\n";

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    let reflow_entry = format!(
        "//! 4-way reflow probe.\n\
         import syntax.tests.four_way_reflow.{{four_way_reflow_checksum}};\n\
         main() -> int = four_way_reflow_checksum({FOUR_WAY_REFLOW_BLOCK:?}, {FOUR_WAY_REFLOW_QUOTE:?});\n"
    );
    run_four_way_and_audit(
        "r8_fmt_4way_reflow",
        &reflow_entry,
        &format!(
            "int:{}",
            rust_oracle::rust_four_way_reflow_checksum(
                FOUR_WAY_REFLOW_BLOCK,
                FOUR_WAY_REFLOW_QUOTE
            )
        ),
        true,
    )?;

    let corpus_entry = "//! 4-way corpus loader probe.\n\
         import syntax.tests.four_way_corpus.{four_way_corpus_checksum};\n\
         main() -> int = four_way_corpus_checksum();\n";
    let corpus_tmp = TempDirGuard::new("rust_4way_corpus")?;
    let corpus_want = rust_oracle::rust_four_way_corpus_checksum(corpus_tmp.path())?;
    run_four_way_and_audit(
        "r8_fmt_4way_corpus",
        corpus_entry,
        &format!("int:{corpus_want}"),
        false,
    )?;

    let fmt_ast_entry = "//! 4-way zero-parser AST formatter probe.\n\
         import syntax.tests.four_way_format_ast.{four_way_format_ast_checksum};\n\
         main() -> int = four_way_format_ast_checksum();\n";
    let fmt_ast_want = rust_oracle::rust_four_way_format_ast_checksum();
    run_four_way_and_audit(
        "r8_fmt_4way_format_ast",
        fmt_ast_entry,
        &format!("int:{fmt_ast_want}"),
        true,
    )?;

    // Also verify the full canonical + idempotence + standard formatter on FOUR_WAY_FORMAT_SRC via the
    // shared JIT harness (which enforces `live_objects() == 0` on every call).
    let probe = shared_probe()?;
    let rust_canon = rust_oracle::rust_format_source_canonical(
        FOUR_WAY_FORMAT_SRC,
        Some(SyntaxMode::DotAssign),
        None,
    );
    let zed_canon = unpack_canon_tuple(&probe.call(
        "probe_format_source_canonical_with_mode",
        &[s(FOUR_WAY_FORMAT_SRC), Value::Bool(true)],
    )?)?;
    assert_eq!(zed_canon, rust_canon);
    let zed_idem = unpack_canon_tuple(&probe.call(
        "probe_format_source_canonical_with_mode",
        &[s(&zed_canon.1), Value::Bool(true)],
    )?)?;
    assert_eq!(zed_idem, (true, zed_canon.1.clone(), false));
    let got_std = probe.call(
        "probe_format_module_with_mode",
        &[s(FOUR_WAY_FORMAT_SRC), Value::Bool(true)],
    )?;
    assert_eq!(
        got_std.as_str()?,
        rust_oracle::rust_format_module(FOUR_WAY_FORMAT_SRC, Some(SyntaxMode::DotAssign))
    );
    Ok(())
}

fn run_mutant_must_diverge(
    tag: &str,
    entry_src: &str,
    rel_file: &str,
    site: &str,
    replacement: &str,
    want: &str,
) -> TestRes {
    let (tmp, entry) = stage_workspace(tag, entry_src)?;
    let path = tmp.path().join(rel_file);
    let orig = fs::read_to_string(&path)?;
    assert_eq!(
        orig.matches(site).count(),
        1,
        "[{tag}] mutation site changed"
    );
    fs::write(&path, orig.replace(site, replacement))?;
    let unit = compile_source_with_mode(
        tag,
        &link_entry(&entry)?,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] mutant must still compile:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(
        &unit,
        &RunConfig {
            opt_level: OptLevel::Fast,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_ne!(
        out.canonical, want,
        "[{tag}] mutation MUST change differential output"
    );
    Ok(())
}

#[test]
fn negative_controls_reject_mutated_formatter_reflow_and_corpus() -> TestRes {
    // 1. Mutate reflow wrap width math so differential check MUST fail.
    let reflow_entry = format!(
        "//! Mutant reflow probe.\n\
         import syntax.tests.four_way_reflow.{{four_way_reflow_checksum}};\n\
         main() -> int = four_way_reflow_checksum({FOUR_WAY_REFLOW_BLOCK:?}, {FOUR_WAY_REFLOW_QUOTE:?});\n"
    );
    let want_reflow = format!(
        "int:{}",
        rust_oracle::rust_four_way_reflow_checksum(FOUR_WAY_REFLOW_BLOCK, FOUR_WAY_REFLOW_QUOTE)
    );
    run_mutant_must_diverge(
        "mutant_reflow",
        &reflow_entry,
        "syntax/format/comment_reflow_wrap.zed",
        "else if cur_w + 1 + tw <= avail {",
        "else if cur_w + 15 + tw <= avail {",
        &want_reflow,
    )?;

    // 2. Mutate corpus expected count so differential check MUST fail.
    let corpus_entry = "//! Mutant corpus probe.\n\
         import syntax.tests.four_way_corpus.{four_way_corpus_checksum};\n\
         main() -> int = four_way_corpus_checksum();\n";
    let corpus_tmp = TempDirGuard::new("rust_mutant_corpus")?;
    let want_corpus = format!(
        "int:{}",
        rust_oracle::rust_four_way_corpus_checksum(corpus_tmp.path())?
    );
    run_mutant_must_diverge(
        "mutant_corpus",
        corpus_entry,
        "syntax/corpus.zed",
        "expected_corpus_count() -> int = 31;",
        "expected_corpus_count() -> int = 30;",
        &want_corpus,
    )?;

    // 3. Mutate DocArena indent width so formatter layout output MUST diverge from Rust.
    let doc_entry = "//! Mutant DocArena layout probe.\n\
         import syntax.format.doc.{\n\
           canon_indent_width, doc_arena_new, doc_blank_line, doc_comment_reflow, doc_concat,\n\
           doc_group, doc_hard_line, doc_if_break, doc_line, doc_nest, doc_soft_line, doc_text,\n\
         };\n\
         import syntax.format.doc_render.{doc_render};\n\
         main() -> int {\n\
           a0 = doc_arena_new();\n\
           (a1, t_open) = doc_text(a0, \"call(\");\n\
           (a2, t_close) = doc_text(a1, \")\");\n\
           (a3, t_a) = doc_text(a2, \"alpha,\");\n\
           (a4, t_b) = doc_text(a3, \"beta\");\n\
           (a5, t_c) = doc_text(a4, \",\");\n\
           (a6, trail) = doc_if_break(a5, t_c, a5.empty_id);\n\
           sl = doc_soft_line(a6);\n\
           ln = doc_line(a6);\n\
           (a7, inner) = doc_concat(a6, [sl, t_a, ln, t_b, trail]);\n\
           (a8, nested) = doc_nest(a7, canon_indent_width(), inner);\n\
           (a9, body) = doc_concat(a8, [t_open, nested, sl, t_close]);\n\
           (a10, grp) = doc_group(a9, body);\n\
           (a11, cmt) = doc_comment_reflow(a10, \"//\", \"hello world\");\n\
           bl = doc_blank_line(a11);\n\
           hl = doc_hard_line(a11);\n\
           (a12, root) = doc_concat(a11, [cmt, bl, grp, hl]);\n\
           doc_render(a12, root, 8).byte_len\n\
         }\n";
    let want_doc = format!("int:{}", rust_oracle::rust_doc_render_sample(8).len());
    run_mutant_must_diverge(
        "mutant_doc_fmt",
        doc_entry,
        "syntax/format/doc.zed",
        "canon_indent_width() -> int = 2;",
        "canon_indent_width() -> int = 4;",
        &want_doc,
    )?;

    // 4. Mutate formatter precedence table so AST formatter analysis MUST diverge from Rust.
    let prec_entry = "//! Mutant formatter precedence probe.\n\
         import syntax.tests.four_way_format_ast.{four_way_format_ast_checksum};\n\
         main() -> int = four_way_format_ast_checksum();\n";
    let want_prec = format!("int:{}", rust_oracle::rust_four_way_format_ast_checksum());
    run_mutant_must_diverge(
        "mutant_prec",
        prec_entry,
        "syntax/format/prec_const.zed",
        "prec_add() -> int = 16;",
        "prec_add() -> int = 17;",
        &want_prec,
    )
}
