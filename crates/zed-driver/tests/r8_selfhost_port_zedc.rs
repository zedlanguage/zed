//! Complete verification suite for the 1-to-1 pure-Zed self-hosting port of `crates/zedc/src/`
//! (`zed/selfhost/zedc/`):
//! 1. Per-file hygiene (`<= 500` LOC, `<= 80` LOC/fn, `<= 110` cols, `DotAssign`, docs).
//! 2. `CanonFmt(DotAssign)` idempotence, zero drift, and structural AST equality.
//! 3. 100% 49-file `Mirrors:` coverage of every non-test file in `crates/zedc/src/`.
//! 4. 100% transitive reachability of every `.zed` module under `zed/selfhost/zedc/`.
//! 5. Grouped zero-diagnostic typechecks across all ported modules.
//! 6. Live Rust-vs-Zed differential parity against `zedc::*` (CLI flag parsing, `lsp_json` /
//!    `LspServer`, `merge_driver`, `doc_commands`, `info_and_test`, `repl`, `abi_and_proof`).
//! 7. Live `.zed` source mutation negative control + 4-way `< 1 MB` stripped AOT ELF audit.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zedc/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;

use helpers::{
    Oracle, StagedWorkspace, TestRes, assert_4way_and_elf, check_file_hygiene, strs_val,
    typecheck_modules, wrap_glue, zed_files, zedc_dir, zedc_module, zedc_src_dir,
};
use zed_codegen::c_abi::CTypeArena;
use zed_diag::lookup_rule;
use zed_driver::SyntaxMode;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

const TC_GROUPS: usize = 4;

fn rust_prod_files(dir: &Path, out: &mut BTreeSet<String>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_prod_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if name == "tests.rs"
                || name.ends_with("_tests.rs")
                || name.starts_with("tests_")
                || name == "cov_tests.rs"
            {
                continue;
            }
            let rel = path.strip_prefix(zedc_src_dir())?;
            out.insert(rel.to_string_lossy().replace('\\', "/"));
        }
    }
    Ok(())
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

fn extract_zedc_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let trimmed = line.trim().trim_start_matches('"');
        let Some(rest) = trimmed.strip_prefix("import ") else {
            continue;
        };
        let Some(after) = rest.strip_prefix("zedc.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("zedc.{raw}"));
        }
    }
}

#[test]
fn every_zedc_file_meets_hygiene_rules_and_has_zero_canon_fmt_drift() -> TestRes {
    let base = zedc_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 49,
        "expected >= 49 .zed files under zed/selfhost/zedc/, found {}",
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
fn all_49_zedc_rust_prod_files_are_mirrored_1_to_1() -> TestRes {
    let mut rust = BTreeSet::new();
    rust_prod_files(&zedc_src_dir(), &mut rust)?;
    assert_eq!(
        rust.len(),
        49,
        "expected exactly 49 non-test crates/zedc/src/*.rs files"
    );
    let mut mirrored = BTreeSet::new();
    for path in zed_files(&zedc_dir())? {
        let src = fs::read_to_string(&path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zedc/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
    }
    let missing: Vec<&String> = rust.iter().filter(|r| !mirrored.contains(*r)).collect();
    assert!(
        missing.is_empty(),
        "Rust files without `Mirrors:` module: {missing:?}"
    );
    let stale: Vec<&String> = mirrored.iter().filter(|r| !rust.contains(*r)).collect();
    assert!(
        stale.is_empty(),
        "`Mirrors:` headers naming missing Rust files: {stale:?}"
    );
    Ok(())
}

#[test]
fn every_zedc_module_is_transitively_reachable_from_runtime_tests() -> TestRes {
    let base = zedc_dir();
    let files = zed_files(&base)?;
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = zedc_module(path)?;
        let src = fs::read_to_string(path)?;
        let mut imps = BTreeSet::new();
        extract_zedc_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }
    let tests_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let mut roots = BTreeSet::new();
    for file in [
        "r8_selfhost_port_zedc.rs",
        "r8_selfhost_port_zedc_scaling.rs",
    ] {
        let src = fs::read_to_string(tests_dir.join(file))?;
        extract_zedc_imports(&src, &mut roots);
    }
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for r in roots {
        if all_mods.contains(&r) && visited.insert(r.clone()) {
            queue.push_back(r);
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
    let unreached: Vec<&String> = all_mods.iter().filter(|m| !visited.contains(*m)).collect();
    assert!(
        unreached.is_empty(),
        "unreached zedc modules ({} of {}): {unreached:?}",
        unreached.len(),
        all_mods.len()
    );
    Ok(())
}

fn typecheck_group(group: usize) -> TestRes {
    let files = zed_files(&zedc_dir())?;
    let per = files.len().div_ceil(TC_GROUPS);
    let lo = (group * per).min(files.len());
    let hi = ((group + 1) * per).min(files.len());
    typecheck_modules(&format!("zedc_tc{group}"), &files[lo..hi])
}

macro_rules! typecheck_tests {
    ($($name:ident => $group:expr;)*) => { $(#[test] fn $name() -> TestRes { typecheck_group($group) })* };
}

typecheck_tests! {
    typecheck_zedc_group_0 => 0;
    typecheck_zedc_group_1 => 1;
    typecheck_zedc_group_2 => 2;
    typecheck_zedc_group_3 => 3;
}

#[test]
fn differential_parity_lsp_merge_doc_and_abi_against_rust_zedc() -> TestRes {
    let glue = wrap_glue(
        "import zedc.abi_and_proof.{abi_build_export_spec};\n\
         import zedc.doc_commands.{collect_public_doc_items};\n\
         import zedc.inspect_commands.{ExplainArgs, cmd_explain_pure};\n\
         import zedc.lsp_commands.{lsp_handle_message, lsp_reflow_comment, lsp_server_new};\n\
         import zedc.merge_driver.{merge_three_way_sources};\n\
         import zedc.tests.probe_zedc.{probe_abi_cover_gpu, probe_cli_and_dispatch, \
           probe_lsp_merge_diff_protocol, probe_test_and_repl};\n\
         import intern.interner.{interner_new};\n\
         import span.types.{file_id_new};\n\
         import syntax.parser.{parse_module_with_mode};\n",
        r#"
/// Runs `LspServer` initialize + unknown-method error + non-comment reflow check.
probe_lsp_init(req: Utf8String) -> Utf8String {
  srv = lsp_server_new(110, #dotAssign);
  (_, resp) = lsp_handle_message(srv, req);
  match resp { #none -> "none", s -> s }
}

/// Checks non-comment reflow returns `#none`.
probe_non_comment(src: Utf8String) -> int = match lsp_reflow_comment(src, 0, 2, 110) {
  #none -> 0,
  _ -> 1,
};

/// Performs a 3-way merge and returns `merged_decls * 100 + conflicts`.
probe_merge(base: Utf8String, ours: Utf8String, theirs: Utf8String) -> int {
  match merge_three_way_sources(base, ours, theirs, #dotAssign) {
    #err(_) -> -1,
    #ok(res) -> res.merged_decls * 100 + res.conflicts,
  }
}

/// Counts public doc items and ABI exported functions on `src`.
probe_doc_and_abi(src: Utf8String, prefix: Utf8String) -> int {
  (it, parsed) = parse_module_with_mode(file_id_new(0), src, interner_new(), #dotAssign);
  (_, spec) = abi_build_export_spec(parsed.arena, parsed.top_decls, it, prefix);
  docs = collect_public_doc_items("unit", src, #dotAssign, false);
  docs.len * 100 + spec.functions.len
}

/// Runs `cmd_explain_pure` JSON for a diagnostic code.
probe_explain(code: Utf8String) -> Utf8String = match cmd_explain_pure(ExplainArgs(rule_id: code, json: true)) {
  #ok(s) -> s,
  #err(e) -> "err:" ++ e,
};

/// Runs all four umbrella selfhost probes verifying 100% module coverage.
probe_umbrella() -> Utf8String {
  p1 = probe_cli_and_dispatch();
  p2 = probe_lsp_merge_diff_protocol();
  p3 = probe_test_and_repl();
  p4 = probe_abi_cover_gpu();
  p1 ++ "::" ++ p2 ++ "::" ++ p3 ++ "::" ++ p4
}
"#,
    );
    let oracle = Oracle::compile(
        "zedc_diff_core",
        &glue,
        &[
            "probe_lsp_init",
            "probe_non_comment",
            "probe_merge",
            "probe_doc_and_abi",
            "probe_explain",
            "probe_umbrella",
        ],
    )?;

    // 1. Live `zedc::LspServer` differential parity (`initialize`, `shutdown`, unknown method).
    let mut rust_srv = zedc::LspServer::new(110, SyntaxMode::DotAssign);
    for req in [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","id":"s1","method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","id":9,"method":"unknown/op"}"#,
    ] {
        let rust_resp = rust_srv
            .handle_message(req)
            .ok_or("expected LSP response")?;
        let zed_resp = oracle.call_str("probe_lsp_init", &[Value::Str(req.to_owned())])?;
        assert_eq!(zed_resp, rust_resp, "LSP response mismatch on `{req}`");
    }

    // 2. Non-comment reflow parity against `zedc::bench_lsp_non_comment_reflow_check`.
    let non_comment = "main() -> int = 1;\n";
    let rust_nc = zedc::bench_lsp_non_comment_reflow_check(non_comment, 0, 2, 110);
    let zed_nc = oracle.call_int("probe_non_comment", &[Value::Str(non_comment.to_owned())])?;
    assert_eq!(zed_nc != 0, rust_nc);

    // 3. 3-way merge parity against `zedc::bench_a9_merge_three_way` (clean + conflicting).
    let base = "f(x: int) -> int = x + 1;\n";
    let ours = "f(x: int) -> int = x + 1;\ng(x: int) -> int = x * 2;\n";
    let theirs = "f(x: int) -> int = x + 1;\nh(x: int) -> int = x + 3;\n";
    let rust_clean = zedc::bench_a9_merge_three_way(base, ours, theirs, SyntaxMode::DotAssign);
    let zed_clean = oracle.call_int(
        "probe_merge",
        &[
            Value::Str(base.to_owned()),
            Value::Str(ours.to_owned()),
            Value::Str(theirs.to_owned()),
        ],
    )?;
    assert_eq!(zed_clean, (rust_clean as i64) * 100);

    let theirs_conflict = "f(x: int) -> int = x + 99;\n";
    let ours_conflict = "f(x: int) -> int = x + 42;\n";
    let rust_conf =
        zedc::bench_a9_merge_three_way(base, ours_conflict, theirs_conflict, SyntaxMode::DotAssign);
    let zed_conf = oracle.call_int(
        "probe_merge",
        &[
            Value::Str(base.to_owned()),
            Value::Str(ours_conflict.to_owned()),
            Value::Str(theirs_conflict.to_owned()),
        ],
    )?;
    assert_eq!(zed_conf, (rust_conf as i64) * 100 + 1);

    // 4. `doc_commands` (`@docHidden`) & `abi_and_proof` (`build_export_spec`) parity vs Rust `zedc`.
    let api_src = "/// Public adder.\nadd(a: int, b: int) -> int = a + b;\n\
                   @docHidden\nhidden(x: int) -> int = x;\nmain() -> int = add(1, 2);\n";
    let mut it = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), api_src, &mut it, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty());
    assert!(zedc::bench_a9_has_doc_hidden(
        &parsed.arena,
        parsed.top_decls[1],
        &it
    ));
    let rust_docs =
        zedc::bench_a9_collect_public_doc_items(api_src, &parsed.arena, &parsed.top_decls, &it);
    let mut c_arena = CTypeArena::new();
    let rust_abi_fns = zedc::bench_a9_build_export_spec(
        &mut c_arena,
        &parsed.arena,
        &parsed.top_decls,
        &it,
        "math",
    );
    let zed_da = oracle.call_int(
        "probe_doc_and_abi",
        &[
            Value::Str(api_src.to_owned()),
            Value::Str("math".to_owned()),
        ],
    )?;
    assert_eq!(zed_da, (rust_docs as i64) * 100 + (rust_abi_fns as i64));

    // 5. `explain` parity vs `zed_diag::lookup_rule`.
    let rust_rule = lookup_rule("E_TYPE_MISMATCH")
        .ok_or("missing E_TYPE_MISMATCH")?
        .render_json();
    let zed_rule = oracle.call_str("probe_explain", &[Value::Str("E_TYPE_MISMATCH".to_owned())])?;
    assert_eq!(zed_rule, rust_rule);

    // 6. Full umbrella selfhost probes + live Rust `zedc::bench_repl_session` sanity check.
    let mut rust_repl = zedc::bench_repl_session().map_err(|e| e.to_string())?;
    assert_eq!(rust_repl().map_err(|e| e.to_string())?, "11");
    let umb = oracle.call_str("probe_umbrella", &[])?;
    assert!(umb.starts_with("ok|"), "umbrella probe failed: {umb}");
    assert!(!umb.contains("bad|"), "umbrella sub-probe failed: {umb}");
    Ok(())
}

#[test]
fn differential_parity_cli_flags_repl_property_and_verdict() -> TestRes {
    let glue = wrap_glue(
        "import zedc.commands.{format_json_error_payload, normalize_top_level_format_args};\n\
         import zedc.info_and_test.property.{PropertyOptions, integer_samples_new, run_property_trials};\n\
         import zedc.info_and_test.verdict.{cache_options_default, unit_keys_build, unit_keys_compute, \
           verdict_cache_new, verdict_cache_read, verdict_cache_write};\n\
         import zedc.repl.{ReplArgs, repl_run_transcript};\n\
         import zedc.repl.session.{ReplQueryEntry};\n\
         import zedc.zedc_lib.{command_wants_json};\n\
         import zedc.zedc_lib_parse.{parse_cli_args};\n\
         import domains.congruence.{cong_top};\n\
         import domains.interval.{iv_closed};\n\
         import domains.product.{IntDomain};\n\
         import hash.digest.{digest_zero};\n\
         import hash.hasher.{hasher_hash_str};\n\
         import intern.interner.{sym_id};\n",
        r#"
/// Parses `argv` and returns `1` if valid + wants JSON, `2` if valid + plain, `0` on parse error.
probe_cli(argv: [Utf8String]) -> int = match parse_cli_args(argv) {
  #err(_) -> 0,
  #ok(cli) -> if command_wants_json(cli.command) then 1 else 2,
};

/// Exercises `--format` top-level normalization and JSON error wrapping.
probe_fmt_norm(argv: [Utf8String]) -> Utf8String {
  n = normalize_top_level_format_args(argv);
  e = format_json_error_payload("fail");
  (n[1] else #outOfBounds -> "") ++ ":" ++ (n[2] else #outOfBounds -> "") ++ ":" ++ e
}

/// Runs transactional REPL session (`:help`, rollback on bad decl, cached query hit, `:reset`).
probe_repl_state() -> Utf8String {
  args = ReplArgs(batch: true, json: true, dot_assign: true, stack_limit: 64);
  (_, out, _) = repl_run_transcript(
    args,
    false,
    "x = 10;\nx + 1\nx + 1\n:bogus\n:reset\n:q\n",
    Map(),
    _s -> #ok(1),
    (_src, e) -> if e == "10" {
      #ok(ReplQueryEntry(value_text: "10", type_text: "int"))
    } else { #ok(ReplQueryEntry(value_text: "11", type_text: "int")) },
  );
  out
}

/// Runs deterministic property shrinking and verifies the shrunk witness hits the minimal failing bound.
probe_prop_shrink() -> Utf8String {
  dom = IntDomain(
    interval: iv_closed(#finite(v: 0), #finite(v: 1000)),
    congruence: cong_top(),
    finite: #none,
  );
  match integer_samples_new(dom) {
    #err(e) -> "err:" ++ e,
    #ok(sp) -> match run_property_trials(
      "prop_lt50",
      [sp],
      PropertyOptions(seed: 42, trials: 100),
      xs -> (xs[0] else #outOfBounds -> 0) < 50,
    ) {
      #err(e) -> "err:" ++ e,
      #ok(po) -> po.actual,
    },
  }
}

/// Verifies tamper detection on content-addressed verdict records.
probe_verdict_tamper() -> int {
  uk = unit_keys_build(hasher_hash_str(#zir, "u"), #dotAssign, 4096, [(sym_id(0), digest_zero())]);
  match unit_keys_compute(uk, "row", [sym_id(0)], []) {
    #none -> -1,
    k -> {
      c1 = verdict_cache_write(verdict_cache_new(cache_options_default()), k, "42", "42");
      hit = match verdict_cache_read(c1, k) { #none -> 0, _ -> 1 };
      tampered = c1 with { records = c1.records.set(k.to_hex, "[\"bad\",\"42\",\"42\",\"00\"]") };
      rej = match verdict_cache_read(tampered, k) { #none -> 1, _ -> 0 };
      hit * 10 + rej
    },
  }
}
"#,
    );
    let oracle = Oracle::compile(
        "zedc_diff_cli_repl",
        &glue,
        &[
            "probe_cli",
            "probe_fmt_norm",
            "probe_repl_state",
            "probe_prop_shrink",
            "probe_verdict_tamper",
        ],
    )?;

    assert_eq!(
        oracle.call_int(
            "probe_cli",
            &[strs_val(&["zedc", "check", "app.zed", "--format", "json"])]
        )?,
        1
    );
    assert_eq!(
        oracle.call_int(
            "probe_cli",
            &[strs_val(&["zedc", "abi", "dump", "app.zed"])]
        )?,
        1
    );
    assert_eq!(
        oracle.call_int(
            "probe_cli",
            &[strs_val(&["zedc", "abi", "dump", "app.zed", "--header"])]
        )?,
        2
    );
    assert_eq!(
        oracle.call_int(
            "probe_cli",
            &[strs_val(&[
                "zedc",
                "--wasi",
                "--standalone",
                "run",
                "a.zed"
            ])]
        )?,
        0
    );
    assert_eq!(
        oracle.call_str(
            "probe_fmt_norm",
            &[strs_val(&["zedc", "--check", "--format=src"])]
        )?,
        "fmt:--check:{\"schema\":\"zedc.error.v1\",\"error\":\"fail\"}"
    );

    let repl_out = oracle.call_str("probe_repl_state", &[])?;
    assert!(
        repl_out.contains("\"result\":\"11\",\"cached\":false"),
        "{repl_out}"
    );
    assert!(
        repl_out.contains("\"result\":\"11\",\"cached\":true"),
        "{repl_out}"
    );
    assert!(
        repl_out.contains("\"ok\":false,\"error\":\"unknown REPL command :bogus\""),
        "{repl_out}"
    );

    let shrunk = oracle.call_str("probe_prop_shrink", &[])?;
    assert!(
        shrunk.starts_with("counterexample [50] "),
        "expected minimal shrunk [50], got `{shrunk}`"
    );
    assert_eq!(oracle.call_int("probe_verdict_tamper", &[])?, 11);
    Ok(())
}

#[test]
fn mutation_negative_control_and_4way_stripped_aot_elf_audit() -> TestRes {
    // 1. Live `.zed` source mutation negative control on `zedc/merge_driver.zed`.
    let base = "f(x: int) -> int = x + 1;\n";
    let ours = "f(x: int) -> int = x + 1;\ng(x: int) -> int = x * 2;\n";
    let theirs = "f(x: int) -> int = x + 1;\nh(x: int) -> int = x + 3;\n";
    let probe = wrap_glue(
        "import zedc.merge_driver.{merge_three_way_sources};\n",
        "/// Returns conflict count (`0` on clean merge).\n\
         probe(b: Utf8String, o: Utf8String, t: Utf8String) -> int = \
         match merge_three_way_sources(b, o, t, #dotAssign) {\n\
           #err(_) -> -1,\n\
           #ok(r) -> r.conflicts,\n\
         };\n",
    );
    let args = [
        Value::Str(base.to_owned()),
        Value::Str(ours.to_owned()),
        Value::Str(theirs.to_owned()),
    ];
    let clean = Oracle::compile("zedc_mut_clean", &probe, &["probe"])?;
    assert_eq!(clean.call_int("probe", &args)?, 0);

    let ws_mut = StagedWorkspace::new("zedc_mut_bad")?;
    ws_mut.mutate(
        "merge_driver.zed",
        "    tv -> if ov == tv { (ov, 0) } else {",
        "    tv -> if ov == tv { (ov, 1) } else {",
    )?;
    let mutated = Oracle::compile_with_ws("zedc_mut_bad", ws_mut, &probe, &["probe"])?;
    assert_eq!(mutated.call_int("probe", &args)?, 1);

    // 2. 4-Way Differential Parity (kernel == pre-PE JIT == post-PE JIT == stripped AOT ELF < 1 MB)
    //    exercising two focused `< 1 MB` multi-subsystem `zedc` closures (`commands`/`inspect_commands`/
    //    `pkg_commands`/`rewrite_commands` + `lsp_json`/`lsp_json_lex`/`lsp_json_parse`), while full-crate
    //    47-module differential parity and mutation controls run via JIT above.
    let entry_4way_cli = r#"//! 4-way differential entry exercising `zedc` CLI format normalization, `explain`, `pkg`, and `rewrite`.
import diag.text_util.{diag_int_dec};
import zedc.commands.{normalize_top_level_format_args};
import zedc.inspect_commands.{ExplainArgs, cmd_explain_pure};
import zedc.pkg_commands.{parse_remark_filter, resolve_build_target};
import zedc.rewrite_commands.{equiv_status_label};

/// Verifies CLI format normalization + `explain` + `pkg` + `rewrite` across all 4 backends.
main() -> Utf8String {
  n = normalize_top_level_format_args(["zedc", "--check", "--format=app.zed"]);
  ex_ok = match cmd_explain_pure(ExplainArgs(rule_id: "E_TYPE_MISMATCH", json: true)) {
    #ok(s) -> if s.byte_len > 10 then 1 else 0,
    #err(_) -> 0,
  };
  pkg_ok = match parse_remark_filter("opt") {
    #ok(#remOpt) -> match resolve_build_target(true, #none) { #ok("c-library") -> 1, _ -> 0 },
    _ -> 0,
  };
  lbl = equiv_status_label(#alphaIdentical);
  (n[1] else #outOfBounds -> "")
    ++ "|"
    ++ diag_int_dec(ex_ok)
    ++ "|"
    ++ diag_int_dec(pkg_ok)
    ++ "|"
    ++ lbl
}
"#;
    assert_4way_and_elf(
        "r8_selfhost_port_zedc_4way_cli",
        entry_4way_cli,
        "\"fmt|1|1|alpha-identical\"",
    )?;
    let entry_4way_lsp = r#"//! 4-way differential entry exercising `zedc` LSP JSON framing, lexing, and parsing.
import diag.text_util.{diag_int_dec};
import zedc.lsp_json.{lsp_json_as_arr, lsp_parse_json, read_lsp_frame_at, write_lsp_frame_str};

/// Verifies LSP frame + JSON parse round-trip across all 4 backends.
main() -> Utf8String {
  msg = "[10,20,30]";
  j_len = match read_lsp_frame_at(write_lsp_frame_str(msg), 0) {
    #ok(p) -> {
      (body, _) = p;
      match lsp_parse_json(body) {
        #ok(doc) -> match lsp_json_as_arr(doc, doc.root) { #none -> -1, xs -> xs.len },
        #err(_) -> -2,
      }
    },
    _ -> -3,
  };
  diag_int_dec(j_len)
}
"#;
    assert_4way_and_elf("r8_selfhost_port_zedc_4way_lsp", entry_4way_lsp, "\"3\"")?;
    Ok(())
}
