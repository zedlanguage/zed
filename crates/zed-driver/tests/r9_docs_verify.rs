//! End-to-end automated doc-site and reactive-playground verification suite.
#![forbid(unsafe_code)]

#[path = "docs_support/jit.rs"]
mod jit;
#[path = "docs_support/json.rs"]
mod json;
#[path = "docs_support/script_wrap.rs"]
mod script_wrap;
#[path = "docs_support/verify_reactive.rs"]
mod verify_reactive;

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use self::json::{JVal, parse_json};

use zed_check::CheckConfig;
use zed_check::erased::check_unit_erased;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf, find_disallowed_symbols};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, emit_aot_object, inspect_elf64, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format::format_source_canonical_with_mode, parse_module_with_mode};

pub(crate) type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
pub(crate) const SHARED_WAVES: [i64; 5] = [42, 45, 73, 79, 12];
pub(crate) const SHARED_EXPECTED: [i64; 5] = [767, 767, 800, 800, 752];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("zed_r9_docs_verify_{tag}_{pid}_{seq}"));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}
pub(crate) fn read_repo(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub(crate) fn strip_main_decl(src: &str) -> String {
    let (mut out, mut skipping, mut depth) = (Vec::new(), false, 0i32);
    for line in src.lines() {
        if !skipping && line.trim_start().starts_with("main()") {
            skipping = true;
            depth = 0;
        }
        if skipping {
            for ch in line.chars() {
                depth += i32::from(ch == '{') - i32::from(ch == '}');
            }
            if depth <= 0 && line.contains(';') {
                skipping = false;
            }
            continue;
        }
        out.push(line);
    }
    out.join("\n")
}

pub(crate) fn verify_4way_and_elf(
    tag: &str,
    raw_src: &str,
    exp: Option<&str>,
    strict_warnings: bool,
    mode: SyntaxMode,
) -> Result<String, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::DOT_ASSIGN);
    let wrapped = script_wrap::wrap_script_for_native(raw_src);
    let src = wrapped.as_str();
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    let f1 = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let f2 = format_source_canonical_with_mode(FileId(0), &f1.formatted, mode)?;
    assert_eq!(f1.formatted, f2.formatted, "[{tag}] fmt not idempotent");

    let unit =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    let ok_diags =
        !unit.has_errors() && (!strict_warnings || unit.diagnostics.as_slice().is_empty());
    assert!(
        ok_diags,
        "[{tag}] diags:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    if let Some(want) = exp {
        assert_eq!(rep.kernel_canonical, want, "[{tag}] canonical mismatch");
    }
    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        (jit_run.live_objects, jit_run.canonical.as_str()),
        (0, rep.kernel_canonical.as_str())
    );

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.0.join(tag);
    let obj = emit_aot_object(&unit, &BuildConfig::new(&bin))?;
    assert!(find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf = fs::read(&built.binary.path)?;
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] rpath leak");
    let cap = MAX_STANDALONE_AOT_BYTES;
    let audit = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(cap))?;
    assert!(audit.total_bytes < cap);
    let info = inspect_elf64(&elf)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    for sym in syms {
        assert!(
            !COMPILER_SYMBOL_DENYLIST.iter().any(|d| sym.contains(d)),
            "[{tag}] leaked `{sym}`"
        );
    }
    eprintln!(
        "[r9_docs_verify] {tag}: 4-way PASS ({}), ELF = {} B (< {cap})",
        rep.kernel_canonical, audit.total_bytes
    );
    Ok(rep.kernel_canonical)
}

pub(crate) fn run_node_script(rel: &str) -> Result<String, Box<dyn Error>> {
    let out = Command::new("node").arg(repo_root().join(rel)).output()?;
    assert!(
        out.status.success(),
        "node {rel} failed ({}):\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?)
}

pub(crate) fn parse_verify_site_json(stdout: &str) -> Result<JVal, Box<dyn Error>> {
    let line = stdout
        .lines()
        .find_map(|l| l.strip_prefix("ZED_DOCS_VERIFY_JSON="))
        .ok_or("missing ZED_DOCS_VERIFY_JSON=")?;
    Ok(parse_json(line)?)
}

#[test]
fn docs_verify_zed_module_and_doc_cover_4way_parity_and_elf_audit() -> TestRes {
    let dv_src = read_repo("docs/site/tests/doc_verify.zed")?;
    assert!(dv_src.lines().count() <= 500);
    let out = verify_4way_and_elf(
        "r9_dv_standalone",
        &dv_src,
        None,
        true,
        SyntaxMode::DotAssign,
    )?;
    assert!(out.starts_with("int:") && out != "int:-999");

    let doc_gen = read_repo("zed/tooling/doc_cover/doc_gen.zed")?;
    let dg = format!(
        "{doc_gen}\n\nmain() -> int = {{\n\
         decls: [DocDecl] = [\
           DocDecl(name: \"showcase-overview\", signature: \"main() -> int\", source_text: \"main() -> int = 38;\", summary: \"Overview\", public: true, doc_hidden: false),\
           DocDecl(name: \"secret-helper\", signature: \"h() -> int\", source_text: \"h() = 1;\", summary: \"Hidden\", public: true, doc_hidden: true)];\n\
         dirs: [DocDirective] = [\
           DocDirective(kind: #link, target: \"showcase-overview\", expected: \"\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #type, target: \"int\", expected: \"\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #sig, target: \"showcase-overview\", expected: \"main() -> int\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #source, target: \"showcase-overview\", expected: \"main() -> int = 38;\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #eval, target: \"overview\", expected: \"int:38\", actual_eval: \"int:38\", is_pure: true, eval_failed: false)];\n\
         r_ok = doc_verify_directives(decls, [\"int\", \"bool\"], dirs, false);\n\
         bad_dirs: [DocDirective] = [\
           DocDirective(kind: #link, target: \"secret-helper\", expected: \"\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #eval, target: \"io\", expected: \"int:1\", actual_eval: \"int:1\", is_pure: false, eval_failed: false)];\n\
         r_bad = doc_verify_directives(decls, [\"int\"], bad_dirs, false);\n\
         if r_ok.passed == 5 && r_ok.errors.len == 0 && r_bad.errors.len == 2 {{ 1 }} else {{ 0 }}\n}};\n"
    );
    verify_4way_and_elf(
        "r9_dv_doc_gen",
        &dg,
        Some("int:1"),
        true,
        SyntaxMode::DotAssign,
    )?;
    let dv = format!(
        "{}\n\nmain() -> int = {{\n\
         dv_d = dv_verify_directives(\
           [\"showcase-overview\"], [\"main() -> int\"], [\"main() -> int = 38;\"], [1], [\"int\"],\
           [0, 1, 2, 3, 4], [\"showcase-overview\", \"int\", \"showcase-overview\", \"showcase-overview\", \"overview\"],\
           [\"\", \"\", \"main() -> int\", \"main() -> int = 38;\", \"int:38\"],\
           [\"\", \"\", \"\", \"\", \"int:38\"], [1, 1, 1, 1, 1]);\n\
         if dv_d.status == 0 && dv_d.passed == 5 {{ 1 }} else {{ 0 }}\n}};\n",
        strip_main_decl(&dv_src)
    );
    verify_4way_and_elf(
        "r9_dv_directives",
        &dv,
        Some("int:1"),
        true,
        SyntaxMode::DotAssign,
    )?;
    Ok(())
}

#[test]
fn docs_verify_all_26_pages_59_snippets_and_live_node_v8_suite() -> TestRes {
    let js_rep = parse_verify_site_json(&run_node_script("docs/site/tests/verify_site.mjs")?)?;
    assert_eq!(
        (
            js_rep.get("pageCount")?.i64()?,
            js_rep.get("exampleCount")?.i64()?,
            js_rep.get("experimentCount")?.i64()?,
            js_rep.get("snippetCount")?.i64()?,
            js_rep.get("vizPages")?.i64()?,
            js_rep.get("renderedVisualizers")?.i64()?,
            js_rep.get("directivesChecked")?.i64()?,
            js_rep.get("wasmModules")?.i64()?,
        ),
        (26, 50, 41, 91, 12, 12, 130, 1)
    );
    assert!(js_rep.get("wasmBytes")?.i64()? > 50_000);
    assert!(
        run_node_script("docs/site/visualizers/test_visualizers.mjs")?
            .contains("ALL_DOCS_VISUALIZER_TESTS_PASS")
    );
    assert!(
        run_node_script("docs/site/runtime/test_reactive_runner.mjs")?
            .contains("REACTIVE_RUNNER_TESTS_OK")
    );

    let toc = parse_json(&read_repo("docs/site/toc.json")?)?;
    let idx = parse_json(&read_repo("docs/site/pages/index.json")?)?;
    let idx_pages = idx.get("pages")?.arr()?;
    assert_eq!(idx_pages.len(), 26);

    let (mut toc_ids, mut id_set, mut prev_lvl) = (Vec::new(), BTreeSet::new(), 0i64);
    for tier in toc.get("tiers")?.arr()? {
        let tl = tier.get("bfsLevel")?.i64()?;
        assert!(tl >= prev_lvl, "BFS level regressed");
        prev_lvl = tl;
        for t in tier.get("topics")?.arr()? {
            let id = t.s("id")?.to_owned();
            assert_eq!(t.get("bfsLevel")?.i64()?, tl);
            assert!(id_set.insert(id.clone()), "duplicate topic id {id}");
            toc_ids.push((id, tl));
        }
    }
    assert_eq!(toc_ids.len(), 26);

    let (mut exec_ok, mut err_ok, mut parity_ok, mut file_idx) = (0usize, 0usize, 0usize, 1u32);
    for (i, (tid, tl)) in toc_ids.iter().enumerate() {
        assert_eq!(idx_pages[i].s("id")?, tid);
        let page = parse_json(&read_repo(&format!("docs/site/pages/{tid}.json"))?)?;
        let anchor = format!("#{tid}");
        assert_eq!(page.s("id")?, tid);
        assert_eq!(page.s("anchor")?, anchor);
        assert_eq!(page.get("bfsLevel")?.i64()?, *tl);
        for key in ["prerequisites", "seeAlso"] {
            for r in page.get(key)?.arr()? {
                let t = r.str()?;
                assert!(id_set.contains(t) && t != tid, "{tid}: bad link {t}");
            }
        }
        for ex in page.get("examples")?.arr()? {
            let (sid, code, exp) = (ex.s("id")?, ex.s("code")?, ex.s("expectedOutput")?);
            check_snippet(
                (tid, sid),
                (ex.s("mode")?, code),
                (Some(exp), None, ex.opt_s("expectedStdout")?),
                file_idx,
            )?;
            file_idx += 1;
            exec_ok += 1;
            if ex.opt_b("parityCheck")? {
                verify_4way_and_elf(
                    &format!("page_{sid}"),
                    code,
                    Some(exp),
                    false,
                    SyntaxMode::DotAssign,
                )?;
                parity_ok += 1;
            }
        }
        for exp in page.get("experiments")?.arr()? {
            let (sid, code, mode) = (exp.s("id")?, exp.s("tryCode")?, exp.s("mode")?);
            assert!(!exp.s("prompt")?.trim().is_empty() && !exp.s("hint")?.trim().is_empty());
            let want = (
                exp.opt_s("expectedOutput")?,
                exp.opt_s("expectedErrorCode")?,
                exp.opt_s("expectedStdout")?,
            );
            if check_snippet((tid, sid), (mode, code), want, file_idx)? {
                exec_ok += 1;
            } else {
                err_ok += 1;
            }
            file_idx += 1;
        }
    }
    assert_eq!((exec_ok, err_ok, parity_ok), (76, 15, 8));
    Ok(())
}

fn check_snippet(
    ids: (&str, &str),
    src: (&str, &str),
    want: (Option<&str>, Option<&str>, Option<&str>),
    file_idx: u32,
) -> Result<bool, Box<dyn Error>> {
    let ((tid, sid), (mode, raw_code), (want_out, want_err, stdout)) = (ids, src, want);
    let wrapped = script_wrap::wrap_script_for_native(raw_code);
    let code = wrapped.as_str();
    let mut interner = Interner::new();
    let parsed =
        parse_module_with_mode(FileId(file_idx), code, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "[{tid}/{sid}] parse: {:?}",
        parsed.errors
    );
    let unit = compile_source_with_mode(
        &format!("{sid}.zed"),
        code,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    if mode == "expected_error" {
        let code_str = want_err.ok_or("missing expectedErrorCode")?;
        let diags = unit.diagnostics.as_slice();
        assert!(
            unit.has_errors() && diags.iter().any(|d| d.code == code_str),
            "[{tid}/{sid}] want `{code_str}`"
        );
        return Ok(false);
    }
    assert!(
        !unit.has_errors(),
        "[{tid}/{sid}] check:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    if code.contains("@erased") {
        assert!(check_unit_erased(&parsed.arena, &parsed.top_decls, &interner).is_ok());
    }
    let exp = want_out.ok_or("missing expectedOutput")?;
    for use_residual in [false, true] {
        let out = jit::run_example(&unit, use_residual, stdout)?;
        assert_eq!(out.live_objects, 0, "[{tid}/{sid}] heap leak");
        assert_eq!(
            out.canonical, exp,
            "[{tid}/{sid}] mismatch (res={use_residual})"
        );
    }
    Ok(true)
}
