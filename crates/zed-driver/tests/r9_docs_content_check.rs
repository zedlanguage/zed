#![forbid(unsafe_code)]
//! Integration verification for the BFS interactive Zed documentation pages (`docs/site/pages/`).

#[path = "docs_support/content_support.rs"]
mod content_support;
#[path = "docs_support/content_viz.rs"]
mod content_viz;
#[path = "docs_support/jit.rs"]
mod jit;
#[path = "docs_support/script_wrap.rs"]
mod script_wrap;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;

use content_support::{
    JsonVal, TempDirGuard, TocTopicMeta, check_public_hygiene, docs_pages_dir, docs_site_dir,
    load_page_json, load_toc_topics, parse_json,
};
use zed_check::CheckConfig;
use zed_check::erased::check_unit_erased;
use zed_codegen::COMPILER_SYMBOL_DENYLIST;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format::format_source_canonical_with_mode, parse_module_with_mode};

fn validate_page_structure(
    toc: &TocTopicMeta,
    page: &JsonVal,
    levels: &BTreeMap<&str, i64>,
    seen_ids: &mut BTreeSet<String>,
) -> Result<(), String> {
    if page
        .field("schemaVersion", &toc.id)?
        .as_i64("schemaVersion")?
        != 1
        || page.str_field("id", &toc.id)? != toc.id
        || page.str_field("tierId", &toc.id)? != toc.tier_id
        || page.field("bfsLevel", &toc.id)?.as_i64("bfsLevel")? != toc.bfs_level
        || page.str_field("anchor", &toc.id)? != toc.anchor
        || page.str_field("title", &toc.id)? != toc.title
        || page.str_field("summary", &toc.id)? != toc.summary
        || page.field("highlights", &toc.id)?.str_vec("highlights")? != toc.highlights
    {
        return Err(format!("{}: page header diverges from toc.json", toc.id));
    }
    for pid in page
        .field("prerequisites", &toc.id)?
        .str_vec("prerequisites")?
    {
        let Some(&pl) = levels.get(pid.as_str()) else {
            return Err(format!("{}: broken prerequisite `{pid}`", toc.id));
        };
        if pid == toc.id || pl > toc.bfs_level {
            return Err(format!("{}: invalid prerequisite `{pid}`", toc.id));
        }
    }
    for rid in page.field("seeAlso", &toc.id)?.str_vec("seeAlso")? {
        if rid == toc.id || !levels.contains_key(rid.as_str()) {
            return Err(format!("{}: invalid seeAlso `{rid}`", toc.id));
        }
    }
    let sections = page.field("sections", &toc.id)?.as_arr("sections")?;
    if sections.is_empty() {
        return Err(format!("{}: empty sections", toc.id));
    }
    for sec in sections {
        let kp_empty = sec
            .field("keyPoints", &toc.id)?
            .as_arr("keyPoints")?
            .is_empty();
        if sec.str_field("heading", &toc.id)?.trim().is_empty()
            || sec.str_field("body", &toc.id)?.trim().is_empty()
            || kp_empty
        {
            return Err(format!("{}: incomplete section", toc.id));
        }
    }
    let examples = page.field("examples", &toc.id)?.as_arr("examples")?;
    let experiments = page.field("experiments", &toc.id)?.as_arr("experiments")?;
    if examples.is_empty() || experiments.is_empty() {
        return Err(format!("{}: empty examples or experiments", toc.id));
    }
    let ex0 = &examples[0];
    if ex0.str_field("code", &toc.id)? != toc.example_code
        || ex0.str_field("expectedOutput", &toc.id)? != toc.example_expected
        || ex0
            .field("expectedTypes", &toc.id)?
            .str_vec("expectedTypes")?
            != toc.example_types
    {
        return Err(format!(
            "{}: toc example diverges from verified page",
            toc.id
        ));
    }
    for ex in examples {
        let id = ex.str_field("id", &toc.id)?;
        if !seen_ids.insert(id.to_owned()) {
            return Err(format!("Duplicate snippet id `{id}`"));
        }
        if ex.str_field("mode", id)? != "executable"
            || ex
                .field("expectedTypes", id)?
                .as_arr("expectedTypes")?
                .is_empty()
            || ex.str_field("expectedOutput", id)?.trim().is_empty()
        {
            return Err(format!("{id}: invalid example metadata"));
        }
    }
    for exp in experiments {
        let id = exp.str_field("id", &toc.id)?;
        if !seen_ids.insert(id.to_owned()) {
            return Err(format!("Duplicate snippet id `{id}`"));
        }
        if exp.str_field("prompt", id)?.trim().is_empty()
            || exp.str_field("hint", id)?.trim().is_empty()
        {
            return Err(format!("{id}: missing prompt or hint"));
        }
        match exp.str_field("mode", id)? {
            "executable" if !exp.str_field("expectedOutput", id)?.trim().is_empty() => {}
            "expected_error" if !exp.str_field("expectedErrorCode", id)?.trim().is_empty() => {}
            other => return Err(format!("{id}: invalid experiment mode `{other}`")),
        }
    }
    match (&toc.viz_kind, page.as_obj(&toc.id)?.get("visualizer")) {
        (Some(kind), Some(viz)) => {
            if viz.str_field("kind", &toc.id)? != kind
                || Some(viz.str_field("title", &toc.id)?) != toc.viz_title.as_deref()
                || viz.field("presets", &toc.id)?.as_arr("presets")?.is_empty()
            {
                return Err(format!("{}: invalid visualizer metadata", toc.id));
            }
        }
        (None, None) => {}
        _ => return Err(format!("{}: visualizer presence mismatch", toc.id)),
    }
    Ok(())
}

fn check_single_snippet(
    topic_id: &str,
    sid: &str,
    mode: &str,
    raw_code: &str,
    (want_out, want_stdout): (Option<&str>, Option<&str>),
    want_err: Option<&str>,
    file_idx: u32,
) -> Result<bool, String> {
    let tag = format!("[{topic_id}/{sid}]");
    let dot = SyntaxMode::DotAssign;
    let wrapped = script_wrap::wrap_script_for_native(raw_code);
    let code = wrapped.as_str();
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(file_idx), code, &mut interner, dot);
    if !parsed.errors.is_empty() || parsed.top_decls.is_empty() {
        return Err(format!("{tag} parse failed: {:?}", parsed.errors));
    }
    let unit = compile_source_with_mode(&format!("{sid}.zed"), code, CompileConfig::default(), dot)
        .map_err(|e| format!("{tag} compile_source error: {e}"))?;
    if mode == "expected_error" {
        let want_code = want_err.ok_or_else(|| format!("{tag} missing expectedErrorCode"))?;
        let codes: Vec<&str> = unit
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        return if unit.has_errors() && codes.contains(&want_code) {
            Ok(false)
        } else {
            Err(format!("{tag} expected `{want_code}`, got {codes:?}"))
        };
    }
    if unit.has_errors() {
        return Err(format!(
            "{tag} check failed:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        ));
    }
    if code.contains("@erased") {
        let er = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
        if !er.is_ok() {
            return Err(format!("{tag} check_unit_erased failed: {:?}", er.refusals));
        }
    }
    let f1 = format_source_canonical_with_mode(FileId(file_idx), code, dot)
        .map_err(|e| format!("{tag} format_source failed: {e}"))?;
    let f2 = format_source_canonical_with_mode(FileId(file_idx), &f1.formatted, dot)
        .map_err(|e| format!("{tag} second format_source failed: {e}"))?;
    if f1.formatted != f2.formatted {
        return Err(format!("{tag} format_source not idempotent"));
    }
    let expected = want_out.ok_or_else(|| format!("{tag} missing expectedOutput"))?;
    let run = |res| {
        jit::run_example(&unit, res, want_stdout)
            .map_err(|e| format!("{tag} JIT (residual={res}): {e}"))
    };
    let (pre, post) = (run(false)?, run(true)?);
    if pre.live_objects != 0 || post.live_objects != 0 {
        return Err(format!(
            "{tag} leaked objects: pre={}, post={}",
            pre.live_objects, post.live_objects
        ));
    }
    if pre.canonical != post.canonical || post.canonical != expected {
        return Err(format!(
            "{tag} want=`{expected}`, pre=`{}`, post=`{}`",
            pre.canonical, post.canonical
        ));
    }
    Ok(true)
}

fn audit_standalone_elf(topic_id: &str, sid: &str, tag: &str, code: &str) -> Result<(), String> {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        code,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .map_err(|e| format!("[{topic_id}/{sid}] ELF compile failed: {e}"))?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path.join(tag)))
        .map_err(|e| format!("[{topic_id}/{sid}] build_aot failed: {e}"))?;
    let elf_bytes = fs::read(&built.binary.path)
        .map_err(|e| format!("[{topic_id}/{sid}] read ELF failed: {e}"))?;
    zed_codegen::check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )
    .map_err(|e| format!("[{topic_id}/{sid}] check_standalone_elf failed: {e}"))?;
    let info = inspect_elf64(&elf_bytes).map_err(|e| format!("[{topic_id}/{sid}] elf: {e}"))?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    if let Some(sym) = syms
        .into_iter()
        .find(|s| COMPILER_SYMBOL_DENYLIST.iter().any(|d| s.contains(d)))
    {
        return Err(format!("[{topic_id}/{sid}] leaked compiler symbol `{sym}`"));
    }
    Ok(())
}

#[test]
fn docs_content_manifest_schema_crosslinks_and_hygiene() -> Result<(), String> {
    let toc_topics = load_toc_topics()?;
    if toc_topics.len() < 26 {
        return Err(format!(
            "Expected >= 26 TOC topics, got {}",
            toc_topics.len()
        ));
    }
    let levels: BTreeMap<&str, i64> = toc_topics
        .iter()
        .map(|t| (t.id.as_str(), t.bfs_level))
        .collect();
    let index_raw =
        fs::read_to_string(docs_pages_dir().join("index.json")).map_err(|e| e.to_string())?;
    check_public_hygiene("pages/index.json", &index_raw)?;
    let index_root = parse_json(&index_raw)?;
    if index_root
        .field("schemaVersion", "index")?
        .as_i64("schemaVersion")?
        != 1
        || !index_root.field("bfsOrder", "index")?.as_bool("bfsOrder")?
    {
        return Err("index.json header invalid".to_owned());
    }
    let manifest_pages = index_root.field("pages", "index")?.as_arr("index.pages")?;
    if manifest_pages.len() != toc_topics.len() {
        return Err(format!(
            "index {} != toc {}",
            manifest_pages.len(),
            toc_topics.len()
        ));
    }

    let mut expected_files = BTreeSet::from(["index.json".to_owned()]);
    let mut seen_ids = BTreeSet::new();
    for (idx, (toc, manifest)) in toc_topics.iter().zip(manifest_pages.iter()).enumerate() {
        let m_ctx = format!("index.pages[{idx}]");
        if manifest.str_field("id", &m_ctx)? != toc.id
            || manifest.str_field("tierId", &m_ctx)? != toc.tier_id
            || manifest.field("bfsLevel", &m_ctx)?.as_i64("bfsLevel")? != toc.bfs_level
            || manifest.str_field("anchor", &m_ctx)? != toc.anchor
            || manifest.str_field("title", &m_ctx)? != toc.title
            || manifest.str_field("path", &m_ctx)? != format!("pages/{}.json", toc.id)
            || manifest.opt_str("visualizerKind", &m_ctx)? != toc.viz_kind.as_deref()
        {
            return Err(format!("index.json mismatch for `{}`", toc.id));
        }
        expected_files.insert(format!("{}.json", toc.id));
        let (raw, page) = load_page_json(&toc.id)?;
        check_public_hygiene(&format!("pages/{}.json", toc.id), &raw)?;
        validate_page_structure(toc, &page, &levels, &mut seen_ids)?;
    }

    let actual_files: BTreeSet<String> = fs::read_dir(docs_pages_dir())
        .map_err(|e| e.to_string())?
        .map(|e| {
            e.map(|x| x.file_name().to_string_lossy().into_owned())
                .map_err(|x| x.to_string())
        })
        .collect::<Result<_, _>>()?;
    if actual_files != expected_files {
        return Err(format!(
            "pages mismatch: {expected_files:?} != {actual_files:?}"
        ));
    }
    if let Some(base) = toc_topics.iter().find(|t| t.id == "numbers-strings") {
        let (_, page) = load_page_json(&base.id)?;
        let c1 = (
            format!("{}x", base.example_code),
            base.example_expected.clone(),
        );
        let c2 = (
            base.example_code.clone(),
            format!("{}x", base.example_expected),
        );
        for (code, exp) in [c1, c2] {
            let mut t = base.clone();
            (t.example_code, t.example_expected) = (code, exp);
            if validate_page_structure(&t, &page, &levels, &mut BTreeSet::new()).is_ok() {
                return Err("tampered toc example must fail".to_owned());
            }
        }
    }
    Ok(())
}

#[test]
fn docs_content_all_zed_examples_and_experiments_parse_check_and_execute() -> Result<(), String> {
    if CheckConfig::default() != CheckConfig::DOT_ASSIGN {
        return Err("Expected default CheckConfig::DOT_ASSIGN".to_owned());
    }
    let toc_topics = load_toc_topics()?;
    let (mut file_idx, mut executed, mut error_demos) = (0_u32, 0_usize, 0_usize);
    let mut failures = Vec::new();

    for toc in &toc_topics {
        let (_, page) = load_page_json(&toc.id)?;
        for ex in page.field("examples", &toc.id)?.as_arr("examples")? {
            let sid = ex.str_field("id", &toc.id)?;
            let want = (
                ex.opt_str("expectedOutput", sid)?,
                ex.opt_str("expectedStdout", sid)?,
            );
            let res = check_single_snippet(
                &toc.id,
                sid,
                ex.str_field("mode", sid)?,
                ex.str_field("code", sid)?,
                want,
                None,
                file_idx,
            );
            match res {
                Ok(true) => executed += 1,
                Ok(false) => error_demos += 1,
                Err(e) => failures.push(e),
            }
            file_idx = file_idx.saturating_add(1);
        }
        for exp in page.field("experiments", &toc.id)?.as_arr("experiments")? {
            let sid = exp.str_field("id", &toc.id)?;
            let want = (
                exp.opt_str("expectedOutput", sid)?,
                exp.opt_str("expectedStdout", sid)?,
            );
            let want_err = exp.opt_str("expectedErrorCode", sid)?;
            let res = check_single_snippet(
                &toc.id,
                sid,
                exp.str_field("mode", sid)?,
                exp.str_field("tryCode", sid)?,
                want,
                want_err,
                file_idx,
            );
            match res {
                Ok(true) => executed += 1,
                Ok(false) => error_demos += 1,
                Err(e) => failures.push(e),
            }
            file_idx = file_idx.saturating_add(1);
        }
    }
    if !failures.is_empty() {
        return Err(format!(
            "{} snippet failures:\n{}",
            failures.len(),
            failures.join("\n")
        ));
    }
    if executed < 50 || error_demos < 6 {
        return Err(format!(
            "Insufficient coverage: executed={executed}, error_demos={error_demos}"
        ));
    }
    println!("DOCS_CONTENT_SNIPPETS_OK:executed={executed}:error_demos={error_demos}");
    Ok(())
}

#[test]
fn docs_content_representative_four_way_differential_parity() -> Result<(), String> {
    let toc_topics = load_toc_topics()?;
    let mut verified = 0_usize;
    for toc in &toc_topics {
        let (_, page) = load_page_json(&toc.id)?;
        for ex in page.field("examples", &toc.id)?.as_arr("examples")? {
            let sid = ex.str_field("id", &toc.id)?;
            if !ex.opt_bool("parityCheck", sid)? {
                continue;
            }
            let wrapped = script_wrap::wrap_script_for_native(ex.str_field("code", sid)?);
            let code = wrapped.as_str();
            let expected = ex.str_field("expectedOutput", sid)?;
            let tag = format!("docs_{}", sid.replace('-', "_"));
            let report = verify_differential_with_mode(
                &tag,
                code,
                &OracleConfig::default(),
                SyntaxMode::DotAssign,
            )
            .map_err(|e| format!("[{}/{}] 4-way parity failed: {e}", toc.id, sid))?;
            if report.max_check_executions > 1
                || report.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES
                || report.kernel_canonical != expected
                || report.jit_pre_pe_canonical != expected
                || report.jit_post_pe_canonical != expected
                || report.aot_canonical != expected
            {
                return Err(format!("[{}/{}] parity mismatch: {report:?}", toc.id, sid));
            }
            audit_standalone_elf(&toc.id, sid, &tag, code)?;
            println!(
                "DOCS_PARITY_OK:{}/{}:{} B:{}",
                toc.id, sid, report.aot_size_bytes, report.aot_canonical
            );
            verified += 1;
        }
    }
    if verified < 6 {
        return Err(format!(
            "Expected >= 6 representative parity examples, got {verified}"
        ));
    }
    Ok(())
}

#[test]
fn docs_content_visualizer_payloads_render_cleanly_in_node() -> Result<(), String> {
    content_viz::verify_visualizer_payloads_in_node(&docs_site_dir())
}
