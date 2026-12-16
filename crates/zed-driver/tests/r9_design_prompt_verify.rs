//! Automated verification of `design/ZED_AUTHORING_PROMPT.md` code snippets and
//! cross-specification Markdown link, anchor, and public-hygiene invariants
//! (`R9-04c/spec-impl-reconcile`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_diag::{Severity, all_rules, lookup_rule};
use zed_driver::agent_targets::{BACKEND_SPECS, SEVEN_TARGETS};
use zed_driver::{
    CompileConfig, CompiledUnit, compile_source_with_mode, resolve_errors_to_docs,
    syntax_errors_to_docs,
};
use zed_intern::Interner;
use zed_resolve::{Capability, builtin_call_capability};
use zed_span::FileId;
use zed_syntax::format::{FormatOptions, format_source_canonical_with_options};
use zed_syntax::{SyntaxMode, format_module_with_mode, parse_module_with_mode};
use zed_types::{language_defined_facts, prelude_facet_defs};
use zed_zir::cpu_feat;

type TestRes = Result<(), String>;

fn repo_root() -> Result<PathBuf, String> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .map(Path::to_path_buf)
        .ok_or_else(|| "unable to locate workspace root".to_owned())
}

fn compile_dot(name: &str, src: &str) -> Result<CompiledUnit, String> {
    let cfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };
    compile_source_with_mode(name, src, cfg, SyntaxMode::DotAssign)
        .map_err(|e| format!("{name}: {e}"))
}

fn diags(u: &CompiledUnit) -> Vec<String> {
    u.diagnostics
        .as_slice()
        .iter()
        .map(|d| format!("{:?}:{}:{}", d.severity, d.code.as_str(), d.headline))
        .collect()
}

fn unescape_gfm_html(s: &str) -> String {
    s.replace("<b>", "")
        .replace("</b>", "")
        .replace("<i>", "")
        .replace("</i>", "")
        .replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&amp;", "&")
}

fn strip_base_indent(line: &str, base_indent: usize) -> &str {
    if base_indent > 0
        && line.len() >= base_indent
        && line.as_bytes()[..base_indent].iter().all(|&b| b == b' ')
    {
        &line[base_indent..]
    } else {
        line
    }
}

fn extract_zed_fences(md: &str) -> Vec<(usize, String, bool)> {
    let (mut out, mut active, mut in_pre, mut buf) = (Vec::new(), None, None, String::new());
    for (i, line) in md.lines().enumerate() {
        let indent_len = line.len() - line.trim_start_matches(' ').len();
        let t = line.trim();
        if let Some((start, is_zed, base_indent)) = active {
            if t.starts_with("```") {
                if is_zed {
                    let neg = buf.contains('✗');
                    out.push((start, std::mem::take(&mut buf), neg));
                }
                active = None;
                buf.clear();
            } else if is_zed {
                buf.push_str(strip_base_indent(line, base_indent));
                buf.push('\n');
            }
        } else if let Some(start) = in_pre {
            if let Some(before) = line.strip_suffix("</code></pre>") {
                buf.push_str(&unescape_gfm_html(before));
                buf.push('\n');
                let neg = buf.contains('✗');
                out.push((start, std::mem::take(&mut buf), neg));
                in_pre = None;
            } else {
                buf.push_str(&unescape_gfm_html(line));
                buf.push('\n');
            }
        } else if let Some(rest) = t.strip_prefix("```") {
            let tag = rest.trim();
            let is_zed = tag == "zed" || tag.starts_with("zed ");
            active = Some((i + 1, is_zed, indent_len));
            buf.clear();
        } else if let Some(rest) = t.strip_prefix("<pre><code>") {
            if let Some(inner) = rest.strip_suffix("</code></pre>") {
                let mut body = unescape_gfm_html(inner);
                body.push('\n');
                let neg = body.contains('✗');
                out.push((i + 1, body, neg));
            } else {
                buf.clear();
                buf.push_str(&unescape_gfm_html(rest));
                buf.push('\n');
                in_pre = Some(i + 1);
            }
        }
    }
    out
}

fn diag_code_token(s: &str) -> Option<String> {
    s.split_whitespace()
        .next()
        .filter(|t| t.starts_with("E_") || t.starts_with("W_"))
        .map(str::to_owned)
}

fn extract_neg_cases(
    start_line: usize,
    body: &str,
) -> Result<Vec<(usize, String, String)>, String> {
    let (mut cases, mut pending) = (Vec::new(), None);
    for (off, raw) in body.lines().enumerate() {
        let line = start_line + 1 + off;
        let t = raw.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(rest) = t.strip_prefix("//") {
            if let Some((_, tail)) = rest.split_once('✗')
                && let Some(c) = diag_code_token(tail)
            {
                pending = Some(c);
            }
            continue;
        }
        if let Some((code, cmt)) = raw.split_once("//")
            && let Some((_, tail)) = cmt.split_once('✗')
        {
            let exp = diag_code_token(tail)
                .ok_or_else(|| format!("L{line}: missing E_*/W_* after `// ✗`"))?;
            cases.push((line, exp, code.trim().to_owned()));
            pending = None;
            continue;
        }
        let exp = pending
            .take()
            .ok_or_else(|| format!("L{line}: missing `// ✗ E_*/W_*` for `{t}`"))?;
        cases.push((line, exp, t.to_owned()));
    }
    Ok(cases)
}

fn max_line_cols(text: &str) -> (usize, usize) {
    let (mut worst_line, mut worst_cols) = (0usize, 0usize);
    for (idx, line) in text.lines().enumerate() {
        let cols = line.chars().count();
        if cols > worst_cols {
            worst_cols = cols;
            worst_line = idx + 1;
        }
    }
    (worst_line, worst_cols)
}

const DOC_CANON_LINE_WIDTH: usize = 92;

fn check_canon_dot_zero_drift(label: &str, src: &str) -> TestRes {
    let (ln, cols) = max_line_cols(src);
    if cols > DOC_CANON_LINE_WIDTH {
        return Err(format!(
            "{label}: line {ln} has {cols} cols (> {DOC_CANON_LINE_WIDTH})"
        ));
    }
    let opts = FormatOptions {
        mode: SyntaxMode::DotAssign,
        line_width: DOC_CANON_LINE_WIDTH,
    };
    let out = format_source_canonical_with_options(FileId(0), src, opts)
        .map_err(|e| format!("{label}: CanonFmt(DotAssign) error: {e:?}"))?;
    if out.changed || out.formatted != src {
        return Err(format!(
            "{label}: CanonFmt(DotAssign) drift detected\n--- actual ---\n{src}--- expected ---\n{}",
            out.formatted
        ));
    }
    let out2 = format_source_canonical_with_options(FileId(0), &out.formatted, opts)
        .map_err(|e| format!("{label}: CanonFmt(DotAssign) reformat error: {e:?}"))?;
    if out2.formatted != out.formatted {
        return Err(format!("{label}: CanonFmt(DotAssign) not idempotent"));
    }
    Ok(())
}

fn check_positive(label: &str, src: &str) -> TestRes {
    let unit = compile_dot(label, src)?;
    if unit.has_errors() {
        return Err(format!("{label}: errors {:?}", diags(&unit)));
    }
    for d in unit.diagnostics.as_slice() {
        let c = d.code.as_str();
        if d.severity == Severity::Warning
            && matches!(c, "W_UNUSED_VALUE" | "W_REDUNDANT_SELF_NEXT_ASSIGN")
        {
            return Err(format!("{label}: unexpected `{c}`: {}", d.headline));
        }
    }
    let mut chk_interner = Interner::new();
    let (parsed_chk, resolved_chk, typed_chk) =
        check_module_source_with_config(FileId(0), src, &mut chk_interner, CheckConfig::DOT_ASSIGN);
    if !parsed_chk.errors.is_empty()
        || !resolved_chk.errors.is_empty()
        || typed_chk.diags.has_errors()
    {
        return Err(format!(
            "{label}: CheckConfig::DOT_ASSIGN rejected snippet (parse={}, res={}, check_err={})",
            parsed_chk.errors.len(),
            resolved_chk.errors.len(),
            typed_chk.diags.has_errors()
        ));
    }
    for d in typed_chk.diags.as_slice() {
        let c = d.code.as_str();
        if d.severity == Severity::Warning
            && matches!(c, "W_UNUSED_VALUE" | "W_REDUNDANT_SELF_NEXT_ASSIGN")
        {
            return Err(format!(
                "{label}: CheckConfig::DOT_ASSIGN warning `{c}`: {}",
                d.headline
            ));
        }
    }
    let mut interner = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    if !p1.errors.is_empty() {
        return Err(format!("{label}: parse errors"));
    }
    let f1 = format_module_with_mode(&p1.arena, &interner, &p1.top_decls, SyntaxMode::DotAssign);
    let p2 = parse_module_with_mode(FileId(0), &f1, &mut interner, SyntaxMode::DotAssign);
    let f2 = format_module_with_mode(&p2.arena, &interner, &p2.top_decls, SyntaxMode::DotAssign);
    if f1 != f2 {
        return Err(format!("{label}: AST formatter not idempotent"));
    }
    check_canon_dot_zero_drift(label, src)
}

fn check_negative(line: usize, exp: &str, src: &str) -> TestRes {
    let unit = compile_dot(&format!("prompt_neg_L{line}.zed"), src)?;
    let is_warn = exp.starts_with("W_");
    let sev = if is_warn {
        Severity::Warning
    } else {
        Severity::Error
    };
    let hit = unit
        .diagnostics
        .as_slice()
        .iter()
        .any(|d| d.code.as_str() == exp && d.severity == sev);
    if unit.has_errors() == is_warn || !hit {
        return Err(format!(
            "L{line}: expected `{exp}`, got {:?} on `{src}`",
            diags(&unit)
        ));
    }
    let mut chk_interner = Interner::new();
    let (parsed_chk, resolved_chk, typed_chk) =
        check_module_source_with_config(FileId(0), src, &mut chk_interner, CheckConfig::DOT_ASSIGN);
    let syn_docs = syntax_errors_to_docs(&parsed_chk.errors);
    let res_docs = resolve_errors_to_docs(&resolved_chk.errors, &chk_interner);
    let chk_hit = syn_docs
        .iter()
        .chain(res_docs.iter())
        .chain(typed_chk.diags.as_slice().iter())
        .any(|d| d.code.as_str() == exp && d.severity == sev);
    if !chk_hit {
        return Err(format!(
            "L{line}: CheckConfig::DOT_ASSIGN missed `{exp}` on `{src}`"
        ));
    }
    Ok(())
}

fn collect_md(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let (mut out, mut stack) = (Vec::new(), vec![dir.to_path_buf()]);
    while let Some(cur) = stack.pop() {
        for e in fs::read_dir(&cur).map_err(|e| format!("read_dir {}: {e}", cur.display()))? {
            let p = e.map_err(|e| format!("entry: {e}"))?.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().and_then(|x| x.to_str()) == Some("md") {
                out.push(p);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn norm_path(path: &Path) -> PathBuf {
    path.components().fold(PathBuf::new(), |mut acc, c| {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                acc.pop();
            }
            other => acc.push(other.as_os_str()),
        }
        acc
    })
}

fn gfm_slug(heading: &str) -> String {
    let (b, mut plain, mut i) = (heading.as_bytes(), String::with_capacity(heading.len()), 0);
    while i < b.len() {
        if b[i] == b'['
            && let Some(cb) = heading[i + 1..].find(']')
            && b.get(i + 2 + cb) == Some(&b'(')
            && let Some(cp) = heading[i + 3 + cb..].find(')')
        {
            plain.push_str(&heading[i + 1..i + 1 + cb]);
            i += 4 + cb + cp;
            continue;
        }
        let ch = heading[i..].chars().next().unwrap_or('\0');
        plain.push(ch);
        i += ch.len_utf8();
    }
    plain
        .trim()
        .chars()
        .filter(|c| !matches!(c, '`' | '*' | '~'))
        .flat_map(char::to_lowercase)
        .filter_map(|lo| {
            (lo == ' ')
                .then_some('-')
                .or_else(|| (lo.is_alphanumeric() || lo == '-' || lo == '_').then_some(lo))
        })
        .collect()
}

fn step_fence(fence: &mut Option<u8>, t: &str) -> bool {
    if let Some(fc) = *fence {
        if t.len() >= 3 && t.bytes().take(3).all(|b| b == fc) {
            *fence = None;
        }
        return true;
    }
    *fence = t
        .starts_with("```")
        .then_some(b'`')
        .or_else(|| t.starts_with("~~~").then_some(b'~'));
    fence.is_some()
}

fn heading_slugs(md: &str) -> BTreeSet<String> {
    let (mut slugs, mut counts, mut fence) =
        (BTreeSet::new(), BTreeMap::<String, usize>::new(), None);
    for line in md.lines() {
        if step_fence(&mut fence, line.trim()) {
            continue;
        }
        let h = line.bytes().take_while(|&b| b == b'#').count();
        if (1..=6).contains(&h) && line.as_bytes().get(h) == Some(&b' ') {
            let base = gfm_slug(line[h + 1..].trim_end_matches('#').trim());
            let n = counts.entry(base.clone()).or_insert(0);
            slugs.insert(if *n == 0 {
                base
            } else {
                format!("{base}-{}", *n)
            });
            *n += 1;
        }
    }
    slugs
}

fn skip_code(b: &[u8], start: usize) -> usize {
    let ticks = b[start..].iter().take_while(|&&c| c == b'`').count();
    let mut i = start + ticks;
    while i < b.len() {
        if b[i] == b'`' {
            let run = b[i..].iter().take_while(|&&c| c == b'`').count();
            if run == ticks {
                return i + run;
            }
            i += run;
        } else {
            i += 1;
        }
    }
    b.len()
}

fn scan_balanced(b: &[u8], start: usize, open: u8, close: u8, skip_ticks: bool) -> Option<usize> {
    let (mut j, mut d) = (start, 1usize);
    while j < b.len() && d > 0 {
        if skip_ticks && b[j] == b'`' {
            j = skip_code(b, j);
        } else if b[j] == b'\\' {
            j = (j + 2).min(b.len());
        } else {
            if b[j] == open {
                d += 1;
            } else if b[j] == close {
                d -= 1;
            }
            j += 1;
        }
    }
    (d == 0).then_some(j)
}

fn extract_links(line: &str) -> Vec<String> {
    let (b, mut out, mut i) = (line.as_bytes(), Vec::new(), 0);
    while i < b.len() {
        match b[i] {
            b'`' => i = skip_code(b, i),
            b'\\' => i = (i + 2).min(b.len()),
            b'[' => {
                if let Some(j) = scan_balanced(b, i + 1, b'[', b']', true)
                    && b.get(j) == Some(&b'(')
                    && let Some(k) = scan_balanced(b, j + 1, b'(', b')', false)
                {
                    if let Some(tok) = line[j + 1..k - 1].split_whitespace().next() {
                        out.push(tok.to_owned());
                    }
                    i = k;
                    continue;
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    out
}

fn has_word(hay: &str, needle: &str, underscore_is_word: bool) -> bool {
    let (b, n, mut pos) = (hay.as_bytes(), needle.len(), 0);
    let w = |c: u8| c.is_ascii_alphanumeric() || (underscore_is_word && c == b'_');
    while let Some(off) = hay[pos..].find(needle) {
        let (s, e) = (pos + off, pos + off + n);
        if (s == 0 || !w(b[s - 1])) && (e == b.len() || !w(b[e])) {
            return true;
        }
        pos = s + 1;
    }
    false
}

#[test]
fn t01_authoring_prompt_positive_and_negative_snippets_verify() -> TestRes {
    let p = repo_root()?.join("design/ZED_AUTHORING_PROMPT.md");
    let md = fs::read_to_string(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
    let fences = extract_zed_fences(&md);
    if fences.len() < 16 {
        return Err(format!("expected >=16 `zed` fences, got {}", fences.len()));
    }
    let (mut pos_n, mut neg_n, mut errs) = (0usize, 0usize, Vec::new());
    for (idx, (start, body, is_neg)) in fences.iter().enumerate() {
        if *is_neg {
            for (ln, exp, src) in extract_neg_cases(*start, body)? {
                neg_n += 1;
                if let Err(e) = check_negative(ln, &exp, &src) {
                    errs.push(e);
                }
            }
        } else {
            pos_n += 1;
            let lbl = format!("prompt_pos_{:02}_L{start}.zed", idx + 1);
            if let Err(e) = check_positive(&lbl, body) {
                errs.push(e);
            }
            if has_word(body, "positional", true) {
                errs.push(format!("{lbl}: retired keyword `positional`"));
            }
        }
    }
    if pos_n < 12 || neg_n < 24 {
        return Err(format!(
            "expected >=12 pos / >=24 neg, got {pos_n} / {neg_n}"
        ));
    }
    if !errs.is_empty() {
        return Err(format!("{} failures:\n{}", errs.len(), errs.join("\n")));
    }
    if check_positive("neg_ctrl.zed", "main() -> int { local x = 1; x }").is_ok() {
        return Err("negative control: legacy block `local` passed positive check".to_owned());
    }
    if check_canon_dot_zero_drift("neg_drift.zed", "main() -> int  =  1;\n").is_ok() {
        return Err("negative control: unformatted spacing passed 0-drift check".to_owned());
    }
    if check_canon_dot_zero_drift(
        "neg_wide.zed",
        &format!("main() -> int = 1;  // {}\n", "x".repeat(100)),
    )
    .is_ok()
    {
        return Err("negative control: >110-col line passed width check".to_owned());
    }
    if check_negative(0, "E_RETIRED_LOCAL_BINDING", "main() -> int { x = 1; x }").is_ok() {
        return Err("negative control: clean DotAssign passed negative check".to_owned());
    }
    let readme_path = repo_root()?.join("README.md");
    let readme_md = fs::read_to_string(&readme_path).map_err(|e| format!("read README.md: {e}"))?;
    let readme_fences = extract_zed_fences(&readme_md);
    if readme_fences.is_empty() {
        return Err("README.md expected >=1 verified DotAssign `zed` snippet".to_owned());
    }
    for (idx, (start, body, is_neg)) in readme_fences.iter().enumerate() {
        if !*is_neg {
            let lbl = format!("readme_pos_{:02}_L{start}.zed", idx + 1);
            check_positive(&lbl, body)?;
        }
    }
    Ok(())
}

fn collect_all_doc_md(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = collect_md(&root.join("design"))?;
    for rel in ["README.md", "BOOTSTRAP.md", "docs/TODO.md"] {
        let p = root.join(rel);
        if p.is_file() {
            files.push(p);
        }
    }
    Ok(files)
}

fn check_links_in_file(
    file: &Path,
    design_dir: &Path,
    cache: &mut BTreeMap<PathBuf, BTreeSet<String>>,
    broken: &mut Vec<String>,
) -> Result<usize, String> {
    let txt = fs::read_to_string(file).map_err(|e| format!("read {}: {e}", file.display()))?;
    cache
        .entry(norm_path(file))
        .or_insert_with(|| heading_slugs(&txt));
    let (mut fence, mut checked) = (None, 0usize);
    for (i, line) in txt.lines().enumerate() {
        if step_fence(&mut fence, line.trim()) {
            continue;
        }
        for target in extract_links(line) {
            if ["http://", "https://", "mailto:", "file://"]
                .iter()
                .any(|s| target.starts_with(s))
            {
                continue;
            }
            checked += 1;
            let (pp, anc) = target.split_once('#').unwrap_or((target.as_str(), ""));
            let res = norm_path(&if pp.is_empty() {
                file.to_path_buf()
            } else {
                file.parent().unwrap_or(design_dir).join(pp)
            });
            if !res.exists() {
                broken.push(format!("{}:{}: missing `{target}`", file.display(), i + 1));
            } else if !anc.is_empty() && res.extension().and_then(|e| e.to_str()) == Some("md") {
                if !cache.contains_key(&res) {
                    let t = fs::read_to_string(&res)
                        .map_err(|e| format!("read {}: {e}", res.display()))?;
                    cache.insert(res.clone(), heading_slugs(&t));
                }
                if !cache.get(&res).is_some_and(|s| s.contains(anc)) {
                    broken.push(format!(
                        "{}:{}: missing `#{anc}` in `{}`",
                        file.display(),
                        i + 1,
                        res.display()
                    ));
                }
            }
        }
    }
    Ok(checked)
}

#[test]
fn t02_all_design_markdown_links_and_anchors_resolve() -> TestRes {
    let root = repo_root()?;
    let design_dir = root.join("design");
    let design_files = collect_md(&design_dir)?;
    if design_files.len() < 43 {
        return Err(format!(
            "expected >=43 design .md files, got {}",
            design_files.len()
        ));
    }
    let files = collect_all_doc_md(&root)?;
    let (mut cache, mut broken, mut checked) = (
        BTreeMap::<PathBuf, BTreeSet<String>>::new(),
        Vec::new(),
        0usize,
    );
    for file in &files {
        checked += check_links_in_file(file, &design_dir, &mut cache, &mut broken)?;
    }
    let readme =
        fs::read_to_string(root.join("README.md")).map_err(|e| format!("read README.md: {e}"))?;
    let design_readme = fs::read_to_string(design_dir.join("README.md"))
        .map_err(|e| format!("read design/README.md: {e}"))?;
    if !readme.contains("design/ZED_AUTHORING_PROMPT.md") {
        broken
            .push("README.md missing prominent link to design/ZED_AUTHORING_PROMPT.md".to_owned());
    }
    if !design_readme.contains("ZED_AUTHORING_PROMPT.md") {
        broken
            .push("design/README.md missing prominent link to ZED_AUTHORING_PROMPT.md".to_owned());
    }
    if checked < 200 {
        return Err(format!("expected >=200 links, checked {checked}"));
    }
    if !broken.is_empty() {
        return Err(format!(
            "{} broken link(s):\n{}",
            broken.len(),
            broken.join("\n")
        ));
    }
    let sample_slugs = heading_slugs("# Real Heading\n");
    if !sample_slugs.contains("real-heading") || sample_slugs.contains("missing-heading") {
        return Err("negative control: heading_slugs misclassified anchor".to_owned());
    }
    Ok(())
}

fn has_retired_positional_decl_keyword(line: &str) -> bool {
    let code = line.split("//").next().unwrap_or("");
    let mut pos = 0;
    while let Some(off) = code[pos..].find("positional") {
        let s = pos + off;
        let e = s + "positional".len();
        let prev = s.checked_sub(1).map(|idx| code.as_bytes()[idx]);
        let next = code.as_bytes().get(e).copied();
        let is_atom = prev == Some(b'#');
        let word_before = prev.is_some_and(|c| c.is_ascii_alphanumeric() || c == b'_');
        let word_after = next.is_some_and(|c| c.is_ascii_alphanumeric() || c == b'_');
        if !is_atom && !word_before && !word_after {
            return true;
        }
        pos = s + 1;
    }
    false
}

fn has_retired_block_local(src: &str) -> bool {
    let (mut brace_depth, mut in_struct_hdr) = (0usize, false);
    for raw in src.lines() {
        let code = raw.split("//").next().unwrap_or("");
        let trimmed = code.trim();
        if brace_depth == 0 && trimmed.starts_with("struct ") {
            in_struct_hdr = true;
        }
        let b = code.as_bytes();
        let mut i = 0;
        while i < b.len() {
            match b[i] {
                b'{' => {
                    brace_depth += 1;
                    i += 1;
                }
                b'}' => {
                    brace_depth = brace_depth.saturating_sub(1);
                    if brace_depth == 0 {
                        in_struct_hdr = false;
                    }
                    i += 1;
                }
                b'l' if brace_depth > 0 && !in_struct_hdr && code[i..].starts_with("local") => {
                    let prev_ok = i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
                    let next_ok = b
                        .get(i + 5)
                        .is_none_or(|&c| !(c.is_ascii_alphanumeric() || c == b'_'));
                    if prev_ok && next_ok {
                        return true;
                    }
                    i += 5;
                }
                _ => i += 1,
            }
        }
    }
    false
}

fn has_stale_positional_param_syntax(line: &str) -> bool {
    let mut pos = 0;
    while let Some(off) = line[pos..].find("positional ") {
        let start = pos + off;
        let prev_ok = start == 0
            || !line.as_bytes()[start - 1].is_ascii_alphanumeric()
                && line.as_bytes()[start - 1] != b'#'
                && line.as_bytes()[start - 1] != b'_';
        let rest = &line[start + "positional ".len()..];
        let ident_len = rest
            .bytes()
            .take_while(|&c| c.is_ascii_alphanumeric() || c == b'_')
            .count();
        if prev_ok && ident_len > 0 && rest[ident_len..].trim_start().starts_with(':') {
            return true;
        }
        pos = start + 1;
    }
    false
}

fn find_internal_milestone_jargon(line: &str, allow_patent_b2: bool) -> Option<&'static str> {
    if line.contains("Deferred:") {
        return Some("Deferred:");
    }
    let bytes = line.as_bytes();
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut i = 0;
    while i < bytes.len() {
        let at_start = i == 0 || !is_word(bytes[i - 1]);
        if at_start && bytes[i].is_ascii_uppercase() {
            let rest = &line[i..];
            if bytes[i] == b'R'
                && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)
                && let Some(dash) = rest[1..].find('-')
                && dash >= 1
                && rest[1..1 + dash].bytes().all(|b| b.is_ascii_digit())
                && rest
                    .as_bytes()
                    .get(2 + dash)
                    .is_some_and(u8::is_ascii_digit)
            {
                return Some("R<ring>-<task>");
            }
            if bytes[i] == b'B'
                && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)
                && let digits = rest[1..].bytes().take_while(u8::is_ascii_digit).count()
                && (1..=2).contains(&digits)
                && bytes.get(i + 1 + digits).is_none_or(|&b| !is_word(b))
                && !(allow_patent_b2 && &rest[..1 + digits] == "B2")
            {
                return Some("B<batch>");
            }
            for (prefix, label, digit_only) in [
                ("Wave ", "Wave N", true),
                ("Round ", "Round N", true),
                ("Pass-", "Pass-N", true),
                ("CR", "CR<n>", true),
                ("Shard-", "Shard-X", false),
                ("Shard ", "Shard X", false),
                ("Bucket ", "Bucket X", false),
            ] {
                if let Some(after) = rest.strip_prefix(prefix) {
                    let b0 = after.as_bytes().first().copied();
                    let matched = if digit_only {
                        b0.is_some_and(|b| b.is_ascii_digit())
                            && (prefix != "CR"
                                || after
                                    .bytes()
                                    .find(|b| !b.is_ascii_digit())
                                    .is_none_or(|b| !is_word(b)))
                    } else {
                        b0.is_some_and(|b| b.is_ascii_digit() || b.is_ascii_uppercase())
                            && after.as_bytes().get(1).is_none_or(|&b| !is_word(b))
                    };
                    if matched {
                        return Some(label);
                    }
                }
            }
        }
        i += 1;
    }
    None
}

#[test]
fn t03_design_public_hygiene_and_retired_syntax_checks() -> TestRes {
    const VENDORS: &[&str] = &[
        concat!("clau", "de"),
        concat!("anthr", "opic"),
        concat!("open", "ai"),
        concat!("chat", "gpt"),
        concat!("gem", "ini"),
        concat!("co", "dex"),
        concat!("fab", "le"),
        concat!("car", "bon"),
        concat!("ast", "ra"),
        concat!("op", "us"),
    ];
    let root = repo_root()?;
    let mut files = collect_md(&root.join("design"))?;
    files.push(root.join("README.md"));
    let mut bad = Vec::new();
    for file in files {
        let allow_b2 = file.file_name().and_then(|n| n.to_str()) == Some("bibliography.md");
        let txt = fs::read_to_string(&file).map_err(|e| format!("read {}: {e}", file.display()))?;
        for (i, line) in txt.lines().enumerate() {
            let (n, lo) = (i + 1, line.to_ascii_lowercase());
            for p in [concat!("/ho", "me/"), concat!("/Us", "ers/")] {
                if line.contains(p) {
                    bad.push(format!("{}:{n}: forbidden `{p}`", file.display()));
                }
            }
            let todo_line = line.replace("docs/TODO.md", "");
            for m in [concat!("TO", "DO"), concat!("FIX", "ME")] {
                if has_word(&todo_line, m, true) {
                    bad.push(format!("{}:{n}: forbidden `{m}`", file.display()));
                }
            }
            for &v in VENDORS {
                if has_word(&lo, v, false) {
                    bad.push(format!("{}:{n}: forbidden `{v}`", file.display()));
                }
            }
            if lo.contains(concat!("gp", "t-")) {
                bad.push(format!("{}:{n}: forbidden prefix", file.display()));
            }
            if has_stale_positional_param_syntax(line) {
                bad.push(format!(
                    "{}:{n}: stale retired `positional` parameter syntax",
                    file.display()
                ));
            }
            if let Some(tag) = find_internal_milestone_jargon(line, allow_b2) {
                bad.push(format!(
                    "{}:{n}: internal ring/batch jargon ({tag})",
                    file.display()
                ));
            }
        }
    }
    if !bad.is_empty() {
        return Err(format!(
            "{} hygiene violation(s):\n{}",
            bad.len(),
            bad.join("\n")
        ));
    }
    let (neg_m, neg_v) = (concat!("TO", "DO"), concat!("clau", "de"));
    if !has_word(&format!("// {neg_m}: x"), neg_m, true)
        || !has_word(&format!("by {neg_v}"), neg_v, false)
        || !has_stale_positional_param_syntax("f(positional x: int) = x;")
        || find_internal_milestone_jargon("sealed in R9-04c", false).is_none()
        || find_internal_milestone_jargon("target Deferred: mcu", false).is_none()
        || find_internal_milestone_jargon("B12 regression", false).is_none()
        || find_internal_milestone_jargon("Wave 3 merge", false).is_none()
        || find_internal_milestone_jargon("Round 2 findings", false).is_none()
        || find_internal_milestone_jargon("Shard-A split", false).is_none()
        || find_internal_milestone_jargon("CR3 gate", false).is_none()
        || find_internal_milestone_jargon("US 11,481,208 B2", true).is_some()
        || find_internal_milestone_jargon("Wave stamps and Round to integral", false).is_some()
        || find_internal_milestone_jargon("Layers R0–R9", false).is_some()
    {
        return Err("negative control: hygiene detector missed known violation".to_owned());
    }
    Ok(())
}

#[test]
fn t04_all_doc_zed_fences_dot_assign_110_col_and_canon_fmt() -> TestRes {
    let root = repo_root()?;
    let files = collect_all_doc_md(&root)?;
    let (mut total_fences, mut canon_checked, mut errs) = (0usize, 0usize, Vec::new());
    for file in &files {
        let rel = file.strip_prefix(&root).unwrap_or(file).display();
        let md = fs::read_to_string(file).map_err(|e| format!("read {rel}: {e}"))?;
        for (start, body, is_neg) in extract_zed_fences(&md) {
            total_fences += 1;
            let lbl = format!("{rel}:L{start}");
            let (ln, cols) = max_line_cols(&body);
            if cols > DOC_CANON_LINE_WIDTH {
                errs.push(format!(
                    "{lbl}: line {ln} has {cols} cols (> {DOC_CANON_LINE_WIDTH})"
                ));
            }
            if is_neg {
                continue;
            }
            for (idx, line) in body.lines().enumerate() {
                if has_retired_positional_decl_keyword(line) {
                    errs.push(format!(
                        "{lbl}: line {} contains retired `positional` keyword: {}",
                        idx + 1,
                        line.trim()
                    ));
                }
            }
            if has_retired_block_local(&body) {
                errs.push(format!(
                    "{lbl}: contains retired block-level `local` inside `{{ ... }}`"
                ));
            }
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &body, &mut interner, SyntaxMode::DotAssign);
            if parsed.errors.is_empty() && !parsed.top_decls.is_empty() {
                canon_checked += 1;
                if let Err(e) = check_canon_dot_zero_drift(&lbl, &body) {
                    errs.push(e);
                }
            }
        }
    }
    if total_fences < 70 || canon_checked < 40 {
        return Err(format!(
            "unexpected fence counts: total={total_fences}, canon_checked={canon_checked}"
        ));
    }
    if !errs.is_empty() {
        return Err(format!(
            "{} doc fence error(s) (checked {canon_checked}/{total_fences}):\n{}",
            errs.len(),
            errs.join("\n")
        ));
    }
    if !has_retired_positional_decl_keyword("f(positional x: int) = x;")
        || has_retired_positional_decl_keyword("struct Param { kind: #positional | #named }")
    {
        return Err("negative control: positional detector misclassified input".to_owned());
    }
    if !has_retired_block_local("f() -> int { local x = 1; x }")
        || has_retired_block_local("local f() -> int = 1;\nstruct S { local x: int }")
    {
        return Err("negative control: block-local detector misclassified input".to_owned());
    }
    eprintln!(
        "[r9_design_prompt_verify] verified {canon_checked}/{total_fences} parseable `zed` fences at 0-drift CanonFmt(DotAssign) <= {DOC_CANON_LINE_WIDTH} cols"
    );
    Ok(())
}

fn check_cited_repo_paths(root: &Path) -> TestRes {
    let mut files = collect_md(&root.join("design"))?;
    files.push(root.join("README.md"));
    let mut missing = Vec::new();
    for file in files {
        let txt = fs::read_to_string(&file).map_err(|e| format!("read {}: {e}", file.display()))?;
        for (idx, line) in txt.lines().enumerate() {
            let mut rest = line;
            while let Some(s) = rest.find('`') {
                rest = &rest[s + 1..];
                let Some(e) = rest.find('`') else { break };
                let tok = &rest[..e];
                rest = &rest[e + 1..];
                let is_repo_file = (tok.starts_with("crates/") || tok.starts_with("zed/"))
                    && [".rs", ".zed", ".peg", ".manifest"]
                        .iter()
                        .any(|ext| tok.ends_with(ext))
                    && !tok.contains('*')
                    && !tok.contains('<')
                    && !tok.contains('{');
                if is_repo_file && !root.join(tok).exists() {
                    missing.push(format!("{}:{}: missing `{tok}`", file.display(), idx + 1));
                }
            }
        }
    }
    if !missing.is_empty() {
        return Err(format!(
            "{} stale cited repo path(s):\n{}",
            missing.len(),
            missing.join("\n")
        ));
    }
    Ok(())
}

#[test]
fn t05_design_spec_impl_facts_match_crates() -> TestRes {
    let root = repo_root()?;
    let rule_count = all_rules().len();
    if rule_count != 393 || lookup_rule("E_TYPED_HOLE").is_none() {
        return Err(format!(
            "diag catalog mismatch: count={rule_count}, E_TYPED_HOLE={}",
            lookup_rule("E_TYPED_HOLE").is_some()
        ));
    }
    let count_str = rule_count.to_string();
    for rel in [
        "README.md",
        "design/ZED_AUTHORING_PROMPT.md",
        "design/04-type-system-and-verification/07-diagnostics-and-repairs.md",
        "design/06-tooling-and-architecture/01-tooling-and-ide.md",
    ] {
        let txt = fs::read_to_string(root.join(rel)).map_err(|e| format!("read {rel}: {e}"))?;
        if !txt.contains(&count_str) {
            return Err(format!("{rel} does not match catalog count {rule_count}"));
        }
    }
    if prelude_facet_defs().len() != 25 || language_defined_facts().len() != 35 {
        return Err(format!(
            "facet/fact count drift: prelude={}, lang_facts={}",
            prelude_facet_defs().len(),
            language_defined_facts().len()
        ));
    }
    if (cpu_feat::X86_V4 & cpu_feat::SHA) != 0
        || (cpu_feat::X86_V4_PLUS & cpu_feat::SHA) != 0
        || (cpu_feat::AARCH64_SVE2 & cpu_feat::ARM_SVE2) == 0
    {
        return Err("SIMD tier mask drift (X86_V4/SHA or AARCH64_SVE2/ARM_SVE2)".to_owned());
    }
    for alias in ["pmu", "bench"] {
        let cap = Capability::parse(alias)
            .map_err(|e| format!("Capability::parse({alias}): {e}"))?
            .canonical();
        if cap != Capability::Port("Pmu".to_owned()) {
            return Err(format!("expected `{alias}` -> port(Pmu), got {cap}"));
        }
    }
    for builtin in ["readBytes", "writeBytes", "readFileBytes", "writeFileBytes"] {
        if builtin_call_capability(builtin) != Some(Capability::Port("Files".to_owned())) {
            return Err(format!("expected `{builtin}` -> port(Files)"));
        }
    }
    let active_targets: Vec<&str> = SEVEN_TARGETS
        .iter()
        .filter(|t| t.lifecycle == "release")
        .map(|t| t.id)
        .collect();
    let planned_targets: Vec<&str> = SEVEN_TARGETS
        .iter()
        .filter(|t| t.lifecycle == "planned")
        .map(|t| t.id)
        .collect();
    if active_targets != ["cpu", "wasm", "gpu", "c-library"]
        || planned_targets != ["cluster", "hdl", "mcu"]
    {
        return Err(format!(
            "target lifecycle drift: active={active_targets:?}, planned={planned_targets:?}"
        ));
    }
    let active_backends: Vec<&str> = BACKEND_SPECS
        .iter()
        .filter(|b| b.lifecycle == "release")
        .map(|b| b.id)
        .collect();
    if active_backends != ["cranelift", "pure-zed", "mlir-llvm", "wami"] {
        return Err(format!(
            "backend lifecycle drift: active={active_backends:?}"
        ));
    }
    check_cited_repo_paths(&root)
}
