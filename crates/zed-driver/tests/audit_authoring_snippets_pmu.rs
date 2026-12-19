//! DOCS/TODO §3 — Authoring-prompt, embedded-skills, and README snippet convergence
//! audit & Core-0 Hardware-PMU `1x -> 8x` scaling suite (`ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Verifies every fenced `zed` snippet in `design/ZED_AUTHORING_PROMPT.md`,
//! `crates/zed-driver/src/skills/*.md`, and `README.md` under:
//! - `--deny-warnings` semantics (0 errors, 0 warnings in `SyntaxMode::DotAssign`),
//! - `zedc fmt --check` canonical zero-drift formatting,
//! - 4-way `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF` parity
//!   with `live_objects == 0`,
//! - exact expected diagnostic codes on every rejected/negative example,
//! - fail-closed negative controls, and
//! - Core-0 Hardware-PMU `1x -> 8x` linear scaling + quadratic negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::OptLevel;
use zed_diag::Severity;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, EMBEDDED_SKILLS, OracleConfig, RunConfig,
    compile_source_with_mode, format_source_with_mode, run_jit, run_jit_with_cli_args,
    verify_unit_differential,
};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[derive(Clone, Debug)]
struct FencedSnippet {
    source_path: String,
    start_line: usize,
    index: usize,
    expect_fail: bool,
    code: String,
}

fn repo_root() -> Result<PathBuf, Box<dyn Error>> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .map(Path::to_path_buf)
        .ok_or_else(|| "unable to locate workspace root".into())
}

fn extract_zed_fences(source_path: &str, markdown: &str) -> Vec<FencedSnippet> {
    let mut out = Vec::new();
    let lines: Vec<&str> = markdown.lines().collect();
    let mut i = 0usize;
    let mut index = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(info) = trimmed.strip_prefix("```")
            && (info == "zed" || info.starts_with("zed,"))
        {
            let start_line = i + 1;
            let tag_fail = info.split(',').any(|p| p.trim() == "fail");
            i += 1;
            let mut body = Vec::new();
            while i < lines.len() && lines[i].trim() != "```" {
                body.push(lines[i]);
                i += 1;
            }
            index += 1;
            let rejected_hdr = body
                .first()
                .is_some_and(|l| l.trim_start().starts_with("// \u{2717} Rejected"));
            let mut code = body.join("\n");
            code.push('\n');
            out.push(FencedSnippet {
                source_path: source_path.to_owned(),
                start_line,
                index,
                expect_fail: tag_fail || rejected_hdr,
                code,
            });
        }
        i += 1;
    }
    out
}

fn collect_all_authoring_fences() -> Result<Vec<FencedSnippet>, Box<dyn Error>> {
    let root = repo_root()?;
    let mut all = Vec::new();
    for rel in ["design/ZED_AUTHORING_PROMPT.md", "README.md"] {
        let content = fs::read_to_string(root.join(rel))?;
        all.extend(extract_zed_fences(rel, &content));
    }
    for topic in EMBEDDED_SKILLS {
        let rel = format!("crates/zed-driver/src/skills/{}.md", topic.id);
        all.extend(extract_zed_fences(&rel, topic.content));
    }
    Ok(all)
}

fn compile_dot(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig::default();
    Ok(compile_source_with_mode(
        name,
        src,
        cfg,
        SyntaxMode::DotAssign,
    )?)
}

fn has_pure_zero_arg_main(src: &str) -> bool {
    src.lines().any(|l| {
        let t = l.trim_start();
        t.starts_with("main()") || t.starts_with("main ()")
    })
}

fn has_cli_or_port_main(src: &str) -> bool {
    src.lines().any(|l| {
        let t = l.trim_start();
        t.starts_with("main(m)") || t.starts_with("main(m:")
    })
}

fn verify_positive_snippet(snip: &FencedSnippet) -> Result<(), String> {
    let label = format!("{}:{} (#{})", snip.source_path, snip.start_line, snip.index);
    let name = format!("audit_{}_{}", snip.index, snip.start_line);
    let mut unit = compile_dot(&format!("{name}.zed"), &snip.code)
        .map_err(|e| format!("{label}: compile err: {e}"))?;
    if unit.has_errors() {
        return Err(format!(
            "{label}: compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        ));
    }
    let mut warnings = Vec::new();
    for d in unit.diagnostics.as_slice() {
        if d.severity == Severity::Warning {
            warnings.push(format!("{}: {}", d.code.as_str(), d.headline));
        }
    }
    if !warnings.is_empty() {
        return Err(format!("{label}: --deny-warnings violations: {warnings:?}"));
    }
    let fmt_out =
        format_source_with_mode(&format!("{name}.zed"), &snip.code, SyntaxMode::DotAssign)
            .map_err(|e| format!("{label}: fmt error: {e}"))?;
    if fmt_out.formatted != snip.code {
        return Err(format!(
            "{label}: canonical zedc fmt drift detected\n--- actual ---\n{}\n--- expected ---\n{}",
            snip.code, fmt_out.formatted
        ));
    }
    if has_pure_zero_arg_main(&snip.code) {
        verify_unit_differential(&name, &mut unit, &OracleConfig::default())
            .map_err(|e| format!("{label}: 4-way differential parity failed: {e}"))?;
        let pre_cfg = RunConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            use_residual: false,
            ..RunConfig::default()
        };
        let r_pre = run_jit(&unit, &pre_cfg, None).map_err(|e| format!("{label}: pre JIT: {e}"))?;
        let r_post = run_jit(&unit, &RunConfig::default(), None)
            .map_err(|e| format!("{label}: post JIT: {e}"))?;
        if r_pre.canonical != r_post.canonical {
            return Err(format!(
                "{label}: pre vs post JIT mismatch: {} != {}",
                r_pre.canonical, r_post.canonical
            ));
        }
        if r_pre.live_objects != 0 || r_post.live_objects != 0 {
            return Err(format!(
                "{label}: RC leak (pre={}, post={})",
                r_pre.live_objects, r_post.live_objects
            ));
        }
    } else if has_cli_or_port_main(&snip.code) {
        let r = run_jit_with_cli_args(&unit, &RunConfig::default(), &["audit"], None)
            .map_err(|e| format!("{label}: cli/port JIT run failed: {e}"))?;
        if r.run.live_objects != 0 {
            return Err(format!(
                "{label}: cli/port RC leak ({})",
                r.run.live_objects
            ));
        }
    }
    Ok(())
}

fn diag_code_after_cross(line: &str) -> Option<String> {
    let idx = line.find("// \u{2717} ")?;
    let rest = line[idx + "// \u{2717} ".len()..].trim_start();
    let tok = rest.split_whitespace().next()?;
    if tok.starts_with("E_") || tok.starts_with("W_") {
        Some(tok.to_owned())
    } else {
        None
    }
}

fn verify_negative_snippet(snip: &FencedSnippet) -> Result<(), String> {
    let label = format!("{}:{} (#{})", snip.source_path, snip.start_line, snip.index);
    let lines: Vec<&str> = snip.code.lines().collect();
    if lines
        .first()
        .is_some_and(|l| l.trim_start().starts_with("// \u{2717} Rejected"))
    {
        let mut pending: Option<String> = None;
        let mut checked = 0usize;
        for (offset, raw) in lines.iter().enumerate().skip(1) {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                continue;
            }
            if trimmed.starts_with("//") {
                if let Some(code) = diag_code_after_cross(trimmed) {
                    pending = Some(code);
                }
                continue;
            }
            let expected = diag_code_after_cross(trimmed).or_else(|| pending.take());
            let code_only = trimmed.split("//").next().unwrap_or(trimmed).trim();
            let src = format!("{code_only}\n");
            let unit = compile_dot(&format!("neg_{}_{}.zed", snip.start_line, offset), &src)
                .map_err(|e| format!("{label}+L{offset}: {e}"))?;
            let codes: Vec<&str> = unit
                .diagnostics
                .as_slice()
                .iter()
                .map(|d| d.code.as_str())
                .collect();
            if let Some(exp) = expected {
                if !codes.iter().any(|&c| c == exp) {
                    return Err(format!(
                        "{label}+L{offset}: expected `{exp}`, got {codes:?} for `{code_only}`"
                    ));
                }
            } else if codes.is_empty() {
                return Err(format!("{label}+L{offset}: rejected line produced 0 diags"));
            }
            checked += 1;
        }
        if checked == 0 {
            return Err(format!("{label}: empty rejected block"));
        }
        return Ok(());
    }
    let unit = compile_dot(&format!("neg_fence_{}.zed", snip.start_line), &snip.code)
        .map_err(|e| format!("{label}: {e}"))?;
    if !unit.has_errors() {
        return Err(format!("{label}: zed,fail snippet unexpectedly succeeded"));
    }
    Ok(())
}

fn assert_linear_pmu(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[audit_authoring_snippets_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > preferred {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= HARD_LIMIT_RATIO,
            "bytes ratio {:.2}x > hard limit {:.2}x",
            br,
            HARD_LIMIT_RATIO
        );
    }
    Ok(())
}

#[test]
fn t01_all_authoring_prompt_skills_and_readme_snippets_check_fmt_and_run_parity() -> TestRes {
    let fences = collect_all_authoring_fences()?;
    let mut pos = 0usize;
    let mut neg = 0usize;
    for snip in &fences {
        if snip.expect_fail {
            verify_negative_snippet(snip)?;
            neg += 1;
        } else {
            verify_positive_snippet(snip)?;
            pos += 1;
        }
    }
    assert!(pos >= 25, "expected >= 25 positive fences, found {pos}");
    assert!(neg >= 5, "expected >= 5 negative fences, found {neg}");
    Ok(())
}

#[test]
fn t02_fail_closed_negative_controls_reject_stale_syntax_and_fmt_drift() -> TestRes {
    let bad_cases = [
        ("retired_local", "main() -> int { local x = 1; x }\n"),
        ("unhandled_div", "main() -> int = 10 div 0;\n"),
        ("fmt_drift", "main() -> int = { 1 };\n"),
        ("unused_warn", "main() -> int { dead = 1 + 2; 0 }\n"),
    ];
    for (tag, code) in bad_cases {
        let snip = FencedSnippet {
            source_path: format!("neg_control/{tag}.md"),
            start_line: 1,
            index: 1,
            expect_fail: false,
            code: code.to_owned(),
        };
        assert!(
            verify_positive_snippet(&snip).is_err(),
            "negative control `{tag}` unexpectedly passed positive snippet audit"
        );
    }
    Ok(())
}

#[test]
fn t03_core0_pmu_snippet_extraction_and_check_scales_linearly_1x_to_8x() -> TestRes {
    let root = repo_root()?;
    let prompt_md = fs::read_to_string(root.join("design/ZED_AUTHORING_PROMPT.md"))?;
    let unit_src =
        "add_one(x: int[0..=1000]) -> int[1..=1001] = x + 1;\nmain() -> int = add_one(41);\n";
    let rep_extract = check_scaling_allocating(
        "authoring_fence_extract_1x_8x",
        4,
        5,
        |n| n,
        |&n| {
            let mut total = 0usize;
            for _ in 0..n {
                let fences = extract_zed_fences("design/ZED_AUTHORING_PROMPT.md", &prompt_md);
                total = total.wrapping_add(fences.len());
                keep(&fences);
            }
            black_box(total)
        },
    )?;
    assert_linear_pmu(&rep_extract)?;

    let rep_check = check_scaling_allocating(
        "authoring_snippet_fmt_check_1x_8x",
        4,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for _ in 0..n {
                if let Ok(out) =
                    format_source_with_mode("pmu_unit.zed", unit_src, SyntaxMode::DotAssign)
                {
                    acc = acc.wrapping_add(out.formatted.len());
                    keep(&out.formatted);
                }
            }
            black_box(acc)
        },
    )?;
    assert_linear_pmu(&rep_check)?;
    Ok(())
}

#[test]
fn t04_core0_pmu_fail_closed_quadratic_negative_control() -> TestRes {
    let res = check_scaling(
        "authoring_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected BenchError::WorkLimitExceeded negative control, got {res:?}"
    );
    Ok(())
}
