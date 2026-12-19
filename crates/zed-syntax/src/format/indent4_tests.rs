//! Unit, idempotence, 110-column wrapping, corpus, and fence-readiness tests for
//! configurable `IndentWidth::{Two, Four}` in [`super`].

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_intern::Interner;
use zed_span::FileId;

use super::{
    CANON_INDENT_WIDTH, CANON_INDENT_WIDTH_4, CANON_LINE_WIDTH, DocArena, IndentWidth,
    format_module_canonical_with_indent, format_source_canonical_with_indent,
    format_source_canonical_with_options_and_indent,
};
use crate::ast::SyntaxMode;
use crate::format::{CanonicalFormatError, FormatOptions, format_source_canonical};
use crate::parser::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn max_line_cols(text: &str) -> usize {
    text.split('\n')
        .map(|line| line.chars().count())
        .max()
        .unwrap_or(0)
}

fn canon4_checked(src: &str) -> Result<String, Box<dyn Error>> {
    let fid = FileId(0);
    let pass1 = format_source_canonical_with_indent(fid, src, IndentWidth::Four)?;
    let pass2 = format_source_canonical_with_indent(fid, &pass1.formatted, IndentWidth::Four)?;
    assert!(
        !pass2.changed,
        "canon4 not idempotent on:\n{}",
        pass1.formatted
    );
    assert_eq!(pass2.formatted, pass1.formatted);
    Ok(pass1.formatted)
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(|e| e.ok().map(|ent| ent.path()))
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

#[test]
fn indent_width_options_scaling_and_cli_parsing() -> TestRes {
    assert_eq!(CANON_INDENT_WIDTH, 2);
    assert_eq!(CANON_INDENT_WIDTH_4, 4);
    assert_eq!(IndentWidth::default(), IndentWidth::Two);
    assert_eq!(IndentWidth::Two.spaces(), 2);
    assert_eq!(IndentWidth::Four.spaces(), 4);

    assert_eq!(IndentWidth::from_spaces(2), Some(IndentWidth::Two));
    assert_eq!(IndentWidth::from_spaces(4), Some(IndentWidth::Four));
    assert_eq!(IndentWidth::from_spaces(0), None);
    assert_eq!(IndentWidth::from_spaces(8), None);

    assert_eq!(IndentWidth::Two.scale_indent(0), 0);
    assert_eq!(IndentWidth::Two.scale_indent(2), 2);
    assert_eq!(IndentWidth::Two.scale_indent(4), 4);
    assert_eq!(IndentWidth::Four.scale_indent(0), 0);
    assert_eq!(IndentWidth::Four.scale_indent(2), 4);
    assert_eq!(IndentWidth::Four.scale_indent(4), 8);
    assert_eq!(IndentWidth::Four.scale_indent(6), 12);

    assert_eq!(IndentWidth::parse_cli_args(&[])?, IndentWidth::Two);
    assert_eq!(
        IndentWidth::parse_cli_args(&["--check", "--indent", "4"])?,
        IndentWidth::Four
    );
    assert_eq!(
        IndentWidth::parse_cli_args(&["--indent=4"])?,
        IndentWidth::Four
    );
    assert_eq!(
        IndentWidth::parse_cli_args(&["--indent", "4", "--indent=2"])?,
        IndentWidth::Two
    );
    assert_eq!(
        IndentWidth::parse_cli_args(&["--indent", "2"])?,
        IndentWidth::Two
    );
    assert!(IndentWidth::parse_cli_args(&["--indent"]).is_err());
    assert!(IndentWidth::parse_cli_args(&["--indent", "3"]).is_err());
    assert!(IndentWidth::parse_cli_args(&["--indent=8"]).is_err());
    Ok(())
}

#[test]
fn stateless_render_width_tag_switches_indent_cleanly() {
    let mut arena = DocArena::default();
    let body = arena.static_text("x");
    let nl = arena.hard_line();
    let inner = arena.concat(&[nl, body]);
    let nested = arena.nest(CANON_INDENT_WIDTH, inner);
    let lb = arena.static_text("{");
    let rb = arena.static_text("}");
    let root = arena.concat(&[lb, nested, nl, rb]);

    assert_eq!(arena.render(root, CANON_LINE_WIDTH), "{\n  x\n}\n");
    assert_eq!(
        arena.render(root, IndentWidth::Two.encode_render_width(CANON_LINE_WIDTH)),
        "{\n  x\n}\n"
    );
    assert_eq!(
        arena.render(
            root,
            IndentWidth::Four.encode_render_width(CANON_LINE_WIDTH)
        ),
        "{\n    x\n}\n"
    );
    assert_eq!(
        arena.render_with_indent(root, CANON_LINE_WIDTH, IndentWidth::Four),
        "{\n    x\n}\n"
    );
    assert_eq!(arena.render(root, CANON_LINE_WIDTH), "{\n  x\n}\n");
}

#[test]
fn doc_arena_primitives_and_fits_edge_cases() {
    let mut arena = DocArena::default();
    assert_eq!(arena.static_text(""), arena.empty());
    assert_eq!(arena.text(""), arena.empty());
    assert_eq!(arena.group(arena.empty()), arena.empty());
    assert_eq!(arena.concat(&[]), arena.empty());

    let c_ascii = arena.char_doc('a');
    let c_utf8 = arena.char_doc('λ');
    assert_eq!(arena.nest(0, c_ascii), c_ascii);
    assert_eq!(arena.nest(2, arena.empty()), arena.empty());
    assert_eq!(arena.concat(&[arena.empty(), c_ascii]), c_ascii);

    // Multi-line text leaf + IfBreak + Nest + Group + Concat + BlankLine + SoftLine + CommentReflow.
    let ml = arena.text("head\ntail");
    let comma = arena.static_text(",");
    let tail_if = arena.if_break(comma, arena.empty());
    let g_inner = arena.concat(&[c_ascii, arena.line(), c_utf8, tail_if]);
    let g = arena.group(g_inner);
    let cm = arena.comment_reflow("//", "alpha beta gamma delta epsilon zeta eta theta");
    let nl_cm = arena.concat(&[arena.hard_line(), cm]);
    let nested_cm = arena.nest(CANON_INDENT_WIDTH, nl_cm);
    let cafe = arena.text("café");
    let soft = arena.concat(&[arena.soft_line(), cafe]);
    let nested_soft = arena.nest(CANON_INDENT_WIDTH, soft);
    let sp = arena.static_text(" ");
    let ml_cat = arena.concat(&[c_ascii, sp]);
    let grp_ml = arena.group(ml_cat);
    let ok_txt = arena.text("ok");
    let ok_nest = arena.nest(CANON_INDENT_WIDTH, ok_txt);
    let grp_nest = arena.group(ok_nest);
    let root = arena.concat(&[
        grp_ml,
        ml,
        arena.blank_line(),
        g,
        arena.hard_line(),
        grp_nest,
        nested_soft,
        nested_cm,
    ]);

    let r2 = arena.render_with_indent(root, 24, IndentWidth::Two);
    let r4 = arena.render_with_indent(root, 24, IndentWidth::Four);
    assert!(r2.contains("\n  // alpha"));
    assert!(r4.contains("\n    // alpha"));
    assert!(r4.contains("café"));

    // Group followed by CommentReflow forces break in `fits()`.
    let ab = arena.text("ab");
    let cd = arena.text("cd");
    let ab_cd = arena.concat(&[ab, arena.line(), cd]);
    let g_before_cm = arena.group(ab_cd);
    let cm2 = arena.comment_reflow("//", "note");
    let seq = arena.concat(&[g_before_cm, cm2]);
    let out_seq = arena.render_with_indent(seq, 80, IndentWidth::Four);
    assert!(out_seq.contains("ab\ncd// note"));
}

#[test]
fn canon4_depths_packed_imports_wrapping_and_modes() -> TestRes {
    let fid = FileId(0);

    // 1. Nested loop and match at 1, 2, and 3 levels (4, 8, 12 spaces).
    let src_nest = "classify(x: int) -> int {\n  v = x + 1;\n  match v {\n    0 -> {\n      a = 1;\n      a + 1\n    },\n    _ -> 3,\n  }\n}\n";
    let out_nest = canon4_checked(src_nest)?;
    assert!(
        out_nest.contains("\n    v = x + 1;\n    match v {\n        0 -> {\n            a = 1;\n")
    );
    assert!(out_nest.contains("\n        _ -> 3,\n    }\n"));

    // 2. Default 2-space formatter remains completely unaffected.
    let out2 = format_source_canonical(fid, src_nest)?;
    assert!(out2.formatted.contains("\n  v = x + 1;\n  match v {\n"));

    // 3. Packed consecutive top-level imports & 4-space wrapped multi-line import.
    let messy_imp = "//! Header.\n\nimport alpha.one.{a, b};\n\n\nimport beta.two.{c};\n\nf(x: int) -> int = x;\n";
    let out_imp = canon4_checked(messy_imp)?;
    assert_eq!(
        out_imp,
        "//! Header.\n\nimport alpha.one.{a, b};\nimport beta.two.{c};\n\nf(x: int) -> int = x;\n"
    );

    let long_imp = "import syntax.format.canon_core.{BuildTask, CanonFmt, canon_close_frame, canon_emit_doc, canon_finish_root, canon_flush_pending, canon_new, canon_sym};\n\nimport span.types.{FileId};\n\ng(x: int) -> int = x;\n";
    let out_long_imp = canon4_checked(long_imp)?;
    assert!(max_line_cols(&out_long_imp) <= CANON_LINE_WIDTH);
    assert!(out_long_imp.contains("\n    BuildTask,\n    CanonFmt,\n"));
    assert!(out_long_imp.contains("\n};\nimport span.types.{FileId};\n\ng(x: int) -> int = x;\n"));

    // 4. 110-col wrapping & narrow custom width (60 cols) & comment reflow at 4-space indent.
    let long_sig = "compute_weighted_accumulator(first_parameter: int, second_parameter: int, third_parameter: int, fourth_parameter: int) -> int = first_parameter + second_parameter + third_parameter + fourth_parameter;\n";
    let out_sig = canon4_checked(long_sig)?;
    assert!(max_line_cols(&out_sig) <= CANON_LINE_WIDTH);
    assert!(out_sig.contains("\n    first_parameter: int,\n    second_parameter: int,\n"));

    let narrow = FormatOptions {
        mode: SyntaxMode::DotAssign,
        line_width: 60,
    };
    let n1 =
        format_source_canonical_with_options_and_indent(fid, long_sig, narrow, IndentWidth::Four)?;
    let n2 = format_source_canonical_with_options_and_indent(
        fid,
        &n1.formatted,
        narrow,
        IndentWidth::Four,
    )?;
    assert!(max_line_cols(&n1.formatted) <= 60);
    assert!(!n2.changed && n2.formatted == n1.formatted);

    // 5. UTF-8 comments, #legacy mode, format_module_canonical_with_indent, and convergence.
    let utf8_src = "/// UTF-8 doc: café & λ.\nsafe_get(xs: [int], i: int) -> int {\n  // inline note: π\n  idx = i;\n  xs[idx] else #outOfBounds -> -1\n}\n";
    let out_utf8 = canon4_checked(utf8_src)?;
    assert!(out_utf8.contains("café & λ"));
    assert!(out_utf8.contains("\n    // inline note: π\n    idx = i;\n"));

    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(fid, utf8_src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty());
    let mod_out = format_module_canonical_with_indent(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        IndentWidth::Four,
    );
    assert!(mod_out.contains("\n    idx = i;\n"));

    let leg_src = "f(x: int) -> int {\n  local y = x + 1;\n  y * 2\n}\n";
    let leg_opt = FormatOptions::for_mode(SyntaxMode::Legacy);
    let l1 =
        format_source_canonical_with_options_and_indent(fid, leg_src, leg_opt, IndentWidth::Four)?;
    let l2 = format_source_canonical_with_options_and_indent(
        fid,
        &l1.formatted,
        leg_opt,
        IndentWidth::Four,
    )?;
    assert!(l1.formatted.contains("\n    local y = x + 1;\n    y * 2\n"));
    assert!(!l2.changed && l2.formatted == l1.formatted);

    // 6. Fail-closed negative control on invalid syntax.
    let err = format_source_canonical_with_indent(fid, "f(x: int -> int = {\n", IndentWidth::Four);
    assert!(matches!(err, Err(CanonicalFormatError::ParseFailed(_))));
    Ok(())
}

#[test]
fn canon4_idempotent_across_all_31_corpus_programs_and_selfhost_samples() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    collect_zed_files(&root.join("zed/corpus"), &mut files)?;
    assert!(
        files.len() >= 31,
        "expected >= 31 corpus .zed files, found {}",
        files.len()
    );

    let extra_samples = [
        "zed/selfhost/syntax/fmt_indent4.zed",
        "zed/selfhost/syntax/fmt_indent4_tests.zed",
        "zed/selfhost/syntax/format/doc.zed",
        "zed/selfhost/syntax/format/canon.zed",
    ];
    for rel in extra_samples {
        files.push(root.join(rel));
    }

    for (idx, path) in files.iter().enumerate() {
        let src = fs::read_to_string(path)?;
        let fid = FileId(u32::try_from(idx).unwrap_or(0));
        let pass1 = format_source_canonical_with_indent(fid, &src, IndentWidth::Four)
            .map_err(|e| format!("pass1 failed for {}: {e}", path.display()))?;
        let pass2 = format_source_canonical_with_indent(fid, &pass1.formatted, IndentWidth::Four)
            .map_err(|e| format!("pass2 failed for {}: {e}", path.display()))?;
        assert!(
            !pass2.changed && pass2.formatted == pass1.formatted,
            "canon4 not idempotent on {}",
            path.display()
        );
    }
    Ok(())
}

#[test]
fn canon4_markdown_zed_fences_are_idempotent() -> TestRes {
    let root = repo_root();
    let md_files = [
        root.join("design/ZED_AUTHORING_PROMPT.md"),
        root.join("design/02-lexical-and-syntax/03-canonical-formatting.md"),
        root.join("README.md"),
    ];
    let mut checked_fences = 0usize;
    for path in md_files {
        let content = fs::read_to_string(&path)?;
        let mut in_zed = false;
        let mut buf = String::new();
        for line in content.lines() {
            if !in_zed {
                let trimmed = line.trim();
                if (trimmed == "```zed" || trimmed.starts_with("```zed "))
                    && !trimmed.contains("pseudo")
                {
                    in_zed = true;
                    buf.clear();
                }
            } else if line.trim() == "```" {
                in_zed = false;
                if let Ok(pass1) =
                    format_source_canonical_with_indent(FileId(0), &buf, IndentWidth::Four)
                {
                    let pass2 = format_source_canonical_with_indent(
                        FileId(0),
                        &pass1.formatted,
                        IndentWidth::Four,
                    )?;
                    assert!(
                        !pass2.changed && pass2.formatted == pass1.formatted,
                        "non-idempotent zed fence in {}:\n{}",
                        path.display(),
                        buf
                    );
                    checked_fences += 1;
                }
            } else {
                buf.push_str(line);
                buf.push('\n');
            }
        }
    }
    assert!(
        checked_fences >= 5,
        "expected >= 5 parseable ```zed fences, checked {checked_fences}"
    );
    Ok(())
}
