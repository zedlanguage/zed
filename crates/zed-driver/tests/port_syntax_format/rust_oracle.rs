//! Live Rust `zed-syntax` oracle computations for differential and 4-way checksum verification.

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::Expr;
use zed_syntax::corpus::{CorpusError, CorpusManifest, ProgramLayout, load_corpus};
use zed_syntax::format::{
    CANON_INDENT_WIDTH, CANON_LINE_WIDTH, DocArena, FormatOptions, format_expr,
    format_expr_with_mode, format_module, format_module_canonical,
    format_module_canonical_with_mode, format_module_with_mode, format_pat,
    format_source_canonical, format_source_canonical_with_mode,
    format_source_canonical_with_options, format_stmt, format_stmt_with_mode, format_type,
    infix_operand_needs_parens, reflow_comment_block, verify_formatted_ast_equality,
};
use zed_syntax::{SyntaxMode, parse_expr_with_mode, parse_module_with_mode, parse_pat, parse_type};

const MOD_P: i64 = 1_000_000_007;

fn fold_i(acc: i64, v: i64) -> i64 {
    let x = acc * 31 + v;
    x - x / MOD_P * MOD_P
}

fn fold_str(acc: i64, s: &str) -> i64 {
    let mut a = fold_i(acc, i64::try_from(s.len()).unwrap_or(0));
    for &b in s.as_bytes() {
        a = fold_i(a, i64::from(b));
    }
    a
}

pub(super) fn rust_format_module(src: &str, mode: Option<SyntaxMode>) -> String {
    let mut it = Interner::new();
    let m = mode.unwrap_or(SyntaxMode::Legacy);
    let parsed = parse_module_with_mode(FileId(0), src, &mut it, m);
    match mode {
        Some(explicit) => format_module_with_mode(&parsed.arena, &it, &parsed.top_decls, explicit),
        None => format_module(&parsed.arena, &it, &parsed.top_decls),
    }
}

pub(super) fn rust_format_expr(src: &str, mode: Option<SyntaxMode>) -> String {
    let mut it = Interner::new();
    let m = mode.unwrap_or(SyntaxMode::Legacy);
    let (arena, eid, _) = parse_expr_with_mode(FileId(0), src, &mut it, m);
    match mode {
        Some(explicit) => format_expr_with_mode(&arena, &it, eid, explicit),
        None => format_expr(&arena, &it, eid),
    }
}

pub(super) fn rust_format_type(src: &str) -> String {
    let mut it = Interner::new();
    let (arena, tid, _) = parse_type(FileId(0), src, &mut it);
    format_type(&arena, &it, tid)
}

pub(super) fn rust_format_pat(src: &str) -> String {
    let mut it = Interner::new();
    let (arena, pid, _) = parse_pat(FileId(0), src, &mut it);
    format_pat(&arena, &it, pid)
}

pub(super) fn rust_format_stmt(src: &str, use_mode: bool, mode: SyntaxMode) -> String {
    let mut it = Interner::new();
    let (arena, eid, _) = parse_expr_with_mode(FileId(0), src, &mut it, mode);
    if let Some(Expr::Block { stmts, .. }) = arena.expr(eid)
        && let Some(&sid) = stmts.first()
    {
        return if use_mode {
            format_stmt_with_mode(&arena, &it, sid, mode)
        } else {
            format_stmt(&arena, &it, sid)
        };
    }
    String::new()
}

pub(super) fn rust_infix_operand_needs_parens(src: &str, is_lhs: bool) -> bool {
    let mut it = Interner::new();
    let (arena, eid, _) = parse_expr_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
    infix_operand_needs_parens(&arena, eid, is_lhs)
}

pub(super) fn rust_format_module_canonical(
    src: &str,
    mode: SyntaxMode,
    explicit_mode: bool,
) -> String {
    let mut it = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut it, mode);
    if explicit_mode {
        format_module_canonical_with_mode(&parsed.arena, &it, &parsed.top_decls, mode)
    } else {
        format_module_canonical(&parsed.arena, &it, &parsed.top_decls)
    }
}

pub(super) fn rust_format_source_canonical(
    src: &str,
    mode: Option<SyntaxMode>,
    width: Option<usize>,
) -> (bool, String, bool) {
    let res = match (mode, width) {
        (None, None) => format_source_canonical(FileId(0), src),
        (Some(m), None) => format_source_canonical_with_mode(FileId(0), src, m),
        (Some(m), Some(w)) => format_source_canonical_with_options(
            FileId(0),
            src,
            FormatOptions {
                mode: m,
                line_width: w,
            },
        ),
        (None, Some(w)) => format_source_canonical_with_options(
            FileId(0),
            src,
            FormatOptions {
                mode: SyntaxMode::Legacy,
                line_width: w,
            },
        ),
    };
    match res {
        Ok(out) => (true, out.formatted, out.changed),
        Err(e) => (false, e.to_string(), false),
    }
}

pub(super) fn rust_verify_formatted_ast_equality(original: &str, formatted: &str) -> String {
    match verify_formatted_ast_equality(FileId(0), original, formatted) {
        Ok(()) => "OK".to_owned(),
        Err(e) => e.to_string(),
    }
}

pub(super) fn rust_doc_render_sample(width: usize) -> String {
    let mut d = DocArena::new();
    let t_open = d.static_text("call(");
    let t_a = d.static_text("alpha,");
    let t_b = d.static_text("beta");
    let t_comma = d.static_text(",");
    let t_close = d.static_text(")");
    let empty = d.empty();
    let trail = d.if_break(t_comma, empty);
    let sl = d.soft_line();
    let ln = d.line();
    let inner = d.concat(&[sl, t_a, ln, t_b, trail]);
    let nested = d.nest(CANON_INDENT_WIDTH, inner);
    let body = d.concat(&[t_open, nested, sl, t_close]);
    let grp = d.group(body);
    let cmt = d.comment_reflow("//", "hello world");
    let bl = d.blank_line();
    let hl = d.hard_line();
    let root = d.concat(&[cmt, bl, grp, hl]);
    let w = if width == 0 { CANON_LINE_WIDTH } else { width };
    d.render(root, w)
}

/// Computes the exact expected integer for `four_way_reflow.zed` using live Rust `zed_syntax::format`.
pub(super) fn rust_four_way_reflow_checksum(block_src: &str, quote_src: &str) -> i64 {
    let b1: Vec<&str> = block_src.split('\n').collect();
    let l1 = reflow_comment_block("///", &b1, 2, 60);
    let mut h1 = fold_i(0, i64::try_from(l1.len()).unwrap_or(0));
    for line in &l1 {
        h1 = fold_str(h1, line);
    }
    let b2: Vec<&str> = quote_src.split('\n').collect();
    let l2 = reflow_comment_block("//", &b2, 4, 50);
    let mut h2 = fold_i(h1, i64::try_from(l2.len()).unwrap_or(0));
    for line in &l2 {
        h2 = fold_str(h2, line);
    }
    h2
}

/// Computes the exact expected integer for `four_way_corpus.zed` using live Rust `zed_syntax::corpus`.
pub(super) fn rust_four_way_corpus_checksum(tmp_dir: &Path) -> Result<i64, Box<dyn Error>> {
    let cdir = tmp_dir.join("corpus");
    fs::create_dir_all(&cdir)?;
    for n in 1usize..=31 {
        let tag = format!("{n:02}-prog{n}");
        let src = format!("// layer L{}\n// prog {tag}\nmain() -> int = {n};\n", n % 5);
        fs::write(cdir.join(format!("{tag}.zed")), src)?;
        fs::write(cdir.join(format!("{tag}.in")), "")?;
        fs::write(cdir.join(format!("{tag}.out")), "")?;
    }
    let m: CorpusManifest = load_corpus(&cdir)?;
    let h0 = fold_str(fold_i(0, 7), "demo");
    let h1 = fold_str(fold_i(h0, 2), "hello world");
    let err_msg = CorpusError::IncompleteCorpus {
        expected: 31,
        found: 3,
    }
    .to_string();
    let h2 = fold_str(h1, &err_msg);
    let slug7 = m.by_number(7).map(|e| e.slug.as_str()).unwrap_or("");
    let main7 = m
        .get_slug("prog7")
        .and_then(|e| e.layout.main_file().strip_prefix(tmp_dir).ok())
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    let l2 = i64::try_from(m.entries_at_layer(2).len()).unwrap_or(0);
    Ok(fold_i(
        fold_str(
            fold_str(
                fold_i(h2, i64::try_from(m.entries.len()).unwrap_or(0)),
                slug7,
            ),
            &main7,
        ),
        l2,
    ))
}

/// Computes the exact expected integer for `four_way_format_ast.zed` using live Rust `zed_syntax::format`.
///
/// Mirrors `crates/zed-syntax/src/format/{mod,prec}.rs`:
/// `PREC_ADD = 16`, `PREC_REL = 8`, `PREC_OR = 2` (for `IfStyle::ThenElse`),
/// live `infix_operand_needs_parens` on `x + 1` and `x > 0`,
/// `head_unsafe_of = false`, `starts_with_block_of = false`, `ends_with_open_if_of = false`,
/// `leading_token_of(-x, 0) = Minus (1)`, and `leading_token_of(x + 1, 100) = LParen (2)`.
pub(super) fn rust_four_way_format_ast_checksum() -> i64 {
    let mut it = Interner::new();
    let (arena_add, ex_add, _) =
        parse_expr_with_mode(FileId(0), "x + 1", &mut it, SyntaxMode::DotAssign);
    let (arena_gt, ex_gt, _) =
        parse_expr_with_mode(FileId(0), "x > 0", &mut it, SyntaxMode::DotAssign);
    let h0 = fold_i(fold_i(fold_i(0, 16), 8), 2);
    let h1 = fold_i(
        fold_i(
            fold_i(
                h0,
                i64::from(infix_operand_needs_parens(&arena_add, ex_add, true)),
            ),
            i64::from(infix_operand_needs_parens(&arena_add, ex_add, false)),
        ),
        i64::from(infix_operand_needs_parens(&arena_gt, ex_gt, true)),
    );
    let h2 = fold_i(fold_i(fold_i(h1, 0), 0), 0);
    fold_i(fold_i(h2, 1), 2)
}

/// Counts package entries in a Rust [`CorpusManifest`].
pub(super) fn count_packages(m: &CorpusManifest) -> usize {
    m.entries
        .iter()
        .filter(|e| matches!(e.layout, ProgramLayout::Package { .. }))
        .count()
}
