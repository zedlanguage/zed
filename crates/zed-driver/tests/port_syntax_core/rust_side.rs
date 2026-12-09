//! Rust halves of the differential: each function runs the live `zed-syntax` call that a probe entry of
//! `zed/selfhost/syntax/tests/probe.zed` mirrors, shapes the result the way the probe returns it, and
//! renders it as `Debug` text for [`canon::from_debug`](super::canon::from_debug).
//!
//! `Result` and wrapper shapes follow the Zed union the probe returns: `Ok(x)` becomes `x`, a plain
//! `Err(e)` becomes `e`, and an error the probe tags (`#parse`, `#errors`) gets the same variant name.

use std::fmt::Debug;

use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::ast::{DeclId, Expr, ExprId};
use zed_syntax::{
    CompiledPeg, LEXICAL_EXTERNAL_RULES, SYNTAX_EXTERNAL_RULES, SyntaxMode,
    analyze_loop_syntax_ext, check_modules_structurally_equal_with_mode, decode_string_literal,
    lex, lex_recovering, parse_expr_with_mode, parse_module_with_mode, parse_pat, parse_peg,
    parse_type, verify_peg,
};

/// Symbol texts of `it` in id order, matching `probe_symbols`.
pub fn symbols(it: &Interner) -> Vec<String> {
    (0..it.len())
        .filter_map(SymId::from_index)
        .map(|id| it.resolve_or_empty(id).to_owned())
        .collect()
}

/// `Debug` text of `Ok(x)` as `x` and of `Err(e)` as `e`.
fn either<T: Debug, E: Debug>(r: &Result<T, E>) -> String {
    match r {
        Ok(x) => format!("{x:?}"),
        Err(e) => format!("{e:?}"),
    }
}

/// Mirrors `probe_lex`.
pub fn lex_text(src: &str) -> String {
    let mut it = Interner::new();
    let res = lex(FileId(0), src, &mut it);
    format!("({:?}, {})", symbols(&it), either(&res))
}

/// Mirrors `probe_lex_recovering`.
pub fn lex_recovering_text(src: &str) -> String {
    let mut it = Interner::new();
    let lexed = lex_recovering(FileId(0), src, &mut it);
    format!("({:?}, {lexed:?})", symbols(&it))
}

/// Mirrors `probe_decode`.
pub fn decode_text(lit: &str) -> String {
    format!("{:?}", decode_string_literal(lit))
}

/// Mirrors `probe_peg_parse`.
pub fn peg_parse_text(text: &str) -> String {
    either(&parse_peg(text))
}

/// Mirrors `probe_peg_verify`.
pub fn peg_verify_text(text: &str, lexical: bool) -> String {
    let ext = if lexical {
        LEXICAL_EXTERNAL_RULES
    } else {
        SYNTAX_EXTERNAL_RULES
    };
    match parse_peg(text) {
        Err(e) => format!("Parse({e:?})"),
        Ok(g) => match verify_peg(&g, ext) {
            Ok(report) => format!("{report:?}"),
            Err(errors) => format!("Errors({errors:?})"),
        },
    }
}

/// Mirrors `probe_peg_runs`.
pub fn peg_runs_text(text: &str, top: &str, inputs: &[String]) -> String {
    match parse_peg(text) {
        Err(e) => format!("Parse({e:?})"),
        Ok(g) => match CompiledPeg::compile(&g) {
            Err(e) => format!("{e:?}"),
            Ok(c) => {
                let runs: Vec<String> = inputs.iter().map(|i| either(&c.parse(top, i))).collect();
                format!("[{}]", runs.join(", "))
            }
        },
    }
}

/// Mirrors `probe_parse`.
pub fn parse_text(src: &str, mode: SyntaxMode) -> String {
    let mut it = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut it, mode);
    format!("({:?}, {out:?})", symbols(&it))
}

/// Mirrors `probe_parse_expr`.
pub fn parse_expr_text(src: &str, mode: SyntaxMode) -> String {
    let mut it = Interner::new();
    let (arena, id, errors) = parse_expr_with_mode(FileId(0), src, &mut it, mode);
    format!("({:?}, {arena:?}, {id:?}, {errors:?})", symbols(&it))
}

/// Mirrors `probe_parse_type`.
pub fn parse_type_text(src: &str) -> String {
    let mut it = Interner::new();
    let (arena, id, errors) = parse_type(FileId(0), src, &mut it);
    format!("({:?}, {arena:?}, {id:?}, {errors:?})", symbols(&it))
}

/// Mirrors `probe_parse_pat`.
pub fn parse_pat_text(src: &str) -> String {
    let mut it = Interner::new();
    let (arena, id, errors) = parse_pat(FileId(0), src, &mut it);
    format!("({:?}, {arena:?}, {id:?}, {errors:?})", symbols(&it))
}

/// Mirrors `probe_loop_syntax`: the extended loop summary of every `loop` and `for` expression, as
/// `(expression id, summary)` in arena order.
pub fn loop_syntax_text(src: &str, mode: SyntaxMode) -> String {
    let mut it = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut it, mode);
    let mut rows = Vec::new();
    for raw in 0..u32::try_from(out.arena.expr_count()).unwrap_or(u32::MAX) {
        let id = ExprId(raw);
        if matches!(
            out.arena.expr(id),
            Some(Expr::Loop { .. } | Expr::For { .. })
        ) {
            rows.push((raw, analyze_loop_syntax_ext(&out.arena, &it, id)));
        }
    }
    format!("{rows:?}")
}

/// Mirrors `probe_ast_eq`: both modules parse in `mode` with their own interner; an equal pair gives
/// `()`.
pub fn ast_eq_text(a: &str, b: &str, mode: SyntaxMode) -> String {
    let (mut ia, mut ib) = (Interner::new(), Interner::new());
    let pa = parse_module_with_mode(FileId(0), a, &mut ia, mode);
    let pb = parse_module_with_mode(FileId(0), b, &mut ib, mode);
    let res = check_modules_structurally_equal_with_mode(
        &pa.arena,
        &ia,
        &pa.top_decls,
        &pb.arena,
        &ib,
        &pb.top_decls,
        mode,
    );
    either(&res)
}

/// Mirrors `probe_checksum`: parses `src` in `DotAssign` mode and folds, with
/// `acc = (acc * 31 + v) mod 1_000_000_007`, the start and end of every expression, type, pattern,
/// statement and declaration span (each table followed by its node count), then the error count and
/// the symbol count.
pub fn checksum(src: &str) -> i64 {
    const P: i64 = 1_000_000_007;
    let mut it = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
    let a = &out.arena;
    let mut acc = 0i64;
    let mut fold = |v: i64| acc = (acc * 31 + v) % P;
    let len = |n: usize| i64::try_from(n).unwrap_or(i64::MAX);
    type SpanLookup<'a> = (usize, &'a dyn Fn(u32) -> Option<zed_span::Span>);
    let tables: [SpanLookup<'_>; 5] = [
        (a.expr_count(), &|i| a.expr_span(ExprId(i))),
        (a.type_count(), &|i| a.type_span(zed_syntax::TypeId(i))),
        (a.pat_count(), &|i| a.pat_span(zed_syntax::PatId(i))),
        (a.stmt_count(), &|i| a.stmt_span(zed_syntax::StmtId(i))),
        (a.decl_count(), &|i| a.decl_span(DeclId(i))),
    ];
    for (count, span) in tables {
        for i in 0..u32::try_from(count).unwrap_or(0) {
            let (start, end) = span(i).map_or((0, 0), |sp| (sp.start.0, sp.end.0));
            fold(i64::from(start));
            fold(i64::from(end));
        }
        fold(len(count));
    }
    fold(len(out.errors.len()));
    fold(len(it.len()));
    acc
}

/// Mirrors `four_way_lex_checksum`.
pub fn lex_checksum(src: &str, lit: &str) -> i64 {
    const P: i64 = 1_000_000_007;
    let mut it = Interner::new();
    let lexed = lex_recovering(FileId(0), src, &mut it);
    let mut acc = 0i64;
    let mut fold = |v: i64| acc = (acc * 31 + v) % P;
    let len = |n: usize| i64::try_from(n).unwrap_or(i64::MAX);
    for tok in &lexed.tokens {
        fold(i64::from(tok.span.start.0));
        fold(i64::from(tok.span.end.0));
    }
    let dec_len = decode_string_literal(lit).map_or(0, |s| len(s.len()) + 1);
    fold(len(lexed.tokens.len()));
    fold(len(lexed.errors.len()));
    fold(len(it.len()));
    fold(dec_len);
    acc
}

/// Mirrors `four_way_peg_checksum`.
pub fn peg_checksum(grammar: &str) -> i64 {
    const P: i64 = 1_000_000_007;
    let fold = |a: i64, v: i64| (a * 31 + v) % P;
    let len = |n: usize| i64::try_from(n).unwrap_or(i64::MAX);
    let Ok(g) = parse_peg(grammar) else {
        return 1;
    };
    match verify_peg(&g, SYNTAX_EXTERNAL_RULES) {
        Err(es) => fold(2, len(es.len())),
        Ok(rep) => {
            let mut a = fold(
                fold(3, len(rep.rules.len())),
                len(rep.left_recursive_sccs.len()),
            );
            for r in &rep.rules {
                a = fold(fold(a, len(r.name.len())), i64::from(r.nullable));
            }
            fold(a, len(g.rules.len()))
        }
    }
}
