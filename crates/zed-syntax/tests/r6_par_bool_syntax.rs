//! Syntax, lexer maximal-munch, flat N-ary AST, precedence, unparenthesized
//! mixing diagnostics + repairs, `AnnotExpr` (`@after(...)`), canonical
//! formatter round-trip, and normative `syntax.peg` differential conformance
//! tests for `R6-00b/par-bool-syntax-check` (`design/03-02 §2.6`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, BinOp, Decl, Expr, ExprId, ParBoolOp, Stmt};
use zed_syntax::diag::{SyntaxRepair, syntax_errors_to_diags};
use zed_syntax::format::format_module;
use zed_syntax::lexer::lex;
use zed_syntax::parser::{parse_expr, parse_module};
use zed_syntax::peg::{PegExpr, PegGrammar, parse_peg};
use zed_syntax::token::{Token, TokenKind};

type TestRes = Result<(), Box<dyn Error>>;

fn apply_syntax_repair(src: &str, repair: &SyntaxRepair) -> String {
    let mut edits = repair.edits.clone();
    edits.sort_by_key(|a| std::cmp::Reverse(a.span.start.0));
    let mut out = src.to_owned();
    for edit in edits {
        let s = edit.span.start.0 as usize;
        let e = edit.span.end.0 as usize;
        out.replace_range(s..e, &edit.replacement);
    }
    out
}

fn lex_kinds(src: &str) -> Result<Vec<TokenKind>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let toks = lex(FileId(0), src, &mut interner)?;
    Ok(toks
        .into_iter()
        .map(|t| t.kind)
        .filter(|k| !matches!(k, TokenKind::Eof))
        .collect())
}

#[test]
fn lex_par_bool_maximal_munch_and_op_helpers() -> TestRes {
    assert_eq!(lex_kinds("&&&")?, vec![TokenKind::AmpAmpAmp]);
    assert_eq!(lex_kinds("|||")?, vec![TokenKind::PipePipePipe]);
    assert_eq!(lex_kinds("&&")?, vec![TokenKind::AmpAmp]);
    assert_eq!(lex_kinds("||")?, vec![TokenKind::PipePipe]);
    assert_eq!(lex_kinds("&")?, vec![TokenKind::Amp]);
    assert_eq!(lex_kinds("|")?, vec![TokenKind::Pipe]);
    assert_eq!(
        lex_kinds("&&&&")?,
        vec![TokenKind::AmpAmpAmp, TokenKind::Amp]
    );
    assert_eq!(
        lex_kinds("||||")?,
        vec![TokenKind::PipePipePipe, TokenKind::Pipe]
    );
    assert_eq!(
        lex_kinds("&&&|")?,
        vec![TokenKind::AmpAmpAmp, TokenKind::Pipe]
    );
    assert_eq!(
        lex_kinds("|||&")?,
        vec![TokenKind::PipePipePipe, TokenKind::Amp]
    );
    assert_eq!(ParBoolOp::And.as_str(), "&&&");
    assert_eq!(ParBoolOp::And.seq_str(), "&&");
    assert_eq!(ParBoolOp::Or.as_str(), "|||");
    assert_eq!(ParBoolOp::Or.seq_str(), "||");
    Ok(())
}

#[test]
fn parse_flat_nary_par_bool_precedence_and_parenthesized_mixing() -> TestRes {
    let mut interner = Interner::new();

    // Flat N-ary &&&
    let (arena, root, errs) = parse_expr(FileId(0), "a &&& b &&& c &&& d", &mut interner);
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
    match arena.expr(root) {
        Some(Expr::ParBool { op, operands }) => {
            assert_eq!(*op, ParBoolOp::And);
            assert_eq!(operands.len(), 4);
        }
        other => return Err(format!("expected flat ParBool(And, 4), got {other:?}").into()),
    }

    // Flat N-ary |||
    let (arena, root, errs) = parse_expr(FileId(0), "a ||| b ||| c", &mut interner);
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
    match arena.expr(root) {
        Some(Expr::ParBool { op, operands }) => {
            assert_eq!(*op, ParBoolOp::Or);
            assert_eq!(operands.len(), 3);
        }
        other => return Err(format!("expected flat ParBool(Or, 3), got {other:?}").into()),
    }

    // Precedence: &&& binds tighter than || and |||, looser than == and <
    let (arena, root, errs) = parse_expr(FileId(0), "a == b &&& c < d || e && f", &mut interner);
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
    match arena.expr(root) {
        Some(Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        }) => {
            assert!(matches!(
                arena.expr(*lhs),
                Some(Expr::ParBool {
                    op: ParBoolOp::And,
                    operands
                }) if operands.len() == 2
            ));
            assert!(matches!(
                arena.expr(*rhs),
                Some(Expr::Binary { op: BinOp::And, .. })
            ));
        }
        other => return Err(format!("unexpected precedence shape: {other:?}").into()),
    }

    // Cross-precedence &&& inside |||
    let (arena, root, errs) = parse_expr(FileId(0), "a &&& b ||| c && d", &mut interner);
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
    match arena.expr(root) {
        Some(Expr::ParBool {
            op: ParBoolOp::Or,
            operands,
        }) => {
            assert_eq!(operands.len(), 2);
            assert!(matches!(
                arena.expr(operands[0]),
                Some(Expr::ParBool {
                    op: ParBoolOp::And,
                    ..
                })
            ));
            assert!(matches!(
                arena.expr(operands[1]),
                Some(Expr::Binary { op: BinOp::And, .. })
            ));
        }
        other => {
            return Err(format!("expected ParBool(Or, [ParBool(And), And]), got {other:?}").into());
        }
    }

    // Parenthesized same-level mixing MUST be accepted cleanly.
    for valid in [
        "(a && b) &&& c",
        "a && (b &&& c)",
        "(a &&& b) && c",
        "a &&& (b && c)",
        "a &&& (b && c) &&& d",
        "(a || b) ||| c",
        "a || (b ||| c)",
        "(a ||| b) || c",
        "a ||| (b || c)",
        "(a &&& b) &&& c",
    ] {
        let (_, _, errs) = parse_expr(FileId(0), valid, &mut interner);
        assert!(errs.is_empty(), "expected `{valid}` to parse, got {errs:?}");
    }
    Ok(())
}

#[test]
fn unparenthesized_par_seq_mixing_emits_diag_and_two_verified_repairs() -> TestRes {
    let mut interner = Interner::new();
    for bad in [
        "a && b &&& c",
        "a &&& b && c",
        "a || b ||| c",
        "a ||| b || c",
        "a &&& b &&& c && d",
        "a && b && c &&& d",
        "a ||| b ||| c || d",
        "a || b || c ||| d",
    ] {
        let (_, _, errs) = parse_expr(FileId(0), bad, &mut interner);
        assert!(!errs.is_empty(), "expected parse error for `{bad}`");
        let diags = syntax_errors_to_diags(&errs);
        let d = diags
            .iter()
            .find(|d| d.code == "E_MIXED_PAR_SEQ_BOOL")
            .ok_or_else(|| format!("missing E_MIXED_PAR_SEQ_BOOL for `{bad}`: {diags:?}"))?;
        assert!(
            d.repairs.len() >= 2,
            "expected both left & right grouping repairs for `{bad}`, got {:?}",
            d.repairs
        );
        for (idx, repair) in d.repairs.iter().enumerate() {
            let fixed = apply_syntax_repair(bad, repair);
            let (_, _, re_errs) = parse_expr(FileId(0), &fixed, &mut interner);
            assert!(
                re_errs.is_empty(),
                "repair #{idx} for `{bad}` produced `{fixed}` which failed to re-parse: {re_errs:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn parse_annot_expr_and_annotated_block_items() -> TestRes {
    let mut interner = Interner::new();
    let src = r#"
f(x: int) -> bool {
    local a = @after(x) check(x);
    @after(a) local b = check(x);
    @total helper(a, b);
    @after(b) (a &&& b)
}
"#;
    let out = parse_module(FileId(0), src, &mut interner);
    assert!(out.errors.is_empty(), "parse errors: {:?}", out.errors);
    assert_eq!(out.top_decls.len(), 1);
    let Some(Decl::Function { body, .. }) = out.arena.decl(out.top_decls[0]) else {
        return Err("expected Decl::Function".into());
    };
    let Some(Expr::Block { stmts, tail }) = out.arena.expr(*body) else {
        return Err("expected Expr::Block".into());
    };
    assert_eq!(stmts.len(), 3);
    // Stmt 0: local a = @after(x) check(x);
    match out.arena.stmt(stmts[0]) {
        Some(Stmt::Bind { value, .. }) => {
            assert!(matches!(
                out.arena.expr(*value),
                Some(Expr::Annotated { .. })
            ));
        }
        other => {
            return Err(format!("expected Stmt::Bind with Expr::Annotated, got {other:?}").into());
        }
    }
    // Stmt 1: @after(a) local b = check(x);
    match out.arena.stmt(stmts[1]) {
        Some(Stmt::Decl(did)) => {
            assert!(matches!(out.arena.decl(*did), Some(Decl::Annotated { .. })));
        }
        other => return Err(format!("expected Stmt::Decl(Decl::Annotated), got {other:?}").into()),
    }
    // Stmt 2: @total helper(a, b);
    match out.arena.stmt(stmts[2]) {
        Some(Stmt::Decl(did)) => {
            assert!(matches!(out.arena.decl(*did), Some(Decl::Annotated { .. })));
        }
        other => {
            return Err(
                format!("expected Stmt::Decl(Decl::Annotated(Expr)), got {other:?}").into(),
            );
        }
    }
    // Tail: @after(b) (a &&& b)
    let tail_eid = tail.ok_or("expected block tail")?;
    match out.arena.expr(tail_eid) {
        Some(Expr::Annotated { annots, expr }) => {
            assert_eq!(annots.len(), 1);
            assert!(matches!(
                out.arena.expr(*expr),
                Some(Expr::ParBool {
                    op: ParBoolOp::And,
                    ..
                })
            ));
        }
        other => {
            return Err(format!("expected tail Expr::Annotated(ParBool), got {other:?}").into());
        }
    }

    // Stacked expr annotations and call-argument position
    let (arena, eid, errs) = parse_expr(
        FileId(0),
        "g(@after(x) @after(y) readPort())",
        &mut interner,
    );
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
    let Some(Expr::Call { args, .. }) = arena.expr(eid) else {
        return Err("expected Expr::Call".into());
    };
    let arg_val = args[0].value.ok_or("missing arg value")?;
    match arena.expr(arg_val) {
        Some(Expr::Annotated { annots, .. }) => assert_eq!(annots.len(), 2),
        other => return Err(format!("expected stacked Expr::Annotated, got {other:?}").into()),
    }
    Ok(())
}

fn assert_expr_eq(a: &AstArena, ai: ExprId, b: &AstArena, bi: ExprId) -> TestRes {
    match (a.expr(ai), b.expr(bi)) {
        (Some(Expr::Name(x)), Some(Expr::Name(y))) if x == y => Ok(()),
        (Some(Expr::Int(x)), Some(Expr::Int(y))) if x == y => Ok(()),
        (Some(Expr::Bool(x)), Some(Expr::Bool(y))) if x == y => Ok(()),
        (
            Some(Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            }),
            Some(Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            }),
        ) if o1 == o2 => {
            assert_expr_eq(a, *l1, b, *l2)?;
            assert_expr_eq(a, *r1, b, *r2)
        }
        (
            Some(Expr::ParBool {
                op: o1,
                operands: xs1,
            }),
            Some(Expr::ParBool {
                op: o2,
                operands: xs2,
            }),
        ) if o1 == o2 && xs1.len() == xs2.len() => {
            for (&x, &y) in xs1.iter().zip(xs2) {
                assert_expr_eq(a, x, b, y)?;
            }
            Ok(())
        }
        (
            Some(Expr::Annotated {
                annots: a1,
                expr: e1,
            }),
            Some(Expr::Annotated {
                annots: a2,
                expr: e2,
            }),
        ) if a1.len() == a2.len() => assert_expr_eq(a, *e1, b, *e2),
        (
            Some(Expr::Call {
                callee: c1,
                args: a1,
            }),
            Some(Expr::Call {
                callee: c2,
                args: a2,
            }),
        ) if a1.len() == a2.len() => {
            assert_expr_eq(a, *c1, b, *c2)?;
            for (x, y) in a1.iter().zip(a2) {
                if let (Some(xv), Some(yv)) = (x.value, y.value) {
                    assert_expr_eq(a, xv, b, yv)?;
                }
            }
            Ok(())
        }
        (
            Some(Expr::Block {
                stmts: s1,
                tail: t1,
            }),
            Some(Expr::Block {
                stmts: s2,
                tail: t2,
            }),
        ) if s1.len() == s2.len() && t1.is_some() == t2.is_some() => {
            if let (Some(x), Some(y)) = (t1, t2) {
                assert_expr_eq(a, *x, b, *y)?;
            }
            Ok(())
        }
        (lhs, rhs) => {
            Err(format!("AST mismatch after format round-trip: {lhs:?} vs {rhs:?}").into())
        }
    }
}

#[test]
fn canonical_formatter_roundtrips_par_bool_and_annot_expr() -> TestRes {
    let mut interner = Interner::new();
    let cases = [
        "f(a: bool, b: bool, c: bool) -> bool = a &&& b &&& c;\n",
        "f(a: bool, b: bool, c: bool) -> bool = a ||| b ||| c;\n",
        "f(a: bool, b: bool, c: bool, d: bool) -> bool = a &&& b || c && d;\n",
        "f(a: bool, b: bool, c: bool) -> bool = (a && b) &&& c;\n",
        "f(a: bool, b: bool, c: bool) -> bool = a && (b &&& c);\n",
        "f(a: bool, b: bool, c: bool) -> bool = (a || b) ||| c;\n",
        "f(a: bool, b: bool, c: bool) -> bool = a || (b ||| c);\n",
        "f(a: bool, b: bool, c: bool) -> bool = (a &&& b) &&& c;\n",
        "f(a: bool, b: bool, c: bool) -> bool = (a ||| b) ||| c;\n",
        "f(x: int) -> bool {\n  local a = @after(x) check(x);\n  @after(a) (a &&& a)\n}\n",
    ];
    for src in cases {
        let out1 = parse_module(FileId(0), src, &mut interner);
        assert!(
            out1.errors.is_empty(),
            "parse1 failed on `{src}`: {:?}",
            out1.errors
        );
        let formatted = format_module(&out1.arena, &interner, &out1.top_decls);
        let out2 = parse_module(FileId(0), &formatted, &mut interner);
        assert!(
            out2.errors.is_empty(),
            "re-parse failed on formatted `{formatted}`: {:?}",
            out2.errors
        );
        let Some(Decl::Function { body: b1, .. }) = out1.arena.decl(out1.top_decls[0]) else {
            return Err("missing fn1".into());
        };
        let Some(Decl::Function { body: b2, .. }) = out2.arena.decl(out2.top_decls[0]) else {
            return Err("missing fn2".into());
        };
        assert_expr_eq(&out1.arena, *b1, &out2.arena, *b2)?;
        // Idempotent second format
        let formatted2 = format_module(&out2.arena, &interner, &out2.top_decls);
        assert_eq!(formatted, formatted2, "formatter not idempotent on `{src}`");
    }

    // Exercise head_unsafe, starts_with_block, ends_with_open_if, and no-arg @annot formatting in format/prec.rs
    for extra in [
        "f(a: bool, b: bool, c: bool) -> int = if (a &&& b) { 1 } else { 2 };\n",
        "f(a: bool, b: bool) -> int = if ({ local x = a; x } &&& b) { 1 } else { 2 };\n",
        "f(a: bool, b: bool) -> int = if (@after(a) b) { 1 } else { 2 };\n",
        "f(a: bool, b: bool) -> bool = ({ local x = a; x } &&& b);\n",
        "f(a: bool, b: bool) -> bool = (@pure a) &&& b;\n",
        "f(a: bool, c: bool) -> bool = (a &&& (if c { true })) else #err -> false;\n",
        "f(a: bool, c: bool) -> bool = (@after(a) (if c { true })) else #err -> false;\n",
        "f(a: bool, b: bool, c: bool) -> bool = (a &&& (b || c)) else #err -> false;\n",
    ] {
        let out = parse_module(FileId(0), extra, &mut interner);
        assert!(
            out.errors.is_empty(),
            "parse failed on `{extra}`: {:?}",
            out.errors
        );
        let fmt1 = format_module(&out.arena, &interner, &out.top_decls);
        let out2 = parse_module(FileId(0), &fmt1, &mut interner);
        assert!(
            out2.errors.is_empty(),
            "re-parse failed on `{fmt1}`: {:?}",
            out2.errors
        );
        let fmt2 = format_module(&out2.arena, &interner, &out2.top_decls);
        assert_eq!(fmt1, fmt2, "formatter not idempotent on `{extra}`");
    }
    Ok(())
}

/// Minimal token-stream PEG oracle for `syntax.peg` verifying accept/reject
/// parity on `&&&`, `|||`, unparenthesized mixing, and `AnnotExpr`.
struct MiniPeg {
    rule_idx: BTreeMap<String, usize>,
    bodies: Vec<PegExpr>,
}

impl MiniPeg {
    fn load() -> Result<Self, Box<dyn Error>> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar");
        let lex_src = fs::read_to_string(root.join("lexical.peg"))?;
        let lex_gram = parse_peg(&lex_src).map_err(|e| format!("lexical.peg: {e}"))?;
        assert!(!lex_gram.rules.is_empty());
        let syn_src = fs::read_to_string(root.join("syntax.peg"))?;
        let syn_gram = parse_peg(&syn_src).map_err(|e| format!("syntax.peg: {e}"))?;
        Ok(Self::compile(&syn_gram, 14))
    }

    fn compile(grammar: &PegGrammar, max_layer: u8) -> Self {
        let mut rule_idx = BTreeMap::new();
        let mut bodies = Vec::with_capacity(grammar.rules.len());
        for (i, rule) in grammar.rules.iter().enumerate() {
            rule_idx.insert(rule.name.clone(), i);
            let alts: Vec<PegExpr> = rule
                .alternatives
                .iter()
                .filter(|a| a.layer.unwrap_or(1) <= max_layer)
                .map(|a| a.expr.clone())
                .collect();
            let body = if alts.len() == 1 {
                alts.into_iter()
                    .next()
                    .unwrap_or_else(|| PegExpr::Choice(Vec::new()))
            } else {
                PegExpr::Choice(alts)
            };
            bodies.push(body);
        }
        Self { rule_idx, bodies }
    }

    fn matches_full(&self, top_rule: &str, source: &str, tokens: &[Token]) -> bool {
        let Some(&top_id) = self.rule_idx.get(top_rule) else {
            return false;
        };
        let mut run = MiniRun {
            peg: self,
            source,
            tokens,
            memo: BTreeMap::new(),
            pos_ver: BTreeMap::new(),
        };
        let eof_pos = tokens.len().saturating_sub(1);
        match run.match_rule(top_id, 0) {
            Some(end) => end == eof_pos || end == tokens.len(),
            None => false,
        }
    }
}

#[derive(Clone, Copy)]
struct MemoCell {
    end_pos: i32,
    in_rec: bool,
    found_lr: bool,
    ver: u32,
}

impl Default for MemoCell {
    fn default() -> Self {
        Self {
            end_pos: -2,
            in_rec: false,
            found_lr: false,
            ver: 0,
        }
    }
}

struct MiniRun<'a> {
    peg: &'a MiniPeg,
    source: &'a str,
    tokens: &'a [Token],
    memo: BTreeMap<(usize, usize), MemoCell>,
    pos_ver: BTreeMap<usize, u32>,
}

impl MiniRun<'_> {
    fn match_rule(&mut self, rule: usize, pos: usize) -> Option<usize> {
        let key = (pos, rule);
        let cur_ver = self.pos_ver.get(&pos).copied().unwrap_or(0);
        if let Some(&e) = self.memo.get(&key) {
            if e.end_pos != -2 && (e.in_rec || e.ver == cur_ver) {
                return (e.end_pos >= 0).then_some(e.end_pos as usize);
            }
            if e.in_rec {
                let slot = self.memo.entry(key).or_default();
                slot.found_lr = true;
                slot.end_pos = -1;
                return None;
            }
        }
        let slot = self.memo.entry(key).or_default();
        slot.end_pos = -2;
        slot.found_lr = false;
        slot.in_rec = true;
        let body = self.peg.bodies[rule].clone();
        loop {
            let res = self.eval(&body, pos);
            let res_i = res.map_or(-1, |e| e as i32);
            let prev = self.memo[&key];
            if !prev.found_lr || res_i <= prev.end_pos {
                let final_end = if prev.found_lr { prev.end_pos } else { res_i };
                let s = self.memo.entry(key).or_default();
                s.end_pos = final_end;
                s.in_rec = false;
                s.ver = self.pos_ver.get(&pos).copied().unwrap_or(0);
                return (final_end >= 0).then_some(final_end as usize);
            }
            let s = self.memo.entry(key).or_default();
            s.end_pos = res_i;
            *self.pos_ver.entry(pos).or_default() += 1;
        }
    }

    fn eval(&mut self, expr: &PegExpr, pos: usize) -> Option<usize> {
        match expr {
            PegExpr::Literal(lit) => self.match_lit(lit, pos),
            PegExpr::Ref(name) | PegExpr::Transparent(name) => self.match_nt(name, pos),
            PegExpr::Seq(xs) => {
                let mut cur = pos;
                for x in xs {
                    cur = self.eval(x, cur)?;
                }
                Some(cur)
            }
            PegExpr::SepList { item, sep } => {
                let mut cur = self.eval(item, pos)?;
                while let Some(after_sep) = self.eval(sep, cur) {
                    let Some(after_item) = self.eval(item, after_sep) else {
                        break;
                    };
                    if after_item == cur {
                        break;
                    }
                    cur = after_item;
                }
                Some(cur)
            }
            PegExpr::Choice(alts) => {
                for a in alts {
                    if let Some(end) = self.eval(a, pos) {
                        return Some(end);
                    }
                }
                None
            }
            PegExpr::Optional(inner) => Some(self.eval(inner, pos).unwrap_or(pos)),
            PegExpr::ZeroOrMore(inner) => {
                let mut cur = pos;
                while let Some(next) = self.eval(inner, cur) {
                    if next == cur {
                        break;
                    }
                    cur = next;
                }
                Some(cur)
            }
            PegExpr::OneOrMore(inner) => {
                let mut cur = self.eval(inner, pos)?;
                while let Some(next) = self.eval(inner, cur) {
                    if next == cur {
                        break;
                    }
                    cur = next;
                }
                Some(cur)
            }
            PegExpr::AndPred(inner) => self.eval(inner, pos).map(|_| pos),
            PegExpr::NotPred(inner) => self.eval(inner, pos).is_none().then_some(pos),
            PegExpr::Wrapper { inner, .. } => self.eval(inner, pos),
            PegExpr::CharClass(_) => None,
        }
    }

    fn match_lit(&self, lit: &str, pos: usize) -> Option<usize> {
        let tok = self.tokens.get(pos)?;
        if tok.kind == TokenKind::Eof {
            return None;
        }
        let s = tok.span.start.0 as usize;
        let e = tok.span.end.0 as usize;
        (self.source.get(s..e) == Some(lit)).then_some(pos + 1)
    }

    fn match_nt(&mut self, name: &str, pos: usize) -> Option<usize> {
        if let Some(&id) = self.peg.rule_idx.get(name) {
            return self.match_rule(id, pos);
        }
        let tok = self.tokens.get(pos)?;
        let ok = match name {
            "HEAD" => false,
            "END" => return (tok.kind == TokenKind::Eof).then_some(pos),
            "IDENT" => matches!(tok.kind, TokenKind::Ident(_)),
            "INT" => tok.kind == TokenKind::IntLit,
            "FLOAT" => tok.kind == TokenKind::FloatLit,
            "RAT" => tok.kind == TokenKind::RatLit,
            "STRING" => tok.kind == TokenKind::StringLit,
            "ATOM" => matches!(tok.kind, TokenKind::Atom(_)),
            "ANNOT" => matches!(tok.kind, TokenKind::Annot(_)),
            "EOF" => tok.kind == TokenKind::Eof,
            _ => false,
        };
        ok.then_some(pos + 1)
    }
}

#[test]
fn syntax_peg_differential_oracle_agrees_on_par_bool_and_annot_expr() -> TestRes {
    let peg = MiniPeg::load()?;
    let mut interner = Interner::new();
    for (expr_src, expect_ok) in [
        ("a &&& b", true),
        ("a &&& b &&& c", true),
        ("a ||| b", true),
        ("a ||| b ||| c", true),
        ("a &&& b || c && d", true),
        ("a &&& b ||| c && d", true),
        ("(a && b) &&& c", true),
        ("a && (b &&& c)", true),
        ("(a || b) ||| c", true),
        ("a || (b ||| c)", true),
        ("@after(x) readPort()", true),
        ("@after(x) @after(y) (a &&& b)", true),
        ("a && b &&& c", false),
        ("a &&& b && c", false),
        ("a || b ||| c", false),
        ("a ||| b || c", false),
        ("a &&& b &&& c && d", false),
        ("a ||| b ||| c || d", false),
    ] {
        let toks = lex(FileId(0), expr_src, &mut interner)?;
        let peg_ok = peg.matches_full("Expr", expr_src, &toks);
        let (_, _, errs) = parse_expr(FileId(0), expr_src, &mut interner);
        let parser_ok = errs.is_empty();
        assert_eq!(
            peg_ok, expect_ok,
            "syntax.peg unexpected verdict for `{expr_src}`"
        );
        assert_eq!(
            parser_ok, peg_ok,
            "differential mismatch on `{expr_src}`: peg={peg_ok}, parser={parser_ok} ({errs:?})"
        );
    }
    Ok(())
}

#[test]
fn format_prec_open_if_head_unsafe_and_par_bool_parens_roundtrip() -> TestRes {
    let cases = [
        "f(a: bool, b: bool, c: bool) = (if a { 1 } else if b { 2 }) else #e -> 0;",
        "f(a: bool, x: int) = (x ~op~ if a { 1 }) else #e -> 0;",
        "f(a: bool, b: bool, x: int) = (x ~op~ (a || b)) else #e -> 0;",
        "f(a: bool) = (!if a { true }) else #e -> false;",
        "f(a: int, b: int) = (-(a + b)) else #e -> 0;",
        "f(a: bool) = (0..=if a { 1 }) else #e -> 0;",
        "f(a: bool, b: bool) = (0..=(a || b)) else #e -> 0;",
        "f(a: bool, c: bool) = (a &&& if c { true }) else #e -> false;",
        "f(a: bool, b: bool, c: bool) = (a &&& (b ||| c)) else #e -> false;",
        "f(x: int, c: bool) = (@after(x) if c { true }) else #e -> false;",
        "f(x: int, a: bool, b: bool) = (@after(x) (a else #d -> b)) else #e -> false;",
        "f(x: int) = if @after(x) { true } { 1 } else { 2 };",
        "f(a: bool) = if a &&& { true } { 1 } else { 2 };",
        "f() = if 0..={ 1 } { 1 } else { 2 };",
        "f(a: bool, b: bool) = if ({ a } else #e -> b) { 1 } else { 2 };",
        "f(a: bool, b: bool, c: bool) = (a &&& b) && c;",
        "f(a: bool, b: bool, c: bool) = (a ||| b) || c;",
        "f(x: int) = @pure x;",
        "f(x: int) = { ({ true } &&& false); 1 };",
        "f(x: int, y: int) = (!x) ~op~ (-y) ~op~ (-1) ~op~ (1 + 2);",
    ];
    for src in cases {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "parse error on `{src}`: {:?}",
            parsed.errors
        );
        let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
        let reparsed = parse_module(FileId(1), &formatted, &mut interner);
        assert!(
            reparsed.errors.is_empty(),
            "reparse error on `{formatted}` (from `{src}`): {:?}",
            reparsed.errors
        );
        let formatted2 = format_module(&reparsed.arena, &interner, &reparsed.top_decls);
        assert_eq!(formatted, formatted2, "format not idempotent for `{src}`");
    }
    Ok(())
}

#[test]
fn multi_operand_mixed_repairs_and_annot_or_parens_preserve_ast() -> TestRes {
    // P1-2a: multi-operand right-grouping repairs MUST re-parse cleanly for both directions!
    for src in [
        "f(a: bool, b: bool, c: bool, d: bool) = a && b &&& c &&& d;",
        "f(a: bool, b: bool, c: bool, d: bool) = a &&& b && c && d;",
        "f(a: bool, b: bool, c: bool, d: bool) = a || b ||| c ||| d;",
        "f(a: bool, b: bool, c: bool, d: bool) = a ||| b || c || d;",
    ] {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        let diags = syntax_errors_to_diags(&parsed.errors);
        let mixed = diags
            .iter()
            .find(|d| d.code == "E_MIXED_PAR_SEQ_BOOL")
            .ok_or("missing E_MIXED_PAR_SEQ_BOOL")?;
        assert_eq!(mixed.repairs.len(), 2, "expected 2 repairs for `{src}`");
        for (idx, repair) in mixed.repairs.iter().enumerate() {
            let patched = apply_syntax_repair(src, repair);
            let reparsed = parse_module(FileId(1), &patched, &mut interner);
            assert!(
                reparsed.errors.is_empty(),
                "repair #{idx} for `{src}` produced `{patched}` with errors: {:?}",
                reparsed.errors
            );
        }
    }

    // P1-2b: `(@after(x) a) || b` MUST preserve parens so AST does not flip to `@after(x) (a || b)`.
    let mut interner = Interner::new();
    let src = "f(x: int, a: bool, b: bool) = (@after(x) a) || b;";
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
    assert!(
        formatted.contains("(@after(x) a) || b"),
        "expected parens preserved around @after on || LHS, got: {formatted}"
    );
    let reparsed = parse_module(FileId(1), &formatted, &mut interner);
    assert!(reparsed.errors.is_empty(), "{:?}", reparsed.errors);
    let Some(zed_syntax::ast::Decl::Function { body, .. }) =
        reparsed.arena.decl(reparsed.top_decls[0])
    else {
        return Err("expected function".into());
    };
    assert!(
        matches!(
            reparsed.arena.expr(*body),
            Some(Expr::Binary {
                op: BinOp::Or,
                lhs,
                ..
            }) if matches!(reparsed.arena.expr(*lhs), Some(Expr::Annotated { .. }))
        ),
        "re-parsed root must remain Binary(Or, Annotated, b), got: {:?}",
        reparsed.arena.expr(*body)
    );
    Ok(())
}
