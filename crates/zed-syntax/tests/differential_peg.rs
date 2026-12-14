//! Differential oracle executing the REAL normative `zed/grammar/syntax.peg`
//! directly over lexed `Token` streams and asserting 100% accept/reject agreement
//! with `zed_syntax::parser` (`S2-23`), catching precedence, non-associativity,
//! postfix-after-`with`, and atom-pattern divergences automatically.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::SyntaxMode;
use zed_syntax::lexer::lex;
use zed_syntax::parser::{parse_expr, parse_module, parse_module_with_mode, parse_pat, parse_type};
use zed_syntax::peg::{PegExpr, PegGrammar, parse_peg};
use zed_syntax::token::{Token, TokenKind};

/// Minimal packrat + Squirrel O(1) cycle-closing LR token-stream interpreter for
/// executing `zed/grammar/syntax.peg` directly on `Token`s.
struct TokenPeg {
    rule_idx: BTreeMap<String, usize>,
    bodies: Vec<PegExpr>,
}

impl TokenPeg {
    /// Compiles `grammar`, keeping only alternatives at `layer <= max_layer`.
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

    fn matches_full_with_trace(
        &self,
        top_rule: &str,
        source: &str,
        tokens: &[Token],
    ) -> (bool, Vec<(String, usize)>) {
        let Some(&top_id) = self.rule_idx.get(top_rule) else {
            return (false, Vec::new());
        };
        let mut run = TokenRun {
            peg: self,
            source,
            tokens,
            memo: BTreeMap::new(),
            pos_ver: BTreeMap::new(),
            choice_trace: Vec::new(),
        };
        let eof_pos = tokens.len().saturating_sub(1);
        let ok = match run.match_rule(top_id, 0, false) {
            Some(end) => end == eof_pos || end == tokens.len(),
            None => false,
        };
        (ok, run.choice_trace)
    }

    fn matches_full(&self, top_rule: &str, source: &str, tokens: &[Token]) -> bool {
        self.matches_full_with_trace(top_rule, source, tokens).0
    }
}

#[derive(Clone, Copy)]
struct TokMemo {
    end_pos: i32, // -2 = unset, -1 = mismatch, >= 0 = matched end token idx
    in_rec: bool,
    found_lr: bool,
    ver: u32,
}

impl Default for TokMemo {
    fn default() -> Self {
        Self {
            end_pos: -2,
            in_rec: false,
            found_lr: false,
            ver: 0,
        }
    }
}

struct TokenRun<'a> {
    peg: &'a TokenPeg,
    source: &'a str,
    tokens: &'a [Token],
    memo: BTreeMap<(usize, usize, bool), TokMemo>,
    pos_ver: BTreeMap<(usize, bool), u32>,
    choice_trace: Vec<(String, usize)>,
}

impl TokenRun<'_> {
    fn match_rule(&mut self, rule: usize, pos: usize, in_head: bool) -> Option<usize> {
        let key = (pos, rule, in_head);
        let cur_ver = self.pos_ver.get(&(pos, in_head)).copied().unwrap_or(0);
        if let Some(&entry) = self.memo.get(&key) {
            if entry.end_pos != -2 && (entry.in_rec || entry.ver == cur_ver) {
                return (entry.end_pos >= 0).then_some(entry.end_pos as usize);
            }
            if entry.in_rec {
                let slot = self.memo.entry(key).or_default();
                slot.found_lr = true;
                slot.end_pos = -1;
                return None;
            }
        }

        {
            let slot = self.memo.entry(key).or_default();
            slot.end_pos = -2;
            slot.found_lr = false;
            slot.in_rec = true;
        }
        let body = self.peg.bodies[rule].clone();
        let track_annot = self.peg.rule_idx.get("AnnotExpr").copied() == Some(rule);
        loop {
            let res = if track_annot && let PegExpr::Choice(xs) = &body {
                let mut hit = None;
                for (alt_idx, x) in xs.iter().enumerate() {
                    if let Some(end) = self.eval(x, pos, in_head) {
                        self.choice_trace.push(("AnnotExpr".to_owned(), alt_idx));
                        hit = Some(end);
                        break;
                    }
                }
                hit
            } else {
                self.eval(&body, pos, in_head)
            };
            let res_i = res.map_or(-1, |e| e as i32);
            let prev = self.memo[&key];
            if prev.end_pos != -2 && res_i <= prev.end_pos {
                break;
            }
            let found_lr = {
                let slot = self.memo.entry(key).or_default();
                slot.end_pos = res_i;
                slot.found_lr
            };
            if !found_lr {
                break;
            }
            let next_ver = self
                .pos_ver
                .entry((pos, in_head))
                .and_modify(|v| *v = v.wrapping_add(1))
                .or_insert(1);
            let next_ver = *next_ver;
            self.memo.entry(key).or_default().ver = next_ver;
        }
        let was_lr = self.memo[&key].found_lr;
        let final_ver = if was_lr {
            *self
                .pos_ver
                .entry((pos, in_head))
                .and_modify(|v| *v = v.wrapping_add(1))
                .or_insert(1)
        } else {
            self.pos_ver.get(&(pos, in_head)).copied().unwrap_or(0)
        };
        let slot = self.memo.entry(key).or_default();
        slot.in_rec = false;
        slot.ver = final_ver;
        (slot.end_pos >= 0).then_some(slot.end_pos as usize)
    }

    fn eval(&mut self, expr: &PegExpr, pos: usize, in_head: bool) -> Option<usize> {
        match expr {
            PegExpr::Choice(xs) => {
                for x in xs {
                    if let Some(end) = self.eval(x, pos, in_head) {
                        return Some(end);
                    }
                }
                None
            }
            PegExpr::Seq(xs) => {
                let mut cur = pos;
                for x in xs {
                    cur = self.eval(x, cur, in_head)?;
                }
                Some(cur)
            }
            PegExpr::SepList { item, sep } => {
                let mut cur = self.eval(item, pos, in_head)?;
                while let Some(after_sep) = self.eval(sep, cur, in_head) {
                    let Some(after_item) = self.eval(item, after_sep, in_head) else {
                        break;
                    };
                    if after_item == cur {
                        break;
                    }
                    cur = after_item;
                }
                Some(cur)
            }
            PegExpr::ZeroOrMore(inner) => Some(self.eval_repeat(inner, pos, in_head)),
            PegExpr::OneOrMore(inner) => {
                let first = self.eval(inner, pos, in_head)?;
                if first == pos {
                    return Some(first);
                }
                Some(self.eval_repeat(inner, first, in_head))
            }
            PegExpr::Optional(inner) => Some(self.eval(inner, pos, in_head).unwrap_or(pos)),
            PegExpr::AndPred(inner) => self.eval(inner, pos, in_head).is_some().then_some(pos),
            PegExpr::NotPred(inner) => self.eval(inner, pos, in_head).is_none().then_some(pos),
            PegExpr::Wrapper { name, inner } => match name.as_str() {
                "head" => self.eval(inner, pos, true),
                "nest" => self.eval(inner, pos, false),
                _ => self.eval(inner, pos, in_head),
            },
            PegExpr::Ref(name) | PegExpr::Transparent(name) => self.eval_ref(name, pos, in_head),
            PegExpr::Literal(lit) => self.eval_literal(lit, pos),
            PegExpr::CharClass(_) => None,
        }
    }

    fn eval_repeat(&mut self, inner: &PegExpr, mut cur: usize, in_head: bool) -> usize {
        while let Some(next) = self.eval(inner, cur, in_head) {
            if next == cur {
                break;
            }
            cur = next;
        }
        cur
    }

    fn eval_ref(&mut self, name: &str, pos: usize, in_head: bool) -> Option<usize> {
        let tok = self.tokens.get(pos)?;
        match name {
            "HEAD" => in_head.then_some(pos),
            "END" => (tok.kind == TokenKind::Eof).then_some(pos),
            "IDENT" => matches!(tok.kind, TokenKind::Ident(_)).then_some(pos + 1),
            "INT" => (tok.kind == TokenKind::IntLit).then_some(pos + 1),
            "FLOAT" => (tok.kind == TokenKind::FloatLit).then_some(pos + 1),
            "RAT" => (tok.kind == TokenKind::RatLit).then_some(pos + 1),
            "STRING" => (tok.kind == TokenKind::StringLit).then_some(pos + 1),
            "ATOM" => matches!(tok.kind, TokenKind::Atom(_)).then_some(pos + 1),
            "ANNOT" => matches!(tok.kind, TokenKind::Annot(_)).then_some(pos + 1),
            "INFIX" => matches!(tok.kind, TokenKind::Infix(_)).then_some(pos + 1),
            "WILD" => (tok.kind == TokenKind::Underscore).then_some(pos + 1),
            _ => {
                let rule_id = *self.peg.rule_idx.get(name)?;
                self.match_rule(rule_id, pos, in_head)
            }
        }
    }

    fn eval_literal(&self, lit: &str, pos: usize) -> Option<usize> {
        let tok = self.tokens.get(pos)?;
        if matches!(tok.kind, TokenKind::StringLit | TokenKind::Eof) {
            return None;
        }
        let s = self
            .source
            .get(tok.span.start.as_usize()..tok.span.end.as_usize())?;
        let expected = if lit == "\\\\" { "\\" } else { lit };
        (s == expected).then_some(pos + 1)
    }
}

fn load_syntax_peg(max_layer: u8) -> Result<TokenPeg, String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar/syntax.peg");
    let src = fs::read_to_string(&path).map_err(|e| format!("read syntax.peg: {e}"))?;
    let grammar = parse_peg(&src).map_err(|e| format!("parse syntax.peg: {e}"))?;
    Ok(TokenPeg::compile(&grammar, max_layer))
}

#[test]
fn differential_syntax_peg_vs_parser_on_expressions_patterns_and_modules() {
    // Restrict `syntax.peg` to L1..L7 (excluding L22 EqChain/AscChain/DescChain).
    let peg = load_syntax_peg(7).expect("load syntax.peg");
    let mut interner = Interner::new();

    let expr_cases = [
        // Positive cases — both syntax.peg and parse_expr MUST accept.
        ("a + b * c", true),
        ("2^3^4", true),
        ("(a^b)^c", true),
        ("a < b == c < d", true),
        ("(a == b) == c", true),
        ("a is int == true", true),
        ("(a.f)(x)", true),
        ("a.f(x)", true),
        ("p with { x = 1 }.x", true),
        ("p with { x = 1 }.x.f(2)", true),
        ("xs >< (+)", true),
        ("xs >< f(1)", true),
        ("a + b >< f", true),
        ("(xs >< f) + 1", true),
        ("1..=10 >< (+)", true),
        ("(a + if c { 1 } else { 2 }) else _ -> { 3 }", true),
        ("match x { p where (a else _ -> #b) -> 1 }", true),
        ("if a + b { 1 } else { 2 }", true),
        ("if k in { 1, 2 } { 0 } else { 1 }", true),
        ("if r == { x: 1 } { 0 } else { 1 }", true),
        ("{}", true),
        ("{ 1 }", true),
        ("{ 1, 2 }", true),
        ("{ \"a\" -> 1, \"b\" -> 2 }", true),
        ("{ x = 1; x }", true),
        ("x -> ({ a: 1 })", true),
        ("x -> ({ 1, 2 })", true),
        ("x -> ({})", true),
        ("for i -> x in xs where x > 0 { x + i }", true),
        ("for x in { 1, 2 } { x }", true),
        ("({ a: 1 } ~f~ k)", true),
        ("x else #a -> 1", true),
        ("x else #a -> 1, #b -> 2", true),
        ("x else #a -> 1, #b -> 2, #_ -> 3", true),
        ("x else { #a -> 1, #b -> 2 }", true),
        ("x else { #a -> 1, #_ -> 2, }", true),
        ("x else #_ -> 1", true),
        ("x else (#a | #b) -> 1", true),
        ("x else _ -> 1", true),
        ("x else _ -> { 1 }", true),
        ("match x { 0 -> f() else #a -> 1, #b -> 2 }", true),
        (
            "match x { 0 -> f() else { #a -> 1, #b -> 2 }, 1 -> 3 }",
            true,
        ),
        ("match x { 0 -> (f() else #a -> 1, #b -> 2), 1 -> 3 }", true),
        ("x else #a -> 1 else #b -> 2", false),
        ("x else { #a -> 1 } else #b -> 2", false),
        ("x else 1", false),
        ("x else { 1 }", false),
        ("x else { a = 1; a }", false),
        ("x else #err", false),
        // R6-00 single-binding no-semicolon blocks & multi-binding blocks (`design/02-02 §2.3, §3.1`).
        ("{ a = 1 }", true),
        ("{ a = 1; }", true),
        ("{ local a = 1 }", true),
        ("{ local a = 1; }", true),
        ("{ a: int = 1 }", true),
        ("{ local a: int = 1 }", true),
        ("{ a, b = p }", true),
        ("{ local a, b = p }", true),
        ("{ _ = f() }", true),
        ("{ a = 1; b = 2; }", true),
        ("{ local tmp = 1; tmp + 2 }", true),
        ("{ a == 1 }", true),
        ("{ a: 1 }", true),
        ("{ a -> 1 }", true),
        ("{ a: { b = 1 } }", true),
        ("{ { a = 1 } -> 2 }", true),
        ("if (c) { a = 1 } else { a = 2 }", true),
        ("if (c) { a = 1; b = 2; } else { a = 2; b = 10; }", true),
        ("if ({ a = 1 }) { b = 2 } else { b = 3 }", true),
        ("match x { 0 -> { a = 1 }, _ -> { a = 2 } }", true),
        ("loop { a = 1 }", true),
        ("for x in xs { a = x }", true),
        ("x -> { a = x }", true),
        ("e else #a -> { a = 0 }", true),
        ("f(a, ...)", true),
        ("@timeout(d) -x", true),
        ("@f (a + b) * c", true),
        ("@timeout(d) x", true),
        // Negative cases — both syntax.peg (L1..L7) and parse_expr MUST reject!
        ("f(...)", false),
        ("f(a, ..., b)", false),
        ("if { x = 1; x } { 1 } else { 2 }", false),
        ("if { a = 1 } { 2 } else { 3 }", false),
        ("if { local a = 1 } { 2 } else { 3 }", false),
        ("{ a = 1; b = 2 }", false),
        ("{ local a = 1; b = 2 }", false),
        ("{ a = 1 b = 2 }", false),
        ("{ a = 1, b = 2 }", false),
        ("{ f(); a = 1 }", false),
        ("{ return 1 }", false),
        ("{ break }", false),
        ("{ p <- 1 }", false),
        ("{ initial a = 0 }", false),
        ("{ a[i] = 1 }", false),
        ("a == b == c", false),
        ("a == b != c", false),
        ("0 < x < 10", false),
        ("a < b <= c", false),
        ("a in s in t", false),
        ("a < b not in s", false),
        ("a is int is bool", false),
        ("a is int < b", false),
        ("1..<2..<3", false),
        ("1..=2..=3", false),
        ("xs >< f + 1", false),
        ("xs >< -f", false),
        ("a is int + 1", false),
        ("1.. + 2", false),
        ("p with { x = 1 } + 1", false),
    ];

    for (src, expect_ok) in expr_cases {
        let toks = lex(FileId(0), src, &mut interner).expect("lex expr case");
        let peg_ok = peg.matches_full("Expr", src, &toks);
        let mode = if src.contains("local ") {
            SyntaxMode::Legacy
        } else {
            SyntaxMode::DotAssign
        };
        let (_, _, errs) = zed_syntax::parse_expr_with_mode(FileId(0), src, &mut interner, mode);
        let parser_ok = errs.is_empty();
        assert_eq!(
            peg_ok, expect_ok,
            "syntax.peg unexpected verdict for `{src}`"
        );
        assert_eq!(
            parser_ok, peg_ok,
            "differential mismatch on expr `{src}`: syntax.peg={peg_ok}, parse_expr={parser_ok} ({errs:?})"
        );
    }

    // Verify `AnnotExpr` alternative-index parity between `syntax.peg` and `parse_expr`:
    // alt 0 = `ANNOT '(' ... ')' !'-' Or` (`has_parens == true`), alt 1 = `ANNOT Or` (`has_parens == false`).
    for (src, expect_alt, expect_has_parens) in [
        ("@timeout(d) -x", 1usize, false),
        ("@f (a + b) * c", 1usize, false),
        ("@timeout(d) x", 0usize, true),
    ] {
        let lex_res = lex(FileId(0), src, &mut interner);
        assert!(
            lex_res.is_ok(),
            "lex annot case failed on `{src}`: {lex_res:?}"
        );
        let Ok(toks) = lex_res else {
            continue;
        };
        let (peg_ok, trace) = peg.matches_full_with_trace("Expr", src, &toks);
        assert!(peg_ok, "syntax.peg rejected `{src}`");
        let peg_alt = trace
            .iter()
            .rev()
            .find(|(r, _)| r == "AnnotExpr")
            .map(|(_, idx)| *idx);
        assert_eq!(
            peg_alt,
            Some(expect_alt),
            "syntax.peg AnnotExpr alt mismatch on `{src}`: {trace:?}"
        );
        let (arena, eid, errs) = parse_expr(FileId(0), src, &mut interner);
        assert!(errs.is_empty(), "parse_expr failed on `{src}`: {errs:?}");
        let has_parens = match arena.expr(eid) {
            Some(zed_syntax::ast::Expr::Annotated { annots, .. }) => {
                annots.first().map(|a| a.has_parens)
            }
            _ => None,
        };
        assert_eq!(
            has_parens,
            Some(expect_has_parens),
            "parser has_parens mismatch on `{src}`"
        );
    }

    let pat_cases = [
        ("#p(0..=9)", true),
        ("#_", true),
        ("#some(#_)", true),
        ("#some#_", false),
        ("#p(0..<10)", true),
        ("#p(0..)", true),
        ("#some(n is int)", true),
        ("#some(is int | f64)", true),
        ("#x(#a | #b)", true),
        ("#err(pos: p, code:)", true),
        ("#pt(a, b)", true),
        ("(0..=9)", true),
        ("(n is int)", true),
        ("(#a | #b)", true),
        ("[h, ..rest]", true),
        ("{ k: kv, v: }", true),
    ];
    for (src, expect_ok) in pat_cases {
        let toks = lex(FileId(0), src, &mut interner).expect("lex pat case");
        let peg_ok = peg.matches_full("Pattern", src, &toks);
        let (_, _, errs) = parse_pat(FileId(0), src, &mut interner);
        let parser_ok = errs.is_empty();
        assert_eq!(peg_ok, expect_ok, "syntax.peg unexpected pat `{src}`");
        assert_eq!(
            parser_ok, peg_ok,
            "differential mismatch on pat `{src}`: syntax.peg={peg_ok}, parse_pat={parser_ok} ({errs:?})"
        );
    }

    // Whole modules + real corpus files: BOTH syntax.peg (`Unit`) and `parse_module` accept!
    let custom_modules = [r#"
import a.b @blake3("abc");
import std.math.{sin, cos} @hash("sha256:1");
struct Pt(T) { x: T, y: T = 0 }
type Byte = int[0..=255];
f(x: int) -> int = x^2 + 1 test { (a else _ -> #b) -> 1 }
g(p: Pt(int)) -> int {
  v = p with { x = 1 }.x;
  w = (p.f)(v);
  match w {
    #p(0..=9) -> 1,
    #some(n is int) -> n,
    #x(#a | #b) -> 2,
    _ -> 0,
  }
}
"#];
    for src in custom_modules {
        let toks = lex(FileId(0), src, &mut interner).expect("lex module");
        let peg_ok = peg.matches_full("Unit", src, &toks);
        let out = parse_module(FileId(0), src, &mut interner);
        assert!(peg_ok, "syntax.peg rejected valid module");
        assert!(
            out.errors.is_empty(),
            "parse_module rejected valid module: {:?}",
            out.errors
        );
    }

    // S2-30 / C2-07(4) declaration conformance against `syntax.peg`:
    // Top-level `if` statements MUST terminate with `;` per `syntax.peg:46`.
    // (Note: open `if` in expr position, bare `return;`, contextual `let`, and
    // general `else (pat) -> ...` delegated to `zed-check::failure_else` `E_INVALID_ELSE_PAT`
    // are established downstream contracts relied on by `zed-resolve`/`zed-check`/`zed-stage`/`zed-driver`.)
    for (unit_src, expect_ok) in [
        ("if c { 1 };", true),
        ("if c { 1 } else { 2 };", true),
        ("f() { if c { 1 }; 0 }", true),
        ("f(x: A -> A for A in int, y: bool) -> int { 0 }", true),
        ("if c { 1 }", false),
        ("if c { 1 } else { 2 }", false),
    ] {
        let toks = lex(FileId(0), unit_src, &mut interner).expect("lex unit case");
        let peg_ok = peg.matches_full("Unit", unit_src, &toks);
        let out = parse_module(FileId(0), unit_src, &mut interner);
        let parser_ok = out.errors.is_empty();
        assert_eq!(peg_ok, expect_ok, "syntax.peg unexpected Unit `{unit_src}`");
        assert_eq!(
            parser_ok, peg_ok,
            "differential mismatch on Unit `{unit_src}`: syntax.peg={peg_ok}, parse_module={parser_ok} ({:?})",
            out.errors
        );
    }

    let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus");
    let manifest = zed_syntax::corpus::load_corpus(&corpus_dir).expect("load corpus manifest");
    let peg_r4 = load_syntax_peg(14).expect("load syntax.peg L14");

    // R3-CORPUS-SYNTAX differential `syntax.peg == parse_expr`/`parse_module` checks
    // for `SortArg` (`asc`/`desc`) and `TupleParam` (`syntax.peg:77,194`).
    for (expr_src, expect_ok) in [
        ("es.sort(desc e -> e.score, asc e -> e.name).take(3)", true),
        ("xs.sort(desc)", true),
        ("xs.sort(asc)", true),
        ("xs.sort(desc, asc)", true),
        ("xs.sort(desc key_fn)", true),
        ("sort(asc x -> x, desc)", true),
        ("es*.sort(desc)", true),
        ("xs with order(asc k -> k)", true),
        ("((s, b), x) -> (s + x, max(b, s + x))", true),
        ("((a, b)) -> a * b", true),
        ("((s1, b1), (s2, b2)) -> (s1 + s2, max(b1, s1 + b2))", true),
        ("((a, _): (int, int)) -> a", true),
        ("((a, b,)) -> a + b", true),
        ("((a)) -> a", false),
        ("((a,)) -> a", false),
        ("(()) -> 1", false),
        ("(positional (a, b)) -> a", false),
        ("((a, b) = (1, 2)) -> a", false),
        ("((1, 2)) -> 3", false),
        ("xs.sort(desc desc)", false),
        ("xs.sort(desc: 1)", false),
        ("xs.sort(asc x: 1)", false),
        ("desc", false),
        ("asc", false),
    ] {
        let toks = lex(FileId(0), expr_src, &mut interner).expect("lex r3-corpus expr case");
        let peg_ok = peg_r4.matches_full("Expr", expr_src, &toks);
        let (_, _, errs) = parse_expr(FileId(0), expr_src, &mut interner);
        let parser_ok = errs.is_empty();
        assert_eq!(
            peg_ok, expect_ok,
            "syntax.peg unexpected Expr verdict for `{expr_src}`"
        );
        assert_eq!(
            parser_ok, peg_ok,
            "differential mismatch on Expr `{expr_src}`: syntax.peg={peg_ok}, parse_expr={parser_ok} ({errs:?})"
        );
    }

    for (unit_src, expect_ok) in [
        ("f((a, b): (int, int)) -> int = a + b;", true),
        ("S.m((a, b)) -> int = a + b;", true),
        ("@meta(desc x);", true),
        ("f((a)) -> int = a;", false),
    ] {
        let toks = lex(FileId(0), unit_src, &mut interner).expect("lex r3-corpus unit case");
        let peg_ok = peg_r4.matches_full("Unit", unit_src, &toks);
        let out = parse_module(FileId(0), unit_src, &mut interner);
        let parser_ok = out.errors.is_empty();
        assert_eq!(
            peg_ok, expect_ok,
            "syntax.peg unexpected Unit verdict for `{unit_src}`"
        );
        assert_eq!(
            parser_ok, peg_ok,
            "differential mismatch on Unit `{unit_src}`: syntax.peg={peg_ok}, parse_module={parser_ok} ({:?})",
            out.errors
        );
    }

    // ALL 28/31 R3–R5 corpus programs MUST be accepted by BOTH `syntax.peg` (`Unit`) and `parse_module`,
    // and ALL 31/31 corpus programs (39 files) MUST be accepted by `syntax.peg` (`L22`)!
    let r3_r5_nums: &[u8] = &[
        1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
        28, 29, 31,
    ];
    for &num in r3_r5_nums {
        let entry = manifest
            .entries
            .iter()
            .find(|e| e.number == num)
            .expect("corpus entry exists");
        for path in entry.layout.all_source_files() {
            let src = fs::read_to_string(path).expect("read corpus file");
            let toks = lex(FileId(0), &src, &mut interner).expect("lex corpus");
            let peg_ok = peg_r4.matches_full("Unit", &src, &toks);
            let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
            assert!(peg_ok, "syntax.peg rejected corpus file {}", path.display());
            assert!(
                out.errors.is_empty(),
                "parse_module_with_mode(DotAssign) rejected corpus file {}: {:?}",
                path.display(),
                out.errors
            );
        }
    }

    let peg_all = load_syntax_peg(22).expect("load syntax.peg L22");
    let mut all_corpus_files = 0usize;
    for entry in &manifest.entries {
        for path in entry.layout.all_source_files() {
            let src = fs::read_to_string(path).expect("read corpus file");
            let toks = lex(FileId(0), &src, &mut interner).expect("lex corpus");
            assert!(
                peg_all.matches_full("Unit", &src, &toks),
                "syntax.peg (L22) rejected corpus file {}",
                path.display()
            );
            all_corpus_files += 1;
        }
    }
    assert_eq!(all_corpus_files, 39);
}

#[test]
fn differential_syntax_peg_vs_parser_on_types() {
    let peg = load_syntax_peg(14).expect("load syntax.peg");
    let mut interner = Interner::new();
    let type_cases = [
        // Positive cases — both syntax.peg (`Type`) and `parse_type` MUST accept.
        ("int", true),
        ("int | f64", true),
        ("int & !0", true),
        ("(int | #a) -> int", true),
        ("int | (#a -> int)", true),
        ("(int,) -> bool", true),
        ("((int,)) -> bool", true),
        ("(A, B) -> C", true),
        ("((A, B)) -> C", true),
        ("() -> int", true),
        ("(()) -> int", true),
        ("(x: int) -> bool", true),
        ("(x: int, y: f64) ->? bool", true),
        ("(_: int, y: f64) ->? bool", true),
        ("(x: int, f64) ->? bool", false),
        ("(int, y: f64) ->? bool", false),
        ("!#none -> int", true),
        ("int[0..=255]", true),
        ("int[0..=255] -> int", true),
        ("!(A | B)", true),
        ("A \\ B \\ C", true),
        ("(A | B) \\ C", true),
        ("(A & B) \\ C", true),
        ("(A \\ B) | C", true),
        ("(A \\ B) & C", true),
        // A3-23 + S2-30 extended L1/L2/L14 type forms:
        ("[bool; 2]", true),
        ("[f64; m: 3, n: 4]", true),
        ("[int; _]", true),
        ("[int]", true),
        ("0..10 -> int", true),
        ("K .. K -> V", true),
        ("(int | bool) .. int -> int", true),
        ("(int & !0) .. int -> int", true),
        ("(int \\ 0) .. int -> int", true),
        ("(..)", true),
        ("(..) -> int", true),
        ("#err(..)", true),
        ("{..}", true),
        ("{ x: int }", true),
        ("A -> A for A in int | f64", true),
        ("A -> B for A in int, B in bool", true),
        ("(A -> A for A in int, bool)", true),
        ("(A -> A for A in int, B in bool, f64)", true),
        ("{ f: A -> A for A in int, g: bool }", true),
        ("Box(A -> A for A in int, bool)", true),
        ("(x: A -> A for A in int, y: bool) -> int", true),
        ("(A for A in int) for B in bool", true),
        // Negative cases — both syntax.peg (`Type`) and `parse_type` MUST reject.
        ("{}", false),
        ("[int;]", false),
        ("int | bool .. int -> int", false),
        ("(int | bool) | f64 .. int -> int", false),
        ("int & !0 .. int -> int", false),
        ("int \\ 0 .. int -> int", false),
        ("int | #a -> int", false),
        ("int & bool -> int", false),
        ("int \\ 0 -> int", false),
        ("(int | #a) | bool -> int", false),
        ("(positional int) -> bool", false),
        ("A | B \\ C", false),
        ("A \\ B | C", false),
        ("A & B \\ C", false),
    ];
    for (src, expect_ok) in type_cases {
        let toks = lex(FileId(0), src, &mut interner).expect("lex type case");
        let peg_ok = peg.matches_full("Type", src, &toks);
        let (_, _, errs) = parse_type(FileId(0), src, &mut interner);
        let parser_ok = errs.is_empty();
        assert_eq!(
            peg_ok, expect_ok,
            "syntax.peg unexpected Type verdict for `{src}`"
        );
        assert_eq!(
            parser_ok, peg_ok,
            "differential mismatch on Type `{src}`: syntax.peg={peg_ok}, parse_type={parser_ok} ({errs:?})"
        );
    }
}

#[test]
fn differential_peg_l8_as_into_remap_parity() -> Result<(), Box<dyn std::error::Error>> {
    let peg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar/syntax.peg");
    let peg_src = fs::read_to_string(&peg_path)?;
    let grammar = parse_peg(&peg_src).map_err(|e| format!("parse peg: {e:?}"))?;
    let peg = TokenPeg::compile(&grammar, 8);
    let mut interner = Interner::new();

    let cases: &[(&str, bool)] = &[
        ("m as k -> v into (k + 1) -> (v * 2)", true),
        ("m as (k -> v) into ((k + 1) -> (v * 2))", true),
        ("m as k1 -> k2 -> v into k2 -> k1 -> v", true),
        (
            "m as k1 -> k2 -> v into outer: k2 -> inner: k1 -> val: v",
            true,
        ),
        ("m as (a, b) -> v into (b, a) -> v", true),
        ("m as (a, _) -> v into (a, 0) -> v", true),
        ("m as k1 -> k2 -> v into k1 -> v >< +", true),
        ("m as k1 -> k2 -> v into k1 -> v >< (*)", true),
        ("m as k1 -> k2 -> v into k1 -> v >< ++", true),
        ("m as k1 -> k2 -> v into k1 -> v >< &&", true),
        ("m as k1 -> k2 -> v into k1 -> v >< ||", true),
        ("m as k1 -> k2 -> v into k1 -> v >< add_fn", true),
        ("m as k -> v into v -> k else #collision -> Map()", true),
        ("m as (k -> v) into (k -> v).len", true),
        // Negative cases — both L8 syntax.peg and parse_expr MUST reject:
        ("m as k into k -> v", false),
        ("m as k -> v", false),
        ("m as () -> v into k -> v", false),
        ("m as k -> v into k", false),
        ("xs >< -f", false),
    ];

    for &(src, expect_ok) in cases {
        let toks = lex(FileId(0), src, &mut interner)?;
        let peg_ok = peg.matches_full("Expr", src, &toks);
        let (_, _, errs) = parse_expr(FileId(0), src, &mut interner);
        let parser_ok = errs.is_empty();
        assert_eq!(
            peg_ok, expect_ok,
            "L8 syntax.peg unexpected verdict for `{src}`"
        );
        assert_eq!(
            parser_ok, peg_ok,
            "L8 differential mismatch on `{src}`: syntax.peg={peg_ok}, parse_expr={parser_ok} ({errs:?})"
        );
    }
    Ok(())
}
