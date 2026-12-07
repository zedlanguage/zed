//! Direct token-stream PEG oracle verification for the default-local /
//! dot-exposed block syntax and brace-less `if..then..else` grammar delta in
//! `zed/grammar/syntax.peg`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::peg::{PegExpr, PegGrammar, parse_peg};
use zed_syntax::{Token, TokenKind, lex, parse_expr};

type TestRes = Result<(), Box<dyn Error>>;
type PegMemo = BTreeMap<(usize, usize, bool), (i32, bool, bool, u32)>;

struct PegState<'a> {
    src: &'a str,
    toks: &'a [Token],
    memo: PegMemo,
    pos_ver: BTreeMap<(usize, bool), u32>,
}

struct MiniPeg {
    rule_idx: BTreeMap<String, usize>,
    bodies: Vec<PegExpr>,
}

impl MiniPeg {
    fn load() -> Result<Self, Box<dyn Error>> {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar/syntax.peg");
        let src = fs::read_to_string(&path)?;
        let grammar: PegGrammar = parse_peg(&src)?;
        let mut rule_idx = BTreeMap::new();
        let mut bodies = Vec::with_capacity(grammar.rules.len());
        for (i, r) in grammar.rules.iter().enumerate() {
            rule_idx.insert(r.name.clone(), i);
            let alts: Vec<PegExpr> = r
                .alternatives
                .iter()
                .filter(|a| a.layer.unwrap_or(1) <= 14)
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
        Ok(Self { rule_idx, bodies })
    }

    fn matches(&self, rule: &str, src: &str, toks: &[Token]) -> bool {
        let Some(&top) = self.rule_idx.get(rule) else {
            return false;
        };
        let mut st = PegState {
            src,
            toks,
            memo: BTreeMap::new(),
            pos_ver: BTreeMap::new(),
        };
        let eof = toks.len().saturating_sub(1);
        match self.run_rule(top, 0, false, &mut st) {
            Some(end) => end == eof || end == toks.len(),
            None => false,
        }
    }

    fn run_rule(
        &self,
        rule: usize,
        pos: usize,
        in_head: bool,
        st: &mut PegState<'_>,
    ) -> Option<usize> {
        let key = (pos, rule, in_head);
        let cur_ver = st.pos_ver.get(&(pos, in_head)).copied().unwrap_or(0);
        if let Some(&(end_p, in_rec, _, ver)) = st.memo.get(&key) {
            if end_p != -2 && (in_rec || ver == cur_ver) {
                return (end_p >= 0).then_some(end_p as usize);
            }
            if in_rec {
                let e = st.memo.entry(key).or_insert((-2, false, false, 0));
                e.2 = true;
                e.0 = -1;
                return None;
            }
        }
        st.memo.insert(key, (-2, true, false, 0));
        let body = self.bodies[rule].clone();
        loop {
            let res_i = self.eval(&body, pos, in_head, st).map_or(-1, |e| e as i32);
            let prev = st.memo.get(&key).copied().unwrap_or((-2, true, false, 0));
            if prev.0 != -2 && res_i <= prev.0 {
                break;
            }
            let e = st.memo.entry(key).or_insert((-2, true, false, 0));
            e.0 = res_i;
            if !e.2 {
                break;
            }
            let nv = *st
                .pos_ver
                .entry((pos, in_head))
                .and_modify(|v| *v = v.wrapping_add(1))
                .or_insert(1);
            if let Some(m) = st.memo.get_mut(&key) {
                m.3 = nv;
            }
        }
        let was_lr = st.memo.get(&key).is_some_and(|e| e.2);
        let fv = if was_lr {
            *st.pos_ver
                .entry((pos, in_head))
                .and_modify(|v| *v = v.wrapping_add(1))
                .or_insert(1)
        } else {
            st.pos_ver.get(&(pos, in_head)).copied().unwrap_or(0)
        };
        let e = st.memo.entry(key).or_insert((-1, false, false, fv));
        e.1 = false;
        e.3 = fv;
        (e.0 >= 0).then_some(e.0 as usize)
    }

    fn eval(
        &self,
        expr: &PegExpr,
        pos: usize,
        in_head: bool,
        st: &mut PegState<'_>,
    ) -> Option<usize> {
        match expr {
            PegExpr::Choice(xs) => xs.iter().find_map(|x| self.eval(x, pos, in_head, st)),
            PegExpr::Seq(xs) => {
                let mut cur = pos;
                for x in xs {
                    cur = self.eval(x, cur, in_head, st)?;
                }
                Some(cur)
            }
            PegExpr::SepList { item, sep } => self.eval_sep_list(item, sep, pos, in_head, st),
            PegExpr::ZeroOrMore(inner) => Some(self.eval_repeat(inner, pos, in_head, st)),
            PegExpr::OneOrMore(inner) => {
                let first = self.eval(inner, pos, in_head, st)?;
                Some(if first > pos {
                    self.eval_repeat(inner, first, in_head, st)
                } else {
                    first
                })
            }
            PegExpr::Optional(inner) => Some(self.eval(inner, pos, in_head, st).unwrap_or(pos)),
            PegExpr::AndPred(inner) => self.eval(inner, pos, in_head, st).is_some().then_some(pos),
            PegExpr::NotPred(inner) => self.eval(inner, pos, in_head, st).is_none().then_some(pos),
            PegExpr::Wrapper { name, inner } => match name.as_str() {
                "head" => self.eval(inner, pos, true, st),
                "nest" => self.eval(inner, pos, false, st),
                _ => self.eval(inner, pos, in_head, st),
            },
            PegExpr::Ref(name) | PegExpr::Transparent(name) => {
                self.eval_ref(name, pos, in_head, st)
            }
            PegExpr::Literal(lit) => eval_literal(lit, pos, st.src, st.toks),
            PegExpr::CharClass(_) => None,
        }
    }

    fn eval_sep_list(
        &self,
        item: &PegExpr,
        sep: &PegExpr,
        pos: usize,
        in_head: bool,
        st: &mut PegState<'_>,
    ) -> Option<usize> {
        let mut cur = self.eval(item, pos, in_head, st)?;
        while let Some(a) = self.eval(sep, cur, in_head, st) {
            let Some(b) = self.eval(item, a, in_head, st) else {
                break;
            };
            if b == cur {
                break;
            }
            cur = b;
        }
        Some(cur)
    }

    fn eval_repeat(
        &self,
        inner: &PegExpr,
        mut cur: usize,
        in_head: bool,
        st: &mut PegState<'_>,
    ) -> usize {
        while let Some(n) = self.eval(inner, cur, in_head, st) {
            if n == cur {
                break;
            }
            cur = n;
        }
        cur
    }

    fn eval_ref(
        &self,
        name: &str,
        pos: usize,
        in_head: bool,
        st: &mut PegState<'_>,
    ) -> Option<usize> {
        let tok = st.toks.get(pos)?;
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
                let id = *self.rule_idx.get(name)?;
                self.run_rule(id, pos, in_head, st)
            }
        }
    }
}

fn eval_literal(lit: &str, pos: usize, src: &str, toks: &[Token]) -> Option<usize> {
    let tok = toks.get(pos)?;
    if matches!(tok.kind, TokenKind::StringLit | TokenKind::Eof) {
        return None;
    }
    let s = src.get(tok.span.start.as_usize()..tok.span.end.as_usize())?;
    let exp = if lit == "\\\\" { "\\" } else { lit };
    (s == exp).then_some(pos + 1)
}

#[test]
fn syntax_peg_matches_dot_assign_and_braceless_if_delta() -> TestRes {
    let peg = MiniPeg::load()?;
    let mut interner = Interner::new();
    let unit_cases = [
        ("f() { .x = 1; }", true),
        ("f(p) { (.a, b) = p; .(c, d) = p; }", true),
        ("f(r) { { .a, b } = r; .{ a: x, b: _ } = r; }", true),
        ("f() { .dp[i in 0..<4] = i; .ack = port <- 1; }", true),
        (
            "f() { loop i { initial .x = 0; while i < 4; x' = x + 1; } }",
            true,
        ),
        ("f(c: bool) = if c then 1 else 2;", true),
        ("f(c: bool) = if c then { a: 1 } else { a: 2 };", true),
        ("f(c: bool) = if @fast(c) then 1 else 2;", true),
        ("f(o) = o.then(1);", true),
        ("(A, B) = (1, 2);", true),
        ("{ a, b: x } = r;", true),
        (
            "f() { r = { .x = 1 }; s = { .{ a, b } = r }; t = { (.a, b) = p }; }",
            true,
        ),
        (".CONST = 1;", false),
        (".dp[i in 0..<4] = i;", false),
        (".ack = port <- 1;", false),
        ("f() { ._ = 1; }", false),
        ("f(c: bool) { if c then 1; }", false),
        ("f(c: bool) = if c then { x = 1; x } else 2;", false),
        ("f(c: bool) = if c { 1 } else 2;", false),
    ];
    for (src, expect) in unit_cases {
        let toks = lex(FileId(0), src, &mut interner)?;
        assert_eq!(
            peg.matches("Unit", src, &toks),
            expect,
            "syntax.peg Unit mismatch for `{src}`"
        );
    }
    let (_, _, errs) = parse_expr(FileId(0), "if c then 1 else 2", &mut interner);
    assert!(errs.is_empty());
    Ok(())
}
