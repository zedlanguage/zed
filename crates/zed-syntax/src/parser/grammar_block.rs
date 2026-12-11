//! `L20` surface grammar-block parser (`syntax.peg:56, 322, 368-372`):
//! - `struct Name grammar { GAlt }`
//! - `Type matching grammar { GAlt }`
//!
//! Validates the exact `GAlt / GSeq / GItem / GPrimary` grammar and interns its
//! normalized single-line body onto [`crate::ast::AstArena`] side tables for
//! lossless canonical formatting and structural AST equality.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::TypeId;
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses a trailing `matching grammar { GAlt }` suffix on `base`, if present.
    pub(crate) fn parse_matching_grammar_suffix(&mut self, base: TypeId) {
        if self.eat_kw(Keyword::Matching).is_none() {
            return;
        }
        if let Some(body) = self.parse_grammar_block() {
            self.arena.set_type_matching_grammar(base, body);
        }
    }

    /// Parses `GrammarBlock = 'grammar' '{' GAlt '}'` (`syntax.peg:368`),
    /// returning the canonically spaced `GAlt` body symbol when `{` is present.
    pub(crate) fn parse_grammar_block(&mut self) -> Option<SymId> {
        self.expect(TokenKind::Kw(Keyword::Grammar))?;
        let open_pos = self.pos;
        let open_tok = self.expect(TokenKind::LBrace)?;
        let close_pos = self.find_matching_paren(open_pos);

        let mut buf = String::new();
        self.parse_grammar_alt(&mut buf);

        if !self.at(TokenKind::RBrace) {
            if let Some(close) = close_pos {
                let found = self.current();
                self.error_unexpected("`}`", found);
                self.pos = close + 1;
            } else {
                self.expect_close("{", open_tok.span, TokenKind::RBrace);
            }
        } else {
            self.bump();
        }
        Some(self.interner.intern(&buf))
    }

    fn parse_grammar_alt(&mut self, buf: &mut String) {
        self.parse_grammar_seq(buf);
        while self.eat(TokenKind::Pipe).is_some() {
            buf.push_str(" | ");
            self.parse_grammar_seq(buf);
        }
    }

    fn parse_grammar_seq(&mut self, buf: &mut String) {
        let mut count = 0usize;
        while self.at_grammar_item_start() {
            if count > 0 {
                buf.push(' ');
            }
            self.parse_grammar_item(buf);
            count += 1;
        }
        if count == 0 {
            let found = self.current();
            self.error_unexpected("grammar item", found);
        }
    }

    fn at_grammar_item_start(&self) -> bool {
        match self.peek() {
            TokenKind::StringLit | TokenKind::LParen => true,
            TokenKind::Ident(sym) => self.interner.resolve(sym) != Some("sep"),
            _ => false,
        }
    }

    fn peek_is_sep(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(sym) if self.interner.resolve(sym) == Some("sep"))
    }

    fn parse_grammar_item(&mut self, buf: &mut String) {
        if let TokenKind::Ident(label) = self.peek()
            && self.peek_at(1) == TokenKind::Colon
        {
            self.bump();
            self.bump();
            if let Some(name) = self.interner.resolve(label) {
                buf.push_str(name);
            }
            buf.push_str(": ");
        }
        self.parse_grammar_primary(buf);
        match self.peek() {
            TokenKind::Star => {
                self.bump();
                buf.push('*');
            }
            TokenKind::Plus => {
                self.bump();
                buf.push('+');
            }
            TokenKind::Question => {
                self.bump();
                buf.push('?');
            }
            _ => {}
        }
        if self.peek_is_sep() {
            self.bump();
            buf.push_str(" sep ");
            self.parse_grammar_primary(buf);
        }
        while self.eat_kw(Keyword::With).is_some() {
            buf.push_str(" with ");
            self.parse_grammar_facet_call(buf);
        }
    }

    fn parse_grammar_facet_call(&mut self, buf: &mut String) {
        let Some((name, _)) = self.expect_ident("grammar facet name") else {
            return;
        };
        if let Some(s) = self.interner.resolve(name) {
            buf.push_str(s);
        }
        let open_pos = self.pos;
        let Some(open_tok) = self.expect(TokenKind::LParen) else {
            return;
        };
        if let Some(close_pos) = self.find_matching_paren(open_pos) {
            self.push_facet_tokens(buf, open_pos, close_pos);
            self.pos = close_pos + 1;
        } else {
            self.expect_close("(", open_tok.span, TokenKind::RParen);
        }
    }

    fn push_facet_tokens(&self, buf: &mut String, open_pos: usize, close_pos: usize) {
        let mut prev_kind: Option<TokenKind> = None;
        let mut prev2_kind: Option<TokenKind> = None;
        for idx in open_pos..=close_pos {
            let Some(tok) = self.tokens.get(idx) else {
                break;
            };
            let cur = tok.kind;
            if let Some(prev) = prev_kind {
                let tight_after_prev = matches!(
                    prev,
                    TokenKind::LParen
                        | TokenKind::LBracket
                        | TokenKind::Dot
                        | TokenKind::ColonColon
                ) || (prev == TokenKind::Minus
                    && matches!(
                        prev2_kind,
                        Some(
                            TokenKind::LParen
                                | TokenKind::LBracket
                                | TokenKind::Comma
                                | TokenKind::Colon
                        )
                    ));
                let tight_before_cur = matches!(
                    cur,
                    TokenKind::RParen
                        | TokenKind::RBracket
                        | TokenKind::Comma
                        | TokenKind::Dot
                        | TokenKind::Colon
                        | TokenKind::ColonColon
                );
                if !tight_after_prev && !tight_before_cur {
                    buf.push(' ');
                }
            }
            let s = tok.span.start.0 as usize;
            let e = tok.span.end.0 as usize;
            if let Some(raw) = self.source.get(s..e) {
                buf.push_str(raw);
            }
            prev2_kind = prev_kind;
            prev_kind = Some(cur);
        }
    }

    fn parse_grammar_primary(&mut self, buf: &mut String) {
        match self.peek() {
            TokenKind::StringLit => {
                let tok = self.bump();
                let s = tok.span.start.0 as usize;
                let e = tok.span.end.0 as usize;
                if let Some(raw) = self.source.get(s..e) {
                    buf.push_str(raw);
                }
            }
            TokenKind::Ident(sym)
                if self.interner.resolve(sym) == Some("bytes")
                    && self.peek_at(1) == TokenKind::LParen =>
            {
                self.bump();
                buf.push_str("bytes");
                let open_pos = self.pos;
                if let Some(close_pos) = self.find_matching_paren(open_pos) {
                    self.push_facet_tokens(buf, open_pos, close_pos);
                    self.pos = close_pos + 1;
                } else if let Some(open_tok) = self.expect(TokenKind::LParen) {
                    self.expect_close("(", open_tok.span, TokenKind::RParen);
                }
            }
            TokenKind::Ident(sym) if self.interner.resolve(sym) != Some("sep") => {
                self.bump();
                if let Some(name) = self.interner.resolve(sym) {
                    buf.push_str(name);
                }
            }
            TokenKind::LParen => {
                let open = self.bump().span;
                if !self.enter_depth() {
                    return;
                }
                buf.push('(');
                self.parse_grammar_alt(buf);
                self.expect_close("(", open, TokenKind::RParen);
                buf.push(')');
                self.leave_depth();
            }
            _ => {
                let found = self.current();
                self.error_unexpected("grammar primary (string literal, rule name, or `(`)", found);
            }
        }
    }
}
