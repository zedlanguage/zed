//! Surface pattern parser for `match` arms and `else` failure tails.

use crate::ast::{Pat, PatField, PatId, RangeKind};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses a Zed pattern (wildcard, binder, literal, atom, ctor, tuple,
    /// list, record, or-pattern, type-test pattern, or range pattern).
    pub(crate) fn parse_pat(&mut self) -> PatId {
        let tok = self.current();
        match tok.kind {
            TokenKind::Underscore => {
                self.bump();
                self.arena.alloc_pat(Pat::Wild, tok.span)
            }
            TokenKind::Kw(Keyword::True) => {
                self.bump();
                self.arena.alloc_pat(Pat::Bool(true), tok.span)
            }
            TokenKind::Kw(Keyword::False) => {
                self.bump();
                self.arena.alloc_pat(Pat::Bool(false), tok.span)
            }
            TokenKind::StringLit => {
                self.bump();
                let sym = self.intern_span(tok.span);
                self.arena.alloc_pat(Pat::String(sym), tok.span)
            }
            TokenKind::Minus | TokenKind::IntLit | TokenKind::RatLit | TokenKind::FloatLit => {
                self.parse_signed_lit_pat()
            }
            TokenKind::Atom(name) => self.parse_atom_pat(name),
            TokenKind::Ident(_) => self.parse_name_or_ctor_pat(),
            TokenKind::LParen => self.parse_paren_pat(),
            TokenKind::LBracket => self.parse_list_pat(),
            TokenKind::LBrace => self.parse_record_pat(),
            _ => {
                self.error_unexpected("pattern", tok);
                self.arena.alloc_pat(Pat::Error, tok.span)
            }
        }
    }

    fn parse_signed_lit_pat(&mut self) -> PatId {
        let start = self.current().span;
        let neg = self.eat(TokenKind::Minus).is_some();
        let tok = self.current();
        let node = match tok.kind {
            TokenKind::IntLit => {
                self.bump();
                Pat::Int {
                    neg,
                    text: self.intern_span(tok.span),
                }
            }
            TokenKind::RatLit => {
                self.bump();
                Pat::Rat {
                    neg,
                    text: self.intern_span(tok.span),
                }
            }
            TokenKind::FloatLit => {
                self.bump();
                Pat::Float {
                    neg,
                    text: self.intern_span(tok.span),
                }
            }
            _ => {
                self.error_unexpected("numeric literal in pattern", tok);
                Pat::Error
            }
        };
        let span = start.merge(self.prev_span());
        self.arena.alloc_pat(node, span)
    }

    fn parse_atom_pat(&mut self, name: zed_intern::SymId) -> PatId {
        let start = self.bump().span; // `#name`
        let mut fields = Vec::new();
        let mut positional = Vec::new();
        if let Some(open) = self.eat(TokenKind::LParen) {
            while !self.at(TokenKind::RParen) && !self.at_eof() {
                let err_before = self.errors.len();
                if matches!(self.peek(), TokenKind::Ident(_)) && self.peek_at(1) == TokenKind::Colon
                {
                    fields.push(self.parse_field_pat());
                } else {
                    positional.push(self.parse_pat());
                }
                if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                    break;
                }
            }
            self.expect_close("(", open.span, TokenKind::RParen);
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_pat(
            Pat::Atom {
                name,
                fields,
                positional,
            },
            span,
        )
    }

    fn parse_name_or_ctor_pat(&mut self) -> PatId {
        let start = self.current().span;
        let path = self.parse_path();
        if let Some(open) = self.eat(TokenKind::LParen) {
            let mut fields = Vec::new();
            while !self.at(TokenKind::RParen) && !self.at_eof() {
                let err_before = self.errors.len();
                fields.push(self.parse_field_pat());
                if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                    break;
                }
            }
            self.expect_close("(", open.span, TokenKind::RParen);
            let span = start.merge(self.prev_span());
            self.arena.alloc_pat(Pat::Ctor { path, fields }, span)
        } else if let [single] = path.as_slice() {
            let span = start.merge(self.prev_span());
            self.arena.alloc_pat(Pat::Name(*single), span)
        } else {
            let found = self.current();
            self.error_unexpected("`(` for constructor pattern", found);
            let span = start.merge(self.prev_span());
            self.arena.alloc_pat(Pat::Error, span)
        }
    }

    fn parse_paren_pat(&mut self) -> PatId {
        let start = self.bump().span; // `(`
        if self.eat(TokenKind::RParen).is_some() {
            let span = start.merge(self.prev_span());
            return self.arena.alloc_pat(Pat::Tuple(Vec::new()), span);
        }
        // `(is T)` or `(n is T)`
        if self.eat_kw(Keyword::Is).is_some() {
            let ty = self.parse_type_union();
            self.expect(TokenKind::RParen);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_pat(Pat::Is { binder: None, ty }, span);
        }
        if matches!(self.peek(), TokenKind::Ident(_))
            && self.peek_at(1) == TokenKind::Kw(Keyword::Is)
        {
            let binder = self.expect_ident("pattern binder").map(|(s, _)| s);
            self.bump(); // `is`
            let ty = self.parse_type_union();
            self.expect(TokenKind::RParen);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_pat(Pat::Is { binder, ty }, span);
        }

        let first = self.parse_pat();
        // Range pattern `(0..=9)`, `(0..<10)`, `(0..)`
        if let Some(kind) = self.eat_range_op() {
            let high = match kind {
                RangeKind::Open => None,
                RangeKind::Below | RangeKind::Through => Some(self.parse_signed_lit_pat()),
            };
            self.expect(TokenKind::RParen);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_pat(
                Pat::Range {
                    low: first,
                    kind,
                    high,
                },
                span,
            );
        }
        // Or-pattern `(p1 | p2)`
        if self.at(TokenKind::Pipe) {
            let mut alts = vec![first];
            while self.eat(TokenKind::Pipe).is_some() {
                alts.push(self.parse_pat());
            }
            self.expect(TokenKind::RParen);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_pat(Pat::Or(alts), span);
        }
        // Tuple pattern `(a,)` or `(a, b)`
        if self.eat(TokenKind::Comma).is_some() {
            let mut items = vec![first];
            while !self.at(TokenKind::RParen) && !self.at_eof() {
                let err_before = self.errors.len();
                items.push(self.parse_pat());
                if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                    break;
                }
            }
            self.expect_close("(", start, TokenKind::RParen);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_pat(Pat::Tuple(items), span);
        }
        self.expect_close("(", start, TokenKind::RParen);
        first
    }

    fn parse_list_pat(&mut self) -> PatId {
        let start = self.bump().span; // `[`
        let mut items = Vec::new();
        let mut rest = None;
        while !self.at(TokenKind::RBracket) && !self.at_eof() {
            let err_before = self.errors.len();
            if self.eat(TokenKind::DotDot).is_some() {
                rest = self.expect_ident("rest pattern name").map(|(s, _)| s);
                self.eat(TokenKind::Comma);
                break;
            }
            items.push(self.parse_pat());
            if !self.finish_delim_item(TokenKind::RBracket, err_before, "`,` or `]`") {
                break;
            }
        }
        self.expect_close("[", start, TokenKind::RBracket);
        let span = start.merge(self.prev_span());
        self.arena.alloc_pat(Pat::List { items, rest }, span)
    }

    fn parse_record_pat(&mut self) -> PatId {
        let start = self.bump().span; // `{`
        let mut fields = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            fields.push(self.parse_field_pat());
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", start, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_pat(Pat::Record(fields), span)
    }

    fn parse_field_pat(&mut self) -> PatField {
        let start = self.current().span;
        let name = self
            .expect_ident("field name")
            .map_or_else(|| self.interner.intern("_"), |(s, _)| s);
        self.expect(TokenKind::Colon);
        let pat = if matches!(
            self.peek(),
            TokenKind::Comma | TokenKind::RParen | TokenKind::RBrace | TokenKind::Eof
        ) {
            None
        } else {
            Some(self.parse_pat())
        };
        let span = start.merge(self.prev_span());
        PatField { name, pat, span }
    }

    pub(crate) fn eat_range_op(&mut self) -> Option<RangeKind> {
        if self.eat(TokenKind::DotDotLt).is_some() {
            Some(RangeKind::Below)
        } else if self.eat(TokenKind::DotDotEq).is_some() {
            Some(RangeKind::Through)
        } else if self.eat(TokenKind::DotDot).is_some() {
            Some(RangeKind::Open)
        } else {
            None
        }
    }
}
