//! Primary and composite expression parsing (literals, tuples, arrays, records,
//! blocks, `if`, and `match`).

use crate::ast::{Expr, ExprId, MatchArm, RecordField};
use crate::parser::Parser;
use crate::parser::expr::BlockItem;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    pub(crate) fn parse_primary(&mut self, in_head: bool) -> ExprId {
        let tok = self.current();
        match tok.kind {
            TokenKind::IntLit => {
                self.bump();
                let sym = self.intern_span(tok.span);
                self.arena.alloc_expr(Expr::Int(sym), tok.span)
            }
            TokenKind::RatLit => {
                self.bump();
                let sym = self.intern_span(tok.span);
                self.arena.alloc_expr(Expr::Rat(sym), tok.span)
            }
            TokenKind::FloatLit => {
                self.bump();
                let sym = self.intern_span(tok.span);
                self.arena.alloc_expr(Expr::Float(sym), tok.span)
            }
            TokenKind::StringLit => {
                self.bump();
                let sym = self.intern_span(tok.span);
                self.arena.alloc_expr(Expr::String(sym), tok.span)
            }
            TokenKind::Kw(Keyword::True) => {
                self.bump();
                self.arena.alloc_expr(Expr::Bool(true), tok.span)
            }
            TokenKind::Kw(Keyword::False) => {
                self.bump();
                self.arena.alloc_expr(Expr::Bool(false), tok.span)
            }
            TokenKind::Kw(Keyword::This) => {
                self.bump();
                self.arena.alloc_expr(Expr::This, tok.span)
            }
            TokenKind::Atom(sym) => {
                self.bump();
                self.arena.alloc_expr(Expr::Atom(sym), tok.span)
            }
            TokenKind::Ident(sym) => {
                self.bump();
                self.arena.alloc_expr(Expr::Name(sym), tok.span)
            }
            TokenKind::LParen => self.parse_paren_or_tuple_expr(),
            TokenKind::LBracket => self.parse_array_expr(),
            TokenKind::LBrace if !in_head => self.parse_block_or_record(),
            TokenKind::Kw(Keyword::If) => self.parse_if_expr(),
            TokenKind::Kw(Keyword::Match) => self.parse_match_expr(),
            _ => {
                self.error_unexpected("expression", tok);
                self.arena.alloc_expr(Expr::Error, tok.span)
            }
        }
    }

    fn parse_paren_or_tuple_expr(&mut self) -> ExprId {
        let start = self.bump().span; // `(`
        if self.eat(TokenKind::RParen).is_some() {
            let span = start.merge(self.prev_span());
            return self.arena.alloc_expr(Expr::Tuple(Vec::new()), span);
        }
        let first = self.parse_expr();
        if self.eat(TokenKind::Comma).is_some() {
            let mut items = vec![first];
            while !self.at(TokenKind::RParen) && !self.at_eof() {
                items.push(self.parse_expr());
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RParen);
            let span = start.merge(self.prev_span());
            self.arena.alloc_expr(Expr::Tuple(items), span)
        } else {
            self.expect(TokenKind::RParen);
            first
        }
    }

    fn parse_array_expr(&mut self) -> ExprId {
        let start = self.bump().span; // `[`
        let mut items = Vec::new();
        while !self.at(TokenKind::RBracket) && !self.at_eof() {
            items.push(self.parse_expr12(false));
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RBracket);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Array(items), span)
    }

    /// Parses either a record display `{ x: 1, y: }` or a block `{ stmts... tail? }`.
    pub(crate) fn parse_block_or_record(&mut self) -> ExprId {
        if self.looks_like_record_display() {
            return self.parse_record_display();
        }
        self.parse_block_expr()
    }

    fn looks_like_record_display(&self) -> bool {
        if !self.at(TokenKind::LBrace) {
            return false;
        }
        if !matches!(self.peek_at(1), TokenKind::Ident(_)) || self.peek_at(2) != TokenKind::Colon {
            return false;
        }
        let mut j = self.pos + 3;
        while let Some(tok) = self.tokens.get(j) {
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    if let Some(close) = self.find_matching_paren(j) {
                        j = close + 1;
                    } else {
                        return false;
                    }
                }
                TokenKind::RBrace | TokenKind::Comma => return true,
                TokenKind::Eq | TokenKind::Semi | TokenKind::Eof => return false,
                _ => j += 1,
            }
        }
        false
    }

    fn parse_record_display(&mut self) -> ExprId {
        let start = self.bump().span; // `{`
        let mut fields = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let f_start = self.current().span;
            let Some((name, _)) = self.expect_ident("record field name") else {
                self.sync_to_stmt();
                break;
            };
            self.expect(TokenKind::Colon);
            let value = if matches!(self.peek(), TokenKind::Comma | TokenKind::RBrace) {
                None
            } else {
                Some(self.parse_expr())
            };
            let span = f_start.merge(self.prev_span());
            fields.push(RecordField { name, value, span });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Record(fields), span)
    }

    pub(crate) fn parse_block_expr(&mut self) -> ExprId {
        let start = self.current().span;
        if self.expect(TokenKind::LBrace).is_none() {
            return self.arena.alloc_expr(Expr::Error, start);
        }
        let mut stmts = Vec::new();
        let mut tail = None;
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let before = self.pos;
            match self.parse_block_item() {
                BlockItem::Stmt(stmt) => stmts.push(stmt),
                BlockItem::Tail(expr) => {
                    tail = Some(expr);
                    break;
                }
            }
            if self.pos == before && !self.at(TokenKind::RBrace) && !self.at_eof() {
                self.bump();
            }
        }
        self.expect(TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Block { stmts, tail }, span)
    }

    fn parse_if_expr(&mut self) -> ExprId {
        let start = self.bump().span; // `if`
        let cond = self.parse_head_expr();
        let then_branch = self.parse_block_expr();
        let else_branch = if self.at_kw(Keyword::Else)
            && matches!(
                self.peek_at(1),
                TokenKind::Kw(Keyword::If) | TokenKind::LBrace
            ) {
            self.bump(); // `else`
            if self.at_kw(Keyword::If) {
                Some(self.parse_if_expr())
            } else {
                Some(self.parse_block_expr())
            }
        } else {
            None
        };
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(
            Expr::If {
                cond,
                then_branch,
                else_branch,
            },
            span,
        )
    }

    fn parse_match_expr(&mut self) -> ExprId {
        let start = self.bump().span; // `match`
        let scrutinee = self.parse_head_expr();
        self.expect(TokenKind::LBrace);
        let mut arms = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let arm_start = self.current().span;
            let pat = self.parse_pat();
            let guard = if self.eat_ident_word("where") {
                Some(self.parse_expr12(false))
            } else {
                None
            };
            self.expect(TokenKind::Arrow);
            let body = self.parse_lambda_body();
            let span = arm_start.merge(self.prev_span());
            arms.push(MatchArm {
                pat,
                guard,
                body,
                span,
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Match { scrutinee, arms }, span)
    }

    pub(crate) fn eat_ident_word(&mut self, word: &str) -> bool {
        if let TokenKind::Ident(sym) = self.peek()
            && self.interner.resolve(sym) == Some(word)
        {
            self.bump();
            return true;
        }
        false
    }
}
