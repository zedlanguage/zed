//! Brace classification (`design/02-02 §3.1`) and display-literal parsing
//! (`{}`, `{ 1, 2 }`, `{ k -> v }`, `{ x: 1 }`) using `O(1)` precomputed
//! delimiter jumps.

use crate::ast::{DisplayExpr, Expr, ExprId, RecordField};
use crate::parser::Parser;
use crate::parser::expr::BlockItem;
use crate::token::{Keyword, SyntaxError, TokenKind};

impl Parser<'_> {
    /// Parses a `{ ... }` expression in ordinary expression or `HEAD` position.
    ///
    /// Follows `design/02-02 §3.1`:
    /// - `&('{' Item)` parses a [`Expr::Block`] (rejected with [`SyntaxError::BlockInHead`]
    ///   when `in_head` is true).
    /// - Otherwise parses a record display [`Expr::Record`] or collection/morphism
    ///   display [`Expr::Display`], both legal in `HEAD` (e.g. `if k in { 1, 2 } { ... }`).
    pub(crate) fn parse_expr_brace(&mut self, in_head: bool) -> ExprId {
        let start = self.current().span;
        if self.looks_like_block_in_expr() {
            let id = self.parse_block_expr();
            if in_head {
                let span = self.arena.expr_span(id).unwrap_or(start);
                self.push_error(SyntaxError::BlockInHead { span });
            }
            return id;
        }
        if self.looks_like_record_display() {
            return self.parse_record_display();
        }
        self.parse_display_expr()
    }

    /// Parses a `{ ... }` block in body position (`fn`, `if`, `else`, `for`,
    /// `match` arm, `else` arm, or lambda body).
    ///
    /// Braces in body position always parse as [`Expr::Block`]; displays such as
    /// `{ a: 1 }`, `{ 1, 2 }`, or `{ "a" -> 1 }` recover via the diagnostic arm
    /// and emit [`SyntaxError::DisplayInBody`] with a verified repair.
    pub(crate) fn parse_body_block(&mut self, wrap_in_block: bool) -> ExprId {
        let start = self.current().span;
        if self.at(TokenKind::LBrace) && !self.looks_like_block_in_expr() {
            if self.looks_like_record_display() {
                let id = self.parse_record_display();
                let span = self.arena.expr_span(id).unwrap_or(start);
                self.push_error(SyntaxError::DisplayInBody {
                    span,
                    wrap_in_block,
                });
                return id;
            }
            if self.looks_like_non_record_display_in_body() {
                let id = self.parse_display_expr();
                let span = self.arena.expr_span(id).unwrap_or(start);
                self.push_error(SyntaxError::DisplayInBody {
                    span,
                    wrap_in_block,
                });
                return id;
            }
        }
        self.parse_block_expr()
    }

    /// Returns `true` when `{ ... }` at `self.pos` starts with a statement or
    /// declaration item (`&('{' Item)`).
    ///
    /// Uses `O(1)` delimiter jumps so every token in the file is inspected at
    /// most once by its immediately enclosing `{ ... }` (`O(N)` total).
    pub(crate) fn looks_like_block_in_expr(&self) -> bool {
        if matches!(
            self.peek_at(1),
            TokenKind::Kw(
                Keyword::Return
                    | Keyword::Local
                    | Keyword::Struct
                    | Keyword::Type
                    | Keyword::Import
            ) | TokenKind::Annot(_)
        ) || self.looks_like_block_bodied_decl_at(self.pos + 1)
        {
            return true;
        }
        let mut j = self.pos + 1;
        while let Some(tok) = self.tokens.get(j) {
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    if let Some(close) = self.find_matching_paren(j) {
                        j = close + 1;
                    } else {
                        return false;
                    }
                }
                TokenKind::Semi | TokenKind::Eq | TokenKind::LeftArrow => return true,
                TokenKind::RBrace | TokenKind::Eof => return false,
                _ => j += 1,
            }
        }
        false
    }

    fn kind_at(&self, idx: usize) -> Option<TokenKind> {
        self.tokens.get(idx).map(|t| t.kind)
    }

    /// Returns `true` when `start` begins a block-bodied nested function or
    /// method declaration without a `local` keyword (e.g. `f(x: int) -> int { ... }`,
    /// `f(x: int) { ... }`, or `Point.norm() -> int { ... }`), while keeping map
    /// displays such as `{ f(1) -> { a: 1 } }` and `{ f(1) -> Foo { a: 1 } }`
    /// classified as displays.
    fn looks_like_block_bodied_decl_at(&self, start: usize) -> bool {
        if !matches!(self.kind_at(start), Some(TokenKind::Ident(_))) {
            return false;
        }
        let mut cur = start + 1;
        let is_method = self.kind_at(cur) == Some(TokenKind::Dot)
            && matches!(self.kind_at(cur + 1), Some(TokenKind::Ident(_)));
        if is_method {
            cur += 2;
        }
        if self.kind_at(cur) == Some(TokenKind::LParen) {
            let Some(close) = self.find_matching_paren(cur) else {
                return false;
            };
            if !self.looks_like_param_list_at(cur, close) {
                return false;
            }
            cur = close + 1;
        } else if !is_method {
            return false;
        }
        match self.kind_at(cur) {
            Some(TokenKind::LBrace) => true,
            Some(TokenKind::Arrow) => self.looks_like_ret_type_then_block(cur + 1),
            _ => false,
        }
    }

    fn looks_like_ret_type_then_block(&self, start: usize) -> bool {
        let mut k = start;
        let mut expect_atom = true;
        while let Some(tok) = self.tokens.get(k) {
            if expect_atom {
                match tok.kind {
                    TokenKind::Bang => k += 1,
                    TokenKind::Minus => {
                        if !matches!(
                            self.tokens.get(k + 1).map(|t| t.kind),
                            Some(TokenKind::IntLit | TokenKind::RatLit | TokenKind::FloatLit)
                        ) {
                            return false;
                        }
                        k += 2;
                        expect_atom = false;
                    }
                    TokenKind::Ident(_)
                    | TokenKind::Underscore
                    | TokenKind::WildAtom
                    | TokenKind::Atom(_)
                    | TokenKind::Kw(Keyword::True | Keyword::False)
                    | TokenKind::IntLit
                    | TokenKind::RatLit
                    | TokenKind::FloatLit
                    | TokenKind::StringLit => {
                        k += 1;
                        expect_atom = false;
                    }
                    TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                        let Some(close) = self.find_matching_paren(k) else {
                            return false;
                        };
                        k = close + 1;
                        expect_atom = false;
                    }
                    _ => return false,
                }
            } else {
                match tok.kind {
                    TokenKind::LBrace => {
                        return self
                            .find_matching_paren(k)
                            .and_then(|close| self.tokens.get(close + 1))
                            .is_none_or(|t| {
                                !matches!(
                                    t.kind,
                                    TokenKind::Comma
                                        | TokenKind::Dot
                                        | TokenKind::QuestionDot
                                        | TokenKind::ColonColon
                                )
                            });
                    }
                    TokenKind::Dot
                    | TokenKind::Pipe
                    | TokenKind::Amp
                    | TokenKind::Backslash
                    | TokenKind::Arrow
                    | TokenKind::PartialArrow => {
                        k += 1;
                        expect_atom = true;
                    }
                    TokenKind::LParen | TokenKind::LBracket => {
                        let Some(close) = self.find_matching_paren(k) else {
                            return false;
                        };
                        k = close + 1;
                    }
                    _ => return false,
                }
            }
        }
        false
    }

    /// Returns `true` when `tokens[open..=close]` matches a `Param` list
    /// (`()` or comma-separated `[positional] ident [: Type] [= Expr]` items).
    fn looks_like_param_list_at(&self, open: usize, close: usize) -> bool {
        let mut i = open + 1;
        while i < close {
            if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Kw(Keyword::Positional)) {
                i += 1;
            }
            if !matches!(
                self.tokens.get(i).map(|t| t.kind),
                Some(TokenKind::Ident(_))
            ) {
                return false;
            }
            i += 1;
            if i == close {
                return true;
            }
            match self.tokens.get(i).map(|t| t.kind) {
                Some(TokenKind::Comma) => i += 1,
                Some(TokenKind::Colon | TokenKind::Eq) => {
                    i += 1;
                    while i < close {
                        match self.tokens.get(i).map(|t| t.kind) {
                            Some(TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace) => {
                                let Some(inner_close) = self.find_matching_paren(i) else {
                                    return false;
                                };
                                i = inner_close + 1;
                            }
                            Some(TokenKind::Comma) => {
                                i += 1;
                                break;
                            }
                            _ => i += 1,
                        }
                    }
                }
                _ => return false,
            }
        }
        i == close
    }

    /// Returns `true` when `{ ... }` in body position is clearly a non-record
    /// display literal (`{ 1, 2 }` or `{ "a" -> 1 }`) rather than a valid
    /// single-expression block (`{}`, `{ 1 }`, `{ x -> x + 1 }`,
    /// `{ a else #err -> 0 }`, or `{ xs ++ for x in xs, y in ys { x + y } }`).
    fn looks_like_non_record_display_in_body(&self) -> bool {
        if self.peek_at(1) == TokenKind::RBrace {
            return false;
        }
        let mut saw_else = false;
        let mut saw_lambda_arrow = false;
        let mut in_for_head = false;
        let mut head_ctrl_braces: usize = 0;
        let mut j = self.pos + 1;
        while let Some(tok) = self.tokens.get(j) {
            match tok.kind {
                TokenKind::Kw(Keyword::For) => {
                    if in_for_head {
                        head_ctrl_braces += 1;
                    } else {
                        in_for_head = true;
                        head_ctrl_braces = 0;
                    }
                    j += 1;
                }
                TokenKind::Kw(Keyword::If | Keyword::Match) => {
                    if in_for_head {
                        head_ctrl_braces += 1;
                    }
                    j += 1;
                }
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    if tok.kind == TokenKind::LBrace
                        && in_for_head
                        && self.prev_ends_head_operand(j)
                    {
                        if head_ctrl_braces > 0 {
                            head_ctrl_braces -= 1;
                        } else {
                            in_for_head = false;
                        }
                    }
                    let Some(close) = self.find_matching_paren(j) else {
                        return false;
                    };
                    j = close + 1;
                }
                TokenKind::Kw(Keyword::Else) => {
                    if !matches!(
                        self.tokens.get(j + 1).map(|t| t.kind),
                        Some(TokenKind::LBrace | TokenKind::Kw(Keyword::If))
                    ) {
                        saw_else = true;
                    }
                    j += 1;
                }
                TokenKind::Comma => {
                    if !in_for_head {
                        return true;
                    }
                    j += 1;
                }
                TokenKind::Arrow => {
                    if !in_for_head && !saw_else && !saw_lambda_arrow {
                        let is_ident_lambda =
                            j == self.pos + 2 && matches!(self.peek_at(1), TokenKind::Ident(_));
                        let is_paren_lambda = self.peek_at(1) == TokenKind::LParen
                            && self.find_matching_paren(self.pos + 1) == Some(j - 1)
                            && self.looks_like_param_list_at(self.pos + 1, j - 1);
                        if !(is_ident_lambda || is_paren_lambda) {
                            return true;
                        }
                        saw_lambda_arrow = true;
                    }
                    j += 1;
                }
                TokenKind::RBrace | TokenKind::Eof => return false,
                _ => j += 1,
            }
        }
        false
    }

    fn prev_ends_head_operand(&self, brace_idx: usize) -> bool {
        matches!(
            brace_idx
                .checked_sub(1)
                .and_then(|i| self.tokens.get(i))
                .map(|t| t.kind),
            Some(
                TokenKind::Ident(_)
                    | TokenKind::IntLit
                    | TokenKind::FloatLit
                    | TokenKind::RatLit
                    | TokenKind::StringLit
                    | TokenKind::Atom(_)
                    | TokenKind::Kw(Keyword::True | Keyword::False | Keyword::This)
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
                    | TokenKind::DotDot
            )
        )
    }

    pub(crate) fn looks_like_record_display(&self) -> bool {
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

    pub(crate) fn parse_record_display(&mut self) -> ExprId {
        let start = self.bump().span; // `{`
        let mut fields = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let f_start = self.current().span;
            let Some((name, _)) = self.expect_ident("record field name") else {
                if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                }
                continue;
            };
            if self.expect(TokenKind::Colon).is_none() {
                if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                }
                continue;
            }
            let value = if matches!(self.peek(), TokenKind::Comma | TokenKind::RBrace) {
                None
            } else {
                Some(self.parse_expr())
            };
            let span = f_start.merge(self.prev_span());
            fields.push(RecordField { name, value, span });
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", start, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Record(fields), span)
    }

    pub(crate) fn parse_display_expr(&mut self) -> ExprId {
        let start = self.current().span;
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, start);
        }
        self.bump(); // `{`
        if self.eat(TokenKind::RBrace).is_some() {
            self.leave_depth();
            let span = start.merge(self.prev_span());
            return self
                .arena
                .alloc_expr(Expr::Display(DisplayExpr::Empty), span);
        }
        let mut set_items = Vec::new();
        let mut map_entries = Vec::new();
        let mut mixed = false;
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let key = self.parse_expr12(false);
            if self.eat(TokenKind::Arrow).is_some() {
                let val = self.parse_expr12(false);
                if !set_items.is_empty() {
                    mixed = true;
                }
                map_entries.push((key, val));
            } else {
                if !map_entries.is_empty() {
                    mixed = true;
                }
                set_items.push(key);
            }
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", start, TokenKind::RBrace);
        self.leave_depth();
        let span = start.merge(self.prev_span());
        if mixed {
            self.push_error(SyntaxError::MixedDisplayEntries { span });
        }
        let display = if !map_entries.is_empty() {
            DisplayExpr::Map(map_entries)
        } else {
            DisplayExpr::Set(set_items)
        };
        self.arena.alloc_expr(Expr::Display(display), span)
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
        self.expect_close("{", start, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Block { stmts, tail }, span)
    }
}
