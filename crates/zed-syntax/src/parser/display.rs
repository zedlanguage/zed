//! Brace classification (`design/02-02 §3.1`) and display-literal parsing
//! (`{}`, `{ 1, 2 }`, `{ k -> v }`, `{ x: 1 }`) using `O(1)` precomputed
//! delimiter jumps.

use crate::ast::{DisplayExpr, Expr, ExprId, RecordField};
use crate::parser::Parser;
use crate::parser::expr::BlockItem;
use crate::token::{Keyword, SyntaxError, TokenKind};

#[derive(Clone, Copy, PartialEq, Eq)]
enum BodyBraceKind {
    Block,
    Display,
    BareLambda,
}

impl Parser<'_> {
    /// Parses a `{ ... }` expression in ordinary expression or `HEAD` position (`design/02-02 §3.1`).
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

    /// Parses a `{ ... }` block in body position, rejecting displays and bare
    /// ungrouped lambdas with verified `DisplayInBody` repairs (`design/02-02 §3.1`).
    pub(crate) fn parse_body_block(&mut self, wrap_in_block: bool) -> ExprId {
        let start = self.current().span;
        if self.at(TokenKind::LBrace) && !self.looks_like_block_in_expr() {
            let kind = if self.looks_like_record_display() {
                let id = self.parse_record_display();
                self.emit_body_brace_error(id, start, wrap_in_block, None);
                return id;
            } else {
                self.classify_non_record_body_brace()
            };
            match kind {
                BodyBraceKind::Display => {
                    let id = self.parse_display_expr();
                    self.emit_body_brace_error(id, start, wrap_in_block, None);
                    return id;
                }
                BodyBraceKind::BareLambda => {
                    let id = self.parse_block_expr();
                    let lambda_span = match self.arena.expr(id) {
                        Some(Expr::Block { tail: Some(t), .. }) => self.arena.expr_span(*t),
                        _ => None,
                    };
                    self.emit_body_brace_error(id, start, wrap_in_block, lambda_span);
                    return id;
                }
                BodyBraceKind::Block => {}
            }
        }
        self.parse_block_expr()
    }

    fn emit_body_brace_error(
        &mut self,
        id: ExprId,
        fallback: zed_span::Span,
        wrap_in_block: bool,
        lambda_span: Option<zed_span::Span>,
    ) {
        let span = self.arena.expr_span(id).unwrap_or(fallback);
        self.push_error(SyntaxError::DisplayInBody {
            span,
            wrap_in_block,
            lambda_span,
        });
    }

    /// Returns `true` when `{ ... }` at `self.pos` starts with a statement,
    /// declaration item, or single value binding (`&('{' (Item | SingleBind))`).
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
                    | Keyword::Initial
                    | Keyword::While
                    | Keyword::Until
                    | Keyword::Break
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

    /// Classifies a non-record `{ ... }` in body position as a valid block,
    /// a set/map display literal, or a bare ungrouped lambda (`design/02-02 §3.1`).
    fn classify_non_record_body_brace(&self) -> BodyBraceKind {
        if self.peek_at(1) == TokenKind::RBrace {
            return BodyBraceKind::Block;
        }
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
                TokenKind::Kw(Keyword::If | Keyword::Match | Keyword::Loop) => {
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
                        return BodyBraceKind::Block;
                    };
                    j = close + 1;
                }
                TokenKind::Kw(Keyword::Else) => {
                    j = self.skip_else_pattern_arrow(j).unwrap_or(j + 1);
                }
                TokenKind::Comma => {
                    if !in_for_head {
                        return BodyBraceKind::Display;
                    }
                    j += 1;
                }
                TokenKind::Arrow => {
                    if !in_for_head && !saw_lambda_arrow {
                        if !self.is_body_lambda_head(j) {
                            return BodyBraceKind::Display;
                        }
                        saw_lambda_arrow = true;
                    }
                    j += 1;
                }
                TokenKind::RBrace | TokenKind::Eof => {
                    return if saw_lambda_arrow {
                        BodyBraceKind::BareLambda
                    } else {
                        BodyBraceKind::Block
                    };
                }
                _ => j += 1,
            }
        }
        BodyBraceKind::Block
    }

    fn skip_else_pattern_arrow(&self, else_idx: usize) -> Option<usize> {
        let next = else_idx + 1;
        match self.kind_at(next)? {
            TokenKind::Atom(_) => {
                if self.kind_at(next + 1) == Some(TokenKind::Arrow) {
                    return Some(next + 2);
                }
                if self.kind_at(next + 1) == Some(TokenKind::LParen)
                    && let Some(close) = self.find_matching_paren(next + 1)
                    && self.kind_at(close + 1) == Some(TokenKind::Arrow)
                {
                    return Some(close + 2);
                }
                None
            }
            TokenKind::LParen => {
                let close = self.find_matching_paren(next)?;
                (self.kind_at(close + 1) == Some(TokenKind::Arrow)).then_some(close + 2)
            }
            _ => None,
        }
    }

    fn is_body_lambda_head(&self, arrow_idx: usize) -> bool {
        (arrow_idx == self.pos + 2 && matches!(self.peek_at(1), TokenKind::Ident(_)))
            || (self.peek_at(1) == TokenKind::LParen
                && self.find_matching_paren(self.pos + 1) == Some(arrow_idx - 1)
                && self.looks_like_param_list_at(self.pos + 1, arrow_idx - 1))
    }

    fn prev_ends_head_operand(&self, brace_idx: usize) -> bool {
        let prev = brace_idx.checked_sub(1).and_then(|i| self.kind_at(i));
        matches!(
            prev,
            Some(
                TokenKind::Ident(_)
                    | TokenKind::IntLit
                    | TokenKind::FloatLit
                    | TokenKind::RatLit
                    | TokenKind::StringLit
                    | TokenKind::Atom(_)
                    | TokenKind::WildAtom
                    | TokenKind::Underscore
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
        self.in_block_depth += 1;
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let before = self.pos;
            match self.parse_block_item(stmts.is_empty()) {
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
        self.in_block_depth = self.in_block_depth.saturating_sub(1);
        self.expect_close("{", start, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Block { stmts, tail }, span)
    }
}
