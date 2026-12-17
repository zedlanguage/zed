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

#[derive(Default)]
struct BodyBraceScan {
    saw_lambda_arrow: bool,
    in_remap: bool,
    in_else: bool,
    in_for_head: bool,
    head_ctrl_braces: usize,
}

enum BodyBraceStep {
    Continue(usize),
    Done(BodyBraceKind),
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
        let mut st = BodyBraceScan::default();
        let mut j = self.pos + 1;
        while let Some(tok) = self.tokens.get(j) {
            match self.step_body_brace_token(j, tok.kind, &mut st) {
                BodyBraceStep::Continue(next_j) => j = next_j,
                BodyBraceStep::Done(kind) => return kind,
            }
        }
        BodyBraceKind::Block
    }

    fn step_body_brace_token(
        &self,
        j: usize,
        kind: TokenKind,
        st: &mut BodyBraceScan,
    ) -> BodyBraceStep {
        match kind {
            TokenKind::Kw(Keyword::For) => {
                st.head_ctrl_braces = if st.in_for_head {
                    st.head_ctrl_braces + 1
                } else {
                    0
                };
                st.in_for_head = true;
            }
            TokenKind::Kw(Keyword::If | Keyword::Match | Keyword::Loop) if st.in_for_head => {
                st.head_ctrl_braces += 1;
            }
            TokenKind::Kw(Keyword::As) if !st.in_for_head => st.in_remap = true,
            TokenKind::Ident(sym)
                if st.in_for_head && self.interner.resolve(sym) == Some("then") =>
            {
                st.head_ctrl_braces = st.head_ctrl_braces.saturating_sub(1);
            }
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                return match self.skip_body_brace_delim(
                    j,
                    kind,
                    &mut st.in_for_head,
                    &mut st.head_ctrl_braces,
                ) {
                    Some(next_j) => BodyBraceStep::Continue(next_j),
                    None => BodyBraceStep::Done(BodyBraceKind::Block),
                };
            }
            TokenKind::Kw(Keyword::Else) => {
                return BodyBraceStep::Continue(self.step_body_brace_else(
                    j,
                    st.in_for_head,
                    &mut st.in_else,
                ));
            }
            TokenKind::Comma if !st.in_for_head => {
                if st.in_else
                    && let Some(next_j) = self.else_pattern_arrow_end_at(j + 1)
                {
                    return BodyBraceStep::Continue(next_j);
                }
                return BodyBraceStep::Done(BodyBraceKind::Display);
            }
            TokenKind::Arrow if !st.in_for_head && !st.in_remap && !st.saw_lambda_arrow => {
                if !self.is_body_lambda_head(j) {
                    return BodyBraceStep::Done(BodyBraceKind::Display);
                }
                st.saw_lambda_arrow = true;
            }
            TokenKind::BiArrow if !st.in_for_head && !st.in_remap && !st.saw_lambda_arrow => {
                return BodyBraceStep::Done(BodyBraceKind::Display);
            }
            TokenKind::RBrace | TokenKind::Eof => {
                return BodyBraceStep::Done(if st.saw_lambda_arrow {
                    BodyBraceKind::BareLambda
                } else {
                    BodyBraceKind::Block
                });
            }
            _ => {}
        }
        BodyBraceStep::Continue(j + 1)
    }

    fn skip_body_brace_delim(
        &self,
        j: usize,
        kind: TokenKind,
        in_for_head: &mut bool,
        head_ctrl_braces: &mut usize,
    ) -> Option<usize> {
        if kind == TokenKind::LBrace && *in_for_head && self.prev_ends_head_operand(j) {
            if *head_ctrl_braces > 0 {
                *head_ctrl_braces -= 1;
            } else {
                *in_for_head = false;
            }
        }
        self.find_matching_paren(j).map(|close| close + 1)
    }

    fn step_body_brace_else(&self, j: usize, in_for_head: bool, in_else: &mut bool) -> usize {
        if let Some(next_j) = self.else_pattern_arrow_end_at(j + 1) {
            if !in_for_head {
                *in_else = true;
            }
            next_j
        } else {
            j + 1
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
                    | TokenKind::Question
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
        let fields = self.with_delim_match_arm(|this| {
            let mut fields = Vec::new();
            while !this.at(TokenKind::RBrace) && !this.at_eof() {
                let err_before = this.errors.len();
                let f_start = this.current().span;
                let Some((name, _)) = this.expect_ident("record field name") else {
                    if !this.sync_to_delim_item(TokenKind::RBrace) {
                        break;
                    }
                    continue;
                };
                if this.expect(TokenKind::Colon).is_none() {
                    if !this.sync_to_delim_item(TokenKind::RBrace) {
                        break;
                    }
                    continue;
                }
                let value = if matches!(this.peek(), TokenKind::Comma | TokenKind::RBrace) {
                    None
                } else {
                    Some(this.parse_expr())
                };
                let span = f_start.merge(this.prev_span());
                fields.push(RecordField { name, value, span });
                if !this.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                    break;
                }
            }
            fields
        });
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
        let (set_items, map_entries, bimap_entries, mixed) = self.with_delim_match_arm(|this| {
            let mut set_items = Vec::new();
            let mut map_entries = Vec::new();
            let mut bimap_entries = Vec::new();
            let mut mixed = false;
            while !this.at(TokenKind::RBrace) && !this.at_eof() {
                let err_before = this.errors.len();
                let key = this.parse_expr12(false);
                if this.eat(TokenKind::Arrow).is_some() {
                    let val = this.parse_expr12(false);
                    if !set_items.is_empty() || !bimap_entries.is_empty() {
                        mixed = true;
                    }
                    map_entries.push((key, val));
                } else if this.eat(TokenKind::BiArrow).is_some() {
                    let val = this.parse_expr12(false);
                    if !set_items.is_empty() || !map_entries.is_empty() {
                        mixed = true;
                    }
                    bimap_entries.push((key, val));
                } else {
                    if !map_entries.is_empty() || !bimap_entries.is_empty() {
                        mixed = true;
                    }
                    set_items.push(key);
                }
                if !this.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                    break;
                }
            }
            (set_items, map_entries, bimap_entries, mixed)
        });
        self.expect_close("{", start, TokenKind::RBrace);
        self.leave_depth();
        let span = start.merge(self.prev_span());
        if mixed {
            self.push_error(SyntaxError::MixedDisplayEntries { span });
        }
        let display = if !bimap_entries.is_empty() {
            DisplayExpr::BiMap(bimap_entries)
        } else if !map_entries.is_empty() {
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
        self.in_block_depth += 1;
        let (stmts, tail) = self.with_delim_match_arm(|this| {
            let mut stmts = Vec::new();
            let mut tail = None;
            while !this.at(TokenKind::RBrace) && !this.at_eof() {
                let before = this.pos;
                match this.parse_block_item(stmts.is_empty()) {
                    BlockItem::Stmt(stmt) => stmts.push(stmt),
                    BlockItem::Tail(expr) => {
                        tail = Some(expr);
                        break;
                    }
                }
                if this.pos == before && !this.at(TokenKind::RBrace) && !this.at_eof() {
                    this.bump();
                }
            }
            (stmts, tail)
        });
        self.in_block_depth = self.in_block_depth.saturating_sub(1);
        self.expect_close("{", start, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Block { stmts, tail }, span)
    }
}
