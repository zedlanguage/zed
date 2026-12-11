//! Default-local / dot-exposed block binding lookahead, plain/typed/indexed
//! dot-bindings, `AckPush`, retired-`local`, and leading-dot recovery helpers.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_span::Span;

use crate::ast::{
    BindTarget, Decl, DeclId, DotBindMeta, Expr, ExprId, PushTarget, Stmt, StmtId, SyntaxMode,
    TypeId,
};
use crate::error::SyntaxError;
use crate::parser::Parser;
use crate::token::TokenKind;

/// Enclosing `loop` frame tracking `initial` declarations for `.x'` validation.
pub(crate) struct LoopFrame {
    pub(crate) block_depth: u32,
    pub(crate) inits: BTreeMap<SymId, Span>,
    pub(crate) pending_primed_dots: Vec<(SymId, Span, Span)>,
}

impl Parser<'_> {
    pub(crate) fn is_dot_assign(&self) -> bool {
        self.mode == SyntaxMode::DotAssign
    }

    /// Computes a clean deletion span covering `kw_span` and a single following ASCII space if any.
    pub(crate) fn keyword_delete_span(&self, kw_span: Span) -> Span {
        let mut end = kw_span.end.as_usize();
        if self.source.as_bytes().get(end) == Some(&b' ') {
            end += 1;
        }
        Span::new(
            kw_span.file,
            kw_span.start,
            zed_span::BytePos(u32::try_from(end).unwrap_or(u32::MAX)),
        )
    }

    /// Emits `E_RETIRED_LOCAL_BINDING` for block-level `local` in `DotAssign` mode.
    pub(crate) fn emit_retired_local(&mut self, local_span: Span) {
        let delete_span = self.keyword_delete_span(local_span);
        self.push_error(SyntaxError::RetiredLocalBinding {
            local_span,
            delete_span,
            span: local_span,
        });
    }

    /// Emits `E_TOP_LEVEL_DOT_BINDING` and consumes the invalid top-level leading `.`.
    pub(crate) fn consume_top_level_leading_dot(&mut self) -> bool {
        if !self.is_dot_assign() || self.in_block_depth > 0 || !self.at(TokenKind::Dot) {
            return false;
        }
        let dot_span = self.bump().span;
        let span = if self.at_eof() {
            dot_span
        } else {
            dot_span.merge(self.current().span)
        };
        self.push_error(SyntaxError::TopLevelDotBinding { dot_span, span });
        true
    }

    /// Emits `E_LEADING_DOT_EXPR` when a leading `.` appears in expression position
    /// under `DotAssign` mode and recovers cleanly by parsing the inner expression.
    pub(crate) fn parse_leading_dot_expr_recovery(&mut self, in_head: bool) -> ExprId {
        let mut last_span = self.current().span;
        while self.at(TokenKind::Dot) {
            let dot_span = self.bump().span;
            let next_span = self.current().span;
            last_span = if self.at_eof() {
                dot_span
            } else {
                dot_span.merge(next_span)
            };
            self.push_error(SyntaxError::LeadingDotExpr {
                dot_span,
                span: last_span,
            });
        }
        if self.at_eof() || matches!(self.peek(), TokenKind::Semi | TokenKind::RBrace) {
            return self.arena.alloc_expr(Expr::Error, last_span);
        }
        self.parse_primary(in_head)
    }

    /// Checks for a missing `;` before `.x = 1;` after an expression (`f()\n.x = 1;`).
    pub(crate) fn try_recover_missing_semi_dot_bind(&mut self, expr: ExprId) -> bool {
        if !self.is_dot_assign() || !self.at(TokenKind::Eq) {
            return false;
        }
        let Some(Expr::Field { receiver, .. }) = self.arena.expr(expr) else {
            return false;
        };
        let Some(recv_span) = self.arena.expr_span(*receiver) else {
            return false;
        };
        let eq_span = self.bump().span;
        let dot_offset = self
            .source
            .get(recv_span.end.as_usize()..)
            .and_then(|s| s.find('.'))
            .map_or(recv_span.end.as_usize(), |off| {
                recv_span.end.as_usize() + off
            });
        let dot_pos = zed_span::BytePos(u32::try_from(dot_offset).unwrap_or(u32::MAX));
        let dot_start = Span::new(eq_span.file, dot_pos, dot_pos);
        self.push_error(SyntaxError::MissingSemiBeforeDotBind {
            dot_start,
            eq_span,
            span: eq_span,
        });
        let _ = self.parse_expr();
        if self.eat(TokenKind::Semi).is_none() && !self.at(TokenKind::RBrace) && !self.at_eof() {
            self.sync_to_stmt();
        }
        true
    }

    /// `O(1)` lookahead for `'.'? '(' BindTarget ',' ... ')' (':' Type)? '='` tuple destructuring.
    pub(crate) fn looks_like_tuple_destruct_at(&self, start: usize) -> bool {
        let mut lparen = start;
        let has_dot = self.tokens.get(lparen).map(|t| t.kind) == Some(TokenKind::Dot);
        if has_dot {
            if !self.is_dot_assign() {
                return false;
            }
            lparen += 1;
        }
        if self.tokens.get(lparen).map(|t| t.kind) != Some(TokenKind::LParen) {
            return false;
        }
        if !self.has_tuple_comma_at(lparen) {
            return false;
        }
        if has_dot {
            return true;
        }
        let Some(close) = self.find_matching_paren(lparen) else {
            return false;
        };
        self.destruct_tail_reaches_eq(close + 1)
    }

    fn has_tuple_comma_at(&self, lparen: usize) -> bool {
        let mut p = lparen + 1;
        if self.tokens.get(p).map(|t| t.kind) == Some(TokenKind::Dot) {
            p += 1;
        }
        if matches!(
            self.tokens.get(p).map(|t| t.kind),
            Some(TokenKind::RParen | TokenKind::Eof) | None
        ) {
            return false;
        }
        self.tokens.get(p + 1).map(|t| t.kind) == Some(TokenKind::Comma)
    }

    fn destruct_tail_reaches_eq(&self, pos: usize) -> bool {
        match self.tokens.get(pos).map(|t| t.kind) {
            Some(TokenKind::Eq) => true,
            Some(TokenKind::Colon) => self.scan_type_to_eq(pos + 1),
            _ => false,
        }
    }

    /// `O(1)` lookahead for `'.'? '{' ... '}' (':' Type)? '='` record destructuring.
    pub(crate) fn looks_like_record_destruct_at(&self, start: usize) -> bool {
        let mut lbrace = start;
        let has_dot = self.tokens.get(lbrace).map(|t| t.kind) == Some(TokenKind::Dot);
        if has_dot {
            if !self.is_dot_assign() {
                return false;
            }
            lbrace += 1;
        }
        if self.tokens.get(lbrace).map(|t| t.kind) != Some(TokenKind::LBrace) {
            return false;
        }
        if has_dot {
            return true;
        }
        let Some(close) = self.find_matching_paren(lbrace) else {
            return false;
        };
        self.destruct_tail_reaches_eq(close + 1)
    }

    /// `O(1)`-per-bracket lookahead for `[.]name = PushTarget ('[' ... ']')* '<-'`.
    pub(crate) fn looks_like_ack_push_at(&self, start: usize) -> bool {
        let mut i = start;
        if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Dot) {
            if !self.is_dot_assign() {
                return false;
            }
            i += 1;
        }
        if !matches!(
            self.tokens.get(i).map(|t| t.kind),
            Some(TokenKind::Ident(_))
        ) || self.tokens.get(i + 1).map(|t| t.kind) != Some(TokenKind::Eq)
        {
            return false;
        }
        self.looks_like_push_from(i + 2)
    }

    /// `O(1)`-per-bracket lookahead for `PushTarget ('[' ... ']')* '<-'` starting at `start`.
    pub(crate) fn looks_like_push_from(&self, start: usize) -> bool {
        if !matches!(
            self.tokens.get(start).map(|t| t.kind),
            Some(TokenKind::Ident(_))
        ) {
            return false;
        }
        let mut i = start + 1;
        while self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Dot)
            && matches!(
                self.tokens.get(i + 1).map(|t| t.kind),
                Some(TokenKind::Ident(_))
            )
        {
            i += 2;
        }
        if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::ColonColon)
            && matches!(
                self.tokens.get(i + 1).map(|t| t.kind),
                Some(TokenKind::Ident(_))
            )
        {
            i += 2;
        }
        while self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::LBracket) {
            let Some(close) = self.find_matching_paren(i) else {
                return false;
            };
            i = close + 1;
        }
        self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::LeftArrow)
    }

    /// `O(1)`-per-bracket lookahead for `.name ('[' ... ']')+ '='` in `DotAssign` mode.
    pub(crate) fn looks_like_dot_indexed_def_at(&self, start: usize) -> bool {
        self.is_dot_assign()
            && self.tokens.get(start).map(|t| t.kind) == Some(TokenKind::Dot)
            && self.looks_like_indexed_def_at(start + 1)
    }

    /// Lookahead for dot-aware plain or typed block binding in `DotAssign` mode.
    pub(crate) fn looks_like_dot_binding_at(&self, start: usize) -> bool {
        if !self.is_dot_assign() {
            return false;
        }
        let mut i = start;
        if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Dot) {
            i += 1;
        }
        if !matches!(
            self.tokens.get(i).map(|t| t.kind),
            Some(TokenKind::Ident(_) | TokenKind::Underscore)
        ) {
            return false;
        }
        i += 1;
        match self.tokens.get(i).map(|t| t.kind) {
            Some(TokenKind::Eq) => return true,
            Some(TokenKind::Colon) => return self.scan_type_to_eq(i + 1),
            Some(TokenKind::Comma) => {}
            _ => return false,
        }
        while self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Comma) {
            i += 1;
            if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Dot) {
                i += 1;
            }
            if !matches!(
                self.tokens.get(i).map(|t| t.kind),
                Some(TokenKind::Ident(_) | TokenKind::Underscore)
            ) {
                return false;
            }
            i += 1;
        }
        self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Eq)
    }

    fn scan_type_to_eq(&self, start: usize) -> bool {
        let mut j = start;
        while let Some(tok) = self.tokens.get(j) {
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    let Some(close) = self.find_matching_paren(j) else {
                        return false;
                    };
                    j = close + 1;
                }
                TokenKind::Eq => return true,
                TokenKind::Semi
                | TokenKind::RBrace
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::Eof => return false,
                _ => j += 1,
            }
        }
        false
    }

    /// Out-of-line dispatcher for dot-assign / destructuring / ack-push block statements
    /// keeping `parse_block_item`'s recursive stack frame minimal.
    #[inline(never)]
    pub(crate) fn try_parse_dot_block_stmt(
        &mut self,
        start: Span,
        allow_omit_semi: bool,
    ) -> Option<StmtId> {
        if self.looks_like_dot_indexed_def_at(self.pos) {
            return Some(self.parse_dot_indexed_def_stmt(start));
        }
        if self.looks_like_ack_push_at(self.pos) {
            return Some(self.parse_ack_push_stmt(start));
        }
        if self.looks_like_tuple_destruct_at(self.pos) {
            return Some(self.parse_tuple_destruct_stmt(start, allow_omit_semi));
        }
        if self.looks_like_record_destruct_at(self.pos) {
            return Some(self.parse_record_destruct_stmt(start, allow_omit_semi));
        }
        if self.looks_like_dot_binding_at(self.pos) {
            return Some(self.parse_dot_binding_stmt(start, allow_omit_semi));
        }
        None
    }

    /// Combined lookahead for any dot-assign or destructuring block declaration item.
    pub(crate) fn looks_like_dot_decl_item(&self) -> bool {
        self.looks_like_dot_indexed_def_at(self.pos)
            || self.looks_like_ack_push_at(self.pos)
            || self.looks_like_tuple_destruct_at(self.pos)
            || self.looks_like_record_destruct_at(self.pos)
            || self.looks_like_dot_binding_at(self.pos)
    }

    /// Parses block-level `[.]ack = target <- value;` into `Stmt::Push` + `DotBindMeta`.
    pub(crate) fn parse_ack_push_stmt(&mut self, start: Span) -> StmtId {
        let (ack_sym, exposed, target, value) = self.parse_ack_push_parts(false);
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_stmt(Stmt::Push { target, value }, span);
        self.arena
            .set_stmt_dot_meta(id, DotBindMeta::ack(ack_sym, exposed));
        id
    }

    /// Parses unit top-level `ack = target <- value;` into `Decl::Push` + `DotBindMeta`.
    pub(crate) fn parse_ack_push_decl(&mut self, start: Span) -> DeclId {
        let (ack_sym, exposed, target, value) = self.parse_ack_push_parts(true);
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_decl(Decl::Push { target, value }, span);
        self.arena
            .set_decl_dot_meta(id, DotBindMeta::ack(ack_sym, exposed));
        id
    }

    fn parse_ack_push_parts(&mut self, top_level: bool) -> (SymId, bool, PushTarget, ExprId) {
        let exposed = self.eat(TokenKind::Dot).is_some();
        let ack_sym = if let Some((s, _)) = self.expect_ident("acknowledgment binder") {
            s
        } else {
            self.interner.intern("_")
        };
        self.expect(TokenKind::Eq);
        let (target, value) = self.parse_push_parts(top_level);
        (ack_sym, exposed, target, value)
    }

    /// Parses block-level `.dp[i] = value;` with `DotBindMeta::single(true)`.
    pub(crate) fn parse_dot_indexed_def_stmt(&mut self, start: Span) -> StmtId {
        let exposed = self.eat(TokenKind::Dot).is_some();
        let id = self.parse_indexed_def_stmt(start);
        self.arena
            .set_stmt_dot_meta(id, DotBindMeta::single(exposed));
        id
    }

    /// Parses an annotated block-level `.dp[i] = value;` as `Decl::IndexedDef` + `DotBindMeta`.
    pub(crate) fn parse_dot_indexed_def_decl(&mut self, start: Span) -> DeclId {
        let exposed = self.eat(TokenKind::Dot).is_some();
        let id = self.parse_indexed_def_decl(start, !exposed);
        self.arena
            .set_decl_dot_meta(id, DotBindMeta::single(exposed));
        id
    }

    /// Parses an annotated block-level `[.]x = value;` (or top-level invalid inner-dot
    /// binding `a, .b = value;`) as `Decl::Bind` + `DotBindMeta`.
    pub(crate) fn parse_dot_binding_decl(&mut self, start: Span, decl_local: bool) -> DeclId {
        let top_level = self.in_block_depth == 0;
        let (targets, exposed_targets, ty, value) = self.parse_dot_plain_parts(top_level, false);
        let meta = DotBindMeta::plain(exposed_targets);
        let local = if top_level {
            decl_local
        } else {
            !meta.any_exposed()
        };
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_decl(
            Decl::Bind {
                local,
                targets,
                ty,
                value,
            },
            span,
        );
        if !top_level {
            self.arena.set_decl_dot_meta(id, meta);
        }
        id
    }

    /// Parses block-level plain/typed/dot-exposed binding in `DotAssign` mode.
    pub(crate) fn parse_dot_binding_stmt(&mut self, start: Span, allow_omit_semi: bool) -> StmtId {
        let (targets, exposed_targets, ty, value) =
            self.parse_dot_plain_parts(false, allow_omit_semi);
        let meta = DotBindMeta::plain(exposed_targets);
        let local = !meta.any_exposed();
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_stmt(
            Stmt::Bind {
                local,
                targets,
                ty,
                value,
            },
            span,
        );
        self.arena.set_stmt_dot_meta(id, meta);
        id
    }

    fn parse_dot_plain_parts(
        &mut self,
        top_level: bool,
        allow_omit_semi: bool,
    ) -> (Vec<BindTarget>, Vec<bool>, Option<TypeId>, ExprId) {
        let mut targets = Vec::new();
        let mut exposed_targets = Vec::new();
        loop {
            let dot_span = self.eat(TokenKind::Dot).map(|t| t.span);
            let Some((target, exposed)) = self.parse_one_bind_target(dot_span, None, top_level)
            else {
                break;
            };
            targets.push(target);
            exposed_targets.push(exposed);
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        let ty = if targets.len() == 1 && self.eat(TokenKind::Colon).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        self.expect(TokenKind::Eq);
        let value = self.parse_expr();
        self.finish_binding_semi(top_level, allow_omit_semi);
        (targets, exposed_targets, ty, value)
    }

    pub(crate) fn finish_binding_semi(&mut self, top_level: bool, allow_omit_semi: bool) {
        if self.eat(TokenKind::Semi).is_none() && !(allow_omit_semi && self.at(TokenKind::RBrace)) {
            let found = self.current();
            self.error_unexpected(TokenKind::Semi.describe(), found);
            if top_level {
                self.sync_to_decl();
            } else {
                self.sync_to_stmt();
            }
        }
    }
}
