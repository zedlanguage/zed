//! Block statement parsing, binding/push helpers, and `O(1)`-bracket lookahead.

use crate::ast::{BindTarget, Decl, Expr, ExprId, PushTarget, Stmt, TestCase, TypeId};
use crate::parser::Parser;
use crate::parser::expr::BlockItem;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses one statement or trailing expression inside a `{ ... }` block.
    ///
    /// `allow_omit_semi` is `true` only for the first item of a block, allowing
    /// a sole value binding (`{ a = 1 }`, `{ local a = 1 }`) directly before `}`
    /// without a trailing `;` (`design/02-02 §2.3`).
    pub(crate) fn parse_block_item(&mut self, allow_omit_semi: bool) -> BlockItem {
        let start = self.current().span;
        if matches!(self.peek(), TokenKind::Annot(_)) {
            return self.parse_annotated_block_item(start);
        }
        if let Some(stmt) = self.try_parse_non_expr_block_stmt(start, allow_omit_semi) {
            return BlockItem::Stmt(stmt);
        }
        let expr = self.parse_expr();
        self.finish_expr_block_item(start, expr)
    }

    #[inline(never)]
    fn try_parse_non_expr_block_stmt(
        &mut self,
        start: zed_span::Span,
        allow_omit_semi: bool,
    ) -> Option<crate::ast::StmtId> {
        if let Some(stmt) = self.try_parse_leading_stmt(start, allow_omit_semi) {
            return Some(stmt);
        }
        if matches!(
            self.peek(),
            TokenKind::Kw(
                Keyword::Import
                    | Keyword::Struct
                    | Keyword::Type
                    | Keyword::Interface
                    | Keyword::Law
                    | Keyword::Proof
            )
        ) || self.looks_like_function_decl()
            || self.looks_like_method_decl()
            || self.looks_like_signature()
        {
            let decl = self.parse_decl();
            let span = self.arena.decl_span(decl).unwrap_or(start);
            return Some(self.arena.alloc_stmt(Stmt::Decl(decl), span));
        }
        if let Some(stmt) = self.try_parse_dot_block_stmt(start, allow_omit_semi) {
            return Some(stmt);
        }
        if self.looks_like_indexed_def_at(self.pos) {
            return Some(self.parse_indexed_def_stmt(start));
        }
        if self.looks_like_push() {
            let (target, value) = self.parse_push_parts(false);
            let span = start.merge(self.prev_span());
            return Some(self.arena.alloc_stmt(Stmt::Push { target, value }, span));
        }
        if self.looks_like_binding() {
            let (targets, ty, value) = self.parse_binding_parts(false, allow_omit_semi);
            let span = start.merge(self.prev_span());
            return Some(self.arena.alloc_stmt(
                Stmt::Bind {
                    local: false,
                    targets,
                    ty,
                    value,
                },
                span,
            ));
        }
        None
    }

    #[inline(never)]
    fn finish_expr_block_item(&mut self, start: zed_span::Span, expr: ExprId) -> BlockItem {
        if matches!(self.arena.expr(expr), Some(Expr::Error)) {
            self.sync_to_stmt();
            let span = start.merge(self.prev_span());
            return BlockItem::Stmt(self.arena.alloc_stmt(Stmt::Error, span));
        }
        if self.eat(TokenKind::Semi).is_some() {
            let span = start.merge(self.prev_span());
            BlockItem::Stmt(self.arena.alloc_stmt(Stmt::Expr(expr), span))
        } else if self.at(TokenKind::RBrace) || self.at_eof() {
            BlockItem::Tail(expr)
        } else if self.try_recover_missing_semi_dot_bind(expr) {
            let span = start.merge(self.prev_span());
            BlockItem::Stmt(self.arena.alloc_stmt(Stmt::Expr(expr), span))
        } else {
            let found = self.current();
            self.error_unexpected("`;` or `}`", found);
            self.sync_to_stmt();
            let span = start.merge(self.prev_span());
            BlockItem::Stmt(self.arena.alloc_stmt(Stmt::Expr(expr), span))
        }
    }

    fn parse_annotated_block_item(&mut self, start: zed_span::Span) -> BlockItem {
        let (first, first_dirs) = self.parse_expr_annot(false, true);
        if self.eat(TokenKind::Semi).is_some() {
            let span = start.merge(self.prev_span());
            let id = self.arena.alloc_decl(Decl::UnitAnnot(first), span);
            self.attach_annot_sort_dirs(id, 0, &first_dirs);
            return BlockItem::Stmt(self.arena.alloc_stmt(Stmt::Decl(id), span));
        }
        let mut annots = vec![first];
        let mut annot_dirs = vec![first_dirs];
        while matches!(self.peek(), TokenKind::Annot(_)) {
            let (a, dirs) = self.parse_expr_annot(false, true);
            annots.push(a);
            annot_dirs.push(dirs);
        }
        let is_non_expr_decl = matches!(
            self.peek(),
            TokenKind::Kw(
                Keyword::Local
                    | Keyword::Import
                    | Keyword::Struct
                    | Keyword::Type
                    | Keyword::Interface
                    | Keyword::Law
                    | Keyword::Proof
            )
        ) || self.looks_like_method_decl()
            || self.looks_like_function_decl()
            || self.looks_like_indexed_def_at(self.pos)
            || self.looks_like_push()
            || self.looks_like_dot_decl_item()
            || self.looks_like_binding()
            || self.looks_like_signature();
        if is_non_expr_decl {
            let inner = self.parse_decl_unannotated();
            return self.finish_annotated_decl_stmt(start, annots, &annot_dirs, inner);
        }
        let expr = self.parse_expr();
        if self.eat(TokenKind::Semi).is_some() {
            let expr_span = self.arena.expr_span(expr).unwrap_or(start);
            let inner = self.arena.alloc_decl(Decl::Expr(expr), expr_span);
            return self.finish_annotated_decl_stmt(start, annots, &annot_dirs, inner);
        }
        let span = start.merge(self.prev_span());
        let wrapped = self
            .arena
            .alloc_expr(Expr::Annotated { annots, expr }, span);
        for (idx, dirs) in annot_dirs.iter().enumerate() {
            self.attach_annot_expr_sort_dirs(wrapped, u32::try_from(idx).unwrap_or(u32::MAX), dirs);
        }
        if self.at(TokenKind::RBrace) || self.at_eof() {
            BlockItem::Tail(wrapped)
        } else {
            let found = self.current();
            self.error_unexpected("`;` or `}`", found);
            self.sync_to_stmt();
            BlockItem::Stmt(self.arena.alloc_stmt(Stmt::Expr(wrapped), span))
        }
    }

    fn finish_annotated_decl_stmt(
        &mut self,
        start: zed_span::Span,
        annots: Vec<crate::ast::Annot>,
        annot_dirs: &[Vec<(u32, crate::ast::SortDir)>],
        decl: crate::ast::DeclId,
    ) -> BlockItem {
        let span = start.merge(self.prev_span());
        let id = self
            .arena
            .alloc_decl(Decl::Annotated { annots, decl }, span);
        for (idx, dirs) in annot_dirs.iter().enumerate() {
            self.attach_annot_sort_dirs(id, u32::try_from(idx).unwrap_or(u32::MAX), dirs);
        }
        BlockItem::Stmt(self.arena.alloc_stmt(Stmt::Decl(id), span))
    }

    fn try_parse_leading_stmt(
        &mut self,
        start: zed_span::Span,
        allow_omit_semi: bool,
    ) -> Option<crate::ast::StmtId> {
        match self.peek() {
            TokenKind::Kw(Keyword::Return) => {
                self.bump();
                let mut vals = Vec::new();
                if !self.at(TokenKind::Semi) {
                    vals.push(self.parse_expr());
                    while self.eat(TokenKind::Comma).is_some() {
                        vals.push(self.parse_expr());
                    }
                }
                if self.expect(TokenKind::Semi).is_none() {
                    self.sync_to_stmt();
                }
                let span = start.merge(self.prev_span());
                Some(self.arena.alloc_stmt(Stmt::Return(vals), span))
            }
            TokenKind::Kw(Keyword::Initial) => Some(self.parse_initial_stmt(start)),
            TokenKind::Kw(Keyword::Emit) => Some(self.parse_emit_stmt(start)),
            TokenKind::Kw(Keyword::While) => Some(self.parse_while_stmt()),
            TokenKind::Kw(Keyword::Until) => Some(self.parse_until_stmt()),
            TokenKind::Kw(Keyword::Break) => Some(self.parse_break_stmt()),
            TokenKind::Kw(Keyword::Local) => Some(self.parse_local_stmt(start, allow_omit_semi)),
            _ => None,
        }
    }

    fn parse_local_stmt(
        &mut self,
        start: zed_span::Span,
        allow_omit_semi: bool,
    ) -> crate::ast::StmtId {
        if self.is_dot_assign() {
            while self.at_kw(Keyword::Local) {
                let local_span = self.bump().span;
                self.emit_retired_local(local_span);
            }
            if self.at_eof() || self.at(TokenKind::RBrace) {
                let span = start.merge(self.prev_span());
                return self.arena.alloc_stmt(Stmt::Error, span);
            }
            return match self.parse_block_item(allow_omit_semi) {
                BlockItem::Stmt(s) => s,
                BlockItem::Tail(e) => {
                    let sp = self.arena.expr_span(e).unwrap_or(start);
                    self.arena.alloc_stmt(Stmt::Expr(e), sp)
                }
            };
        }
        if self.peek_at(1) == TokenKind::Kw(Keyword::Initial) {
            let local_span = self.bump().span;
            self.emit_local_initial_error(local_span);
            return self.parse_initial_stmt(start);
        }
        if self.looks_like_binding_at(self.pos + 1) {
            self.bump(); // `local`
            let (targets, ty, value) = self.parse_binding_parts(false, allow_omit_semi);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_stmt(
                Stmt::Bind {
                    local: true,
                    targets,
                    ty,
                    value,
                },
                span,
            );
        }
        let decl = self.parse_decl();
        let span = self.arena.decl_span(decl).unwrap_or(start);
        self.arena.alloc_stmt(Stmt::Decl(decl), span)
    }

    pub(crate) fn parse_push_parts(&mut self, top_level: bool) -> (PushTarget, ExprId) {
        let path = self.parse_path();
        let port = if self.eat(TokenKind::ColonColon).is_some() {
            self.expect_ident("port name").map(|(s, _)| s)
        } else {
            None
        };
        let mut keys = Vec::new();
        while self.at(TokenKind::LBracket) {
            let open = self.bump().span;
            keys.push(self.parse_expr());
            self.expect_close("[", open, TokenKind::RBracket);
        }
        self.expect(TokenKind::LeftArrow);
        let value = self.parse_expr();
        if self.expect(TokenKind::Semi).is_none() {
            if top_level {
                self.sync_to_decl();
            } else {
                self.sync_to_stmt();
            }
        }
        (PushTarget { path, port, keys }, value)
    }

    pub(crate) fn parse_binding_parts(
        &mut self,
        top_level: bool,
        allow_omit_semi: bool,
    ) -> (Vec<BindTarget>, Option<TypeId>, ExprId) {
        // Optional contextual `let` prefix when followed by a binder (`let x = ...;`).
        if let TokenKind::Ident(sym) = self.peek()
            && self.interner.resolve(sym) == Some("let")
            && matches!(self.peek_at(1), TokenKind::Ident(_) | TokenKind::Underscore)
        {
            self.bump();
        }
        let mut targets = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Ident(sym) => {
                    self.bump();
                    targets.push(BindTarget::Name(sym));
                }
                TokenKind::Underscore => {
                    self.bump();
                    targets.push(BindTarget::Wild);
                }
                _ => break,
            }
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
        if self.eat(TokenKind::Semi).is_none() && !(allow_omit_semi && self.at(TokenKind::RBrace)) {
            let found = self.current();
            self.error_unexpected(TokenKind::Semi.describe(), found);
            if top_level {
                self.sync_to_decl();
            } else {
                self.sync_to_stmt();
            }
        }
        (targets, ty, value)
    }

    pub(crate) fn looks_like_function_decl(&self) -> bool {
        if !matches!(self.peek(), TokenKind::Ident(_)) || self.peek_at(1) != TokenKind::LParen {
            return false;
        }
        let Some(close) = self.find_matching_paren(self.pos + 1) else {
            return false;
        };
        matches!(
            self.tokens.get(close + 1).map(|t| t.kind),
            Some(TokenKind::Arrow | TokenKind::Eq | TokenKind::LBrace)
        )
    }

    pub(crate) fn looks_like_method_decl(&self) -> bool {
        if !matches!(self.peek(), TokenKind::Ident(_))
            || self.peek_at(1) != TokenKind::Dot
            || !matches!(self.peek_at(2), TokenKind::Ident(_))
        {
            return false;
        }
        let after = if self.peek_at(3) == TokenKind::LParen {
            let Some(close) = self.find_matching_paren(self.pos + 3) else {
                return false;
            };
            close + 1
        } else {
            self.pos + 3
        };
        matches!(
            self.tokens.get(after).map(|t| t.kind),
            Some(TokenKind::Arrow | TokenKind::Eq | TokenKind::LBrace)
        )
    }

    pub(crate) fn looks_like_push(&self) -> bool {
        self.looks_like_push_from(self.pos)
    }

    pub(crate) fn looks_like_binding(&self) -> bool {
        self.looks_like_binding_at(self.pos)
    }

    pub(crate) fn looks_like_binding_at(&self, start: usize) -> bool {
        let mut i = start;
        if let Some(TokenKind::Ident(sym)) = self.tokens.get(i).map(|t| t.kind)
            && self.interner.resolve(sym) == Some("let")
            && matches!(
                self.tokens.get(i + 1).map(|t| t.kind),
                Some(TokenKind::Ident(_) | TokenKind::Underscore)
            )
        {
            i += 1;
        }
        if !matches!(
            self.tokens.get(i).map(|t| t.kind),
            Some(TokenKind::Ident(_) | TokenKind::Underscore)
        ) {
            return false;
        }
        i += 1;
        if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Eq) {
            return true;
        }
        if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Colon) {
            let mut j = i + 1;
            while let Some(tok) = self.tokens.get(j) {
                match tok.kind {
                    TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                        if let Some(close) = self.find_matching_paren(j) {
                            j = close + 1;
                        } else {
                            return false;
                        }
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
            return false;
        }
        while self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Comma) {
            i += 1;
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

    /// True if the cursor begins a type signature `name: Type;` (with no `=`).
    pub(crate) fn looks_like_signature(&self) -> bool {
        if !matches!(self.peek(), TokenKind::Ident(_)) || self.peek_at(1) != TokenKind::Colon {
            return false;
        }
        let mut j = self.pos + 2;
        while let Some(tok) = self.tokens.get(j) {
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    if let Some(close) = self.find_matching_paren(j) {
                        j = close + 1;
                    } else {
                        return false;
                    }
                }
                TokenKind::Semi => return true,
                TokenKind::Eq
                | TokenKind::RBrace
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::Eof => return false,
                _ => j += 1,
            }
        }
        false
    }

    pub(crate) fn parse_test_table(&mut self) -> Vec<TestCase> {
        self.bump(); // `test`
        let Some(open_tok) = self.expect(TokenKind::LBrace) else {
            return Vec::new();
        };
        if !self.enter_depth() {
            return Vec::new();
        }
        let open_brace = open_tok.span;
        let mut cases = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let c_start = self.current().span;
            let input = self.parse_expr12(false);
            if self.eat(TokenKind::Arrow).is_none() {
                if self.errors.len() == err_before {
                    let found = self.current();
                    self.error_unexpected("`->`", found);
                }
                if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                }
                continue;
            }
            let expected = self.parse_expr12(false);
            let span = c_start.merge(self.prev_span());
            cases.push(TestCase {
                input,
                expected,
                span,
            });
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", open_brace, TokenKind::RBrace);
        self.leave_depth();
        cases
    }
}
