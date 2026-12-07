//! Generation `loop`, `initial`/`with carryForward`, `while`/`until`/`break`,
//! `IndexedDef`, `*.` mutating call, and `with facet(...)` parsing.

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_span::Span;

use crate::ast::{BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId};
use crate::parser::Parser;
use crate::parser::dot_bind::LoopFrame;
use crate::token::{Keyword, SyntaxError, TokenKind};

impl Parser<'_> {
    /// Parses `loop [t] { ... }` (`syntax.peg:236`).
    pub(crate) fn parse_loop_expr(&mut self) -> ExprId {
        let start = self.bump().span; // `loop`
        let err_before = self.errors.len();
        let step_var = if let TokenKind::Ident(sym) = self.peek() {
            self.bump();
            Some(sym)
        } else {
            None
        };
        if !self.at(TokenKind::LBrace) {
            if self.errors.len() == err_before {
                let found = self.current();
                let expected = if step_var.is_some() {
                    "`{`"
                } else {
                    "loop step variable or `{`"
                };
                self.error_unexpected(expected, found);
            }
            self.sync_to_block_start();
        }
        let body = if !self.at(TokenKind::LBrace) && self.errors.len() > err_before {
            self.arena.alloc_expr(Expr::Error, self.current().span)
        } else {
            self.push_loop_frame();
            let b = self.parse_body_block(true);
            self.pop_and_finalize_loop_frame();
            b
        };
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Loop { step_var, body }, span)
    }

    /// Parses postfix `*.method(args...)` mutating call (`syntax.peg:172,180`).
    pub(crate) fn parse_mut_method_suffix(
        &mut self,
        start: Span,
        receiver: ExprId,
    ) -> Option<ExprId> {
        self.bump(); // `*.`
        let (method, _) = self.expect_ident("method name after `*.`")?;
        let (args, sort_dirs) = if self.at(TokenKind::LParen) {
            self.parse_call_args()
        } else {
            let found = self.current();
            self.error_unexpected("`(` argument list after `*.` method", found);
            (Vec::new(), Vec::new())
        };
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_expr(
            Expr::MutMethodCall {
                receiver,
                method,
                args,
            },
            span,
        );
        self.attach_call_sort_dirs(id, &sort_dirs);
        Some(id)
    }

    /// Parses `base with facet(args...) Suffix*` (`syntax.peg:146`).
    pub(crate) fn parse_with_facet_tail(&mut self, start: Span, base: ExprId) -> ExprId {
        self.bump(); // `with`
        let facet = match self.bump().kind {
            TokenKind::Ident(sym) => sym,
            _ => self.interner.intern("_"),
        };
        let (args, sort_dirs) = self.parse_call_args();
        let span = start.merge(self.prev_span());
        let with_expr = self
            .arena
            .alloc_expr(Expr::WithFacet { base, facet, args }, span);
        self.attach_call_sort_dirs(with_expr, &sort_dirs);
        self.parse_postfix_suffixes(start, with_expr)
    }

    /// Emits `SyntaxError::LocalInitial` when `local` precedes `initial`.
    pub(crate) fn emit_local_initial_error(&mut self, local_span: Span) {
        let next_start = self.current().span.start;
        let delete_span = Span::new(local_span.file, local_span.start, next_start);
        self.push_error(SyntaxError::LocalInitial {
            span: local_span,
            delete_span,
        });
    }

    /// Parses `initial target = value [with carryForward];` (`syntax.peg:36-40`, `design/03-04 §4.1`).
    pub(crate) fn parse_initial_stmt(&mut self, start: Span) -> StmtId {
        self.bump(); // `initial`
        let (target, dot_exposed) = if self.is_dot_assign() {
            let Some((t, exp)) = self.parse_dot_init_target() else {
                self.sync_to_stmt();
                return self
                    .arena
                    .alloc_stmt(Stmt::Error, start.merge(self.prev_span()));
            };
            (t, Some(exp))
        } else {
            let Some(t) = self.parse_init_target() else {
                self.sync_to_stmt();
                return self
                    .arena
                    .alloc_stmt(Stmt::Error, start.merge(self.prev_span()));
            };
            (t, None)
        };
        if self.expect(TokenKind::Eq).is_none() {
            self.sync_to_stmt();
            return self
                .arena
                .alloc_stmt(Stmt::Error, start.merge(self.prev_span()));
        }
        let value = self.parse_expr();
        let (carry_forward, synced) = self.parse_carry_forward(&target, value);
        if !synced && self.expect(TokenKind::Semi).is_none() {
            self.sync_to_stmt();
        }
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_stmt(
            Stmt::Initial {
                target,
                value,
                carry_forward,
            },
            span,
        );
        if let Some(exposed) = dot_exposed {
            self.arena
                .set_stmt_dot_meta(id, crate::ast::DotBindMeta::plain(exposed));
        }
        id
    }

    fn parse_init_target(&mut self) -> Option<InitTarget> {
        match self.peek() {
            TokenKind::Underscore => {
                let mut names = Vec::new();
                self.consume_initial_name_list(&mut names);
                Some(InitTarget::Names(names))
            }
            TokenKind::Ident(first) => match self.peek_at(1) {
                TokenKind::Colon => {
                    self.bump();
                    self.bump(); // `:`
                    let ty = self.parse_type();
                    Some(InitTarget::Typed { name: first, ty })
                }
                TokenKind::ColonColon => {
                    self.bump();
                    self.bump(); // `::`
                    let facet = self
                        .expect_ident("facet name after `::`")
                        .map_or_else(|| self.interner.intern("frames"), |(s, _)| s);
                    let keys = self.parse_required_index_keys("frame index `[...]`");
                    self.expect(TokenKind::Dot);
                    let field = self
                        .expect_ident("field name after `.`")
                        .map_or_else(|| self.interner.intern("_"), |(s, _)| s);
                    Some(InitTarget::FrameBoundary {
                        loop_name: first,
                        facet,
                        keys,
                        field,
                    })
                }
                TokenKind::LBracket => {
                    self.bump();
                    let keys = self.parse_index_keys();
                    Some(InitTarget::Indexed { name: first, keys })
                }
                _ => {
                    let mut names = Vec::new();
                    self.consume_initial_name_list(&mut names);
                    Some(InitTarget::Names(names))
                }
            },
            _ => {
                let found = self.current();
                self.error_unexpected("`initial` target name", found);
                None
            }
        }
    }

    fn consume_initial_name_list(&mut self, names: &mut Vec<SymId>) {
        loop {
            match self.peek() {
                TokenKind::Ident(sym) => {
                    self.bump();
                    names.push(sym);
                }
                TokenKind::Underscore => {
                    let span = self.current().span;
                    self.push_error(SyntaxError::WildcardInInitial { span });
                    self.bump();
                }
                _ => {
                    let found = self.current();
                    self.error_unexpected("variable name in `initial`", found);
                    break;
                }
            }
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
    }

    fn parse_carry_forward(&mut self, target: &InitTarget, value: ExprId) -> (bool, bool) {
        if !self.at_kw(Keyword::With) {
            return (false, false);
        }
        let with_span = self.bump().span;
        if let TokenKind::Ident(word) = self.peek()
            && self.interner.resolve(word) == Some("carryForward")
        {
            let cf_span = self.bump().span;
            if target.is_keyed() {
                let span = with_span.merge(cf_span);
                let delete_span = self
                    .arena
                    .expr_span(value)
                    .map_or(span, |vs| Span::new(vs.file, vs.end, cf_span.end));
                self.push_error(SyntaxError::CarryForwardOnKeyedInitial { span, delete_span });
                return (false, false);
            }
            return (true, false);
        }
        let found = self.current();
        self.error_unexpected("`carryForward` after `with`", found);
        self.sync_to_stmt();
        (false, true)
    }

    /// Parses `while cond;` (`syntax.peg:43`).
    pub(crate) fn parse_while_stmt(&mut self) -> StmtId {
        let start = self.bump().span; // `while`
        let cond = self.parse_expr();
        if self.expect(TokenKind::Semi).is_none() {
            self.sync_to_stmt();
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_stmt(Stmt::While(cond), span)
    }

    /// Parses `until cond;` (`syntax.peg:44`).
    pub(crate) fn parse_until_stmt(&mut self) -> StmtId {
        let start = self.bump().span; // `until`
        let cond = self.parse_expr();
        if self.expect(TokenKind::Semi).is_none() {
            self.sync_to_stmt();
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_stmt(Stmt::Until(cond), span)
    }

    /// Parses `break;`, rejecting `break expr;` with a verified deletion repair.
    pub(crate) fn parse_break_stmt(&mut self) -> StmtId {
        let break_tok = self.bump();
        if self.eat(TokenKind::Semi).is_some() {
            let span = break_tok.span.merge(self.prev_span());
            return self.arena.alloc_stmt(Stmt::Break, span);
        }
        if !self.at(TokenKind::RBrace) && !self.at_eof() {
            let val = self.parse_expr();
            let expr_span = self
                .arena
                .expr_span(val)
                .unwrap_or_else(|| self.prev_span());
            let delete_span = Span::new(break_tok.span.file, break_tok.span.end, expr_span.end);
            self.push_error(SyntaxError::BreakWithValue {
                span: expr_span,
                delete_span,
            });
            if self.expect(TokenKind::Semi).is_none() {
                self.sync_to_stmt();
            }
        } else {
            self.expect(TokenKind::Semi);
        }
        let span = break_tok.span.merge(self.prev_span());
        self.arena.alloc_stmt(Stmt::Break, span)
    }

    /// Returns `true` when `start` begins `name ('[' ... ']')+ '='` using `O(1)`
    /// precomputed bracket jumps.
    pub(crate) fn looks_like_indexed_def_at(&self, start: usize) -> bool {
        if !matches!(
            self.tokens.get(start).map(|t| t.kind),
            Some(TokenKind::Ident(_))
        ) {
            return false;
        }
        let mut i = start + 1;
        let mut saw_bracket = false;
        while self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::LBracket) {
            let Some(close) = self.find_matching_paren(i) else {
                return false;
            };
            saw_bracket = true;
            i = close + 1;
        }
        saw_bracket && self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Eq)
    }

    /// Parses a block-level `name[k1]... = value [with boundaries];` statement.
    pub(crate) fn parse_indexed_def_stmt(&mut self, start: Span) -> StmtId {
        let (name, keys, value, boundaries) = self.parse_indexed_def_parts(false);
        let span = start.merge(self.prev_span());
        self.arena.alloc_stmt(
            Stmt::IndexedDef {
                name,
                keys,
                value,
                boundaries,
            },
            span,
        )
    }

    /// Parses a top-level or `local` indexed definition declaration.
    pub(crate) fn parse_indexed_def_decl(&mut self, start: Span, local: bool) -> DeclId {
        let (name, keys, value, boundaries) = self.parse_indexed_def_parts(true);
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(
            Decl::IndexedDef {
                local,
                name,
                keys,
                value,
                boundaries,
            },
            span,
        )
    }

    fn parse_indexed_def_parts(
        &mut self,
        top_level: bool,
    ) -> (SymId, Vec<IndexKey>, ExprId, Vec<BoundaryItem>) {
        let name = match self.bump().kind {
            TokenKind::Ident(sym) => sym,
            _ => self.interner.intern("_"),
        };
        let keys = self.parse_index_keys();
        self.expect(TokenKind::Eq);
        let value = self.parse_expr();
        let boundaries = if self.at_kw(Keyword::With) {
            self.parse_boundary_clause()
        } else {
            Vec::new()
        };
        if self.expect(TokenKind::Semi).is_none() {
            if top_level {
                self.sync_to_decl();
            } else {
                self.sync_to_stmt();
            }
        }
        (name, keys, value, boundaries)
    }

    pub(crate) fn parse_required_index_keys_pub(
        &mut self,
        expected: &'static str,
    ) -> Vec<IndexKey> {
        self.parse_required_index_keys(expected)
    }

    pub(crate) fn parse_index_keys_pub(&mut self) -> Vec<IndexKey> {
        self.parse_index_keys()
    }

    fn parse_required_index_keys(&mut self, expected: &'static str) -> Vec<IndexKey> {
        if !self.at(TokenKind::LBracket) {
            let found = self.current();
            self.error_unexpected(expected, found);
            return Vec::new();
        }
        self.parse_index_keys()
    }

    fn parse_index_keys(&mut self) -> Vec<IndexKey> {
        let mut keys = Vec::new();
        while self.at(TokenKind::LBracket) {
            let open = self.bump().span;
            keys.push(self.parse_index_key());
            self.expect_close("[", open, TokenKind::RBracket);
        }
        keys
    }

    fn parse_index_key(&mut self) -> IndexKey {
        let k_start = self.current().span;
        if let TokenKind::Ident(name) = self.peek()
            && self.peek_at(1) == TokenKind::Kw(Keyword::In)
        {
            self.bump();
            self.bump(); // `in`
            let iter = self.parse_expr();
            let span = k_start.merge(self.prev_span());
            return IndexKey::Bound { name, iter, span };
        }
        let expr = self.parse_expr();
        let span = self.arena.expr_span(expr).unwrap_or(k_start);
        IndexKey::Expr { expr, span }
    }

    fn parse_boundary_clause(&mut self) -> Vec<BoundaryItem> {
        self.bump(); // `with`
        let mut items = Vec::new();
        loop {
            let b_start = self.current().span;
            let Some((name, _)) = self.expect_ident("boundary family name") else {
                break;
            };
            let keys = self.parse_required_index_keys("boundary index `[...]`");
            if self.expect(TokenKind::Eq).is_none() {
                break;
            }
            let value = self.parse_expr();
            let span = b_start.merge(self.prev_span());
            items.push(BoundaryItem {
                name,
                keys,
                value,
                span,
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        items
    }

    /// Pushes a loop frame onto `self.loop_frames` (kept out-of-line for minimal stack frames).
    #[inline(never)]
    pub(crate) fn push_loop_frame(&mut self) {
        if self.is_dot_assign() {
            self.loop_frames.push(LoopFrame {
                block_depth: self.in_block_depth + 1,
                inits: BTreeMap::new(),
                pending_primed_dots: Vec::new(),
            });
        }
    }

    /// Pops and validates the active loop frame (kept out-of-line for minimal stack frames).
    #[inline(never)]
    pub(crate) fn pop_and_finalize_loop_frame(&mut self) {
        if self.is_dot_assign()
            && let Some(frame) = self.loop_frames.pop()
        {
            self.finalize_loop_frame(frame);
        }
    }

    fn finalize_loop_frame(&mut self, frame: LoopFrame) {
        for (base_sym, dot_span, full_span) in frame.pending_primed_dots {
            if let Some(&init_sp) = frame.inits.get(&base_sym) {
                let name = self.interner.resolve(base_sym).unwrap_or("_").to_owned();
                let init_at = Span::new(init_sp.file, init_sp.start, init_sp.start);
                self.push_error(SyntaxError::DotOnStateUpdate {
                    dot_span,
                    name,
                    init_name_start: Some(init_at),
                    span: full_span,
                });
            }
        }
    }

    pub(crate) fn record_loop_init(&mut self, sym: SymId, name_span: Span) {
        if let Some(frame) = self.loop_frames.last_mut()
            && frame.block_depth == self.in_block_depth
        {
            frame.inits.entry(sym).or_insert(name_span);
        }
    }
}
