//! Tuple/record destructuring, dot-aware `initial` target parsing, and
//! loop-frame `.x'` state-update validation for [`Parser`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use crate::ast::{
    BindTarget, Decl, DeclId, DotBindMeta, ExprId, InitTarget, RecDestructField, Stmt, StmtId,
    TypeId,
};
use crate::error::SyntaxError;
use crate::parser::Parser;
use crate::token::TokenKind;

impl Parser<'_> {
    fn alloc_dot_bind_stmt(
        &mut self,
        start: Span,
        parts: (Vec<BindTarget>, DotBindMeta, Option<TypeId>, ExprId),
    ) -> StmtId {
        let (targets, meta, ty, value) = parts;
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

    fn alloc_dot_bind_decl(
        &mut self,
        start: Span,
        decl_local: bool,
        top_level: bool,
        parts: (Vec<BindTarget>, DotBindMeta, Option<TypeId>, ExprId),
    ) -> DeclId {
        let (targets, meta, ty, value) = parts;
        let local = if top_level || !self.is_dot_assign() {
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
        self.arena.set_decl_dot_meta(id, meta);
        id
    }

    /// Parses tuple destructuring `[.](t1, t2, ...) [: Type] = expr [;]`.
    pub(crate) fn parse_tuple_destruct_stmt(
        &mut self,
        start: Span,
        allow_omit_semi: bool,
    ) -> StmtId {
        let parts = self.parse_tuple_destruct_parts(false, allow_omit_semi);
        self.alloc_dot_bind_stmt(start, parts)
    }

    /// Parses top-level (or annotated block-level) tuple destructuring `(t1, t2) [: Type] = expr;`.
    pub(crate) fn parse_tuple_destruct_decl(&mut self, start: Span, local: bool) -> DeclId {
        let top_level = self.in_block_depth == 0;
        let parts = self.parse_tuple_destruct_parts(top_level, false);
        self.alloc_dot_bind_decl(start, local, top_level, parts)
    }

    fn parse_tuple_destruct_parts(
        &mut self,
        top_level: bool,
        allow_omit_semi: bool,
    ) -> (Vec<BindTarget>, DotBindMeta, Option<TypeId>, ExprId) {
        let outer_dot = self.eat(TokenKind::Dot).map(|t| t.span);
        let whole_exposed = outer_dot.is_some();
        let open_span = self.bump().span; // `(`
        let mut targets = Vec::new();
        let mut exposed_targets = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            let inner_dot = self.eat(TokenKind::Dot).map(|t| t.span);
            if let Some((target, item_exp)) =
                self.parse_one_bind_target(inner_dot, outer_dot, top_level)
            {
                let is_named = matches!(target, BindTarget::Name(_));
                targets.push(target);
                exposed_targets.push(if whole_exposed { is_named } else { item_exp });
            } else if !self.sync_to_delim_item(TokenKind::RParen) {
                break;
            } else {
                continue;
            }
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        self.check_empty_dot_exposure(outer_dot, &exposed_targets);
        let (ty, value) = self.finish_destruct_rhs(top_level, allow_omit_semi);
        let meta = DotBindMeta::tuple(whole_exposed, exposed_targets);
        (targets, meta, ty, value)
    }

    fn check_empty_dot_exposure(&mut self, outer_dot: Option<Span>, exposed: &[bool]) {
        if let Some(dot_span) = outer_dot
            && !exposed.iter().any(|&b| b)
        {
            self.push_error(SyntaxError::EmptyDotExposure {
                dot_span,
                span: dot_span.merge(self.prev_span()),
            });
        }
    }

    fn finish_destruct_rhs(
        &mut self,
        top_level: bool,
        allow_omit_semi: bool,
    ) -> (Option<TypeId>, ExprId) {
        let ty = if self.eat(TokenKind::Colon).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        self.expect(TokenKind::Eq);
        let value = self.parse_expr();
        self.finish_binding_semi(top_level, allow_omit_semi);
        (ty, value)
    }

    /// Parses record destructuring `[.]{ a, .b, c: .x } [: Type] = expr [;]`.
    pub(crate) fn parse_record_destruct_stmt(
        &mut self,
        start: Span,
        allow_omit_semi: bool,
    ) -> StmtId {
        let parts = self.parse_record_destruct_parts(false, allow_omit_semi);
        self.alloc_dot_bind_stmt(start, parts)
    }

    /// Parses top-level (or annotated block-level) record destructuring `{ a, b: x } [: Type] = expr;`.
    pub(crate) fn parse_record_destruct_decl(&mut self, start: Span, local: bool) -> DeclId {
        let top_level = self.in_block_depth == 0;
        let parts = self.parse_record_destruct_parts(top_level, false);
        self.alloc_dot_bind_decl(start, local, top_level, parts)
    }

    fn parse_record_destruct_parts(
        &mut self,
        top_level: bool,
        allow_omit_semi: bool,
    ) -> (Vec<BindTarget>, DotBindMeta, Option<TypeId>, ExprId) {
        let outer_dot = self.eat(TokenKind::Dot).map(|t| t.span);
        let whole_exposed = outer_dot.is_some();
        let open_span = self.bump().span; // `{`
        let mut fields = Vec::new();
        let mut targets = Vec::new();
        let mut exposed_targets = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            if let Some(rf) = self.parse_one_rec_destruct_field(outer_dot, top_level) {
                targets.push(rf.target);
                exposed_targets.push(rf.exposed);
                fields.push(rf);
            } else if !self.sync_to_delim_item(TokenKind::RBrace) {
                break;
            } else {
                continue;
            }
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", open_span, TokenKind::RBrace);
        self.check_empty_dot_exposure(outer_dot, &exposed_targets);
        let (ty, value) = self.finish_destruct_rhs(top_level, allow_omit_semi);
        let meta = DotBindMeta::record(whole_exposed, fields, exposed_targets);
        (targets, meta, ty, value)
    }

    fn parse_one_rec_destruct_field(
        &mut self,
        outer_dot: Option<Span>,
        top_level: bool,
    ) -> Option<RecDestructField> {
        let f_start = self.current().span;
        let whole_exposed = outer_dot.is_some();
        if let Some(inner_dot) = self.eat(TokenKind::Dot).map(|t| t.span) {
            let (name, name_span) = self.expect_ident("record field name after `.`")?;
            let exposed = if top_level {
                self.push_error(SyntaxError::TopLevelDotBinding {
                    dot_span: inner_dot,
                    span: inner_dot.merge(name_span),
                });
                false
            } else {
                if let Some(od) = outer_dot {
                    self.push_error(SyntaxError::RedundantDotExposure {
                        outer_dot_span: od,
                        inner_dot_span: inner_dot,
                        span: inner_dot.merge(name_span),
                    });
                }
                self.validate_dot_on_primed_name(name, inner_dot, name_span);
                true
            };
            return Some(RecDestructField {
                field: name,
                target: BindTarget::Name(name),
                exposed,
                renamed: false,
                span: f_start.merge(name_span),
            });
        }
        let (field, field_span) = self.expect_ident("record field name")?;
        if self.eat(TokenKind::Colon).is_some() {
            let inner_dot = self.eat(TokenKind::Dot).map(|t| t.span);
            let (target, item_exp) = self.parse_one_bind_target(inner_dot, outer_dot, top_level)?;
            let is_named = matches!(target, BindTarget::Name(_));
            return Some(RecDestructField {
                field,
                target,
                exposed: if whole_exposed { is_named } else { item_exp },
                renamed: true,
                span: f_start.merge(self.prev_span()),
            });
        }
        if !top_level && let Some(dot_span) = outer_dot {
            self.validate_dot_on_primed_name(field, dot_span, field_span);
        }
        Some(RecDestructField {
            field,
            target: BindTarget::Name(field),
            exposed: whole_exposed,
            renamed: false,
            span: f_start.merge(field_span),
        })
    }

    pub(crate) fn parse_one_bind_target(
        &mut self,
        inner_dot: Option<Span>,
        outer_dot: Option<Span>,
        top_level: bool,
    ) -> Option<(BindTarget, bool)> {
        match self.peek() {
            TokenKind::Ident(sym) => {
                let name_span = self.bump().span;
                if top_level {
                    if let Some(dot_span) = inner_dot {
                        self.push_error(SyntaxError::TopLevelDotBinding {
                            dot_span,
                            span: dot_span.merge(name_span),
                        });
                    }
                    return Some((BindTarget::Name(sym), false));
                }
                if let (Some(od), Some(id)) = (outer_dot, inner_dot) {
                    self.push_error(SyntaxError::RedundantDotExposure {
                        outer_dot_span: od,
                        inner_dot_span: id,
                        span: id.merge(name_span),
                    });
                }
                if let Some(dot_span) = inner_dot.or(outer_dot) {
                    self.validate_dot_on_primed_name(sym, dot_span, name_span);
                }
                Some((BindTarget::Name(sym), inner_dot.is_some()))
            }
            TokenKind::Underscore => {
                let wild_span = self.bump().span;
                if let Some(dot_span) = inner_dot {
                    let err = if top_level {
                        SyntaxError::TopLevelDotBinding {
                            dot_span,
                            span: dot_span.merge(wild_span),
                        }
                    } else {
                        SyntaxError::DotWildcard {
                            dot_span,
                            span: dot_span.merge(wild_span),
                        }
                    };
                    self.push_error(err);
                }
                Some((BindTarget::Wild, false))
            }
            _ => {
                let found = self.current();
                self.error_unexpected("binding target name or `_`", found);
                None
            }
        }
    }

    fn validate_dot_on_primed_name(&mut self, sym: SymId, dot_span: Span, name_span: Span) {
        let Some(text) = self.interner.resolve(sym) else {
            return;
        };
        let Some(base_str) = text.strip_suffix('\'') else {
            return;
        };
        let base_owned = base_str.to_owned();
        let base_sym = self.interner.intern(&base_owned);
        let full_span = dot_span.merge(name_span);
        let Some(frame) = self.loop_frames.last_mut() else {
            self.push_error(SyntaxError::DotOnStateUpdate {
                dot_span,
                name: base_owned,
                init_name_start: None,
                span: full_span,
            });
            return;
        };
        let init_at = frame
            .inits
            .get(&base_sym)
            .copied()
            .map(|sp| Span::new(sp.file, sp.start, sp.start));
        if frame.block_depth != self.in_block_depth || init_at.is_some() {
            self.push_error(SyntaxError::DotOnStateUpdate {
                dot_span,
                name: base_owned,
                init_name_start: init_at,
                span: full_span,
            });
        } else {
            frame
                .pending_primed_dots
                .push((base_sym, dot_span, full_span));
        }
    }

    /// Parses dot-aware `initial` target (`initial .x = e;`, `initial .a, b = e;`, etc.).
    pub(crate) fn parse_dot_init_target(&mut self) -> Option<(InitTarget, Vec<bool>)> {
        let first_dot = self.eat(TokenKind::Dot).map(|t| t.span);
        match self.peek() {
            TokenKind::Underscore => {
                if let Some(dot_span) = first_dot {
                    let wild_span = self.current().span;
                    self.push_error(SyntaxError::DotWildcard {
                        dot_span,
                        span: dot_span.merge(wild_span),
                    });
                }
                let mut names = Vec::new();
                let mut exposed = Vec::new();
                self.consume_dot_initial_name_list(&mut names, &mut exposed, false);
                Some((InitTarget::Names(names), exposed))
            }
            TokenKind::Ident(first) => self.parse_dot_init_ident(first, first_dot),
            _ => {
                let found = self.current();
                self.error_unexpected("`initial` target name", found);
                None
            }
        }
    }

    fn parse_dot_init_ident(
        &mut self,
        first: SymId,
        first_dot: Option<Span>,
    ) -> Option<(InitTarget, Vec<bool>)> {
        let first_span = self.current().span;
        match self.peek_at(1) {
            TokenKind::Colon => {
                self.bump();
                self.bump(); // `:`
                self.record_loop_init(first, first_span);
                let ty = self.parse_type();
                Some((
                    InitTarget::Typed { name: first, ty },
                    vec![first_dot.is_some()],
                ))
            }
            TokenKind::ColonColon => {
                if let Some(dot_span) = first_dot {
                    let name = self.interner.resolve(first).unwrap_or("_").to_owned();
                    self.push_error(SyntaxError::DotOnStateUpdate {
                        dot_span,
                        name,
                        init_name_start: None,
                        span: dot_span.merge(first_span),
                    });
                }
                self.bump();
                self.bump(); // `::`
                let facet = match self.expect_ident("facet name after `::`") {
                    Some((s, _)) => s,
                    None => self.interner.intern("frames"),
                };
                let keys = self.parse_required_index_keys_pub("frame index `[...]`");
                self.expect(TokenKind::Dot);
                let field = match self.expect_ident("field name after `.`") {
                    Some((s, _)) => s,
                    None => self.interner.intern("_"),
                };
                Some((
                    InitTarget::FrameBoundary {
                        loop_name: first,
                        facet,
                        keys,
                        field,
                    },
                    vec![false],
                ))
            }
            TokenKind::LBracket => {
                self.bump();
                self.record_loop_init(first, first_span);
                let keys = self.parse_index_keys_pub();
                Some((
                    InitTarget::Indexed { name: first, keys },
                    vec![first_dot.is_some()],
                ))
            }
            _ => {
                let mut names = Vec::new();
                let mut exposed = Vec::new();
                self.consume_dot_initial_name_list(&mut names, &mut exposed, first_dot.is_some());
                Some((InitTarget::Names(names), exposed))
            }
        }
    }

    fn consume_dot_initial_name_list(
        &mut self,
        names: &mut Vec<SymId>,
        exposed: &mut Vec<bool>,
        first_exposed: bool,
    ) {
        let mut is_first = true;
        loop {
            let dot_span = if is_first {
                is_first = false;
                None
            } else {
                self.eat(TokenKind::Dot).map(|t| t.span)
            };
            let is_exp = if names.is_empty() && exposed.is_empty() {
                first_exposed || dot_span.is_some()
            } else {
                dot_span.is_some()
            };
            match self.peek() {
                TokenKind::Ident(sym) => {
                    let sp = self.bump().span;
                    self.record_loop_init(sym, sp);
                    names.push(sym);
                    exposed.push(is_exp);
                }
                TokenKind::Underscore => {
                    let span = self.current().span;
                    if let Some(ds) = dot_span {
                        self.push_error(SyntaxError::DotWildcard {
                            dot_span: ds,
                            span: ds.merge(span),
                        });
                    } else {
                        self.push_error(SyntaxError::WildcardInInitial { span });
                    }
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
}
