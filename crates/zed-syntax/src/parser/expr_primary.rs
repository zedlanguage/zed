//! Primary and composite expression parsing (literals, tuples, arrays, records,
//! blocks, `if`, `match`, `for` comprehensions, and operator functions).

use crate::ast::{BinOp, BindTarget, Expr, ExprId, ForGen, MatchArm, StringPart};
use crate::parser::Parser;
use crate::token::{Keyword, Token, TokenKind};
use zed_span::Span;

impl Parser<'_> {
    pub(crate) fn parse_primary(&mut self, in_head: bool) -> ExprId {
        let tok = self.current();
        match tok.kind {
            TokenKind::LParen => self.parse_paren_or_tuple_expr(),
            TokenKind::LBracket => self.parse_array_expr(),
            TokenKind::LBrace => self.parse_expr_brace(in_head),
            TokenKind::Kw(Keyword::If) => self.parse_if_expr_unified(),
            TokenKind::Kw(Keyword::Match) => self.parse_match_expr(),
            TokenKind::Kw(Keyword::For) => self.parse_for_expr(),
            TokenKind::Kw(Keyword::Loop) => self.parse_loop_expr(),
            TokenKind::Dot if self.is_dot_assign() => self.parse_leading_dot_expr_recovery(in_head),
            _ => self.parse_primary_leaf(tok),
        }
    }

    #[inline(never)]
    fn parse_primary_leaf(&mut self, tok: Token) -> ExprId {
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
                self.parse_string_lit(tok.span)
            }
            TokenKind::Kw(Keyword::True | Keyword::False | Keyword::This) | TokenKind::Question => {
                self.bump();
                let node = match tok.kind {
                    TokenKind::Kw(Keyword::True) => Expr::Bool(true),
                    TokenKind::Kw(Keyword::False) => Expr::Bool(false),
                    TokenKind::Kw(Keyword::This) => Expr::This,
                    _ => Expr::Hole,
                };
                self.arena.alloc_expr(node, tok.span)
            }
            TokenKind::Atom(sym) => {
                self.bump();
                self.arena.alloc_expr(Expr::Atom(sym), tok.span)
            }
            TokenKind::Ident(sym) => {
                self.bump();
                self.arena.alloc_expr(Expr::Name(sym), tok.span)
            }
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
        if let Some(op) = op_func_binop(self.peek())
            && self.peek_at(1) == TokenKind::RParen
        {
            self.bump();
            self.bump();
            let span = start.merge(self.prev_span());
            return self.arena.alloc_expr(Expr::OpFunc(op), span);
        }
        let err_before = self.errors.len();
        self.with_delim_match_arm(|this| {
            let first = this.parse_expr();
            if this.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                let mut items = vec![first];
                while !this.at(TokenKind::RParen) && !this.at_eof() {
                    let item_err = this.errors.len();
                    items.push(this.parse_expr());
                    if !this.finish_delim_item(TokenKind::RParen, item_err, "`,` or `)`") {
                        break;
                    }
                }
                this.expect_close("(", start, TokenKind::RParen);
                let span = start.merge(this.prev_span());
                this.arena.alloc_expr(Expr::Tuple(items), span)
            } else {
                this.expect_close("(", start, TokenKind::RParen);
                first
            }
        })
    }

    fn parse_array_expr(&mut self) -> ExprId {
        let start = self.current().span;
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, start);
        }
        self.bump(); // `[`
        let items = self.with_delim_match_arm(|this| {
            let mut items = Vec::new();
            while !this.at(TokenKind::RBracket) && !this.at_eof() {
                let err_before = this.errors.len();
                items.push(this.parse_expr12(false));
                if !this.finish_delim_item(TokenKind::RBracket, err_before, "`,` or `]`") {
                    break;
                }
            }
            items
        });
        self.expect_close("[", start, TokenKind::RBracket);
        self.leave_depth();
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Array(items), span)
    }

    fn parse_match_expr(&mut self) -> ExprId {
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, self.current().span);
        }
        let start = self.bump().span; // `match`
        let head_err = self.errors.len();
        let scrutinee = self.parse_head_expr();
        self.recover_before_block(head_err);
        let Some(open_tok) = self.expect(TokenKind::LBrace) else {
            self.leave_depth();
            let span = start.merge(self.prev_span());
            return self.arena.alloc_expr(
                Expr::Match {
                    scrutinee,
                    arms: Vec::new(),
                },
                span,
            );
        };
        let arms = self.parse_match_arms(open_tok.span);
        self.leave_depth();
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Match { scrutinee, arms }, span)
    }

    fn parse_for_expr(&mut self) -> ExprId {
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, self.current().span);
        }
        let start = self.bump().span; // `for`
        let head_err = self.errors.len();
        let mut gens = Vec::new();
        loop {
            let g_start = self.current().span;
            let mut binders = Vec::new();
            loop {
                match self.peek() {
                    TokenKind::Ident(sym) => {
                        self.bump();
                        binders.push(BindTarget::Name(sym));
                    }
                    TokenKind::Underscore => {
                        self.bump();
                        binders.push(BindTarget::Wild);
                    }
                    _ => {
                        let found = self.current();
                        self.error_unexpected("binder name or `_`", found);
                        break;
                    }
                }
                if self.eat(TokenKind::Arrow).is_none() {
                    break;
                }
            }
            if binders.is_empty() && !self.at_kw(Keyword::In) {
                self.sync_to_block_start();
                break;
            }
            self.expect(TokenKind::Kw(Keyword::In));
            let iter = self.parse_head_expr();
            let g_span = g_start.merge(self.prev_span());
            gens.push(ForGen {
                binders,
                iter,
                span: g_span,
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        let (guard, body) = if self.eat_ident_word("where") {
            if self.at_kw(Keyword::Match) {
                (None, self.parse_for_where_match(&gens))
            } else {
                let g = Some(self.parse_head_expr());
                self.recover_before_block(head_err);
                let b = if !self.at(TokenKind::LBrace) && self.errors.len() > head_err {
                    self.arena.alloc_expr(Expr::Error, self.current().span)
                } else {
                    self.parse_body_block(true)
                };
                (g, b)
            }
        } else {
            self.recover_before_block(head_err);
            let b = if !self.at(TokenKind::LBrace) && self.errors.len() > head_err {
                self.arena.alloc_expr(Expr::Error, self.current().span)
            } else {
                self.parse_body_block(true)
            };
            (None, b)
        };
        self.leave_depth();
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::For { gens, guard, body }, span)
    }

    fn parse_match_arms(&mut self, open_brace: Span) -> Vec<MatchArm> {
        let arms = self.with_delim_match_arm(|this| {
            let mut arms = Vec::new();
            while !this.at(TokenKind::RBrace) && !this.at_eof() {
                let err_before = this.errors.len();
                let arm_start = this.current().span;
                let pat = this.parse_pat();
                let guard = if this.eat_ident_word("where") {
                    if !this.enter_depth() {
                        Some(this.arena.alloc_expr(Expr::Error, this.current().span))
                    } else {
                        let g = this.parse_expr12(false);
                        this.leave_depth();
                        Some(g)
                    }
                } else {
                    None
                };
                if this.eat(TokenKind::Arrow).is_none() {
                    if this.errors.len() == err_before {
                        let found = this.current();
                        this.error_unexpected("`->`", found);
                    }
                    if !this.sync_to_delim_item(TokenKind::RBrace) {
                        break;
                    }
                    continue;
                }
                this.in_match_arm = true;
                let body = this.parse_lambda_body();
                this.in_match_arm = false;
                let span = arm_start.merge(this.prev_span());
                arms.push(MatchArm {
                    pat,
                    guard,
                    body,
                    span,
                });
                if !this.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                    break;
                }
            }
            arms
        });
        self.expect_close("{", open_brace, TokenKind::RBrace);
        arms
    }

    fn parse_for_where_match(&mut self, gens: &[ForGen]) -> ExprId {
        let match_span = self.bump().span;
        let scrutinee = if self.at(TokenKind::LBrace) {
            if gens.len() == 1 {
                if let Some(BindTarget::Name(sym)) = gens[0].binders.last() {
                    let zsp = Span::new(match_span.file, match_span.end, match_span.end);
                    self.arena.alloc_expr(Expr::Name(*sym), zsp)
                } else {
                    self.error_unexpected(
                        "a named generator binder or explicit scrutinee",
                        self.current(),
                    );
                    self.arena.alloc_expr(Expr::Error, match_span)
                }
            } else {
                self.error_unexpected("an explicit scrutinee (e.g. `(a, b)`) for multi-generator `for ... where match`", self.current());
                self.arena.alloc_expr(Expr::Error, match_span)
            }
        } else {
            self.parse_head_expr()
        };
        let Some(open_tok) = self.eat(TokenKind::LBrace) else {
            self.error_unexpected("`{`", self.current());
            return self
                .arena
                .alloc_expr(Expr::Error, match_span.merge(self.prev_span()));
        };
        let mut arms = self.parse_match_arms(open_tok.span);
        let end_sp = self.prev_span();
        let skip_sym = self
            .interner
            .intern(crate::format::where_match_fmt::WHERE_MATCH_SKIP_ATOM);
        let skip_pat = self.arena.alloc_pat(crate::ast::Pat::Wild, end_sp);
        let skip_body = self.arena.alloc_expr(Expr::Atom(skip_sym), end_sp);
        arms.push(MatchArm {
            pat: skip_pat,
            guard: None,
            body: skip_body,
            span: end_sp,
        });
        self.arena
            .alloc_expr(Expr::Match { scrutinee, arms }, match_span.merge(end_sp))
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

    fn parse_string_lit(&mut self, tok_span: zed_span::Span) -> ExprId {
        let (start, end) = (tok_span.start.as_usize(), tok_span.end.as_usize());
        let (segments, is_nested, saved_plan) =
            self.acquire_string_segments(tok_span.file, start, end);
        if segments.is_empty() {
            if let Some((p, c)) = saved_plan {
                (self.interp_plan, self.interp_cursor) = (p, c);
            }
            let sym = self.intern_span(tok_span);
            return self.arena.alloc_expr(Expr::String(sym), tok_span);
        }
        // Root interns original raw spelling; nested strings format from `parts` to stay O(N).
        let raw = if is_nested {
            self.interner.intern("")
        } else {
            self.intern_span(tok_span)
        };
        let mut parts = Vec::with_capacity(segments.len());
        for seg in segments {
            match seg {
                crate::lexer::RawStringSegment::Literal(text) => {
                    parts.push(StringPart::Literal(self.interner.intern(&text)));
                }
                crate::lexer::RawStringSegment::Hole {
                    start,
                    end,
                    tokens,
                    errors,
                } => {
                    let expr_id = self.parse_string_hole(tok_span.file, start, end, tokens, errors);
                    parts.push(StringPart::Hole(expr_id));
                }
            }
        }
        if let Some((p, c)) = saved_plan {
            (self.interp_plan, self.interp_cursor) = (p, c);
        }
        self.arena
            .alloc_expr(Expr::StringInterp { raw, parts }, tok_span)
    }

    /// Validates every `${...}` interpolation hole inside a non-expression string literal.
    pub(crate) fn validate_string_interpolations(&mut self, tok_span: zed_span::Span) {
        let (start, end) = (tok_span.start.as_usize(), tok_span.end.as_usize());
        let (segments, _, saved_plan) = self.acquire_string_segments(tok_span.file, start, end);
        for seg in segments {
            if let crate::lexer::RawStringSegment::Hole {
                start,
                end,
                tokens,
                errors,
            } = seg
            {
                let _ = self.parse_string_hole(tok_span.file, start, end, tokens, errors);
            }
        }
        if let Some((p, c)) = saved_plan {
            (self.interp_plan, self.interp_cursor) = (p, c);
        }
    }

    fn acquire_string_segments(
        &mut self,
        file: zed_span::FileId,
        start: usize,
        end: usize,
    ) -> (
        Vec<crate::lexer::RawStringSegment>,
        bool,
        Option<(super::InterpPlan, usize)>,
    ) {
        if let Some(segs) = self.take_planned_segments(start, end) {
            return (segs, true, None);
        }
        let (segments, children) =
            crate::lexer::extract_string_segments(file, self.source, start, end, self.interner);
        let saved = (!children.is_empty()).then(|| {
            (
                std::mem::replace(&mut self.interp_plan, children),
                std::mem::replace(&mut self.interp_cursor, 0),
            )
        });
        (segments, false, saved)
    }

    fn parse_string_hole(
        &mut self,
        file: zed_span::FileId,
        hole_start: usize,
        hole_end: usize,
        tokens: Vec<crate::token::Token>,
        errors: Vec<crate::token::SyntaxError>,
    ) -> ExprId {
        let hole_span = zed_span::Span::new(
            file,
            zed_span::BytePos(u32::try_from(hole_start).unwrap_or(u32::MAX)),
            zed_span::BytePos(u32::try_from(hole_end).unwrap_or(u32::MAX)),
        );
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, hole_span);
        }
        let arena = std::mem::take(&mut self.arena);
        let plan = std::mem::take(&mut self.interp_plan);
        let cursor = self.interp_cursor;
        let mut sub = Parser::new_with_arena(
            self.source,
            &tokens,
            self.interner,
            arena,
            errors,
            self.depth(),
        );
        sub.mode = self.mode;
        sub.interp_plan = plan;
        sub.interp_cursor = cursor;
        let expr_id = if sub.at_eof() {
            if sub.errors.is_empty() {
                let close_end = (hole_end + 1).min(self.source.len());
                let span = zed_span::Span::new(
                    file,
                    zed_span::BytePos(u32::try_from(hole_end).unwrap_or(u32::MAX)),
                    zed_span::BytePos(u32::try_from(close_end).unwrap_or(u32::MAX)),
                );
                sub.push_error(crate::token::SyntaxError::UnexpectedToken {
                    expected: "expression",
                    found: "}".to_owned(),
                    span,
                });
            }
            sub.arena.alloc_expr(Expr::Error, hole_span)
        } else {
            let id = sub.parse_expr();
            if !sub.at_eof() {
                sub.error_unexpected("`}`", sub.current());
            }
            id
        };
        self.arena = sub.arena;
        self.interp_plan = sub.interp_plan;
        self.interp_cursor = sub.interp_cursor;
        self.errors.extend(sub.errors);
        self.leave_depth();
        expr_id
    }
}

const fn op_func_binop(kind: TokenKind) -> Option<BinOp> {
    match kind {
        TokenKind::Plus => Some(BinOp::Add),
        TokenKind::Minus => Some(BinOp::Sub),
        TokenKind::Star => Some(BinOp::Mul),
        TokenKind::Slash => Some(BinOp::Div),
        TokenKind::Caret => Some(BinOp::Pow),
        TokenKind::PlusPlus => Some(BinOp::Concat),
        TokenKind::Kw(Keyword::Div) => Some(BinOp::IntDiv),
        TokenKind::Kw(Keyword::Mod) => Some(BinOp::Mod),
        TokenKind::AmpAmp => Some(BinOp::And),
        TokenKind::PipePipe => Some(BinOp::Or),
        TokenKind::AmpAmpAmp => Some(BinOp::ParAnd),
        TokenKind::PipePipePipe => Some(BinOp::ParOr),
        TokenKind::EqEq => Some(BinOp::Eq),
        TokenKind::NotEq => Some(BinOp::Ne),
        TokenKind::Le => Some(BinOp::Le),
        TokenKind::Lt => Some(BinOp::Lt),
        TokenKind::Ge => Some(BinOp::Ge),
        TokenKind::Gt => Some(BinOp::Gt),
        _ => None,
    }
}
