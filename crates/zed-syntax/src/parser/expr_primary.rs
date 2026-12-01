//! Primary and composite expression parsing (literals, tuples, arrays, records,
//! blocks, `if`, `match`, `for` comprehensions, and operator functions).

use crate::ast::{BinOp, BindTarget, CallArg, Expr, ExprId, ForGen, MatchArm, RecordField};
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
                self.validate_string_interpolations(tok.span);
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
            TokenKind::Kw(Keyword::For) => self.parse_for_expr(),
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
        let first = self.parse_expr();
        if self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
            let mut items = vec![first];
            while !self.at(TokenKind::RParen) && !self.at_eof() {
                let item_err = self.errors.len();
                items.push(self.parse_expr());
                if !self.finish_delim_item(TokenKind::RParen, item_err, "`,` or `)`") {
                    break;
                }
            }
            self.expect_close("(", start, TokenKind::RParen);
            let span = start.merge(self.prev_span());
            self.arena.alloc_expr(Expr::Tuple(items), span)
        } else {
            self.expect_close("(", start, TokenKind::RParen);
            first
        }
    }

    fn parse_array_expr(&mut self) -> ExprId {
        let start = self.current().span;
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, start);
        }
        self.bump(); // `[`
        let mut items = Vec::new();
        while !self.at(TokenKind::RBracket) && !self.at_eof() {
            let err_before = self.errors.len();
            items.push(self.parse_expr12(false));
            if !self.finish_delim_item(TokenKind::RBracket, err_before, "`,` or `]`") {
                break;
            }
        }
        self.expect_close("[", start, TokenKind::RBracket);
        self.leave_depth();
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

    fn parse_if_expr(&mut self) -> ExprId {
        let mut chain: Vec<(zed_span::Span, ExprId, ExprId)> = Vec::new();
        let mut final_else: Option<ExprId> = None;
        loop {
            let start = self.bump().span; // `if`
            let err_before = self.errors.len();
            let cond = self.parse_head_expr();
            self.recover_before_block(err_before);
            let then_branch = if !self.at(TokenKind::LBrace) && self.errors.len() > err_before {
                self.arena.alloc_expr(Expr::Error, self.current().span)
            } else {
                self.parse_block_expr()
            };
            chain.push((start, cond, then_branch));
            if self.at_kw(Keyword::Else)
                && matches!(
                    self.peek_at(1),
                    TokenKind::Kw(Keyword::If) | TokenKind::LBrace
                )
            {
                self.bump(); // `else`
                if self.at_kw(Keyword::If) {
                    continue;
                }
                final_else = Some(self.parse_block_expr());
            }
            break;
        }
        let end_span = self.prev_span();
        let Some((last_start, last_cond, last_then)) = chain.pop() else {
            return self.arena.alloc_expr(Expr::Error, end_span);
        };
        let mut cur = self.arena.alloc_expr(
            Expr::If {
                cond: last_cond,
                then_branch: last_then,
                else_branch: final_else,
            },
            last_start.merge(end_span),
        );
        while let Some((start, cond, then_branch)) = chain.pop() {
            cur = self.arena.alloc_expr(
                Expr::If {
                    cond,
                    then_branch,
                    else_branch: Some(cur),
                },
                start.merge(end_span),
            );
        }
        cur
    }

    fn parse_match_expr(&mut self) -> ExprId {
        let start = self.bump().span; // `match`
        let head_err = self.errors.len();
        let scrutinee = self.parse_head_expr();
        self.recover_before_block(head_err);
        let Some(open_tok) = self.expect(TokenKind::LBrace) else {
            let span = start.merge(self.prev_span());
            return self.arena.alloc_expr(
                Expr::Match {
                    scrutinee,
                    arms: Vec::new(),
                },
                span,
            );
        };
        let open_brace = open_tok.span;
        let mut arms = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let arm_start = self.current().span;
            let pat = self.parse_pat();
            let guard = if self.eat_ident_word("where") {
                if !self.enter_depth() {
                    Some(self.arena.alloc_expr(Expr::Error, self.current().span))
                } else {
                    let g = self.parse_expr12(false);
                    self.leave_depth();
                    Some(g)
                }
            } else {
                None
            };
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
            let body = self.parse_lambda_body();
            let span = arm_start.merge(self.prev_span());
            arms.push(MatchArm {
                pat,
                guard,
                body,
                span,
            });
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", open_brace, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Match { scrutinee, arms }, span)
    }

    fn parse_for_expr(&mut self) -> ExprId {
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
        let guard = if self.eat_ident_word("where") {
            Some(self.parse_head_expr())
        } else {
            None
        };
        self.recover_before_block(head_err);
        let body = if !self.at(TokenKind::LBrace) && self.errors.len() > head_err {
            self.arena.alloc_expr(Expr::Error, self.current().span)
        } else {
            self.parse_block_expr()
        };
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::For { gens, guard, body }, span)
    }

    pub(crate) fn parse_call_args(&mut self) -> Vec<CallArg> {
        let open_span = self.bump().span; // `(`
        let mut args = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            let arg_start = self.current().span;
            let (label, value) = if matches!(self.peek(), TokenKind::Ident(_))
                && self.peek_at(1) == TokenKind::Colon
            {
                let sym = self.expect_ident("argument name").map(|(s, _)| s);
                self.bump(); // `:`
                let val = if matches!(self.peek(), TokenKind::Comma | TokenKind::RParen) {
                    None
                } else {
                    Some(self.parse_expr())
                };
                (sym, val)
            } else {
                (None, Some(self.parse_expr()))
            };
            let span = arg_start.merge(self.prev_span());
            args.push(CallArg { label, value, span });
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        args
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

    /// Lexes and parses every direct `${...}` interpolation hole inside a string
    /// literal with original source offsets and shared nesting-depth protection.
    pub(crate) fn validate_string_interpolations(&mut self, tok_span: zed_span::Span) {
        let holes = crate::lexer::extract_direct_string_holes(
            self.source,
            tok_span.start.as_usize(),
            tok_span.end.as_usize(),
        );
        if holes.is_empty() {
            return;
        }
        for (hole_start, hole_end) in holes {
            if !self.enter_depth() {
                return;
            }
            let lexed = crate::lexer::lex_hole_slice(
                tok_span.file,
                self.source,
                hole_start,
                hole_end,
                self.interner,
            );
            let mut sub = Parser::new_at_depth(
                self.source,
                &lexed.tokens,
                self.interner,
                lexed.errors,
                self.depth(),
            );
            if sub.at_eof() {
                if sub.errors.is_empty() {
                    let close_end = (hole_end + 1).min(self.source.len());
                    let span = zed_span::Span::new(
                        tok_span.file,
                        zed_span::BytePos(u32::try_from(hole_end).unwrap_or(u32::MAX)),
                        zed_span::BytePos(u32::try_from(close_end).unwrap_or(u32::MAX)),
                    );
                    sub.push_error(crate::token::SyntaxError::UnexpectedToken {
                        expected: "expression",
                        found: "}".to_owned(),
                        span,
                    });
                }
            } else {
                let _ = sub.parse_expr();
                if !sub.at_eof() {
                    let tok = sub.current();
                    sub.error_unexpected("`}`", tok);
                }
            }
            self.errors.extend(sub.errors);
            self.leave_depth();
        }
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
        TokenKind::EqEq => Some(BinOp::Eq),
        TokenKind::NotEq => Some(BinOp::Ne),
        TokenKind::Le => Some(BinOp::Le),
        TokenKind::Lt => Some(BinOp::Lt),
        TokenKind::Ge => Some(BinOp::Ge),
        TokenKind::Gt => Some(BinOp::Gt),
        _ => None,
    }
}
