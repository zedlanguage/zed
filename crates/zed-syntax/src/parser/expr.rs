//! Pratt expression parser matching Zed's exact operator precedence
//! (`zed/grammar/syntax.peg:112-236`), including lambdas, `else` failure tails,
//! `~infix~` calls, UFCS method calls, and `with` updates.

use crate::ast::{BinOp, CallArg, ElseArm, Expr, ExprId, FieldUpdate, Param, UnaryOp};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

/// Operator binding powers (higher binds tighter).
const BP_OR: u8 = 2;
const BP_AND: u8 = 4;
const BP_EQ: u8 = 6;
const BP_REL: u8 = 8;
const BP_REDUCE: u8 = 10;
const BP_RANGE: u8 = 12;
const BP_INFIX: u8 = 14;
const BP_ADD: u8 = 16;
const BP_MUL: u8 = 18;
const BP_PREFIX: u8 = 20;

impl Parser<'_> {
    /// Parses any Zed expression (including lambdas and `else` tails).
    pub(crate) fn parse_expr(&mut self) -> ExprId {
        self.parse_expr_ctx(false)
    }

    /// Parses an expression in `if`/`match` head position (disallowing bare
    /// `{ ... }` blocks as `else` fallback or standalone primary).
    pub(crate) fn parse_head_expr(&mut self) -> ExprId {
        self.parse_expr12(true)
    }

    /// Parses an additive-or-tighter expression (used for type range bounds
    /// like `int[0..=n - 1]`).
    pub(crate) fn parse_additive_expr(&mut self) -> ExprId {
        self.parse_pratt(BP_ADD, false)
    }

    pub(crate) fn parse_expr_ctx(&mut self, in_head: bool) -> ExprId {
        if let Some(lambda) = self.try_parse_lambda() {
            return lambda;
        }
        self.parse_expr12(in_head)
    }

    /// Parses `Expr12` (`Or` with zero or more chained `else` failure tails).
    pub(crate) fn parse_expr12(&mut self, in_head: bool) -> ExprId {
        let start = self.current().span;
        let base = self.parse_pratt(BP_OR, in_head);
        if !self.at_kw(Keyword::Else) {
            return base;
        }
        let mut arms = Vec::new();
        while self.at_kw(Keyword::Else) {
            if in_head && self.peek_at(1) == TokenKind::LBrace {
                break;
            }
            let arm_start = self.bump().span; // `else`
            let (pat, body) = if self.looks_like_else_pattern() {
                let pat = self.parse_pat();
                self.expect(TokenKind::Arrow);
                let body = self.parse_else_body(in_head);
                (Some(pat), body)
            } else {
                let body = self.parse_else_body(in_head);
                (None, body)
            };
            let span = arm_start.merge(self.prev_span());
            arms.push(ElseArm { pat, body, span });
        }
        if arms.is_empty() {
            return base;
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Else { expr: base, arms }, span)
    }

    fn parse_else_body(&mut self, in_head: bool) -> ExprId {
        if !in_head && self.at(TokenKind::LBrace) {
            self.parse_block_or_record()
        } else {
            self.parse_pratt(BP_OR, in_head)
        }
    }

    fn looks_like_else_pattern(&self) -> bool {
        match self.peek() {
            TokenKind::Atom(_) => {
                if self.peek_at(1) == TokenKind::Arrow {
                    return true;
                }
                if self.peek_at(1) == TokenKind::LParen
                    && let Some(close) = self.find_matching_paren(self.pos + 1)
                {
                    return self.tokens.get(close + 1).map(|t| t.kind) == Some(TokenKind::Arrow);
                }
                false
            }
            TokenKind::LParen => {
                if let Some(close) = self.find_matching_paren(self.pos) {
                    return self.tokens.get(close + 1).map(|t| t.kind) == Some(TokenKind::Arrow);
                }
                false
            }
            _ => false,
        }
    }

    fn try_parse_lambda(&mut self) -> Option<ExprId> {
        let start = self.current().span;
        if let TokenKind::Ident(sym) = self.peek()
            && self.peek_at(1) == TokenKind::Arrow
        {
            let param_span = self.bump().span;
            self.bump(); // `->`
            let body = self.parse_lambda_body();
            let span = start.merge(self.prev_span());
            let param = Param {
                positional: false,
                name: sym,
                ty: None,
                default: None,
                span: param_span,
            };
            return Some(self.arena.alloc_expr(
                Expr::Lambda {
                    params: vec![param],
                    body,
                },
                span,
            ));
        }
        if self.at(TokenKind::LParen)
            && let Some(close) = self.find_matching_paren(self.pos)
            && self.tokens.get(close + 1).map(|t| t.kind) == Some(TokenKind::Arrow)
        {
            let params = self.parse_param_list();
            self.bump(); // `->`
            let body = self.parse_lambda_body();
            let span = start.merge(self.prev_span());
            return Some(self.arena.alloc_expr(Expr::Lambda { params, body }, span));
        }
        None
    }

    pub(crate) fn parse_lambda_body(&mut self) -> ExprId {
        if self.at(TokenKind::LBrace) {
            self.parse_block_or_record()
        } else {
            self.parse_expr_ctx(false)
        }
    }

    fn parse_pratt(&mut self, min_bp: u8, in_head: bool) -> ExprId {
        let start = self.current().span;
        let mut lhs = self.parse_prefix(in_head);
        if matches!(self.arena.expr(lhs), Some(Expr::Error)) {
            return lhs;
        }

        loop {
            if BP_REL >= min_bp && self.at_kw(Keyword::Is) {
                self.bump();
                let negated = self.eat_kw(Keyword::Not).is_some();
                let ty = self.parse_type_union();
                let span = start.merge(self.prev_span());
                lhs = self.arena.alloc_expr(
                    Expr::Is {
                        expr: lhs,
                        negated,
                        ty,
                    },
                    span,
                );
                continue;
            }
            if BP_REL >= min_bp
                && self.at_kw(Keyword::Not)
                && self.peek_at(1) == TokenKind::Kw(Keyword::In)
            {
                self.bump();
                self.bump();
                let rhs = self.parse_pratt(BP_REL + 1, in_head);
                let span = start.merge(self.prev_span());
                lhs = self.arena.alloc_expr(
                    Expr::Binary {
                        op: BinOp::NotIn,
                        lhs,
                        rhs,
                    },
                    span,
                );
                continue;
            }
            if BP_REDUCE >= min_bp
                && self.at_kw(Keyword::With)
                && self.peek_at(1) == TokenKind::LBrace
            {
                lhs = self.parse_with_tail(start, lhs);
                continue;
            }
            if BP_RANGE >= min_bp
                && let Some(kind) = self.eat_range_op()
            {
                let end = match kind {
                    crate::ast::RangeKind::Open => None,
                    crate::ast::RangeKind::Below | crate::ast::RangeKind::Through => {
                        Some(self.parse_pratt(BP_RANGE + 1, in_head))
                    }
                };
                let span = start.merge(self.prev_span());
                lhs = self.arena.alloc_expr(
                    Expr::Range {
                        start: lhs,
                        kind,
                        end,
                    },
                    span,
                );
                continue;
            }
            if BP_INFIX >= min_bp
                && let TokenKind::Infix(op) = self.peek()
            {
                self.bump();
                let rhs = self.parse_pratt(BP_INFIX + 1, in_head);
                let span = start.merge(self.prev_span());
                lhs = self
                    .arena
                    .alloc_expr(Expr::InfixCall { op, lhs, rhs }, span);
                continue;
            }
            let Some((op, l_bp, r_bp)) = infix_bin_op(self.peek()) else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            self.bump();
            let rhs = self.parse_pratt(r_bp, in_head);
            let span = start.merge(self.prev_span());
            lhs = self.arena.alloc_expr(Expr::Binary { op, lhs, rhs }, span);
        }
        lhs
    }

    fn parse_with_tail(&mut self, start: zed_span::Span, base: ExprId) -> ExprId {
        self.bump(); // `with`
        let open_span = self.bump().span; // `{`
        let mut updates = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let u_start = self.current().span;
            let path = self.parse_path();
            if path.is_empty() || self.expect(TokenKind::Eq).is_none() {
                if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                }
                continue;
            }
            let value = self.parse_expr();
            let span = u_start.merge(self.prev_span());
            updates.push(FieldUpdate { path, value, span });
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", open_span, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::With { base, updates }, span)
    }

    fn parse_prefix(&mut self, in_head: bool) -> ExprId {
        let tok = self.current();
        match tok.kind {
            TokenKind::Minus => {
                self.bump();
                let operand = self.parse_pratt(BP_PREFIX, in_head);
                let span = tok.span.merge(self.prev_span());
                self.arena.alloc_expr(
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        operand,
                    },
                    span,
                )
            }
            TokenKind::Bang => {
                self.bump();
                let operand = self.parse_pratt(BP_PREFIX, in_head);
                let span = tok.span.merge(self.prev_span());
                self.arena.alloc_expr(
                    Expr::Unary {
                        op: UnaryOp::Not,
                        operand,
                    },
                    span,
                )
            }
            _ => self.parse_power(in_head),
        }
    }

    fn parse_power(&mut self, in_head: bool) -> ExprId {
        let start = self.current().span;
        let base = self.parse_postfix(in_head);
        if matches!(self.arena.expr(base), Some(Expr::Error)) {
            return base;
        }
        if self.eat(TokenKind::Caret).is_some() {
            // Right-associative: `a ^ b ^ c == a ^ (b ^ c)` and `2 ^ -1 == 2 ^ (-1)`.
            let exp = self.parse_prefix(in_head);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_expr(
                Expr::Binary {
                    op: BinOp::Pow,
                    lhs: base,
                    rhs: exp,
                },
                span,
            );
        }
        base
    }

    fn parse_postfix(&mut self, in_head: bool) -> ExprId {
        let start = self.current().span;
        let mut cur = self.parse_primary(in_head);
        if matches!(self.arena.expr(cur), Some(Expr::Error)) {
            return cur;
        }
        loop {
            match self.peek() {
                TokenKind::LParen => {
                    let args = self.parse_call_args();
                    let span = start.merge(self.prev_span());
                    cur = self
                        .arena
                        .alloc_expr(Expr::Call { callee: cur, args }, span);
                }
                TokenKind::LBracket => {
                    self.bump();
                    let index = self.parse_expr();
                    self.expect(TokenKind::RBracket);
                    let span = start.merge(self.prev_span());
                    cur = self.arena.alloc_expr(
                        Expr::Index {
                            receiver: cur,
                            index,
                        },
                        span,
                    );
                }
                TokenKind::Dot => {
                    self.bump();
                    let Some((field, _)) = self.expect_ident("field or method name") else {
                        break;
                    };
                    if self.at(TokenKind::LParen) {
                        let args = self.parse_call_args();
                        let span = start.merge(self.prev_span());
                        cur = self.arena.alloc_expr(
                            Expr::MethodCall {
                                receiver: cur,
                                method: field,
                                args,
                            },
                            span,
                        );
                    } else {
                        let span = start.merge(self.prev_span());
                        cur = self.arena.alloc_expr(
                            Expr::Field {
                                receiver: cur,
                                field,
                            },
                            span,
                        );
                    }
                }
                TokenKind::QuestionDot => {
                    self.bump();
                    let Some((field, _)) = self.expect_ident("field name after `?.`") else {
                        break;
                    };
                    let span = start.merge(self.prev_span());
                    cur = self.arena.alloc_expr(
                        Expr::SafeField {
                            receiver: cur,
                            field,
                        },
                        span,
                    );
                }
                TokenKind::ColonColon => {
                    self.bump();
                    let Some((facet, _)) = self.expect_ident("facet name after `::`") else {
                        break;
                    };
                    let span = start.merge(self.prev_span());
                    cur = self.arena.alloc_expr(
                        Expr::ReadFacet {
                            receiver: cur,
                            facet,
                        },
                        span,
                    );
                }
                _ => break,
            }
        }
        cur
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
}

pub(crate) enum BlockItem {
    Stmt(crate::ast::StmtId),
    Tail(ExprId),
}

fn infix_bin_op(kind: TokenKind) -> Option<(BinOp, u8, u8)> {
    match kind {
        TokenKind::PipePipe => Some((BinOp::Or, BP_OR, BP_OR + 1)),
        TokenKind::AmpAmp => Some((BinOp::And, BP_AND, BP_AND + 1)),
        TokenKind::EqEq => Some((BinOp::Eq, BP_EQ, BP_EQ + 1)),
        TokenKind::NotEq => Some((BinOp::Ne, BP_EQ, BP_EQ + 1)),
        TokenKind::Lt => Some((BinOp::Lt, BP_REL, BP_REL + 1)),
        TokenKind::Le => Some((BinOp::Le, BP_REL, BP_REL + 1)),
        TokenKind::Gt => Some((BinOp::Gt, BP_REL, BP_REL + 1)),
        TokenKind::Ge => Some((BinOp::Ge, BP_REL, BP_REL + 1)),
        TokenKind::Kw(Keyword::In) => Some((BinOp::In, BP_REL, BP_REL + 1)),
        TokenKind::Reduce => Some((BinOp::Reduce, BP_REDUCE, BP_REDUCE + 1)),
        TokenKind::Plus => Some((BinOp::Add, BP_ADD, BP_ADD + 1)),
        TokenKind::Minus => Some((BinOp::Sub, BP_ADD, BP_ADD + 1)),
        TokenKind::PlusPlus => Some((BinOp::Concat, BP_ADD, BP_ADD + 1)),
        TokenKind::Star => Some((BinOp::Mul, BP_MUL, BP_MUL + 1)),
        TokenKind::Slash => Some((BinOp::Div, BP_MUL, BP_MUL + 1)),
        TokenKind::Kw(Keyword::Div) => Some((BinOp::IntDiv, BP_MUL, BP_MUL + 1)),
        TokenKind::Kw(Keyword::Mod) => Some((BinOp::Mod, BP_MUL, BP_MUL + 1)),
        _ => None,
    }
}
