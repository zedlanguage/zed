//! Pratt expression parser matching Zed's exact operator precedence
//! (`zed/grammar/syntax.peg:112-236`), including lambdas, `else` failure tails,
//! `~infix~` calls, UFCS method calls, and `with` updates.

use zed_span::Span;

use crate::ast::{BinOp, ElseArm, Expr, ExprId, ParBoolOp, Param, RangeKind, UnaryOp};
use crate::parser::Parser;
use crate::token::{Keyword, SyntaxError, TokenKind};

/// Operator binding powers (higher binds tighter).
pub(crate) const BP_OR: u8 = 2;
const BP_AND: u8 = 4;
const BP_EQ: u8 = 6;
const BP_REL: u8 = 8;
pub(crate) const BP_REDUCE: u8 = 10;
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
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, self.current().span);
        }
        let id = self.parse_expr12(true);
        self.leave_depth();
        id
    }

    /// Parses an additive-or-tighter expression (used for type range bounds
    /// like `int[0..=n - 1]`).
    pub(crate) fn parse_additive_expr(&mut self) -> ExprId {
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, self.current().span);
        }
        let id = self.parse_pratt(BP_ADD, false);
        self.leave_depth();
        id
    }

    pub(crate) fn parse_expr_ctx(&mut self, in_head: bool) -> ExprId {
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, self.current().span);
        }
        let id = if let Some(lambda) = self.try_parse_lambda() {
            lambda
        } else {
            self.parse_expr12(in_head)
        };
        self.leave_depth();
        id
    }

    /// Parses `Expr12` (`Or` with zero or more chained `else` failure tails).
    pub(crate) fn parse_expr12(&mut self, in_head: bool) -> ExprId {
        let start = self.current().span;
        let base = self.parse_pratt(BP_OR, in_head);
        if !self.at_kw(Keyword::Else) {
            return base;
        }
        self.parse_else_tails(start, base, in_head)
    }

    #[inline(never)]
    fn parse_else_tails(&mut self, start: Span, base: ExprId, in_head: bool) -> ExprId {
        let mut arms = Vec::new();
        while self.at_kw(Keyword::Else) {
            if in_head && self.peek_at(1) == TokenKind::LBrace {
                break;
            }
            let arm_start = self.bump().span; // `else`
            let (pat, body) = if self.else_pattern_arrow_end_at(self.pos).is_some() {
                let pat = self.parse_pat();
                self.expect(TokenKind::Arrow);
                let body = self.parse_else_body(in_head);
                (Some(pat), body)
            } else if matches!(
                self.peek(),
                TokenKind::Eof
                    | TokenKind::Semi
                    | TokenKind::Comma
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
            ) {
                let tok = self.current();
                self.error_unexpected("failure pattern (`#atom ->` or `_ ->`)", tok);
                break;
            } else {
                let body_start = self.current().span;
                let insert_pat_at =
                    zed_span::Span::new(body_start.file, body_start.start, body_start.start);
                let body = self.parse_else_body(in_head);
                let err_span = arm_start.merge(self.prev_span());
                self.push_error(crate::token::SyntaxError::BareElse {
                    else_span: arm_start,
                    insert_pat_at,
                    span: err_span,
                });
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
            self.parse_body_block(false)
        } else {
            self.parse_pratt(BP_OR, in_head)
        }
    }

    /// If `tokens[pos..]` starts a valid `else` failure-arm pattern followed by `->`
    /// (`_ ->`, `#tag ->`, `#tag(...) ->`, or `(...) ->`), returns the token index
    /// immediately after `->`.
    pub(crate) fn else_pattern_arrow_end_at(&self, pos: usize) -> Option<usize> {
        match self.tokens.get(pos).map(|t| t.kind)? {
            TokenKind::Underscore => (self.tokens.get(pos + 1).map(|t| t.kind)
                == Some(TokenKind::Arrow))
            .then_some(pos + 2),
            TokenKind::Atom(_) => {
                if self.tokens.get(pos + 1).map(|t| t.kind) == Some(TokenKind::Arrow) {
                    return Some(pos + 2);
                }
                if self.tokens.get(pos + 1).map(|t| t.kind) == Some(TokenKind::LParen)
                    && let Some(close) = self.find_matching_paren(pos + 1)
                    && self.tokens.get(close + 1).map(|t| t.kind) == Some(TokenKind::Arrow)
                {
                    return Some(close + 2);
                }
                None
            }
            TokenKind::LParen => {
                let close = self.find_matching_paren(pos)?;
                (self.tokens.get(close + 1).map(|t| t.kind) == Some(TokenKind::Arrow))
                    .then_some(close + 2)
            }
            _ => None,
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
            let (params, param_pats) = self.parse_param_list();
            self.bump(); // `->`
            let body = self.parse_lambda_body();
            let span = start.merge(self.prev_span());
            let id = self.arena.alloc_expr(Expr::Lambda { params, body }, span);
            self.attach_expr_param_pats(id, &param_pats);
            return Some(id);
        }
        None
    }

    pub(crate) fn parse_lambda_body(&mut self) -> ExprId {
        if self.at(TokenKind::LBrace) {
            self.parse_body_block(false)
        } else {
            self.parse_expr_ctx(false)
        }
    }

    fn check_non_assoc(
        &mut self,
        last_non_assoc: Option<u8>,
        tier_bp: u8,
        op: &'static str,
        span: Span,
    ) {
        if last_non_assoc == Some(tier_bp) {
            self.push_error(SyntaxError::NonAssociativeOp { op, span });
        }
    }

    pub(crate) fn parse_pratt(&mut self, min_bp: u8, in_head: bool) -> ExprId {
        let start = self.current().span;
        let mut lhs = self.parse_prefix(in_head);
        if matches!(self.arena.expr(lhs), Some(Expr::Error)) {
            return lhs;
        }
        let mut max_next_bp = u8::MAX;
        let mut last_non_assoc: Option<u8> = None;
        let mut last_bool: Option<(u8, bool, ExprId)> = None;

        loop {
            if let Some((op, tier_bp)) = par_bool_op(self.peek())
                && tier_bp >= min_bp
                && tier_bp <= max_next_bp
            {
                let (next_lhs, last_rhs) =
                    self.parse_par_bool_tail(start, lhs, op, tier_bp, in_head, last_bool);
                lhs = next_lhs;
                max_next_bp = tier_bp;
                last_non_assoc = None;
                last_bool = Some((tier_bp, true, last_rhs));
                continue;
            }
            if let Some((next_lhs, tier_bp, non_assoc)) = self.try_parse_special_infix(
                start,
                lhs,
                min_bp,
                max_next_bp,
                in_head,
                last_non_assoc,
            ) {
                lhs = next_lhs;
                max_next_bp = tier_bp;
                last_non_assoc = non_assoc;
                last_bool = None;
                continue;
            }
            let Some((op, l_bp, r_bp)) = infix_bin_op(self.peek()) else {
                break;
            };
            if l_bp < min_bp || l_bp > max_next_bp {
                break;
            }
            let op_tok = self.bump();
            if matches!(l_bp, BP_EQ | BP_REL) {
                self.check_non_assoc(last_non_assoc, l_bp, op.as_str(), op_tok.span);
                last_non_assoc = Some(l_bp);
            } else {
                last_non_assoc = None;
            }
            max_next_bp = l_bp;
            let rhs = self.parse_pratt(r_bp, in_head);
            if matches!(l_bp, BP_OR | BP_AND) {
                if let Some((prev_bp, true, prev_rhs)) = last_bool
                    && prev_bp == l_bp
                {
                    let (combined, last_seq_rhs) = self.parse_mixed_seq_bool_tail(
                        start,
                        lhs,
                        prev_rhs,
                        rhs,
                        op,
                        r_bp,
                        in_head,
                        op_tok.span,
                    );
                    last_bool = Some((l_bp, false, last_seq_rhs));
                    lhs = combined;
                    continue;
                }
                last_bool = Some((l_bp, false, rhs));
            } else {
                last_bool = None;
            }
            lhs = self
                .arena
                .alloc_expr(Expr::Binary { op, lhs, rhs }, start.merge(self.prev_span()));
        }
        lhs
    }

    fn try_parse_special_infix(
        &mut self,
        start: Span,
        lhs: ExprId,
        min_bp: u8,
        max_next_bp: u8,
        in_head: bool,
        last_non_assoc: Option<u8>,
    ) -> Option<(ExprId, u8, Option<u8>)> {
        if BP_REL >= min_bp && BP_REL <= max_next_bp {
            if self.at_kw(Keyword::Is) {
                let next = self.parse_is_tail(start, lhs, last_non_assoc);
                return Some((next, BP_REL, Some(BP_REL)));
            }
            if self.at_kw(Keyword::Not) && self.peek_at(1) == TokenKind::Kw(Keyword::In) {
                let op_span = self.bump().span.merge(self.bump().span);
                self.check_non_assoc(last_non_assoc, BP_REL, "not in", op_span);
                let rhs = self.parse_pratt(BP_REL + 1, in_head);
                let next = self.arena.alloc_expr(
                    Expr::Binary {
                        op: BinOp::NotIn,
                        lhs,
                        rhs,
                    },
                    start.merge(self.prev_span()),
                );
                return Some((next, BP_REL, Some(BP_REL)));
            }
        }
        if BP_REDUCE >= min_bp && BP_REDUCE <= max_next_bp {
            if self.at_kw(Keyword::With) && self.peek_at(1) == TokenKind::LBrace {
                return Some((self.parse_with_tail(start, lhs), BP_REDUCE, None));
            }
            if self.at_kw(Keyword::With)
                && matches!(self.peek_at(1), TokenKind::Ident(_))
                && self.peek_at(2) == TokenKind::LParen
            {
                return Some((self.parse_with_facet_tail(start, lhs), BP_REDUCE, None));
            }
            if self.at_kw(Keyword::Without) {
                return Some((self.parse_without_tail(start, lhs), BP_REDUCE, None));
            }
            if self.at_kw(Keyword::As) {
                return Some((self.parse_remap_tail(start, lhs, in_head), BP_REDUCE, None));
            }
            if self.eat(TokenKind::Reduce).is_some() {
                let rhs = self.parse_postfix(in_head);
                let next = self.arena.alloc_expr(
                    Expr::Binary {
                        op: BinOp::Reduce,
                        lhs,
                        rhs,
                    },
                    start.merge(self.prev_span()),
                );
                return Some((next, BP_REDUCE, None));
            }
        }
        if BP_RANGE >= min_bp
            && BP_RANGE <= max_next_bp
            && let Some(next) = self.try_parse_range_tail(start, lhs, in_head, last_non_assoc)
        {
            return Some((next, BP_RANGE, Some(BP_RANGE)));
        }
        if BP_INFIX >= min_bp
            && BP_INFIX <= max_next_bp
            && let TokenKind::Infix(op) = self.peek()
        {
            self.bump();
            let rhs = self.parse_pratt(BP_INFIX + 1, in_head);
            let next = self.arena.alloc_expr(
                Expr::InfixCall { op, lhs, rhs },
                start.merge(self.prev_span()),
            );
            return Some((next, BP_INFIX, None));
        }
        None
    }

    fn parse_is_tail(&mut self, start: Span, lhs: ExprId, last_non_assoc: Option<u8>) -> ExprId {
        let op_tok = self.bump();
        let negated = self.eat_kw(Keyword::Not).is_some();
        let op_name = if negated { "is not" } else { "is" };
        self.check_non_assoc(last_non_assoc, BP_REL, op_name, op_tok.span);
        let ty = self.parse_type_union();
        self.arena.alloc_expr(
            Expr::Is {
                expr: lhs,
                negated,
                ty,
            },
            start.merge(self.prev_span()),
        )
    }

    fn try_parse_range_tail(
        &mut self,
        start: Span,
        lhs: ExprId,
        in_head: bool,
        last_non_assoc: Option<u8>,
    ) -> Option<ExprId> {
        let op_span = self.current().span;
        let kind = self.eat_range_op()?;
        self.check_non_assoc(last_non_assoc, BP_RANGE, kind.as_str(), op_span);
        let end = match kind {
            RangeKind::Open => None,
            RangeKind::Below | RangeKind::Through => Some(self.parse_pratt(BP_RANGE + 1, in_head)),
        };
        let span = start.merge(self.prev_span());
        Some(self.arena.alloc_expr(
            Expr::Range {
                start: lhs,
                kind,
                end,
            },
            span,
        ))
    }

    fn parse_prefix(&mut self, in_head: bool) -> ExprId {
        let tok = self.current();
        if matches!(tok.kind, TokenKind::Annot(_)) {
            return self.parse_annot_expr(tok.span, BP_OR, in_head);
        }
        let op = match tok.kind {
            TokenKind::Minus => UnaryOp::Neg,
            TokenKind::Bang => UnaryOp::Not,
            _ => return self.parse_power(in_head),
        };
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, tok.span);
        }
        self.bump();
        let operand = self.parse_pratt(BP_PREFIX, in_head);
        self.leave_depth();
        let span = tok.span.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Unary { op, operand }, span)
    }

    fn parse_power(&mut self, in_head: bool) -> ExprId {
        let start = self.current().span;
        let base = self.parse_postfix(in_head);
        if matches!(self.arena.expr(base), Some(Expr::Error)) {
            return base;
        }
        if self.eat(TokenKind::Caret).is_some() {
            if !self.enter_depth() {
                return self.arena.alloc_expr(Expr::Error, self.current().span);
            }
            // Right-associative: `a ^ b ^ c == a ^ (b ^ c)` and `2 ^ -1 == 2 ^ (-1)`.
            let exp = self.parse_prefix(in_head);
            self.leave_depth();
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
}

pub(crate) enum BlockItem {
    Stmt(crate::ast::StmtId),
    Tail(ExprId),
}

pub(crate) fn par_bool_op(kind: TokenKind) -> Option<(ParBoolOp, u8)> {
    match kind {
        TokenKind::PipePipePipe => Some((ParBoolOp::Or, BP_OR)),
        TokenKind::AmpAmpAmp => Some((ParBoolOp::And, BP_AND)),
        _ => None,
    }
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
