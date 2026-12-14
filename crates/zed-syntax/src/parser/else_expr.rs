//! Single-`else` failure-clause parser supporting single-arm (`e else #a -> 1`),
//! comma-separated multi-arm (`e else #a -> 1, #b -> 2` outside unparenthesized
//! `match` arms), and braced multi-arm (`e else { #a -> 1, #b -> 2 }` everywhere),
//! while rejecting chained `else ... else ...` with `E_SYNTAX_CHAINED_ELSE`.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ast::{ElseArm, Expr, ExprId};
use crate::parser::Parser;
use crate::parser::expr::BP_OR;
use crate::token::{Keyword, SyntaxError, TokenKind};

impl Parser<'_> {
    #[inline(never)]
    pub(crate) fn parse_else_tails(&mut self, start: Span, base: ExprId, in_head: bool) -> ExprId {
        if in_head && self.peek_at(1) == TokenKind::LBrace {
            return base;
        }
        let mut arms = Vec::new();
        let first_else = self.bump().span; // `else`
        self.parse_one_else_clause(first_else, in_head, &mut arms);
        while self.at_kw(Keyword::Else) {
            if in_head && self.peek_at(1) == TokenKind::LBrace {
                break;
            }
            let chained_else = self.bump().span;
            self.parse_one_else_clause(chained_else, in_head, &mut arms);
            let err_span = chained_else.merge(self.prev_span());
            self.errors.push(SyntaxError::ChainedElse {
                else_span: chained_else,
                span: err_span,
            });
            self.last_error_pos = Some(self.pos);
        }
        if arms.is_empty() {
            return base;
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_expr(Expr::Else { expr: base, arms }, span)
    }

    fn parse_one_else_clause(&mut self, else_span: Span, in_head: bool, arms: &mut Vec<ElseArm>) {
        if !in_head
            && self.at(TokenKind::LBrace)
            && self.else_pattern_arrow_end_at(self.pos + 1).is_some()
        {
            self.parse_braced_else_arms(else_span, arms);
            return;
        }
        if self.else_pattern_arrow_end_at(self.pos).is_some() {
            let first = self.parse_else_pat_arm(else_span, in_head);
            arms.push(first);
            while !self.in_match_arm
                && self.at(TokenKind::Comma)
                && self.else_pattern_arrow_end_at(self.pos + 1).is_some()
            {
                self.bump(); // `,`
                let arm_start = self.current().span;
                let next = self.parse_else_pat_arm(arm_start, in_head);
                arms.push(next);
            }
            return;
        }
        if matches!(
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
            return;
        }
        let body_start = self.current().span;
        let insert_pat_at = Span::new(body_start.file, body_start.start, body_start.start);
        let body = self.parse_else_body(in_head);
        let span = else_span.merge(self.prev_span());
        self.push_error(SyntaxError::BareElse {
            else_span,
            insert_pat_at,
            span,
        });
        arms.push(ElseArm {
            pat: None,
            body,
            span,
        });
    }

    fn parse_braced_else_arms(&mut self, else_span: Span, arms: &mut Vec<ElseArm>) {
        let open_span = self.bump().span; // `{`
        let base_len = arms.len();
        self.with_delim_match_arm(|this| {
            while !this.at(TokenKind::RBrace) && !this.at_eof() {
                let err_before = this.errors.len();
                let arm_start = if arms.len() == base_len {
                    else_span
                } else {
                    this.current().span
                };
                if this.else_pattern_arrow_end_at(this.pos).is_some() {
                    let arm = this.parse_else_pat_arm(arm_start, false);
                    arms.push(arm);
                } else {
                    let pat = this.parse_pat();
                    if this.expect(TokenKind::Arrow).is_none() {
                        if !this.sync_to_delim_item(TokenKind::RBrace) {
                            break;
                        }
                        continue;
                    }
                    let body = this.parse_else_body(false);
                    let span = arm_start.merge(this.prev_span());
                    arms.push(ElseArm {
                        pat: Some(pat),
                        body,
                        span,
                    });
                }
                if !this.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                    break;
                }
            }
        });
        self.expect_close("{", open_span, TokenKind::RBrace);
    }

    fn parse_else_pat_arm(&mut self, arm_start: Span, in_head: bool) -> ElseArm {
        let pat = self.parse_pat();
        self.expect(TokenKind::Arrow);
        let body = self.parse_else_body(in_head);
        let span = arm_start.merge(self.prev_span());
        ElseArm {
            pat: Some(pat),
            body,
            span,
        }
    }

    fn parse_else_body(&mut self, in_head: bool) -> ExprId {
        if !in_head && self.at(TokenKind::LBrace) {
            self.parse_body_block(false)
        } else {
            self.parse_pratt(BP_OR, in_head)
        }
    }

    /// If `tokens[pos..]` starts a valid `else` failure-arm pattern followed by `->`
    /// (`_ ->`, `#_ ->`, `#tag ->`, `#tag(...) ->`, or `(...) ->`), returns the token
    /// index immediately after `->`.
    pub(crate) fn else_pattern_arrow_end_at(&self, pos: usize) -> Option<usize> {
        match self.tokens.get(pos).map(|t| t.kind)? {
            TokenKind::Underscore | TokenKind::WildAtom => {
                (self.tokens.get(pos + 1).map(|t| t.kind) == Some(TokenKind::Arrow))
                    .then_some(pos + 2)
            }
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
}
