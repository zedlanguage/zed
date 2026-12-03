//! Postfix suffix and `with` record-update expression parsing (`syntax.peg:145,166-189`).

use zed_span::Span;

use crate::ast::{Expr, ExprId, FieldUpdate};
use crate::parser::Parser;
use crate::token::TokenKind;

impl Parser<'_> {
    pub(crate) fn parse_with_tail(&mut self, start: Span, base: ExprId) -> ExprId {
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
        let with_expr = self.arena.alloc_expr(Expr::With { base, updates }, span);
        self.parse_postfix_suffixes(start, with_expr)
    }

    pub(crate) fn parse_postfix(&mut self, in_head: bool) -> ExprId {
        let start = self.current().span;
        let cur = self.parse_primary(in_head);
        if matches!(self.arena.expr(cur), Some(Expr::Error)) {
            return cur;
        }
        self.parse_postfix_suffixes(start, cur)
    }

    pub(crate) fn parse_postfix_suffixes(&mut self, start: Span, mut cur: ExprId) -> ExprId {
        loop {
            match self.peek() {
                TokenKind::LParen => {
                    let (args, sort_dirs) = self.parse_call_args();
                    let span = start.merge(self.prev_span());
                    let call_id = self
                        .arena
                        .alloc_expr(Expr::Call { callee: cur, args }, span);
                    self.attach_call_sort_dirs(call_id, &sort_dirs);
                    cur = call_id;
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
                    let Some(next) = self.parse_dot_suffix(start, cur) else {
                        break;
                    };
                    cur = next;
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
                TokenKind::StarDot => {
                    let Some(next) = self.parse_mut_method_suffix(start, cur) else {
                        break;
                    };
                    cur = next;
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

    fn parse_dot_suffix(&mut self, start: Span, receiver: ExprId) -> Option<ExprId> {
        self.bump();
        let (field, _) = self.expect_ident("field or method name")?;
        let next = if self.at(TokenKind::LParen) {
            let (args, sort_dirs) = self.parse_call_args();
            let span = start.merge(self.prev_span());
            let id = self.arena.alloc_expr(
                Expr::MethodCall {
                    receiver,
                    method: field,
                    args,
                },
                span,
            );
            self.attach_call_sort_dirs(id, &sort_dirs);
            id
        } else {
            let span = start.merge(self.prev_span());
            self.arena.alloc_expr(Expr::Field { receiver, field }, span)
        };
        Some(next)
    }
}
