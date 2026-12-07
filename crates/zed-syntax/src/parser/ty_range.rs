//! Bracket range and comma-separated multi-interval integer type refinement
//! parser (`design/04-type-system-and-verification/01-set-theoretic-types.md §1.2`).

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ast::{ExprId, RangeKind, Type, TypeId};
use crate::parser::Parser;
use crate::token::TokenKind;

struct BracketRangeItem {
    low: Option<ExprId>,
    kind: RangeKind,
    high: Option<ExprId>,
    span: Span,
}

impl Parser<'_> {
    /// Parses `[r]` or comma-separated multi-interval integer unions `[r1, r2, ...]`
    /// following a primary type `base`, after the opening `[` has been consumed.
    pub(super) fn parse_bracket_range_refinement(&mut self, start: Span, base: TypeId) -> TypeId {
        let mut items = Vec::new();
        loop {
            let item_start = self.current().span;
            let low = if self.eat(TokenKind::Underscore).is_some() {
                None
            } else {
                Some(self.parse_additive_expr())
            };
            let (kind, high) = self.parse_bracket_range_tail(low);
            let item_span = item_start.merge(self.prev_span());
            items.push(BracketRangeItem {
                low,
                kind,
                high,
                span: item_span,
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
            if self.at(TokenKind::RBracket) || self.at_eof() {
                break;
            }
        }
        self.expect(TokenKind::RBracket);
        let full_span = start.merge(self.prev_span());
        if items.len() == 1 {
            let it = &items[0];
            return self.arena.alloc_type(
                Type::Range {
                    base,
                    low: it.low,
                    kind: it.kind,
                    high: it.high,
                },
                full_span,
            );
        }
        let mut union_members = Vec::with_capacity(items.len());
        for it in items {
            let member = self.arena.alloc_type(
                Type::Range {
                    base,
                    low: it.low,
                    kind: it.kind,
                    high: it.high,
                },
                it.span,
            );
            union_members.push(member);
        }
        self.arena.alloc_type(Type::Or(union_members), full_span)
    }

    fn parse_bracket_range_tail(&mut self, low: Option<ExprId>) -> (RangeKind, Option<ExprId>) {
        if self.eat(TokenKind::DotDotLt).is_some() {
            let high = self.parse_bracket_range_high();
            (RangeKind::Below, high)
        } else if self.eat(TokenKind::DotDotEq).is_some() {
            let high = self.parse_bracket_range_high();
            (RangeKind::Through, high)
        } else if self.eat(TokenKind::DotDot).is_some() {
            (RangeKind::Open, None)
        } else if low.is_some() && (self.at(TokenKind::Comma) || self.at(TokenKind::RBracket)) {
            (RangeKind::Through, low)
        } else {
            let found = self.current();
            self.error_unexpected("range operator (`..=`, `..<`, or `..`)", found);
            (RangeKind::Open, None)
        }
    }

    fn parse_bracket_range_high(&mut self) -> Option<ExprId> {
        if self.eat(TokenKind::Underscore).is_some() {
            None
        } else {
            Some(self.parse_additive_expr())
        }
    }
}
