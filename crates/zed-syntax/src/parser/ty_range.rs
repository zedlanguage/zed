//! Bracket range, comparison, float-class, measure, and parenthesized `where`
//! type refinement parser (`design/04-type-system-and-verification/01-set-theoretic-types.md §1.2`).

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ast::{
    BracketRefineItem, ExprId, FloatClass, MeasureConstraint, RangeKind, RefineCmpOp,
    RefineMeasure, Type, TypeId, TypeWhereRefine,
};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses `[r]` or comma-separated refinements `[r1, r2, ...]` following a
    /// primary type `base`, after the opening `[` has been consumed.
    ///
    /// Pure numeric ranges and multi-interval integer lists continue to build
    /// `Type::Range` / `Type::Or(Type::Range...)` unchanged; open comparisons,
    /// named-binder comparisons, semantic `[finite]`, and measure refinements
    /// (`len`, `card`, `num`, `den`) attach structured [`BracketRefineItem`]s.
    pub(super) fn parse_bracket_range_refinement(&mut self, start: Span, base: TypeId) -> TypeId {
        let mut items = Vec::new();
        loop {
            items.push(self.parse_single_bracket_item());
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
            if self.at(TokenKind::RBracket) || self.at_eof() {
                break;
            }
        }
        self.expect(TokenKind::RBracket);
        let full_span = start.merge(self.prev_span());
        if items
            .iter()
            .all(|it| matches!(it, BracketRefineItem::Range { .. }))
        {
            return self.build_plain_range_type(base, &items, full_span);
        }
        self.arena.push_type_bracket_refine(base, items);
        self.arena.set_type_span(base, full_span);
        base
    }

    /// Parses a parenthesized predicate refinement `(s: Utf8String where !s.contains("\n"))`
    /// after the opening `(` has been consumed and `Ident :` lookahead succeeded.
    pub(super) fn parse_paren_where_type(&mut self, start: Span) -> TypeId {
        let Some((binder, _)) = self.expect_ident("refinement binder name") else {
            self.expect_close("(", start, TokenKind::RParen);
            return self.arena.alloc_type(Type::Error, start);
        };
        let _ = self.expect(TokenKind::Colon);
        let base = self.parse_arrow_type();
        self.parse_type_facets(base);
        if self.eat_ident_word("where") {
            let pred = self.parse_head_expr();
            if self.at_kw(Keyword::For) {
                self.parse_type_bounds(base);
            }
            self.expect_close("(", start, TokenKind::RParen);
            let full_span = start.merge(self.prev_span());
            self.arena.push_type_where_refine(
                base,
                TypeWhereRefine {
                    binder: Some(binder),
                    pred,
                    span: full_span,
                },
            );
            self.arena.set_type_span(base, full_span);
            return base;
        }
        let found = self.current();
        self.error_unexpected("`where` predicate in parenthesized refinement type", found);
        self.expect_close("(", start, TokenKind::RParen);
        base
    }

    /// Parses an optional trailing `TypeWhere` (`where Expr12`) clause on `ty`.
    pub(super) fn parse_trailing_type_where(&mut self, ty: TypeId) {
        if !self.eat_ident_word("where") {
            return;
        }
        let pred = self.parse_head_expr();
        let fallback = self.prev_span();
        let base_span = self.arena.type_span(ty).unwrap_or(fallback);
        let full_span = base_span.merge(self.prev_span());
        self.arena.push_type_where_refine(
            ty,
            TypeWhereRefine {
                binder: None,
                pred,
                span: full_span,
            },
        );
        self.arena.set_type_span(ty, full_span);
    }

    fn parse_single_bracket_item(&mut self) -> BracketRefineItem {
        let item_start = self.current().span;
        if let Some(op) = self.eat_refine_cmp_op() {
            let rhs = self.parse_additive_expr();
            return BracketRefineItem::Cmp {
                binder: None,
                op,
                rhs,
                span: item_start.merge(self.prev_span()),
            };
        }
        if matches!(self.peek(), TokenKind::Ident(_))
            && let Some(item) = self.try_parse_ident_bracket_item(item_start)
        {
            return item;
        }
        let (low, kind, high) = self.parse_range_item_bounds();
        BracketRefineItem::Range {
            low,
            kind,
            high,
            span: item_start.merge(self.prev_span()),
        }
    }

    fn try_parse_ident_bracket_item(&mut self, item_start: Span) -> Option<BracketRefineItem> {
        let next = self.peek_at(1);
        let word = self.slice(item_start);
        if Self::token_to_refine_cmp(next).is_some() {
            let (sym, _) = self.expect_ident("refinement identifier")?;
            let op = self.eat_refine_cmp_op()?;
            let rhs = self.parse_additive_expr();
            let span = item_start.merge(self.prev_span());
            if let Some(measure) = RefineMeasure::from_name(word) {
                return Some(BracketRefineItem::Measure {
                    measure,
                    constraint: MeasureConstraint::Cmp { op, rhs },
                    span,
                });
            }
            return Some(BracketRefineItem::Cmp {
                binder: Some(sym),
                op,
                rhs,
                span,
            });
        }
        if let Some(measure) = RefineMeasure::from_name(word)
            && Self::starts_measure_range(next)
        {
            self.bump();
            let (low, kind, high) = self.parse_range_item_bounds();
            return Some(BracketRefineItem::Measure {
                measure,
                constraint: MeasureConstraint::Range { low, kind, high },
                span: item_start.merge(self.prev_span()),
            });
        }
        if matches!(next, TokenKind::Comma | TokenKind::RBracket) {
            let (sym, _) = self.expect_ident("refinement keyword")?;
            let span = item_start.merge(self.prev_span());
            if word == "finite" {
                return Some(BracketRefineItem::FloatClass {
                    class: FloatClass::Finite,
                    span,
                });
            }
            return Some(BracketRefineItem::UnknownWord { name: sym, span });
        }
        None
    }

    fn starts_measure_range(next: TokenKind) -> bool {
        matches!(
            next,
            TokenKind::Underscore
                | TokenKind::IntLit
                | TokenKind::FloatLit
                | TokenKind::RatLit
                | TokenKind::Minus
                | TokenKind::LParen
                | TokenKind::Ident(_)
        )
    }

    fn token_to_refine_cmp(kind: TokenKind) -> Option<RefineCmpOp> {
        match kind {
            TokenKind::Lt => Some(RefineCmpOp::Lt),
            TokenKind::Le => Some(RefineCmpOp::Le),
            TokenKind::Gt => Some(RefineCmpOp::Gt),
            TokenKind::Ge => Some(RefineCmpOp::Ge),
            TokenKind::EqEq => Some(RefineCmpOp::Eq),
            _ => None,
        }
    }

    fn eat_refine_cmp_op(&mut self) -> Option<RefineCmpOp> {
        let op = Self::token_to_refine_cmp(self.peek())?;
        self.bump();
        Some(op)
    }

    fn parse_range_item_bounds(&mut self) -> (Option<ExprId>, RangeKind, Option<ExprId>) {
        let low = if self.eat(TokenKind::Underscore).is_some() {
            None
        } else {
            Some(self.parse_additive_expr())
        };
        let (kind, high) = self.parse_bracket_range_tail(low);
        (low, kind, high)
    }

    fn build_plain_range_type(
        &mut self,
        base: TypeId,
        items: &[BracketRefineItem],
        full_span: Span,
    ) -> TypeId {
        if let [
            BracketRefineItem::Range {
                low, kind, high, ..
            },
        ] = items
        {
            return self.arena.alloc_type(
                Type::Range {
                    base,
                    low: *low,
                    kind: *kind,
                    high: *high,
                },
                full_span,
            );
        }
        let mut union_members = Vec::with_capacity(items.len());
        for item in items {
            if let BracketRefineItem::Range {
                low,
                kind,
                high,
                span,
            } = *item
            {
                let member = self.arena.alloc_type(
                    Type::Range {
                        base,
                        low,
                        kind,
                        high,
                    },
                    span,
                );
                union_members.push(member);
            }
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
