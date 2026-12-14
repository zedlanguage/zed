//! Parser for calculus-register `as`/`into` collection remapping
//! (`m as k1 -> k2 -> v into e1 -> e2 -> v' [>< op]` and parenthesized
//! `m as (k1 -> k2 -> v) into (e1 -> e2 -> v')`, `R3-02a`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use crate::ast::{BinOp, Expr, ExprId, RemapBinder, RemapClause, RemapOutLevel};
use crate::parser::Parser;
use crate::parser::expr::BP_REDUCE;
use crate::token::{Keyword, TokenKind};

struct ParsedRemapOut {
    keys: Vec<RemapOutLevel>,
    tupled: bool,
    val_label: Option<SymId>,
    val: ExprId,
    reducer: Option<ExprId>,
    into_paren: bool,
}

impl Parser<'_> {
    /// Parses `as <in_pattern> into <out_pattern>` at `BP_REDUCE` precedence.
    pub(crate) fn parse_remap_tail(
        &mut self,
        start: Span,
        source: ExprId,
        in_head: bool,
    ) -> ExprId {
        if !self.enter_depth() {
            let err_span = self.current().span;
            self.bump();
            return self.arena.alloc_expr(Expr::Error, err_span);
        }
        self.bump(); // `as`
        let Some((key_binders, input_tupled, val_binder)) = self.parse_remap_in_clause() else {
            self.leave_depth();
            return self
                .arena
                .alloc_expr(Expr::Error, start.merge(self.prev_span()));
        };
        if self
            .expect_kw(Keyword::Into, "`into` after `as` remap pattern")
            .is_none()
        {
            self.leave_depth();
            return self
                .arena
                .alloc_expr(Expr::Error, start.merge(self.prev_span()));
        }
        let Some(out) = self.parse_remap_out_clause(in_head) else {
            self.leave_depth();
            return self
                .arena
                .alloc_expr(Expr::Error, start.merge(self.prev_span()));
        };
        self.leave_depth();
        let span = start.merge(self.prev_span());
        let remap_id = self.arena.alloc_expr(
            Expr::Remap(RemapClause {
                source,
                key_binders,
                input_tupled,
                val_binder,
                out_keys: out.keys,
                output_tupled: out.tupled,
                val_label: out.val_label,
                out_val: out.val,
                reducer: out.reducer,
            }),
            span,
        );
        if out.into_paren {
            self.parse_postfix_suffixes(start, remap_id)
        } else {
            remap_id
        }
    }

    fn parse_remap_in_clause(&mut self) -> Option<(Vec<RemapBinder>, bool, RemapBinder)> {
        let wrapped = self.paren_contains_top_arrow(self.pos);
        let open_span = wrapped.then(|| self.bump().span);
        let res = self.parse_remap_in_pattern();
        if let Some(os) = open_span {
            self.expect_close("(", os, TokenKind::RParen);
        }
        res
    }

    fn parse_remap_in_pattern(&mut self) -> Option<(Vec<RemapBinder>, bool, RemapBinder)> {
        let mut input_tupled = false;
        let mut binders: Vec<RemapBinder> = Vec::new();
        if self.at(TokenKind::LParen) {
            let open_span = self.bump().span;
            while !self.at(TokenKind::RParen) && !self.at_eof() {
                binders.push(self.parse_remap_binder()?);
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect_close("(", open_span, TokenKind::RParen);
            if binders.len() < 2 {
                let tok = self.current();
                self.error_unexpected("at least two key binders inside tuple `(...)`", tok);
                return None;
            }
            input_tupled = true;
            self.expect(TokenKind::Arrow)?;
            let val_binder = self.parse_remap_binder()?;
            return Some((binders, input_tupled, val_binder));
        }
        binders.push(self.parse_remap_binder()?);
        while self.eat(TokenKind::Arrow).is_some() {
            binders.push(self.parse_remap_binder()?);
        }
        if binders.len() < 2 {
            let tok = self.current();
            self.error_unexpected("`->` and value binder in `as` pattern", tok);
            return None;
        }
        let val_binder = binders.pop()?;
        Some((binders, input_tupled, val_binder))
    }

    fn parse_remap_binder(&mut self) -> Option<RemapBinder> {
        let tok = self.current();
        match tok.kind {
            TokenKind::Ident(sym) => {
                self.bump();
                Some(RemapBinder {
                    name: Some(sym),
                    span: tok.span,
                })
            }
            TokenKind::Underscore => {
                self.bump();
                Some(RemapBinder {
                    name: None,
                    span: tok.span,
                })
            }
            _ => {
                self.error_unexpected("identifier or `_` binder in `as` pattern", tok);
                None
            }
        }
    }

    fn parse_remap_out_clause(&mut self, in_head: bool) -> Option<ParsedRemapOut> {
        let wrapped = self.is_wrapped_into_paren(self.pos);
        let open_span = wrapped.then(|| self.bump().span);
        let res = if wrapped {
            self.with_delim_match_arm(|this| this.parse_remap_out_pattern(in_head))
        } else {
            self.parse_remap_out_pattern(in_head)
        };
        if let Some(os) = open_span {
            self.expect_close("(", os, TokenKind::RParen);
        }
        let mut out = res?;
        out.into_paren = wrapped;
        Some(out)
    }

    fn parse_remap_out_pattern(&mut self, in_head: bool) -> Option<ParsedRemapOut> {
        if self.is_labeled_tuple_key_start(self.pos) {
            let keys = self.parse_labeled_tuple_keys(in_head)?;
            self.expect(TokenKind::Arrow)?;
            let val_label = self.eat_remap_label();
            let (val, reducer) = self.parse_remap_leaf(in_head);
            return Some(ParsedRemapOut {
                keys,
                tupled: true,
                val_label,
                val,
                reducer,
                into_paren: false,
            });
        }
        let mut levels: Vec<RemapOutLevel> = Vec::new();
        loop {
            let seg_start = self.current().span;
            let label = if let TokenKind::Ident(lbl) = self.peek()
                && self.peek_at(1) == TokenKind::Colon
            {
                self.bump();
                self.bump();
                Some(lbl)
            } else {
                None
            };
            let expr = self.parse_pratt(BP_REDUCE + 1, in_head);
            let seg_span = seg_start.merge(self.prev_span());
            if self.eat(TokenKind::Arrow).is_some() {
                levels.push(RemapOutLevel {
                    label,
                    expr,
                    span: seg_span,
                });
                continue;
            }
            let (out_val, reducer) = self.finish_remap_leaf(expr, in_head);
            if levels.is_empty() {
                let tok = self.current();
                self.error_unexpected("`<key> -> <val>` pattern after `into`", tok);
                return None;
            }
            let (keys, tupled) = self.unpack_single_tuple_key(levels);
            return Some(ParsedRemapOut {
                keys,
                tupled,
                val_label: label,
                val: out_val,
                reducer,
                into_paren: false,
            });
        }
    }

    fn eat_remap_label(&mut self) -> Option<SymId> {
        if let TokenKind::Ident(lbl) = self.peek()
            && self.peek_at(1) == TokenKind::Colon
        {
            self.bump();
            self.bump();
            Some(lbl)
        } else {
            None
        }
    }

    fn parse_labeled_tuple_keys(&mut self, in_head: bool) -> Option<Vec<RemapOutLevel>> {
        let open_span = self.bump().span;
        let keys = self.with_delim_match_arm(|this| {
            let mut keys = Vec::new();
            while !this.at(TokenKind::RParen) && !this.at_eof() {
                let start = this.current().span;
                let label = if let TokenKind::Ident(lbl) = this.peek()
                    && this.peek_at(1) == TokenKind::Colon
                {
                    this.bump();
                    this.bump();
                    Some(lbl)
                } else {
                    None
                };
                let expr = this.parse_pratt(BP_REDUCE + 1, in_head);
                let span = start.merge(this.prev_span());
                keys.push(RemapOutLevel { label, expr, span });
                if this.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            keys
        });
        self.expect_close("(", open_span, TokenKind::RParen);
        (keys.len() >= 2).then_some(keys)
    }

    fn unpack_single_tuple_key(&self, levels: Vec<RemapOutLevel>) -> (Vec<RemapOutLevel>, bool) {
        if levels.len() == 1
            && levels[0].label.is_none()
            && let Some(Expr::Tuple(elems)) = self.arena.expr(levels[0].expr)
            && elems.len() >= 2
        {
            let unpacked = elems
                .iter()
                .map(|&e| RemapOutLevel {
                    label: None,
                    expr: e,
                    span: self.arena.expr_span(e).unwrap_or(levels[0].span),
                })
                .collect();
            return (unpacked, true);
        }
        (levels, false)
    }

    fn parse_remap_leaf(&mut self, in_head: bool) -> (ExprId, Option<ExprId>) {
        let expr = self.parse_pratt(BP_REDUCE + 1, in_head);
        self.finish_remap_leaf(expr, in_head)
    }

    fn finish_remap_leaf(&mut self, expr: ExprId, in_head: bool) -> (ExprId, Option<ExprId>) {
        if self.eat(TokenKind::Reduce).is_some() {
            let red = self.parse_remap_reducer_rhs(in_head);
            return (expr, Some(red));
        }
        if let Some(Expr::Binary {
            op: BinOp::Reduce,
            lhs,
            rhs,
        }) = self.arena.expr(expr)
        {
            return (*lhs, Some(*rhs));
        }
        (expr, None)
    }

    fn parse_remap_reducer_rhs(&mut self, in_head: bool) -> ExprId {
        let tok = self.current();
        let bare = match tok.kind {
            TokenKind::Plus => Some(BinOp::Add),
            TokenKind::Star => Some(BinOp::Mul),
            TokenKind::PlusPlus => Some(BinOp::Concat),
            TokenKind::AmpAmp => Some(BinOp::And),
            TokenKind::PipePipe => Some(BinOp::Or),
            _ => None,
        };
        if let Some(op) = bare {
            self.bump();
            return self.arena.alloc_expr(Expr::OpFunc(op), tok.span);
        }
        self.parse_postfix(in_head)
    }

    fn paren_contains_top_arrow(&self, open_pos: usize) -> bool {
        if self.tokens.get(open_pos).map(|t| t.kind) != Some(TokenKind::LParen) {
            return false;
        }
        let Some(close) = self.find_matching_paren(open_pos) else {
            return false;
        };
        let mut i = open_pos + 1;
        while i < close {
            match self.tokens[i].kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    let Some(next) = self.find_matching_paren(i) else {
                        return false;
                    };
                    i = next + 1;
                }
                TokenKind::Arrow => return true,
                _ => i += 1,
            }
        }
        false
    }

    fn is_wrapped_into_paren(&self, open_pos: usize) -> bool {
        if !self.paren_contains_top_arrow(open_pos) {
            return false;
        }
        let Some(close) = self.find_matching_paren(open_pos) else {
            return false;
        };
        self.tokens.get(close + 1).map(|t| t.kind) != Some(TokenKind::Arrow)
    }

    fn is_labeled_tuple_key_start(&self, open_pos: usize) -> bool {
        if self.tokens.get(open_pos).map(|t| t.kind) != Some(TokenKind::LParen) {
            return false;
        }
        let Some(close) = self.find_matching_paren(open_pos) else {
            return false;
        };
        if self.tokens.get(close + 1).map(|t| t.kind) != Some(TokenKind::Arrow) {
            return false;
        }
        let mut has_comma = false;
        let mut has_label = false;
        let mut i = open_pos + 1;
        while i < close {
            match self.tokens[i].kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    let Some(next) = self.find_matching_paren(i) else {
                        return false;
                    };
                    i = next + 1;
                }
                TokenKind::Comma => {
                    has_comma = true;
                    i += 1;
                }
                TokenKind::Ident(_)
                    if i + 1 < close && self.tokens[i + 1].kind == TokenKind::Colon =>
                {
                    has_label = true;
                    i += 2;
                }
                _ => i += 1,
            }
        }
        has_comma && has_label
    }

    fn expect_kw(&mut self, kw: Keyword, expected: &'static str) -> Option<Span> {
        if let Some(tok) = self.eat_kw(kw) {
            Some(tok.span)
        } else {
            let tok = self.current();
            self.error_unexpected(expected, tok);
            None
        }
    }
}
