//! Postfix suffix and `with` record-update expression parsing (`syntax.peg:145,166-189`).

use zed_span::Span;

use crate::ast::{Annot, Expr, ExprId, FieldUpdate, ParBoolOp, SortDir};
use crate::parser::Parser;
use crate::parser::expr::par_bool_op;
use crate::token::{Keyword, SyntaxError, TokenKind};

impl Parser<'_> {
    pub(crate) fn parse_with_tail(&mut self, start: Span, base: ExprId) -> ExprId {
        self.bump(); // `with`
        let open_span = self.bump().span; // `{`
        let updates = self.with_delim_match_arm(|this| {
            let mut updates = Vec::new();
            while !this.at(TokenKind::RBrace) && !this.at_eof() {
                let err_before = this.errors.len();
                let u_start = this.current().span;
                let path = this.parse_path();
                if path.is_empty() || this.expect(TokenKind::Eq).is_none() {
                    if !this.sync_to_delim_item(TokenKind::RBrace) {
                        break;
                    }
                    continue;
                }
                let value = this.parse_expr();
                let span = u_start.merge(this.prev_span());
                updates.push(FieldUpdate { path, value, span });
                if !this.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                    break;
                }
            }
            updates
        });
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
                    let index = self.with_delim_match_arm(|this| this.parse_expr());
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

    pub(crate) fn emit_mixed_par_seq(
        &mut self,
        first_op: &'static str,
        second_op: &'static str,
        lhs: ExprId,
        mid: ExprId,
        rhs: ExprId,
        span: Span,
    ) {
        let lhs_span = self.arena.expr_span(lhs).unwrap_or(span);
        let mid_span = self.arena.expr_span(mid).unwrap_or(span);
        let rhs_span = self.arena.expr_span(rhs).unwrap_or(span);
        self.push_error(SyntaxError::MixedParSeqBool {
            first_op,
            second_op,
            lhs_span,
            mid_span,
            rhs_span,
            span,
        });
    }

    pub(crate) fn parse_par_bool_tail(
        &mut self,
        start: Span,
        lhs: ExprId,
        op: ParBoolOp,
        tier_bp: u8,
        in_head: bool,
        last_bool: Option<(u8, bool, ExprId)>,
    ) -> (ExprId, ExprId) {
        let op_tok = self.bump();
        let first_rhs = self.parse_pratt(tier_bp + 1, in_head);
        let mut operands = vec![lhs, first_rhs];
        let mut last_rhs = first_rhs;
        while par_bool_op(self.peek()).is_some_and(|(next_op, _)| next_op == op) {
            self.bump();
            let next_rhs = self.parse_pratt(tier_bp + 1, in_head);
            operands.push(next_rhs);
            last_rhs = next_rhs;
        }
        if let Some((prev_bp, false, prev_rhs)) = last_bool
            && prev_bp == tier_bp
        {
            self.emit_mixed_par_seq(
                op.seq_str(),
                op.as_str(),
                lhs,
                prev_rhs,
                last_rhs,
                op_tok.span,
            );
        }
        let id = self.arena.alloc_expr(
            Expr::ParBool { op, operands },
            start.merge(self.prev_span()),
        );
        (id, last_rhs)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mixed-bool repair helper threads Pratt state and full sequential suffix span"
    )]
    pub(crate) fn parse_mixed_seq_bool_tail(
        &mut self,
        start: Span,
        lhs: ExprId,
        prev_rhs: ExprId,
        first_rhs: ExprId,
        op: crate::ast::BinOp,
        r_bp: u8,
        in_head: bool,
        op_span: Span,
    ) -> (ExprId, ExprId) {
        let (first_op, seq_tok) = if op == crate::ast::BinOp::And {
            ("&&&", TokenKind::AmpAmp)
        } else {
            ("|||", TokenKind::PipePipe)
        };
        let mut combined = self.arena.alloc_expr(
            Expr::Binary {
                op,
                lhs,
                rhs: first_rhs,
            },
            start.merge(self.prev_span()),
        );
        let mut last_seq_rhs = first_rhs;
        while self.peek() == seq_tok {
            self.bump();
            let next_rhs = self.parse_pratt(r_bp, in_head);
            combined = self.arena.alloc_expr(
                Expr::Binary {
                    op,
                    lhs: combined,
                    rhs: next_rhs,
                },
                start.merge(self.prev_span()),
            );
            last_seq_rhs = next_rhs;
        }
        self.emit_mixed_par_seq(first_op, op.as_str(), lhs, prev_rhs, last_seq_rhs, op_span);
        (combined, last_seq_rhs)
    }

    pub(crate) fn parse_annot_expr(&mut self, start: Span, or_bp: u8, in_head: bool) -> ExprId {
        if !self.enter_depth() {
            return self.arena.alloc_expr(Expr::Error, start);
        }
        let mut annots = Vec::new();
        let mut annot_dirs = Vec::new();
        while matches!(self.peek(), TokenKind::Annot(_)) {
            let (a, dirs) = self.parse_expr_annot(in_head, false);
            annots.push(a);
            annot_dirs.push(dirs);
        }
        let expr = self.parse_pratt(or_bp, in_head);
        self.leave_depth();
        let span = start.merge(self.prev_span());
        let id = self
            .arena
            .alloc_expr(Expr::Annotated { annots, expr }, span);
        for (idx, dirs) in annot_dirs.iter().enumerate() {
            self.attach_annot_expr_sort_dirs(id, u32::try_from(idx).unwrap_or(u32::MAX), dirs);
        }
        id
    }

    pub(crate) fn parse_expr_annot(
        &mut self,
        in_head: bool,
        allow_decl_or_semi: bool,
    ) -> (Annot, Vec<(u32, SortDir)>) {
        if self.peek_at(1) == TokenKind::LParen
            && !self.annot_parens_are_args(in_head, allow_decl_or_semi)
        {
            let tok = self.bump();
            let name = match tok.kind {
                TokenKind::Annot(sym) => sym,
                _ => self.interner.intern("_"),
            };
            return (
                Annot {
                    name,
                    args: Vec::new(),
                    has_parens: false,
                    span: tok.span,
                },
                Vec::new(),
            );
        }
        self.parse_annot()
    }

    fn annot_parens_are_args(&self, in_head: bool, allow_decl_or_semi: bool) -> bool {
        let Some(close) = self.find_matching_paren(self.pos + 1) else {
            return true;
        };
        match self
            .tokens
            .get(close + 1)
            .map_or(TokenKind::Eof, |t| t.kind)
        {
            TokenKind::LBrace => {
                if !in_head {
                    return true;
                }
                let Some(brace_close) = self.find_matching_paren(close + 1) else {
                    return false;
                };
                let after_brace = self
                    .tokens
                    .get(brace_close + 1)
                    .map_or(TokenKind::Eof, |t| t.kind);
                after_brace == TokenKind::LBrace
                    || matches!(
                        after_brace,
                        TokenKind::Ident(s) if self.interner.resolve(s) == Some("where")
                    )
            }
            TokenKind::Ident(s) if in_head && self.interner.resolve(s) == Some("then") => false,
            TokenKind::Semi
            | TokenKind::Dot
            | TokenKind::Underscore
            | TokenKind::Kw(
                Keyword::Local
                | Keyword::Import
                | Keyword::Struct
                | Keyword::Type
                | Keyword::Interface
                | Keyword::Law
                | Keyword::Proof,
            ) if allow_decl_or_semi => true,
            k => can_start_annot_operand(k),
        }
    }
}

const fn can_start_annot_operand(k: TokenKind) -> bool {
    matches!(
        k,
        TokenKind::IntLit
            | TokenKind::RatLit
            | TokenKind::FloatLit
            | TokenKind::StringLit
            | TokenKind::Atom(_)
            | TokenKind::Ident(_)
            | TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::Annot(_)
            | TokenKind::Bang
            | TokenKind::Kw(
                Keyword::True
                    | Keyword::False
                    | Keyword::This
                    | Keyword::If
                    | Keyword::Match
                    | Keyword::For
                    | Keyword::Loop,
            )
    )
}
