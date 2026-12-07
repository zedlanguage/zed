//! Position-sensitive brace-less `if cond then expr1 else expr2` and braced
//! `if cond { ... } else { ... }` parser with strict branch-form symmetry
//! (`E_MIXED_IF_BRANCH_FORM`) and mandatory `else` (`E_IF_THEN_MISSING_ELSE`).

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ast::{Expr, ExprId, IfStyle};
use crate::error::{MixedIfRepair, SyntaxError};
use crate::parser::Parser;
use crate::parser::expr::BP_OR;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Returns `true` iff the current token is an identifier matching `word`.
    pub(crate) fn is_ident_word(&self, word: &str) -> bool {
        matches!(
            self.peek(),
            TokenKind::Ident(sym) if self.interner.resolve(sym) == Some(word)
        )
    }

    /// Parses braced `if cond { ... } [else ...]` or brace-less
    /// `if cond then expr1 else expr2`, recording [`IfStyle`] on each [`Expr::If`].
    #[inline(never)]
    pub(crate) fn parse_if_expr_unified(&mut self) -> ExprId {
        let first_start = self.bump().span; // `if`
        let err_before = self.errors.len();
        let first_cond = self.parse_head_expr();
        if self.is_ident_word("then") {
            return self.parse_then_else_chain(first_start, first_cond);
        }
        self.parse_block_if_chain(first_start, first_cond, err_before)
    }

    fn parse_then_else_chain(&mut self, first_start: Span, first_cond: ExprId) -> ExprId {
        let mut chain: Vec<(Span, ExprId, ExprId)> = Vec::new();
        let mut final_else: Option<ExprId> = None;
        let mut cur_start = first_start;
        let mut cur_cond = first_cond;

        loop {
            let then_kw_span = if self.is_ident_word("then") {
                Some(self.bump().span)
            } else {
                None
            };
            let then_arm = if let Some(tk) = then_kw_span {
                self.parse_then_expr_arm(Some(tk))
            } else {
                // Mixed `else if c2 { ... }` inside a `then`-chain.
                let blk_start = self.current().span;
                let insert_pos = Span::new(blk_start.file, blk_start.start, blk_start.start);
                self.push_error(SyntaxError::MixedIfBranchForm {
                    span: blk_start,
                    repair: MixedIfRepair::InsertThenBeforeBlock {
                        block_start: insert_pos,
                    },
                });
                if self.at(TokenKind::LBrace) {
                    self.parse_body_block(true)
                } else {
                    self.parse_pratt(BP_OR, false)
                }
            };
            let then_arm_end = self.prev_span();
            chain.push((cur_start, cur_cond, then_arm));

            if !self.at_kw(Keyword::Else) {
                let insert_at = Span::new(then_arm_end.file, then_arm_end.end, then_arm_end.end);
                let arm_span = self.arena.expr_span(then_arm).unwrap_or(then_arm_end);
                let then_to_body_open = if let Some(tk) = then_kw_span {
                    Span::new(tk.file, tk.start, arm_span.start)
                } else {
                    Span::new(arm_span.file, arm_span.start, arm_span.start)
                };
                let body_end = Span::new(arm_span.file, arm_span.end, arm_span.end);
                self.push_error(SyntaxError::IfThenMissingElse {
                    insert_else_at: insert_at,
                    then_to_body_open,
                    body_end,
                    span: cur_start.merge(then_arm_end),
                });
                break;
            }
            self.bump(); // `else`
            if self.at_kw(Keyword::If) {
                cur_start = self.bump().span;
                cur_cond = self.parse_head_expr();
                continue;
            }
            final_else = Some(self.parse_then_expr_arm(None));
            break;
        }
        self.build_if_chain(chain, final_else, IfStyle::ThenElse)
    }

    fn parse_then_expr_arm(&mut self, then_kw_span: Option<Span>) -> ExprId {
        if self.at(TokenKind::LBrace) && self.looks_like_block_in_expr() {
            let blk = self.parse_block_expr();
            let prev = self.prev_span();
            let blk_span = self.arena.expr_span(blk).unwrap_or(prev);
            let repair = if let Some(tk) = then_kw_span {
                MixedIfRepair::SwitchThenToBlock {
                    then_delete_span: self.keyword_delete_span(tk),
                }
            } else {
                MixedIfRepair::InsertThenBeforeBlock {
                    block_start: Span::new(blk_span.file, blk_span.start, blk_span.start),
                }
            };
            self.push_error(SyntaxError::MixedIfBranchForm {
                span: blk_span,
                repair,
            });
            return blk;
        }
        self.parse_pratt(BP_OR, false)
    }

    fn parse_block_if_chain(
        &mut self,
        first_start: Span,
        first_cond: ExprId,
        first_err_before: usize,
    ) -> ExprId {
        let mut chain: Vec<(Span, ExprId, ExprId)> = Vec::new();
        let mut final_else: Option<ExprId> = None;
        let mut cur_start = first_start;
        let mut cur_cond = first_cond;
        let mut err_before = first_err_before;

        loop {
            let then_branch = if self.is_ident_word("then") {
                let tk = self.bump().span;
                self.push_error(SyntaxError::MixedIfBranchForm {
                    span: tk,
                    repair: MixedIfRepair::SwitchThenToBlock {
                        then_delete_span: self.keyword_delete_span(tk),
                    },
                });
                self.parse_pratt(BP_OR, false)
            } else {
                self.recover_before_block(err_before);
                if !self.at(TokenKind::LBrace) && self.errors.len() > err_before {
                    self.arena.alloc_expr(Expr::Error, self.current().span)
                } else {
                    self.parse_body_block(true)
                }
            };
            chain.push((cur_start, cur_cond, then_branch));

            if !self.at_kw(Keyword::Else) {
                break;
            }
            if matches!(
                self.peek_at(1),
                TokenKind::Kw(Keyword::If) | TokenKind::LBrace
            ) {
                self.bump(); // `else`
                if self.at_kw(Keyword::If) {
                    cur_start = self.bump().span;
                    err_before = self.errors.len();
                    cur_cond = self.parse_head_expr();
                    continue;
                }
                final_else = Some(self.parse_body_block(true));
                break;
            }
            if self.is_dot_assign() && !self.else_is_failure_arm_at(self.pos + 1) {
                self.bump(); // `else`
                let arm = self.parse_pratt(BP_OR, false);
                let prev = self.prev_span();
                let arm_span = self.arena.expr_span(arm).unwrap_or(prev);
                self.push_error(SyntaxError::MixedIfBranchForm {
                    span: arm_span,
                    repair: MixedIfRepair::WrapExprInBraces {
                        arm_start: Span::new(arm_span.file, arm_span.start, arm_span.start),
                        arm_end: Span::new(arm_span.file, arm_span.end, arm_span.end),
                    },
                });
                final_else = Some(arm);
            }
            break;
        }
        self.build_if_chain(chain, final_else, IfStyle::Block)
    }

    fn tok_kind_at(&self, pos: usize) -> Option<TokenKind> {
        self.tokens.get(pos).map(|t| t.kind)
    }

    fn else_is_failure_arm_at(&self, pos: usize) -> bool {
        match self.tok_kind_at(pos) {
            Some(TokenKind::Atom(_)) => {
                if self.tok_kind_at(pos + 1) == Some(TokenKind::Arrow) {
                    return true;
                }
                if self.tok_kind_at(pos + 1) == Some(TokenKind::LParen)
                    && let Some(close) = self.find_matching_paren(pos + 1)
                {
                    return self.tok_kind_at(close + 1) == Some(TokenKind::Arrow);
                }
                false
            }
            Some(TokenKind::LParen) => {
                if let Some(close) = self.find_matching_paren(pos) {
                    self.tok_kind_at(close + 1) == Some(TokenKind::Arrow)
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn build_if_chain(
        &mut self,
        mut chain: Vec<(Span, ExprId, ExprId)>,
        final_else: Option<ExprId>,
        style: IfStyle,
    ) -> ExprId {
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
        self.arena.set_if_style(cur, style);
        while let Some((start, cond, then_branch)) = chain.pop() {
            cur = self.arena.alloc_expr(
                Expr::If {
                    cond,
                    then_branch,
                    else_branch: Some(cur),
                },
                start.merge(end_span),
            );
            self.arena.set_if_style(cur, style);
        }
        cur
    }
}
