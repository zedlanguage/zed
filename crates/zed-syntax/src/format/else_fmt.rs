//! Single-`else` multi-arm formatting helpers for [`super::Fmt`].

#![forbid(unsafe_code)]

use crate::ast::{ElseArm, Expr, ExprId};

use super::{Fmt, PREC_LAMBDA, PREC_OR};

impl Fmt<'_> {
    pub(super) fn needs_brace_body_parens(&self, body: ExprId) -> bool {
        !matches!(self.arena.expr(body), Some(Expr::Block { .. })) && self.starts_with_block(body)
    }

    pub(super) fn expand_else(
        &mut self,
        base: ExprId,
        arms: &[ElseArm],
        ind: usize,
        in_match_arm: bool,
    ) {
        let wrap_base = self.expr_prec(base) >= PREC_OR && self.ends_with_open_if(base);
        if wrap_base {
            self.push_char('(');
        }
        self.push_expr(base, PREC_OR, ind, false);
        if wrap_base {
            self.push_char(')');
        }
        if arms.is_empty() {
            return;
        }
        let braced = arms.len() >= 2 && in_match_arm;
        self.push_str(if braced { " else { " } else { " else " });
        for (i, arm) in arms.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            if let Some(pat) = arm.pat {
                self.push_pat(pat);
                self.push_str(" -> ");
            }
            self.push_else_arm_body(arm.body, ind);
        }
        if braced {
            self.push_str(" }");
        }
    }

    fn push_else_arm_body(&mut self, body: ExprId, ind: usize) {
        let wrap_arm = self.expr_prec(body) >= PREC_OR && self.needs_brace_body_parens(body);
        if wrap_arm {
            self.push_char('(');
            self.push_expr(body, PREC_LAMBDA, ind, false);
            self.push_char(')');
        } else {
            self.push_expr(body, PREC_OR, ind, false);
        }
    }
}
