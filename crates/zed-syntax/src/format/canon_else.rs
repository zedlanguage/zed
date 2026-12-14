//! Single-`else` multi-arm canonical formatter Doc builders for [`super::canon::CanonFmt`].

#![forbid(unsafe_code)]

use crate::ast::{ElseArm, ExprId};

use super::canon::CanonFmt;
use super::prec::{ends_with_open_if_of, expr_prec_of, needs_brace_body_parens_of};
use super::{PREC_LAMBDA, PREC_OR};

impl CanonFmt<'_> {
    pub(super) fn expand_else(
        &mut self,
        base: ExprId,
        arms: &[ElseArm],
        end_pos: u32,
        in_match_arm: bool,
    ) {
        let Some(first) = arms.first() else {
            self.push_else_base(base);
            return;
        };
        let last_end = arms.last().map_or(end_pos, |a| a.span.end.0);
        let has_dangling = end_pos > last_end && self.has_comments_in(last_end, end_pos);
        if (arms.len() >= 2 && in_match_arm) || has_dangling {
            self.expand_else_braced(base, arms, end_pos);
            return;
        }
        if arms.len() == 1 {
            let else_start = first.span.start.0;
            let inner_start = self.else_arm_inner_start(first);
            self.begin_frame();
            self.push_else_base(base);
            self.begin_frame();
            self.push_drain_between(self.expr_end(base), else_start);
            self.push_line();
            self.push_static("else ");
            self.push_drain_between(else_start, inner_start);
            self.push_else_arm_core(first);
            self.end_nest();
            self.end_group();
            return;
        }
        self.expand_else_comma(base, arms, end_pos);
    }

    fn expand_else_braced(&mut self, base: ExprId, arms: &[ElseArm], end_pos: u32) {
        let else_start = arms[0].span.start.0;
        self.begin_frame();
        self.push_else_base(base);
        self.push_drain_between(self.expr_end(base), else_start);
        self.push_static(" else {");
        self.begin_frame();
        self.push_line();
        let mut prev_end = None;
        for (i, arm) in arms.iter().enumerate() {
            let astart = if i == 0 {
                self.else_arm_inner_start(arm)
            } else {
                arm.span.start.0
            };
            let aend = arm.span.end.0;
            let next_bound = arms.get(i + 1).map_or(end_pos, |a| a.span.start.0);
            if i > 0 {
                self.push_line();
            }
            self.push_drain_leading(astart, false, prev_end, true);
            self.push_else_arm_core(arm);
            if i + 1 < arms.len() {
                self.push_char(',');
            } else {
                self.push_trailing_comma();
            }
            self.push_drain_trailing(aend, next_bound, false);
            prev_end = Some(aend);
        }
        self.push_drain_dangling(end_pos, prev_end);
        self.end_nest();
        self.push_line();
        self.push_char('}');
        self.end_group();
    }

    fn expand_else_comma(&mut self, base: ExprId, arms: &[ElseArm], end_pos: u32) {
        let first = &arms[0];
        let else_start = first.span.start.0;
        let first_start = self.else_arm_inner_start(first);
        let first_end = first.span.end.0;
        let second_start = arms[1].span.start.0;
        self.begin_frame();
        self.push_else_base(base);
        self.begin_frame();
        self.push_drain_between(self.expr_end(base), else_start);
        self.push_line();
        self.push_static("else ");
        self.begin_frame();
        self.push_drain_between(else_start, first_start);
        self.push_else_arm_core(first);
        self.push_char(',');
        self.push_drain_trailing(first_end, second_start, false);
        self.begin_frame();
        let mut prev_end = Some(first_end);
        for (offset, arm) in arms[1..].iter().enumerate() {
            let i = offset + 1;
            let astart = arm.span.start.0;
            let aend = arm.span.end.0;
            let next_bound = arms.get(i + 1).map_or(end_pos, |a| a.span.start.0);
            self.push_line();
            self.push_drain_leading(astart, false, prev_end, true);
            self.push_else_arm_core(arm);
            if i + 1 < arms.len() {
                self.push_char(',');
                self.push_drain_trailing(aend, next_bound, false);
            }
            prev_end = Some(aend);
        }
        self.end_nest();
        self.end_group();
        self.end_nest();
        self.end_group();
    }

    fn push_else_base(&mut self, base: ExprId) {
        let wrap_base =
            expr_prec_of(self.arena, base) >= PREC_OR && ends_with_open_if_of(self.arena, base);
        if wrap_base {
            self.push_char('(');
        }
        self.push_expr(base, PREC_OR, false);
        if wrap_base {
            self.push_char(')');
        }
    }

    fn push_else_arm_core(&mut self, arm: &ElseArm) {
        if let Some(pat) = arm.pat {
            self.push_pat(pat);
            self.push_static(" -> ");
        }
        let wrap_arm = expr_prec_of(self.arena, arm.body) >= PREC_OR
            && needs_brace_body_parens_of(self.arena, arm.body);
        if wrap_arm {
            self.push_char('(');
            self.push_expr(arm.body, PREC_LAMBDA, false);
            self.push_char(')');
        } else {
            self.push_expr(arm.body, PREC_OR, false);
        }
    }

    fn else_arm_inner_start(&self, arm: &ElseArm) -> u32 {
        arm.pat
            .and_then(|p| self.arena.pat_span(p))
            .map_or_else(|| self.expr_start(arm.body), |s| s.start.0)
    }
}
