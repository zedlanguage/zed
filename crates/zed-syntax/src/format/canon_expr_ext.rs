//! Iterative compound-expression, block, control-flow, delimited-collection,
//! and string-interpolation Doc builders for [`super::canon::CanonFmt`]
//! (`R9-01b/canon-fmt`, `design/02-03 §§4–6`).

#![forbid(unsafe_code)]

use crate::ast::{
    DisplayExpr, ElseArm, Expr, ExprId, FieldUpdate, MatchArm, Param, RecordField, StmtId,
};

use super::canon::CanonFmt;
use super::prec::{ends_with_open_if_of, expr_prec_of, needs_brace_body_parens_of};
use super::{PREC_ELSE, PREC_LAMBDA, PREC_OR, PREC_REDUCE};

impl CanonFmt<'_> {
    pub(super) fn expand_expr_compound(
        &mut self,
        id: ExprId,
        expr: &Expr,
        force_multiline_block: bool,
    ) {
        let span_end = self.expr_end(id);
        match expr {
            Expr::Tuple(items) => self.expand_tuple(items, span_end),
            Expr::Array(items) => self.expand_array(items, span_end),
            Expr::Record(fields) => self.expand_record(fields, span_end),
            Expr::Display(display) => self.expand_display(display, span_end),
            Expr::Block { stmts, tail } => {
                self.expand_block(id, stmts, *tail, force_multiline_block);
            }
            Expr::Lambda { params, body } => self.expand_lambda(id, params, *body),
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => self.expand_if_with_style(id, *cond, *then_branch, *else_branch),
            Expr::Else { expr: base, arms } => self.expand_else(*base, arms),
            Expr::Match { scrutinee, arms } => self.expand_match(*scrutinee, arms, span_end),
            Expr::With { base, updates } => self.expand_with(*base, updates, span_end),
            Expr::WithFacet { base, facet, args } => {
                self.push_expr(*base, PREC_REDUCE, false);
                self.push_static(" with ");
                self.push_sym(*facet);
                self.push_expr_call_args(id, args);
            }
            Expr::Without { base, facet, args } => {
                self.expand_without(id, *base, *facet, args.as_deref());
            }
            Expr::For { gens, guard, body } => self.expand_for(gens, *guard, *body),
            Expr::Loop { step_var, body } => {
                self.push_static("loop ");
                if let Some(var) = step_var {
                    self.push_sym(*var);
                    self.push_char(' ');
                }
                self.push_expr(*body, PREC_LAMBDA, false);
            }
            Expr::Annotated { annots, expr } => self.expand_annotated_expr(id, annots, *expr),
            Expr::Remap(r) => self.expand_remap(r),
            Expr::OpFunc(op) => {
                self.push_char('(');
                self.push_static(op.as_str());
                self.push_char(')');
            }
            Expr::Error => self.push_static("/* error */"),
            _ => {}
        }
    }

    fn expand_tuple(&mut self, items: &[ExprId], end_pos: u32) {
        self.begin_frame();
        self.push_char('(');
        if !items.is_empty() {
            self.begin_frame();
            self.push_soft_line();
            let mut prev_end = None;
            for (i, &item) in items.iter().enumerate() {
                let istart = self.expr_start(item);
                let iend = self.expr_end(item);
                let next_bound = items.get(i + 1).map_or(end_pos, |&n| self.expr_start(n));
                if i > 0 {
                    self.push_line();
                }
                self.push_drain_leading(istart, false, prev_end, true);
                self.push_expr(item, PREC_LAMBDA, false);
                if items.len() == 1 || i + 1 < items.len() {
                    self.push_char(',');
                } else {
                    self.push_trailing_comma();
                }
                self.push_drain_trailing(iend, next_bound, false);
                prev_end = Some(iend);
            }
            self.push_drain_dangling(end_pos, prev_end);
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(')');
        self.end_group();
    }

    fn expand_array(&mut self, items: &[ExprId], end_pos: u32) {
        self.begin_frame();
        self.push_char('[');
        if !items.is_empty() {
            self.begin_frame();
            self.push_soft_line();
            let mut prev_end = None;
            for (i, &item) in items.iter().enumerate() {
                let istart = self.expr_start(item);
                let iend = self.expr_end(item);
                let next_bound = items.get(i + 1).map_or(end_pos, |&n| self.expr_start(n));
                if i > 0 {
                    self.push_line();
                }
                self.push_drain_leading(istart, false, prev_end, true);
                self.push_expr(item, PREC_ELSE, false);
                if i + 1 < items.len() {
                    self.push_char(',');
                } else {
                    self.push_trailing_comma();
                }
                self.push_drain_trailing(iend, next_bound, false);
                prev_end = Some(iend);
            }
            self.push_drain_dangling(end_pos, prev_end);
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(']');
        self.end_group();
    }

    fn expand_record(&mut self, fields: &[RecordField], end_pos: u32) {
        self.begin_frame();
        self.push_char('{');
        if !fields.is_empty() {
            self.begin_frame();
            self.push_line();
            let mut prev_end = None;
            for (i, field) in fields.iter().enumerate() {
                let fstart = field.span.start.0;
                let fend = field.span.end.0;
                let next_bound = fields.get(i + 1).map_or(end_pos, |f| f.span.start.0);
                if i > 0 {
                    self.push_line();
                }
                self.push_drain_leading(fstart, false, prev_end, true);
                self.push_sym(field.name);
                self.push_char(':');
                if let Some(val) = field.value {
                    self.push_char(' ');
                    self.push_expr(val, PREC_LAMBDA, false);
                }
                if i + 1 < fields.len() {
                    self.push_char(',');
                } else {
                    self.push_trailing_comma();
                }
                self.push_drain_trailing(fend, next_bound, false);
                prev_end = Some(fend);
            }
            self.push_drain_dangling(end_pos, prev_end);
            self.end_nest();
            self.push_line();
        }
        self.push_char('}');
        self.end_group();
    }

    fn expand_display(&mut self, display: &DisplayExpr, end_pos: u32) {
        match display {
            DisplayExpr::Empty => self.push_static("{}"),
            DisplayExpr::Set(items) => {
                self.begin_frame();
                self.push_char('{');
                self.begin_frame();
                self.push_line();
                let mut prev_end = None;
                for (i, &item) in items.iter().enumerate() {
                    let istart = self.expr_start(item);
                    let iend = self.expr_end(item);
                    let next_bound = items.get(i + 1).map_or(end_pos, |&n| self.expr_start(n));
                    if i > 0 {
                        self.push_line();
                    }
                    self.push_drain_leading(istart, false, prev_end, true);
                    self.push_expr(item, PREC_ELSE, false);
                    if i + 1 < items.len() {
                        self.push_char(',');
                    } else {
                        self.push_trailing_comma();
                    }
                    self.push_drain_trailing(iend, next_bound, false);
                    prev_end = Some(iend);
                }
                self.push_drain_dangling(end_pos, prev_end);
                self.end_nest();
                self.push_line();
                self.push_char('}');
                self.end_group();
            }
            DisplayExpr::Map(entries) => {
                self.begin_frame();
                self.push_char('{');
                self.begin_frame();
                self.push_line();
                let mut prev_end = None;
                for (i, &(k, v)) in entries.iter().enumerate() {
                    let kstart = self.expr_start(k);
                    let vend = self.expr_end(v);
                    let next_bound = entries
                        .get(i + 1)
                        .map_or(end_pos, |&(nk, _)| self.expr_start(nk));
                    if i > 0 {
                        self.push_line();
                    }
                    self.push_drain_leading(kstart, false, prev_end, true);
                    self.push_expr(k, PREC_ELSE, false);
                    self.push_static(" -> ");
                    self.push_expr(v, PREC_ELSE, false);
                    if i + 1 < entries.len() {
                        self.push_char(',');
                    } else {
                        self.push_trailing_comma();
                    }
                    self.push_drain_trailing(vend, next_bound, false);
                    prev_end = Some(vend);
                }
                self.push_drain_dangling(end_pos, prev_end);
                self.end_nest();
                self.push_line();
                self.push_char('}');
                self.end_group();
            }
        }
    }

    fn expand_block(
        &mut self,
        id: ExprId,
        stmts: &[StmtId],
        tail: Option<ExprId>,
        force_multiline: bool,
    ) {
        let block_start = self.expr_start(id);
        let block_end = self.expr_end(id);
        let has_interior_comments =
            block_start < block_end && self.has_comments_in(block_start, block_end);

        if stmts.is_empty() && tail.is_none() && !has_interior_comments {
            self.push_static("{}");
            return;
        }
        if !force_multiline
            && stmts.is_empty()
            && !has_interior_comments
            && let Some(t) = tail
            && !matches!(self.arena.expr(t), Some(Expr::Block { .. }))
        {
            self.expand_inline_tail_block(t);
            return;
        }

        self.push_char('{');
        if has_interior_comments {
            let open_end = block_start.saturating_add(1);
            self.push_drain_trailing(open_end, block_end, true);
        }
        self.begin_frame();
        self.push_hard_line();
        let mut prev_end: Option<u32> = None;
        for (i, &s) in stmts.iter().enumerate() {
            let sspan = self.arena.stmt_span(s);
            let sstart = sspan.map_or(block_end, |sp| sp.start.0);
            let send = sspan.map_or(block_end, |sp| sp.end.0);
            let next_bound = stmts
                .get(i + 1)
                .and_then(|&ns| self.arena.stmt_span(ns))
                .map(|sp| sp.start.0)
                .or_else(|| tail.map(|t| self.expr_start(t)))
                .unwrap_or(block_end);
            if i > 0 {
                self.push_hard_line();
            }
            self.push_drain_leading(sstart, false, prev_end, false);
            self.push_stmt(s);
            self.push_drain_trailing(send, next_bound, true);
            prev_end = Some(send);
        }
        if let Some(t) = tail {
            let tstart = self.expr_start(t);
            let tend = self.expr_end(t);
            let wrap_lambda =
                stmts.is_empty() && matches!(self.arena.expr(t), Some(Expr::Lambda { .. }));
            if !stmts.is_empty() {
                self.push_hard_line();
            }
            self.push_drain_leading(tstart, false, prev_end, false);
            if wrap_lambda {
                self.push_char('(');
            }
            self.push_expr(t, PREC_LAMBDA, false);
            if wrap_lambda {
                self.push_char(')');
            }
            self.push_drain_trailing(tend, block_end, true);
            prev_end = Some(tend);
        }
        self.push_drain_dangling(block_end, prev_end);
        self.end_nest();
        self.push_hard_line();
        self.push_char('}');
    }

    fn expand_inline_tail_block(&mut self, tail: ExprId) {
        let wrap_lambda = matches!(self.arena.expr(tail), Some(Expr::Lambda { .. }));
        self.begin_frame();
        self.push_char('{');
        self.begin_frame();
        self.push_line();
        if wrap_lambda {
            self.push_char('(');
        }
        self.push_expr(tail, PREC_LAMBDA, false);
        if wrap_lambda {
            self.push_char(')');
        }
        self.end_nest();
        self.push_line();
        self.push_char('}');
        self.end_group();
    }

    fn expand_lambda(&mut self, id: ExprId, params: &[Param], body: ExprId) {
        if let [p] = params
            && p.ty.is_none()
            && p.default.is_none()
            && !self.arena.is_erased_param(p)
            && self.arena.expr_param_pat(id, 0).is_none()
        {
            self.push_sym(p.name);
        } else {
            self.push_expr_params(id, params);
        }
        self.push_static(" -> ");
        self.push_arrow_body(body, PREC_LAMBDA);
    }

    fn expand_else(&mut self, base: ExprId, arms: &[ElseArm]) {
        self.begin_frame();
        let wrap_base =
            expr_prec_of(self.arena, base) >= PREC_OR && ends_with_open_if_of(self.arena, base);
        if wrap_base {
            self.push_char('(');
        }
        self.push_expr(base, PREC_OR, false);
        if wrap_base {
            self.push_char(')');
        }
        self.begin_frame();
        for (i, arm) in arms.iter().enumerate() {
            self.push_line();
            self.push_static("else ");
            if let Some(pat) = arm.pat {
                self.push_pat(pat);
                self.push_static(" -> ");
            }
            let prec_ok = expr_prec_of(self.arena, arm.body) >= PREC_OR;
            let wrap_arm = prec_ok
                && ((i + 1 < arms.len() && ends_with_open_if_of(self.arena, arm.body))
                    || needs_brace_body_parens_of(self.arena, arm.body));
            if wrap_arm {
                self.push_char('(');
                self.push_expr(arm.body, PREC_LAMBDA, false);
                self.push_char(')');
            } else {
                self.push_expr(arm.body, PREC_OR, false);
            }
        }
        self.end_nest();
        self.end_group();
    }

    fn expand_match(&mut self, scrutinee: ExprId, arms: &[MatchArm], end_pos: u32) {
        self.begin_frame();
        self.push_static("match ");
        self.push_expr(scrutinee, PREC_ELSE, true);
        if arms.is_empty() {
            self.push_static(" {}");
            self.end_group();
            return;
        }
        self.push_static(" {");
        self.begin_frame();
        self.push_line();
        let mut prev_end = None;
        for (i, arm) in arms.iter().enumerate() {
            let astart = arm.span.start.0;
            let aend = arm.span.end.0;
            let next_bound = arms.get(i + 1).map_or(end_pos, |a| a.span.start.0);
            if i > 0 {
                self.push_line();
            }
            self.push_drain_leading(astart, false, prev_end, true);
            self.push_pat(arm.pat);
            if let Some(g) = arm.guard {
                self.push_static(" where ");
                self.push_expr(g, PREC_OR, false);
            }
            self.push_static(" -> ");
            self.push_arrow_body(arm.body, PREC_LAMBDA);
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

    fn expand_with(&mut self, base: ExprId, updates: &[FieldUpdate], end_pos: u32) {
        self.begin_frame();
        self.push_expr(base, PREC_REDUCE, false);
        self.push_static(" with {");
        if !updates.is_empty() {
            self.begin_frame();
            self.push_line();
            let mut prev_end = None;
            for (i, u) in updates.iter().enumerate() {
                let ustart = u.span.start.0;
                let uend = u.span.end.0;
                let next_bound = updates.get(i + 1).map_or(end_pos, |nu| nu.span.start.0);
                if i > 0 {
                    self.push_line();
                }
                self.push_drain_leading(ustart, false, prev_end, true);
                self.push_path(&u.path);
                self.push_static(" = ");
                self.push_expr(u.value, PREC_LAMBDA, false);
                if i + 1 < updates.len() {
                    self.push_char(',');
                } else {
                    self.push_trailing_comma();
                }
                self.push_drain_trailing(uend, next_bound, false);
                prev_end = Some(uend);
            }
            self.push_drain_dangling(end_pos, prev_end);
            self.end_nest();
            self.push_line();
        }
        self.push_char('}');
        self.end_group();
    }
}
