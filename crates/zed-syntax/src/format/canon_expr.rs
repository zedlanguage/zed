//! Iterative expression, binary-chain, and fluent method-chain Doc builders
//! for [`super::canon::CanonFmt`] (`R9-01b/canon-fmt`, `design/02-03 §§2–6`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{BinOp, CallArg, Expr, ExprId, ParBoolOp, UnaryOp};

use super::canon::CanonFmt;
use super::prec::{
    bin_prec_bounds, binary_lhs_min_prec_of, expr_prec_of, head_unsafe_of,
    infix_operand_needs_parens, needs_brace_body_parens_of, par_bool_prec,
};
use super::{
    PREC_INFIX, PREC_LAMBDA, PREC_POSTFIX, PREC_PREFIX, PREC_RANGE, PREC_REL, TPREC_UNION,
};

impl<'a> CanonFmt<'a> {
    pub(super) fn expand_expr(
        &mut self,
        id: ExprId,
        min_prec: u8,
        in_head: bool,
        force_multiline_block: bool,
        in_match_arm: bool,
    ) {
        let Some(expr) = self.arena.expr(id) else {
            return;
        };
        let prec = expr_prec_of(self.arena, id);
        let needs_parens = prec < min_prec || (in_head && head_unsafe_of(self.arena, id));
        let inner_match = in_match_arm && !needs_parens;
        if needs_parens {
            self.push_char('(');
        }
        match expr {
            Expr::Int(s) | Expr::Rat(s) | Expr::Float(s) | Expr::String(s) | Expr::Name(s) => {
                self.push_sym(*s);
            }
            Expr::StringInterp { raw, parts } => {
                if !self.sym(*raw).is_empty() {
                    self.push_sym(*raw);
                } else {
                    self.expand_string_interp(parts);
                }
            }
            Expr::Bool(b) => self.push_static(if *b { "true" } else { "false" }),
            Expr::This => self.push_static("this"),
            Expr::Hole => self.push_char('?'),
            Expr::Atom(s) => {
                self.push_char('#');
                self.push_sym(*s);
            }
            Expr::Unary { .. }
            | Expr::Binary { .. }
            | Expr::Is { .. }
            | Expr::Range { .. }
            | Expr::InfixCall { .. }
            | Expr::ParBool { .. } => self.expand_operator(expr),
            Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::Field { .. }
            | Expr::SafeField { .. }
            | Expr::ReadFacet { .. }
            | Expr::Index { .. } => self.expand_postfix(id, expr),
            _ => self.expand_expr_compound(id, expr, force_multiline_block, inner_match),
        }
        if needs_parens {
            self.push_char(')');
        }
    }

    fn expand_operator(&mut self, expr: &Expr) {
        match expr {
            Expr::Unary { op, operand } => {
                self.push_static(match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::Not => "!",
                });
                self.push_expr(*operand, PREC_PREFIX, false);
            }
            Expr::Binary { op, lhs, rhs } => self.expand_binary(*op, *lhs, *rhs),
            Expr::ParBool { op, operands } => self.expand_par_bool(*op, operands),
            Expr::Is {
                expr: e,
                negated,
                ty,
            } => {
                self.push_expr(*e, PREC_REL + 1, false);
                self.push_static(if *negated { " is not " } else { " is " });
                self.push_ty(*ty, TPREC_UNION);
            }
            Expr::Range { start, kind, end } => {
                self.push_expr(*start, PREC_RANGE + 1, false);
                self.push_static(kind.as_str());
                if let Some(hi) = end {
                    self.push_expr(*hi, PREC_RANGE + 1, false);
                }
            }
            Expr::InfixCall { op, lhs, rhs } => {
                self.begin_frame();
                self.push_infix_operand(*lhs, PREC_INFIX, true);
                self.begin_frame();
                self.push_drain_between(self.expr_end(*lhs), self.expr_start(*rhs));
                self.push_line();
                self.push_char('~');
                self.push_sym(*op);
                self.push_static("~ ");
                self.push_infix_operand(*rhs, PREC_INFIX + 1, false);
                self.end_nest();
                self.end_group();
            }
            _ => {}
        }
    }

    fn expand_binary(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId) {
        if op == BinOp::Pow {
            let (lp, rp) = bin_prec_bounds(op);
            let left_min = binary_lhs_min_prec_of(self.arena, op, lhs, lp);
            self.push_expr(lhs, left_min, false);
            self.push_char('^');
            self.push_expr(rhs, rp, false);
            return;
        }
        let tier = chain_tier(op);
        if tier == 0 {
            let (lp, rp) = bin_prec_bounds(op);
            let left_min = binary_lhs_min_prec_of(self.arena, op, lhs, lp);
            self.begin_frame();
            self.push_expr(lhs, left_min, false);
            self.begin_frame();
            self.push_drain_between(self.expr_end(lhs), self.expr_start(rhs));
            self.push_line();
            self.push_static(op.as_str());
            self.push_char(' ');
            self.push_expr(rhs, rp, false);
            self.end_nest();
            self.end_group();
            return;
        }
        self.expand_binary_chain(tier, op, lhs, rhs);
    }

    fn expand_binary_chain(&mut self, tier: u8, op: BinOp, lhs: ExprId, rhs: ExprId) {
        let mut steps: Vec<(BinOp, ExprId)> = vec![(op, rhs)];
        let mut head = lhs;
        let mut head_op = op;
        while let Some(Expr::Binary {
            op: cur_op,
            lhs: cur_lhs,
            rhs: cur_rhs,
        }) = self.arena.expr(head)
        {
            if chain_tier(*cur_op) != tier {
                break;
            }
            let (lp, _) = bin_prec_bounds(head_op);
            if binary_lhs_min_prec_of(self.arena, head_op, head, lp) > lp {
                break;
            }
            steps.push((*cur_op, *cur_rhs));
            head = *cur_lhs;
            head_op = *cur_op;
        }
        steps.reverse();

        let (base_lp, _) = bin_prec_bounds(head_op);
        let head_min = binary_lhs_min_prec_of(self.arena, head_op, head, base_lp);
        self.begin_frame();
        self.push_expr(head, head_min, false);
        self.begin_frame();
        let mut prev_end = self.expr_end(head);
        for (step_op, step_rhs) in steps {
            let (_, rp) = bin_prec_bounds(step_op);
            let rhs_start = self.expr_start(step_rhs);
            self.push_drain_between(prev_end, rhs_start);
            self.push_line();
            self.push_static(step_op.as_str());
            self.push_char(' ');
            self.push_expr(step_rhs, rp, false);
            prev_end = self.expr_end(step_rhs);
        }
        self.end_nest();
        self.end_group();
    }

    fn expand_par_bool(&mut self, op: ParBoolOp, operands: &[ExprId]) {
        let child_prec = par_bool_prec(op) + 1;
        let Some((&first, rest)) = operands.split_first() else {
            return;
        };
        self.begin_frame();
        self.push_expr(first, child_prec, false);
        if !rest.is_empty() {
            self.begin_frame();
            let mut prev_end = self.expr_end(first);
            for &operand in rest {
                self.push_drain_between(prev_end, self.expr_start(operand));
                self.push_line();
                self.push_static(op.as_str());
                self.push_char(' ');
                self.push_expr(operand, child_prec, false);
                prev_end = self.expr_end(operand);
            }
            self.end_nest();
        }
        self.end_group();
    }

    fn push_infix_operand(&mut self, id: ExprId, min_prec: u8, is_lhs: bool) {
        let needs_guard = expr_prec_of(self.arena, id) >= min_prec
            && infix_operand_needs_parens(self.arena, id, is_lhs);
        if needs_guard {
            self.push_char('(');
            self.push_expr(id, PREC_LAMBDA, false);
            self.push_char(')');
        } else {
            self.push_expr(id, min_prec, false);
        }
    }

    pub(super) fn push_arrow_body(&mut self, body: ExprId, min_prec: u8, in_match_arm: bool) {
        let wrap = expr_prec_of(self.arena, body) >= min_prec
            && needs_brace_body_parens_of(self.arena, body);
        if wrap {
            self.push_char('(');
            self.push_expr(body, PREC_LAMBDA, false);
            self.push_char(')');
        } else {
            self.push_expr_match(body, min_prec, in_match_arm);
        }
    }

    fn expand_postfix(&mut self, id: ExprId, expr: &Expr) {
        if let Some((root, steps, is_fluent)) = self.collect_postfix_chain(id) {
            if is_fluent {
                self.emit_fluent_chain(root, &steps);
            } else {
                self.emit_plain_postfix_chain(root, &steps);
            }
            return;
        }
        if let Expr::Call { callee, args } = expr {
            let wrap_field = matches!(self.arena.expr(*callee), Some(Expr::Field { .. }));
            if wrap_field {
                self.push_char('(');
            }
            self.push_expr(*callee, PREC_POSTFIX, false);
            if wrap_field {
                self.push_char(')');
            }
            self.push_expr_call_args(id, args);
        }
    }

    fn push_drain_after_tok(&mut self, prev_end: u32, step_end: u32) {
        let comments = &self.trivia.comments;
        let idx = comments.partition_point(|c| c.start < prev_end);
        let mut bound = prev_end;
        for c in &comments[idx..] {
            if c.start >= step_end || c.prev_tok_end != prev_end {
                break;
            }
            bound = c.end;
        }
        if bound > prev_end {
            self.push_drain_between(prev_end, bound);
        }
    }

    fn emit_plain_postfix_chain(&mut self, root: ExprId, steps: &[ChainStep]) {
        self.push_expr(root, PREC_POSTFIX, false);
        let mut prev_end = self.expr_end(root);
        for &step in steps {
            let step_end = self.expr_end(step.expr_id());
            self.push_drain_after_tok(prev_end, step_end);
            match step {
                ChainStep::Method {
                    id,
                    method,
                    mutable,
                } => {
                    self.push_static(if mutable { "*." } else { "." });
                    self.push_sym(method);
                    if let Some(args) = self.method_args(id) {
                        self.push_expr_call_args(id, args);
                    }
                }
                ChainStep::Field { field, .. } => {
                    self.push_char('.');
                    self.push_sym(field);
                }
                ChainStep::SafeField { field, .. } => {
                    self.push_static("?.");
                    self.push_sym(field);
                }
                ChainStep::ReadFacet { facet, .. } => {
                    self.push_static("::");
                    self.push_sym(facet);
                }
                ChainStep::Index { index, .. } => {
                    self.push_char('[');
                    self.push_expr(index, PREC_LAMBDA, false);
                    self.push_char(']');
                }
            }
            prev_end = step_end;
        }
    }

    fn collect_postfix_chain(&self, id: ExprId) -> Option<(ExprId, Vec<ChainStep>, bool)> {
        let mut steps = Vec::new();
        let mut method_count = 0usize;
        let mut cur = id;
        loop {
            match self.arena.expr(cur) {
                Some(Expr::MethodCall {
                    receiver, method, ..
                }) => {
                    method_count += 1;
                    steps.push(ChainStep::Method {
                        id: cur,
                        method: *method,
                        mutable: false,
                    });
                    cur = *receiver;
                }
                Some(Expr::MutMethodCall {
                    receiver, method, ..
                }) => {
                    method_count += 1;
                    steps.push(ChainStep::Method {
                        id: cur,
                        method: *method,
                        mutable: true,
                    });
                    cur = *receiver;
                }
                Some(Expr::Field { receiver, field }) => {
                    steps.push(ChainStep::Field {
                        id: cur,
                        field: *field,
                    });
                    cur = *receiver;
                }
                Some(Expr::SafeField { receiver, field }) => {
                    steps.push(ChainStep::SafeField {
                        id: cur,
                        field: *field,
                    });
                    cur = *receiver;
                }
                Some(Expr::ReadFacet { receiver, facet }) => {
                    steps.push(ChainStep::ReadFacet {
                        id: cur,
                        facet: *facet,
                    });
                    cur = *receiver;
                }
                Some(Expr::Index { receiver, index }) => {
                    steps.push(ChainStep::Index {
                        id: cur,
                        index: *index,
                    });
                    cur = *receiver;
                }
                _ => break,
            }
        }
        if steps.is_empty() {
            return None;
        }
        steps.reverse();
        Some((cur, steps, method_count >= 2))
    }

    fn emit_fluent_chain(&mut self, root: ExprId, steps: &[ChainStep]) {
        self.begin_frame();
        self.push_expr(root, PREC_POSTFIX, false);
        self.begin_frame();
        let mut prev_end = self.expr_end(root);
        for (i, step) in steps.iter().enumerate() {
            let step_end = self.expr_end(step.expr_id());
            let next_bound = steps
                .get(i + 1)
                .map_or(step_end, |s| self.expr_end(s.expr_id()));
            match *step {
                ChainStep::Method {
                    id,
                    method,
                    mutable,
                } => {
                    self.push_drain_trailing(prev_end, step_end, true);
                    self.push_soft_line();
                    self.push_static(if mutable { "*." } else { "." });
                    self.push_sym(method);
                    if let Some(args) = self.method_args(id) {
                        self.push_expr_call_args(id, args);
                    }
                    if i + 1 < steps.len() {
                        self.push_drain_trailing(step_end, next_bound, true);
                    }
                }
                ChainStep::Field { field, .. } => {
                    self.push_drain_after_tok(prev_end, step_end);
                    self.push_char('.');
                    self.push_sym(field);
                }
                ChainStep::SafeField { field, .. } => {
                    self.push_drain_after_tok(prev_end, step_end);
                    self.push_static("?.");
                    self.push_sym(field);
                }
                ChainStep::ReadFacet { facet, .. } => {
                    self.push_drain_after_tok(prev_end, step_end);
                    self.push_static("::");
                    self.push_sym(facet);
                }
                ChainStep::Index { index, .. } => {
                    self.push_drain_after_tok(prev_end, step_end);
                    self.push_char('[');
                    self.push_expr(index, PREC_LAMBDA, false);
                    self.push_char(']');
                }
            }
            prev_end = step_end;
        }
        self.end_nest();
        self.end_group();
    }

    fn method_args(&self, id: ExprId) -> Option<&'a [CallArg]> {
        match self.arena.expr(id) {
            Some(Expr::MethodCall { args, .. } | Expr::MutMethodCall { args, .. }) => Some(args),
            _ => None,
        }
    }

    pub(super) fn expr_start(&self, id: ExprId) -> u32 {
        self.arena.expr_span(id).map_or(u32::MAX, |s| s.start.0)
    }

    pub(super) fn expr_end(&self, id: ExprId) -> u32 {
        self.arena.expr_span(id).map_or(u32::MAX, |s| s.end.0)
    }
}

#[derive(Clone, Copy)]
enum ChainStep {
    Method {
        id: ExprId,
        method: SymId,
        mutable: bool,
    },
    Field {
        id: ExprId,
        field: SymId,
    },
    SafeField {
        id: ExprId,
        field: SymId,
    },
    ReadFacet {
        id: ExprId,
        facet: SymId,
    },
    Index {
        id: ExprId,
        index: ExprId,
    },
}

impl ChainStep {
    const fn expr_id(self) -> ExprId {
        match self {
            Self::Method { id, .. }
            | Self::Field { id, .. }
            | Self::SafeField { id, .. }
            | Self::ReadFacet { id, .. }
            | Self::Index { id, .. } => id,
        }
    }
}

const fn chain_tier(op: BinOp) -> u8 {
    match op {
        BinOp::Or => 1,
        BinOp::And => 2,
        BinOp::Add | BinOp::Sub | BinOp::Concat => 3,
        BinOp::Mul | BinOp::Div | BinOp::IntDiv | BinOp::Mod => 4,
        _ => 0,
    }
}
