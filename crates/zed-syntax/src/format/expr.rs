//! Iterative expression formatting expansion helpers for [`super::Fmt`].

#![forbid(unsafe_code)]

use crate::ast::{
    BinOp, BindTarget, DisplayExpr, Expr, ExprId, FieldUpdate, ForGen, MatchArm, Param,
    RecordField, StmtId, StringPart, UnaryOp,
};

use super::prec::{bin_prec_bounds, comma_item_min_prec_of, infix_operand_needs_parens};
use super::{
    Fmt, PREC_ELSE, PREC_INFIX, PREC_LAMBDA, PREC_OR, PREC_POSTFIX, PREC_PREFIX, PREC_RANGE,
    PREC_REDUCE, PREC_REL, TPREC_UNION,
};

impl Fmt<'_> {
    pub(super) fn expand_expr(
        &mut self,
        id: ExprId,
        min_prec: u8,
        ind: usize,
        in_head: bool,
        in_match_arm: bool,
    ) {
        let Some(expr) = self.arena.expr(id) else {
            return;
        };
        let prec = self.expr_prec(id);
        // Once `head_unsafe(id)` is checked here, no descendant can be head-unsafe
        // when `needs_parens` is false, so children always receive `in_head = false`.
        let needs_parens = prec < min_prec || (in_head && self.head_unsafe(id));
        let inner_match_arm = in_match_arm && !needs_parens;
        if needs_parens {
            self.push_char('(');
        }
        self.expand_expr_body(id, expr, ind, inner_match_arm);
        if needs_parens {
            self.push_char(')');
        }
    }

    fn expand_expr_body(&mut self, id: ExprId, expr: &Expr, ind: usize, inner_match_arm: bool) {
        match expr {
            Expr::Int(s) | Expr::Rat(s) | Expr::Float(s) | Expr::String(s) | Expr::Name(s) => {
                self.push_sym(*s);
            }
            Expr::StringInterp { raw, parts } => {
                if !self.sym(*raw).is_empty() {
                    self.push_sym(*raw);
                } else {
                    self.expand_string_interp(parts, ind);
                }
            }
            Expr::Bool(b) => self.push_str(if *b { "true" } else { "false" }),
            Expr::This => self.push_str("this"),
            Expr::Atom(s) => {
                self.push_char('#');
                self.push_sym(*s);
            }
            Expr::Unary { .. }
            | Expr::Binary { .. }
            | Expr::Is { .. }
            | Expr::Range { .. }
            | Expr::InfixCall { .. } => self.expand_operator(expr, ind),
            Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::Field { .. }
            | Expr::SafeField { .. }
            | Expr::ReadFacet { .. }
            | Expr::Index { .. } => self.expand_postfix(id, expr, ind),
            Expr::Tuple(items) => self.expand_tuple(items, ind),
            Expr::Array(items) => self.expand_array(items, ind),
            Expr::Record(fields) => self.expand_record(fields, ind),
            Expr::Display(display) => self.expand_display(display, ind),
            Expr::Block { stmts, tail } => self.expand_block(stmts, *tail, ind),
            Expr::Lambda { params, body } => {
                self.expand_lambda(id, params, *body, ind, inner_match_arm);
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => self.expand_if_with_style(id, *cond, *then_branch, *else_branch, ind),
            Expr::Else { expr: base, arms } => {
                self.expand_else(*base, arms, ind, inner_match_arm);
            }
            Expr::Match { scrutinee, arms } => self.expand_match(*scrutinee, arms, ind),
            Expr::With { base, updates } => self.expand_with(*base, updates, ind),
            Expr::WithFacet { base, facet, args } => {
                self.expand_with_facet(id, *base, *facet, args, ind);
            }
            Expr::Without { base, facet, args } => {
                self.expand_without(id, *base, *facet, args.as_deref(), ind);
            }
            Expr::For { gens, guard, body } => self.expand_for(gens, *guard, *body, ind),
            Expr::Loop { step_var, body } => self.expand_loop(*step_var, *body, ind),
            Expr::ParBool { op, operands } => self.expand_par_bool(*op, operands, ind),
            Expr::Annotated { annots, expr } => self.expand_annotated_expr(id, annots, *expr, ind),
            Expr::Remap(r) => self.expand_remap(r, ind),
            Expr::OpFunc(op) => {
                self.push_char('(');
                self.push_str(op.as_str());
                self.push_char(')');
            }
            Expr::Hole => self.push_char('?'),
            Expr::Error => self.push_str("/* error */"),
        }
    }

    fn expand_operator(&mut self, expr: &Expr, ind: usize) {
        match expr {
            Expr::Unary { op, operand } => {
                self.push_str(match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::Not => "!",
                });
                self.push_expr(*operand, PREC_PREFIX, ind, false);
            }
            Expr::Binary { op, lhs, rhs } => self.expand_binary(*op, *lhs, *rhs, ind),
            Expr::Is {
                expr: e,
                negated,
                ty,
            } => {
                self.push_expr(*e, PREC_REL + 1, ind, false);
                self.push_str(if *negated { " is not " } else { " is " });
                self.push_ty(*ty, TPREC_UNION);
            }
            Expr::Range { start, kind, end } => {
                self.push_expr(*start, PREC_RANGE + 1, ind, false);
                self.push_str(kind.as_str());
                if let Some(hi) = end {
                    self.push_expr(*hi, PREC_RANGE + 1, ind, false);
                }
            }
            Expr::InfixCall { op, lhs, rhs } => {
                self.push_infix_operand(*lhs, PREC_INFIX, true, ind);
                self.push_str(" ~");
                self.push_sym(*op);
                self.push_str("~ ");
                self.push_infix_operand(*rhs, PREC_INFIX + 1, false, ind);
            }
            _ => {}
        }
    }

    fn push_infix_operand(&mut self, id: ExprId, min_prec: u8, is_lhs: bool, ind: usize) {
        let needs_guard =
            self.expr_prec(id) >= min_prec && infix_operand_needs_parens(self.arena, id, is_lhs);
        if needs_guard {
            self.push_char('(');
            self.push_expr(id, PREC_LAMBDA, ind, false);
            self.push_char(')');
        } else {
            self.push_expr(id, min_prec, ind, false);
        }
    }

    fn push_arrow_body(&mut self, body: ExprId, min_prec: u8, ind: usize, in_match_arm: bool) {
        let wrap = self.expr_prec(body) >= min_prec && self.needs_brace_body_parens(body);
        if wrap {
            self.push_char('(');
            self.push_expr(body, PREC_LAMBDA, ind, false);
            self.push_char(')');
        } else {
            self.push_expr_ctx(body, min_prec, ind, false, in_match_arm);
        }
    }

    fn expand_binary(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, ind: usize) {
        let (lp, rp) = bin_prec_bounds(op);
        self.push_expr(lhs, self.binary_lhs_min_prec(op, lhs, lp), ind, false);
        if op == BinOp::Pow {
            // Canonical tight exponentiation `a^b` (`design/02-03 §4`).
            self.push_char('^');
        } else {
            self.push_char(' ');
            self.push_str(op.as_str());
            self.push_char(' ');
        }
        self.push_expr(rhs, rp, ind, false);
    }

    fn expand_postfix(&mut self, id: ExprId, expr: &Expr, ind: usize) {
        match expr {
            Expr::Call { callee, args } => {
                // Parenthesize `Expr::Field` callees `(a.f)(x)` so they do not
                // reparse as `Expr::MethodCall`.
                let wrap_field = matches!(self.arena.expr(*callee), Some(Expr::Field { .. }));
                if wrap_field {
                    self.push_char('(');
                }
                self.push_expr(*callee, PREC_POSTFIX, ind, false);
                if wrap_field {
                    self.push_char(')');
                }
                self.push_expr_call_args(id, args, ind);
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => {
                self.push_expr(*receiver, PREC_POSTFIX, ind, false);
                self.push_char('.');
                self.push_sym(*method);
                self.push_expr_call_args(id, args, ind);
            }
            Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => self.expand_mut_method_call(id, *receiver, *method, args, ind),
            Expr::Field { receiver, field } => {
                self.push_expr(*receiver, PREC_POSTFIX, ind, false);
                self.push_char('.');
                self.push_sym(*field);
            }
            Expr::SafeField { receiver, field } => {
                self.push_expr(*receiver, PREC_POSTFIX, ind, false);
                self.push_str("?.");
                self.push_sym(*field);
            }
            Expr::ReadFacet { receiver, facet } => {
                self.push_expr(*receiver, PREC_POSTFIX, ind, false);
                self.push_str("::");
                self.push_sym(*facet);
            }
            Expr::Index { receiver, index } => {
                self.push_expr(*receiver, PREC_POSTFIX, ind, false);
                self.push_char('[');
                self.push_expr(*index, PREC_LAMBDA, ind, false);
                self.push_char(']');
            }
            _ => {}
        }
    }

    fn expand_tuple(&mut self, items: &[ExprId], ind: usize) {
        self.push_char('(');
        for (i, &item) in items.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            let mp = comma_item_min_prec_of(self.arena, item, items.get(i + 1).copied());
            self.push_expr(item, mp, ind, false);
        }
        if items.len() == 1 {
            self.push_char(',');
        }
        self.push_char(')');
    }

    fn expand_array(&mut self, items: &[ExprId], ind: usize) {
        self.push_char('[');
        for (i, &item) in items.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_expr(item, PREC_ELSE, ind, false);
        }
        self.push_char(']');
    }

    fn expand_record(&mut self, fields: &[RecordField], ind: usize) {
        self.push_str("{ ");
        for (i, field) in fields.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_sym(field.name);
            self.push_char(':');
            if let Some(val) = field.value {
                self.push_char(' ');
                self.push_expr(val, PREC_LAMBDA, ind, false);
            }
        }
        self.push_str(" }");
    }

    fn expand_display(&mut self, display: &DisplayExpr, ind: usize) {
        match display {
            DisplayExpr::Empty => self.push_str("{}"),
            DisplayExpr::Set(items) => {
                self.push_str("{ ");
                for (i, &item) in items.iter().enumerate() {
                    if i > 0 {
                        self.push_str(", ");
                    }
                    self.push_expr(item, PREC_ELSE, ind, false);
                }
                self.push_str(" }");
            }
            DisplayExpr::Map(entries) | DisplayExpr::BiMap(entries) => {
                let sep = if matches!(display, DisplayExpr::BiMap(_)) {
                    " <-> "
                } else {
                    " -> "
                };
                self.push_str("{ ");
                for (i, &(k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        self.push_str(", ");
                    }
                    self.push_expr(k, PREC_ELSE, ind, false);
                    self.push_str(sep);
                    let vp = if i + 1 < entries.len() {
                        PREC_OR
                    } else {
                        PREC_ELSE
                    };
                    self.push_expr(v, vp, ind, false);
                }
                self.push_str(" }");
            }
        }
    }

    fn expand_block(&mut self, stmts: &[StmtId], tail: Option<ExprId>, ind: usize) {
        if stmts.is_empty() && tail.is_none() {
            self.push_str("{}");
            return;
        }
        self.push_str("{\n");
        for &s in stmts {
            self.push_indent(ind + 1);
            self.push_stmt(s, ind + 1);
            self.push_char('\n');
        }
        if let Some(t) = tail {
            let wrap_lambda =
                stmts.is_empty() && matches!(self.arena.expr(t), Some(Expr::Lambda { .. }));
            self.push_indent(ind + 1);
            if wrap_lambda {
                self.push_char('(');
            }
            self.push_expr(t, PREC_LAMBDA, ind + 1, false);
            if wrap_lambda {
                self.push_char(')');
            }
            self.push_char('\n');
        }
        self.push_indent(ind);
        self.push_char('}');
    }

    fn expand_lambda(
        &mut self,
        id: ExprId,
        params: &[Param],
        body: ExprId,
        ind: usize,
        in_match_arm: bool,
    ) {
        if let [p] = params
            && p.ty.is_none()
            && p.default.is_none()
            && !self.arena.is_erased_param(p)
            && self.arena.expr_param_pat(id, 0).is_none()
        {
            self.push_sym(p.name);
        } else {
            self.push_expr_params(id, params, ind);
        }
        self.push_str(" -> ");
        self.push_arrow_body(body, PREC_LAMBDA, ind, in_match_arm);
    }

    fn expand_match(&mut self, scrutinee: ExprId, arms: &[MatchArm], ind: usize) {
        self.push_str("match ");
        self.push_expr(scrutinee, PREC_ELSE, ind, true);
        self.push_str(" { ");
        for (i, arm) in arms.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_pat(arm.pat);
            if let Some(g) = arm.guard {
                self.push_str(" where ");
                // `PREC_OR` keeps parens around `where (x else #a) -> body`.
                self.push_expr(g, PREC_OR, ind, false);
            }
            self.push_str(" -> ");
            self.push_arrow_body(arm.body, PREC_LAMBDA, ind, true);
        }
        self.push_str(" }");
    }

    fn expand_with(&mut self, base: ExprId, updates: &[FieldUpdate], ind: usize) {
        self.push_expr(base, PREC_REDUCE, ind, false);
        self.push_str(" with { ");
        for (i, u) in updates.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_path(&u.path);
            self.push_str(" = ");
            self.push_expr(u.value, PREC_LAMBDA, ind, false);
        }
        self.push_str(" }");
    }

    fn expand_for(&mut self, gens: &[ForGen], guard: Option<ExprId>, body: ExprId, ind: usize) {
        self.push_str("for ");
        for (i, g) in gens.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            for (bi, b) in g.binders.iter().enumerate() {
                if bi > 0 {
                    self.push_str(" -> ");
                }
                match *b {
                    BindTarget::Name(sym) => self.push_sym(sym),
                    BindTarget::Wild => self.push_char('_'),
                }
            }
            self.push_str(" in ");
            let next_wild_arrow = gens.get(i + 1).is_some_and(|ng| {
                ng.binders.len() >= 2 && matches!(ng.binders.first(), Some(BindTarget::Wild))
            });
            let iter_prec = if next_wild_arrow && super::prec::ends_with_else_of(self.arena, g.iter)
            {
                PREC_OR
            } else {
                PREC_ELSE
            };
            self.push_expr(g.iter, iter_prec, ind, true);
        }
        if let Some(gd) = guard {
            self.push_str(" where ");
            self.push_expr(gd, PREC_ELSE, ind, true);
        } else if self.try_expand_for_where_match(body, ind) {
            return;
        }
        self.push_char(' ');
        self.push_expr(body, PREC_LAMBDA, ind, false);
    }

    fn expand_string_interp(&mut self, parts: &[StringPart], ind: usize) {
        // Verbatim (non-dedent) triple-quoted wrapper allows multiline holes (`Block`, `Loop`,
        // `Match`) at arbitrary nesting depth in `O(1)` without triggering canonical dedent or
        // premature closing because `expand_interp_literal` escapes newlines and quotes.
        self.push_str("\"\"\"");
        for (idx, part) in parts.iter().enumerate() {
            match *part {
                StringPart::Literal(sym) => {
                    let followed_by_hole = matches!(parts.get(idx + 1), Some(StringPart::Hole(_)));
                    self.expand_interp_literal(sym, followed_by_hole);
                }
                StringPart::Hole(hole) => {
                    self.push_str("${");
                    self.push_expr(hole, PREC_LAMBDA, ind, false);
                    self.push_char('}');
                }
            }
        }
        self.push_str("\"\"\"");
    }

    fn expand_interp_literal(&mut self, sym: zed_intern::SymId, followed_by_hole: bool) {
        let text = self.sym(sym);
        let mut chars = text.chars().peekable();
        while let Some(ch) = chars.next() {
            match ch {
                '\n' => self.push_str("\\n"),
                '\r' => self.push_str("\\r"),
                '\t' => self.push_str("\\t"),
                '\0' => self.push_str("\\0"),
                '\\' => self.push_str("\\\\"),
                '"' => self.push_str("\\\""),
                '$' if chars.peek() == Some(&'{')
                    || (chars.peek().is_none() && followed_by_hole) =>
                {
                    self.push_str("\\$");
                }
                // Escape control chars and non-ASCII scalar values so expanded
                // literals are strictly printable ASCII, preserving NFC and
                // avoiding forbidden bidirectional control characters on re-lex.
                other if other.is_control() || !other.is_ascii() => {
                    self.push_unicode_escape(other);
                }
                other => self.push_char(other),
            }
        }
    }

    fn push_unicode_escape(&mut self, ch: char) {
        const HEX: &[u8; 16] = b"0123456789ABCDEF";
        let cp = ch as u32;
        self.push_str("\\u{");
        let digits = if cp > 0xFFFF { 6 } else { 4 };
        let mut started = false;
        for shift in (0..digits).rev() {
            let nib = ((cp >> (shift * 4)) & 0xF) as usize;
            if nib != 0 || started || shift < 4 {
                started = true;
                self.push_char(char::from(HEX[nib]));
            }
        }
        self.push_char('}');
    }
}
