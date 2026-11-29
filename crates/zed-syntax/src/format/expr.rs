//! Expression precedence and minimal-parentheses formatting.

use std::fmt::Write;

use crate::ast::{
    BinOp, BindTarget, ElseArm, Expr, ExprId, FieldUpdate, ForGen, MatchArm, Param, RecordField,
    StmtId, UnaryOp,
};

use super::{
    Fmt, PREC_ADD, PREC_AND, PREC_ATOM, PREC_ELSE, PREC_EQ, PREC_INFIX, PREC_LAMBDA, PREC_MUL,
    PREC_OR, PREC_POSTFIX, PREC_POW, PREC_PREFIX, PREC_RANGE, PREC_REDUCE, PREC_REL, TPREC_UNION,
};

impl Fmt<'_> {
    /// True if `id` begins with `{ ... }` at expression-start (including
    /// `{ a: 1 } ~f~ k`, keeping round-trip syntax unambiguous).
    pub(super) fn starts_with_block(&self, id: ExprId) -> bool {
        let Some(e) = self.arena.expr(id) else {
            return false;
        };
        match e {
            Expr::Block { .. } | Expr::Record(_) => true,
            Expr::Binary { lhs, .. }
            | Expr::InfixCall { lhs, .. }
            | Expr::Is { expr: lhs, .. }
            | Expr::Range { start: lhs, .. }
            | Expr::Call { callee: lhs, .. }
            | Expr::MethodCall { receiver: lhs, .. }
            | Expr::Field { receiver: lhs, .. }
            | Expr::SafeField { receiver: lhs, .. }
            | Expr::ReadFacet { receiver: lhs, .. }
            | Expr::Index { receiver: lhs, .. }
            | Expr::Else { expr: lhs, .. }
            | Expr::With { base: lhs, .. } => self.starts_with_block(*lhs),
            _ => false,
        }
    }

    /// True if `id` contains an unparenthesized `{ ... }` that would confuse
    /// an `if`/`match` head (checking BOTH `lhs` and `rhs` of `InfixCall`).
    pub(super) fn head_unsafe(&self, id: ExprId) -> bool {
        let Some(e) = self.arena.expr(id) else {
            return false;
        };
        match e {
            Expr::Block { .. } | Expr::Record(_) => true,
            Expr::Unary { operand, .. } => self.head_unsafe(*operand),
            Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
                self.head_unsafe(*lhs) || self.head_unsafe(*rhs)
            }
            Expr::Is { expr, .. }
            | Expr::Call { callee: expr, .. }
            | Expr::MethodCall { receiver: expr, .. }
            | Expr::Field { receiver: expr, .. }
            | Expr::SafeField { receiver: expr, .. }
            | Expr::ReadFacet { receiver: expr, .. }
            | Expr::Index { receiver: expr, .. }
            | Expr::With { base: expr, .. } => self.head_unsafe(*expr),
            Expr::Range { start, end, .. } => {
                self.head_unsafe(*start) || end.is_some_and(|e| self.head_unsafe(e))
            }
            Expr::Else { expr, arms } => {
                self.head_unsafe(*expr) || arms.iter().any(|a| self.head_unsafe(a.body))
            }
            _ => false,
        }
    }

    fn expr_prec(&self, id: ExprId) -> u8 {
        match self.arena.expr(id) {
            Some(Expr::Lambda { .. }) => PREC_LAMBDA,
            Some(Expr::Else { .. }) => PREC_ELSE,
            Some(Expr::Binary { op, .. }) => bin_prec(*op),
            Some(Expr::Is { .. }) => PREC_REL,
            Some(Expr::With { .. }) => PREC_REDUCE,
            Some(Expr::Range { .. }) => PREC_RANGE,
            Some(Expr::InfixCall { .. }) => PREC_INFIX,
            Some(Expr::Unary { .. }) => PREC_PREFIX,
            Some(
                Expr::Call { .. }
                | Expr::MethodCall { .. }
                | Expr::Field { .. }
                | Expr::SafeField { .. }
                | Expr::ReadFacet { .. }
                | Expr::Index { .. },
            ) => PREC_POSTFIX,
            _ => PREC_ATOM,
        }
    }

    pub(super) fn expr(&mut self, id: ExprId, min_prec: u8, ind: usize, in_head: bool) {
        let Some(expr) = self.arena.expr(id) else {
            return;
        };
        let prec = self.expr_prec(id);
        let needs_parens = prec < min_prec || (in_head && self.head_unsafe(id));
        if needs_parens {
            self.out.push('(');
        }
        let child_head = if needs_parens { false } else { in_head };
        match expr {
            Expr::Int(s) | Expr::Rat(s) | Expr::Float(s) | Expr::String(s) | Expr::Name(s) => {
                self.out.push_str(self.sym(*s));
            }
            Expr::Bool(b) => self.out.push_str(if *b { "true" } else { "false" }),
            Expr::This => self.out.push_str("this"),
            Expr::Atom(s) => {
                self.out.push('#');
                self.out.push_str(self.sym(*s));
            }
            Expr::Unary { op, operand } => {
                self.out.push_str(match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::Not => "!",
                });
                self.expr(*operand, PREC_PREFIX, ind, child_head);
            }
            Expr::Binary { op, lhs, rhs } => {
                let p = bin_prec(*op);
                let (lp, rp) = if *op == BinOp::Pow {
                    (PREC_POSTFIX, PREC_PREFIX)
                } else {
                    (p, p + 1)
                };
                self.expr(*lhs, lp, ind, child_head);
                let _ = write!(self.out, " {} ", op.as_str());
                self.expr(*rhs, rp, ind, child_head);
            }
            Expr::Is {
                expr: e,
                negated,
                ty,
            } => {
                self.expr(*e, PREC_REL + 1, ind, child_head);
                self.out
                    .push_str(if *negated { " is not " } else { " is " });
                self.ty(*ty, TPREC_UNION);
            }
            Expr::Range { start, kind, end } => {
                self.expr(*start, PREC_RANGE + 1, ind, child_head);
                self.out.push_str(kind.as_str());
                if let Some(hi) = end {
                    self.expr(*hi, PREC_RANGE + 1, ind, child_head);
                }
            }
            Expr::InfixCall { op, lhs, rhs } => {
                self.expr(*lhs, PREC_INFIX, ind, child_head);
                let _ = write!(self.out, " ~{}~ ", self.sym(*op));
                self.expr(*rhs, PREC_INFIX + 1, ind, child_head);
            }
            Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::Field { .. }
            | Expr::SafeField { .. }
            | Expr::ReadFacet { .. }
            | Expr::Index { .. } => self.expr_postfix(expr, ind, child_head),
            Expr::Tuple(items) => self.expr_tuple(items, ind),
            Expr::Array(items) => self.expr_array(items, ind),
            Expr::Record(fields) => self.expr_record(fields, ind),
            Expr::Block { stmts, tail } => self.expr_block(stmts, *tail, ind),
            Expr::Lambda { params, body } => self.expr_lambda(params, *body, ind),
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => self.expr_if(*cond, *then_branch, *else_branch, ind),
            Expr::Else { expr: base, arms } => self.expr_else(*base, arms, ind, child_head),
            Expr::Match { scrutinee, arms } => self.expr_match(*scrutinee, arms, ind),
            Expr::With { base, updates } => self.expr_with(*base, updates, ind, child_head),
            Expr::For { gens, guard, body } => self.expr_for(gens, *guard, *body, ind),
            Expr::OpFunc(op) => {
                let _ = write!(self.out, "({})", op.as_str());
            }
            Expr::Error => self.out.push_str("/* error */"),
        }
        if needs_parens {
            self.out.push(')');
        }
    }

    fn expr_postfix(&mut self, expr: &Expr, ind: usize, child_head: bool) {
        match expr {
            Expr::Call { callee, args } => {
                self.expr(*callee, PREC_POSTFIX, ind, child_head);
                self.call_args(args, ind);
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => {
                self.expr(*receiver, PREC_POSTFIX, ind, child_head);
                self.out.push('.');
                self.out.push_str(self.sym(*method));
                self.call_args(args, ind);
            }
            Expr::Field { receiver, field } => {
                self.expr(*receiver, PREC_POSTFIX, ind, child_head);
                self.out.push('.');
                self.out.push_str(self.sym(*field));
            }
            Expr::SafeField { receiver, field } => {
                self.expr(*receiver, PREC_POSTFIX, ind, child_head);
                self.out.push_str("?.");
                self.out.push_str(self.sym(*field));
            }
            Expr::ReadFacet { receiver, facet } => {
                self.expr(*receiver, PREC_POSTFIX, ind, child_head);
                self.out.push_str("::");
                self.out.push_str(self.sym(*facet));
            }
            Expr::Index { receiver, index } => {
                self.expr(*receiver, PREC_POSTFIX, ind, child_head);
                self.out.push('[');
                self.expr(*index, PREC_LAMBDA, ind, false);
                self.out.push(']');
            }
            _ => {}
        }
    }

    fn expr_tuple(&mut self, items: &[ExprId], ind: usize) {
        self.out.push('(');
        for (i, &item) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.expr(item, PREC_LAMBDA, ind, false);
        }
        if items.len() == 1 {
            self.out.push(',');
        }
        self.out.push(')');
    }

    fn expr_array(&mut self, items: &[ExprId], ind: usize) {
        self.out.push('[');
        for (i, &item) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.expr(item, PREC_ELSE, ind, false);
        }
        self.out.push(']');
    }

    fn expr_record(&mut self, fields: &[RecordField], ind: usize) {
        self.out.push_str("{ ");
        for (i, field) in fields.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.out.push_str(self.sym(field.name));
            self.out.push(':');
            if let Some(val) = field.value {
                self.out.push(' ');
                self.expr(val, PREC_LAMBDA, ind, false);
            }
        }
        self.out.push_str(" }");
    }

    fn expr_block(&mut self, stmts: &[StmtId], tail: Option<ExprId>, ind: usize) {
        if stmts.is_empty() && tail.is_none() {
            self.out.push_str("{}");
            return;
        }
        self.out.push_str("{\n");
        for &s in stmts {
            self.indent(ind + 1);
            self.stmt(s, ind + 1);
            self.out.push('\n');
        }
        if let Some(t) = tail {
            self.indent(ind + 1);
            self.expr(t, PREC_LAMBDA, ind + 1, false);
            self.out.push('\n');
        }
        self.indent(ind);
        self.out.push('}');
    }

    fn expr_lambda(&mut self, params: &[Param], body: ExprId, ind: usize) {
        if let [p] = params
            && !p.positional
            && p.ty.is_none()
            && p.default.is_none()
        {
            self.out.push_str(self.sym(p.name));
        } else {
            self.params(params, ind);
        }
        self.out.push_str(" -> ");
        self.expr(body, PREC_LAMBDA, ind, false);
    }

    fn expr_if(
        &mut self,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        ind: usize,
    ) {
        self.out.push_str("if ");
        self.expr(cond, PREC_ELSE, ind, true);
        self.out.push(' ');
        self.expr(then_branch, PREC_LAMBDA, ind, false);
        if let Some(eb) = else_branch {
            self.out.push_str(" else ");
            self.expr(eb, PREC_LAMBDA, ind, false);
        }
    }

    fn ends_with_open_if(&self, id: ExprId) -> bool {
        match self.arena.expr(id) {
            Some(Expr::If {
                else_branch: None, ..
            }) => true,
            Some(Expr::If {
                else_branch: Some(eb),
                ..
            }) => self.ends_with_open_if(*eb),
            _ => false,
        }
    }

    fn expr_else(&mut self, base: ExprId, arms: &[ElseArm], ind: usize, child_head: bool) {
        if self.ends_with_open_if(base) {
            self.out.push('(');
            self.expr(base, PREC_OR, ind, false);
            self.out.push(')');
        } else {
            self.expr(base, PREC_OR, ind, child_head);
        }
        for arm in arms {
            self.out.push_str(" else ");
            if let Some(pat) = arm.pat {
                self.pat(pat);
                self.out.push_str(" -> ");
            }
            self.expr(arm.body, PREC_OR, ind, child_head);
        }
    }

    fn expr_match(&mut self, scrutinee: ExprId, arms: &[MatchArm], ind: usize) {
        self.out.push_str("match ");
        self.expr(scrutinee, PREC_ELSE, ind, true);
        self.out.push_str(" { ");
        for (i, arm) in arms.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.pat(arm.pat);
            if let Some(g) = arm.guard {
                self.out.push_str(" where ");
                self.expr(g, PREC_ELSE, ind, false);
            }
            self.out.push_str(" -> ");
            self.expr(arm.body, PREC_LAMBDA, ind, false);
        }
        self.out.push_str(" }");
    }

    fn expr_with(&mut self, base: ExprId, updates: &[FieldUpdate], ind: usize, child_head: bool) {
        self.expr(base, PREC_REDUCE, ind, child_head);
        self.out.push_str(" with { ");
        for (i, u) in updates.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.path(&u.path);
            self.out.push_str(" = ");
            self.expr(u.value, PREC_LAMBDA, ind, false);
        }
        self.out.push_str(" }");
    }

    fn expr_for(&mut self, gens: &[ForGen], guard: Option<ExprId>, body: ExprId, ind: usize) {
        self.out.push_str("for ");
        for (i, g) in gens.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            for (bi, b) in g.binders.iter().enumerate() {
                if bi > 0 {
                    self.out.push_str(" -> ");
                }
                match *b {
                    BindTarget::Name(sym) => self.out.push_str(self.sym(sym)),
                    BindTarget::Wild => self.out.push('_'),
                }
            }
            self.out.push_str(" in ");
            self.expr(g.iter, PREC_ELSE, ind, true);
        }
        if let Some(gd) = guard {
            self.out.push_str(" where ");
            self.expr(gd, PREC_ELSE, ind, true);
        }
        self.out.push(' ');
        self.expr(body, PREC_LAMBDA, ind, false);
    }
}

const fn bin_prec(op: BinOp) -> u8 {
    match op {
        BinOp::Or => PREC_OR,
        BinOp::And => PREC_AND,
        BinOp::Eq | BinOp::Ne => PREC_EQ,
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In | BinOp::NotIn => PREC_REL,
        BinOp::Reduce => PREC_REDUCE,
        BinOp::Add | BinOp::Sub | BinOp::Concat => PREC_ADD,
        BinOp::Mul | BinOp::Div | BinOp::IntDiv | BinOp::Mod => PREC_MUL,
        BinOp::Pow => PREC_POW,
    }
}
