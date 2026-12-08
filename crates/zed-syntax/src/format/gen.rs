//! Iterative formatting expansion helpers for generation `loop`, `initial`,
//! `while`/`until`/`break`, `IndexedDef`, `*.` mutating call, and `with facet(...)`.

use zed_intern::SymId;

use crate::ast::{BoundaryItem, BracketRefineItem, CallArg, ExprId, IndexKey, MeasureConstraint};

use super::{Fmt, PREC_ADD, PREC_LAMBDA, PREC_POSTFIX, PREC_REDUCE};

impl Fmt<'_> {
    pub(super) fn expand_loop(&mut self, step_var: Option<SymId>, body: ExprId, ind: usize) {
        self.push_str("loop ");
        if let Some(var) = step_var {
            self.push_sym(var);
            self.push_char(' ');
        }
        self.push_expr(body, PREC_LAMBDA, ind, false);
    }

    pub(super) fn expand_mut_method_call(
        &mut self,
        id: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
        ind: usize,
    ) {
        self.push_expr(receiver, PREC_POSTFIX, ind, false);
        self.push_str("*.");
        self.push_sym(method);
        self.push_expr_call_args(id, args, ind);
    }

    pub(super) fn expand_with_facet(
        &mut self,
        id: ExprId,
        base: ExprId,
        facet: SymId,
        args: &[CallArg],
        ind: usize,
    ) {
        self.push_expr(base, PREC_REDUCE, ind, false);
        self.push_str(" with ");
        self.push_sym(facet);
        self.push_expr_call_args(id, args, ind);
    }

    pub(super) fn push_indexed_def(
        &mut self,
        local: bool,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        ind: usize,
    ) {
        if local {
            self.push_str("local ");
        }
        self.push_sym(name);
        self.push_index_keys(keys, ind);
        self.push_str(" = ");
        self.push_expr(value, PREC_LAMBDA, ind, false);
        if !boundaries.is_empty() {
            self.push_str(" with ");
            for (i, item) in boundaries.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                self.push_sym(item.name);
                self.push_index_keys(&item.keys, ind);
                self.push_str(" = ");
                self.push_expr(item.value, PREC_LAMBDA, ind, false);
            }
        }
        self.push_char(';');
    }

    pub(super) fn push_index_keys(&mut self, keys: &[IndexKey], ind: usize) {
        for key in keys {
            self.push_char('[');
            match *key {
                IndexKey::Bound { name, iter, .. } => {
                    self.push_sym(name);
                    self.push_str(" in ");
                    self.push_expr(iter, PREC_LAMBDA, ind, false);
                }
                IndexKey::Expr { expr, .. } => {
                    self.push_expr(expr, PREC_LAMBDA, ind, false);
                }
            }
            self.push_char(']');
        }
    }

    pub(super) fn expand_ty_bracket_refines(&mut self, groups: &[Vec<BracketRefineItem>]) {
        for group in groups {
            self.push_char('[');
            for (i, item) in group.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                self.push_bracket_refine_item(*item);
            }
            self.push_char(']');
        }
    }

    fn push_bracket_refine_item(&mut self, item: BracketRefineItem) {
        match item {
            BracketRefineItem::Cmp {
                binder, op, rhs, ..
            } => {
                if let Some(b) = binder {
                    self.push_sym(b);
                    self.push_char(' ');
                }
                self.push_str(op.as_str());
                self.push_char(' ');
                self.push_expr(rhs, PREC_ADD, 0, false);
            }
            BracketRefineItem::FloatClass { class, .. } => self.push_str(class.as_str()),
            BracketRefineItem::Measure {
                measure,
                constraint,
                ..
            } => {
                self.push_str(measure.as_str());
                self.push_char(' ');
                match constraint {
                    MeasureConstraint::Range { low, kind, high } => {
                        self.push_range_item(low, kind, high);
                    }
                    MeasureConstraint::Cmp { op, rhs } => {
                        self.push_str(op.as_str());
                        self.push_char(' ');
                        self.push_expr(rhs, PREC_ADD, 0, false);
                    }
                }
            }
            BracketRefineItem::Range {
                low, kind, high, ..
            } => self.push_range_item(low, kind, high),
            BracketRefineItem::UnknownWord { name, .. } => self.push_sym(name),
        }
    }
}
