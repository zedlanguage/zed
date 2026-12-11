//! Formatting helpers for calculus-register `Expr::Remap` (`as`/`into`)
//! in both minimal-parentheses [`Fmt`] and canonical [`CanonFmt`] formatters.

#![forbid(unsafe_code)]

use crate::ast::{RemapBinder, RemapClause};

use super::canon::CanonFmt;
use super::{Fmt, PREC_POSTFIX, PREC_REDUCE};

impl Fmt<'_> {
    pub(super) fn expand_remap(&mut self, r: &RemapClause, ind: usize) {
        self.push_expr(r.source, PREC_REDUCE, ind, false);
        self.push_str(" as ");
        if r.input_tupled {
            self.push_char('(');
            for (i, b) in r.key_binders.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                self.push_remap_binder(*b);
            }
            self.push_str(") -> ");
        } else {
            for b in &r.key_binders {
                self.push_remap_binder(*b);
                self.push_str(" -> ");
            }
        }
        self.push_remap_binder(r.val_binder);
        self.push_str(" into ");
        if r.output_tupled {
            self.push_char('(');
            for (i, lv) in r.out_keys.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                if let Some(lbl) = lv.label {
                    self.push_sym(lbl);
                    self.push_str(": ");
                }
                self.push_expr(lv.expr, PREC_REDUCE + 1, ind, false);
            }
            self.push_str(") -> ");
        } else {
            for lv in &r.out_keys {
                if let Some(lbl) = lv.label {
                    self.push_sym(lbl);
                    self.push_str(": ");
                }
                self.push_expr(lv.expr, PREC_REDUCE + 1, ind, false);
                self.push_str(" -> ");
            }
        }
        if let Some(lbl) = r.val_label {
            self.push_sym(lbl);
            self.push_str(": ");
        }
        self.push_expr(r.out_val, PREC_REDUCE + 1, ind, false);
        if let Some(red) = r.reducer {
            self.push_str(" >< ");
            self.push_expr(red, PREC_POSTFIX, ind, false);
        }
    }

    fn push_remap_binder(&mut self, b: RemapBinder) {
        match b.name {
            Some(sym) => self.push_sym(sym),
            None => self.push_char('_'),
        }
    }
}

impl CanonFmt<'_> {
    pub(super) fn expand_remap(&mut self, r: &RemapClause) {
        self.push_expr(r.source, PREC_REDUCE, false);
        self.push_static(" as ");
        if r.input_tupled {
            self.push_char('(');
            for (i, b) in r.key_binders.iter().enumerate() {
                if i > 0 {
                    self.push_static(", ");
                }
                self.push_remap_binder(*b);
            }
            self.push_static(") -> ");
        } else {
            for b in &r.key_binders {
                self.push_remap_binder(*b);
                self.push_static(" -> ");
            }
        }
        self.push_remap_binder(r.val_binder);
        self.push_static(" into ");
        if r.output_tupled {
            self.push_char('(');
            for (i, lv) in r.out_keys.iter().enumerate() {
                if i > 0 {
                    self.push_static(", ");
                }
                if let Some(lbl) = lv.label {
                    self.push_sym(lbl);
                    self.push_static(": ");
                }
                self.push_expr(lv.expr, PREC_REDUCE + 1, false);
            }
            self.push_static(") -> ");
        } else {
            for lv in &r.out_keys {
                if let Some(lbl) = lv.label {
                    self.push_sym(lbl);
                    self.push_static(": ");
                }
                self.push_expr(lv.expr, PREC_REDUCE + 1, false);
                self.push_static(" -> ");
            }
        }
        if let Some(lbl) = r.val_label {
            self.push_sym(lbl);
            self.push_static(": ");
        }
        self.push_expr(r.out_val, PREC_REDUCE + 1, false);
        if let Some(red) = r.reducer {
            self.push_static(" >< ");
            self.push_expr(red, PREC_POSTFIX, false);
        }
    }

    fn push_remap_binder(&mut self, b: RemapBinder) {
        match b.name {
            Some(sym) => self.push_sym(sym),
            None => self.push_char('_'),
        }
    }
}
