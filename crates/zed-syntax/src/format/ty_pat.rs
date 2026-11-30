//! Type expression and pattern formatting (zero raw-source slicing).

use zed_intern::SymId;

use crate::ast::{ArrowParam, ExprId, Pat, PatField, PatId, RangeKind, Type, TypeField, TypeId};

use super::{
    Fmt, PREC_ADD, TPREC_AND, TPREC_ARROW, TPREC_ATOM, TPREC_NOT, TPREC_POSTFIX, TPREC_UNION,
};

impl Fmt<'_> {
    fn ty_prec(&self, id: TypeId) -> u8 {
        match self.arena.ty(id) {
            Some(Type::Arrow { .. }) => TPREC_ARROW,
            Some(Type::Or(_) | Type::Diff { .. }) => TPREC_UNION,
            Some(Type::And(_)) => TPREC_AND,
            Some(Type::Not(_)) => TPREC_NOT,
            Some(Type::Range { .. }) => TPREC_POSTFIX,
            _ => TPREC_ATOM,
        }
    }

    pub(super) fn ty(&mut self, id: TypeId, min_prec: u8) {
        let Some(ty) = self.arena.ty(id) else {
            return;
        };
        let parens = self.ty_prec(id) < min_prec;
        if parens {
            self.out.push('(');
        }
        match ty {
            Type::Name(path) => self.path(path),
            Type::Apply { path, args } => {
                self.path(path);
                self.type_args(args);
            }
            Type::Atom(sym) => {
                self.out.push('#');
                self.out.push_str(self.sym(*sym));
            }
            Type::AtomApply { name, args } => {
                self.out.push('#');
                self.out.push_str(self.sym(*name));
                self.type_args(args);
            }
            Type::AnyAtom => self.out.push_str("#_"),
            Type::Infer => self.out.push('_'),
            Type::LitInt { neg, text }
            | Type::LitRat { neg, text }
            | Type::LitFloat { neg, text } => self.signed_lit(*neg, *text),
            Type::LitBool(b) => self.out.push_str(if *b { "true" } else { "false" }),
            Type::LitString(s) => self.out.push_str(self.sym(*s)),
            Type::Range {
                base,
                low,
                kind,
                high,
            } => self.ty_range(*base, *low, *kind, *high),
            Type::Array(inner) => {
                self.out.push('[');
                self.ty(*inner, TPREC_ARROW);
                self.out.push(']');
            }
            Type::Tuple(items) => self.ty_tuple(items),
            Type::Record(fields) => self.ty_record(fields),
            Type::Not(inner) => {
                self.out.push('!');
                self.ty(*inner, TPREC_NOT);
            }
            Type::And(items) => self.ty_join(items, " & ", TPREC_NOT),
            Type::Or(items) => self.ty_join(items, " | ", TPREC_AND),
            Type::Diff { base, without } => {
                let base_prec = if matches!(self.arena.ty(*base), Some(Type::Diff { .. })) {
                    TPREC_UNION
                } else {
                    TPREC_NOT
                };
                self.ty(*base, base_prec);
                self.out.push_str(" \\ ");
                self.ty(*without, TPREC_NOT);
            }
            Type::Arrow {
                params,
                partial,
                ret,
            } => self.ty_arrow(params, *partial, *ret),
            Type::Error => self.out.push_str("/* error */"),
        }
        if parens {
            self.out.push(')');
        }
    }

    fn signed_lit(&mut self, neg: bool, text: SymId) {
        if neg {
            self.out.push('-');
        }
        self.out.push_str(self.sym(text));
    }

    fn ty_range(
        &mut self,
        base: TypeId,
        low: Option<ExprId>,
        kind: RangeKind,
        high: Option<ExprId>,
    ) {
        self.ty(base, TPREC_POSTFIX);
        self.out.push('[');
        match low {
            Some(e) => self.expr(e, PREC_ADD, 0, false),
            None => self.out.push('_'),
        }
        self.out.push_str(kind.as_str());
        if !matches!(kind, RangeKind::Open) {
            match high {
                Some(e) => self.expr(e, PREC_ADD, 0, false),
                None => self.out.push('_'),
            }
        }
        self.out.push(']');
    }

    fn ty_tuple(&mut self, items: &[TypeId]) {
        self.out.push('(');
        for (i, &it) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.ty(it, TPREC_ARROW);
        }
        if items.len() == 1 {
            self.out.push(',');
        }
        self.out.push(')');
    }

    fn ty_record(&mut self, fields: &[TypeField]) {
        if fields.is_empty() {
            self.out.push_str("{..}");
            return;
        }
        self.out.push_str("{ ");
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.out.push_str(self.sym(f.name));
            self.out.push_str(": ");
            self.ty(f.ty, TPREC_ARROW);
        }
        self.out.push_str(" }");
    }

    fn ty_join(&mut self, items: &[TypeId], sep: &str, prec: u8) {
        for (i, &it) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(sep);
            }
            self.ty(it, prec);
        }
    }

    fn ty_arrow(&mut self, params: &[ArrowParam], partial: bool, ret: TypeId) {
        if let [p] = params
            && !p.positional
            && p.name.is_none()
            && !matches!(self.arena.ty(p.ty), Some(Type::Tuple(_)))
        {
            self.ty(p.ty, TPREC_NOT);
        } else {
            self.out.push('(');
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(", ");
                }
                if p.positional {
                    self.out.push_str("positional ");
                }
                if let Some(name) = p.name {
                    self.out.push_str(self.sym(name));
                    self.out.push_str(": ");
                }
                self.ty(p.ty, TPREC_ARROW);
            }
            self.out.push(')');
        }
        self.out.push_str(if partial { " ->? " } else { " -> " });
        self.ty(ret, TPREC_ARROW);
    }

    pub(super) fn pat(&mut self, id: PatId) {
        let Some(pat) = self.arena.pat(id) else {
            return;
        };
        match pat {
            Pat::Wild => self.out.push('_'),
            Pat::Name(s) | Pat::String(s) => self.out.push_str(self.sym(*s)),
            Pat::Bool(b) => self.out.push_str(if *b { "true" } else { "false" }),
            Pat::Int { neg, text } | Pat::Rat { neg, text } | Pat::Float { neg, text } => {
                self.signed_lit(*neg, *text);
            }
            Pat::Atom {
                name,
                fields,
                positional,
            } => self.pat_atom(*name, fields, positional),
            Pat::Ctor { path, fields } => {
                self.path(path);
                self.out.push('(');
                self.pat_fields(fields);
                self.out.push(')');
            }
            Pat::Tuple(items) => self.pat_tuple(items),
            Pat::List { items, rest } => self.pat_list(items, *rest),
            Pat::Record(fields) => {
                self.out.push_str("{ ");
                self.pat_fields(fields);
                self.out.push_str(" }");
            }
            Pat::Or(alts) => {
                self.out.push('(');
                for (i, &a) in alts.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(" | ");
                    }
                    self.pat(a);
                }
                self.out.push(')');
            }
            Pat::Is { binder, ty } => {
                self.out.push('(');
                if let Some(b) = binder {
                    self.out.push_str(self.sym(*b));
                    self.out.push(' ');
                }
                self.out.push_str("is ");
                self.ty(*ty, TPREC_UNION);
                self.out.push(')');
            }
            Pat::Range { low, kind, high } => {
                self.out.push('(');
                self.pat(*low);
                self.out.push_str(kind.as_str());
                if let Some(hi) = high {
                    self.pat(*hi);
                }
                self.out.push(')');
            }
            Pat::Error => self.out.push_str("/* error */"),
        }
    }

    fn pat_atom(&mut self, name: SymId, fields: &[PatField], positional: &[PatId]) {
        self.out.push('#');
        self.out.push_str(self.sym(name));
        if !fields.is_empty() || !positional.is_empty() {
            self.out.push('(');
            self.pat_fields(fields);
            for (i, &p) in positional.iter().enumerate() {
                if i > 0 || !fields.is_empty() {
                    self.out.push_str(", ");
                }
                self.pat(p);
            }
            self.out.push(')');
        }
    }

    fn pat_tuple(&mut self, items: &[PatId]) {
        self.out.push('(');
        for (i, &p) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.pat(p);
        }
        if items.len() == 1 {
            self.out.push(',');
        }
        self.out.push(')');
    }

    fn pat_list(&mut self, items: &[PatId], rest: Option<SymId>) {
        self.out.push('[');
        for (i, &p) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.pat(p);
        }
        if let Some(r) = rest {
            if !items.is_empty() {
                self.out.push_str(", ");
            }
            self.out.push_str("..");
            self.out.push_str(self.sym(r));
        }
        self.out.push(']');
    }

    fn pat_fields(&mut self, fields: &[PatField]) {
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.out.push_str(self.sym(f.name));
            self.out.push(':');
            if let Some(p) = f.pat {
                self.out.push(' ');
                self.pat(p);
            }
        }
    }
}
