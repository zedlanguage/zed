//! Iterative pattern Doc builders for [`super::canon::CanonFmt`]
//! (`R9-01b/canon-fmt`, `design/02-03 §§4–6`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{AstArena, Pat, PatField, PatId, Type};

use super::TPREC_UNION;
use super::canon::CanonFmt;

pub(super) fn is_wild_atom_pat(arena: &AstArena, id: PatId) -> bool {
    matches!(
        arena.pat(id),
        Some(Pat::Is { binder: None, ty }) if matches!(arena.ty(*ty), Some(Type::AnyAtom))
    )
}

impl CanonFmt<'_> {
    pub(super) fn expand_pat(&mut self, id: PatId) {
        let Some(pat) = self.arena.pat(id) else {
            return;
        };
        match pat {
            Pat::Wild => self.push_char('_'),
            Pat::Name(s) | Pat::String(s) => self.push_sym(*s),
            Pat::Bool(b) => self.push_static(if *b { "true" } else { "false" }),
            Pat::Int { neg, text } | Pat::Rat { neg, text } | Pat::Float { neg, text } => {
                self.push_signed_lit(*neg, *text);
            }
            Pat::Atom {
                name,
                fields,
                positional,
            } => self.expand_pat_atom(*name, fields, positional),
            Pat::Ctor { path, fields } => self.expand_pat_ctor(path, fields),
            Pat::Tuple(items) => self.expand_pat_tuple(items),
            Pat::List { items, rest } => self.expand_pat_list(items, *rest),
            Pat::Record(fields) => self.expand_pat_record(fields),
            Pat::Or(alts) => {
                self.begin_frame();
                self.push_char('(');
                for (i, &a) in alts.iter().enumerate() {
                    if i > 0 {
                        self.push_line();
                        self.push_static("| ");
                    }
                    self.push_pat(a);
                }
                self.push_char(')');
                self.end_group();
            }
            Pat::Is { binder: None, ty } if matches!(self.arena.ty(*ty), Some(Type::AnyAtom)) => {
                self.push_static("#_");
            }
            Pat::Is { binder, ty } => {
                self.push_char('(');
                if let Some(b) = binder {
                    self.push_sym(*b);
                    self.push_char(' ');
                }
                self.push_static("is ");
                self.push_ty(*ty, TPREC_UNION);
                self.push_char(')');
            }
            Pat::Range { low, kind, high } => {
                self.push_char('(');
                self.push_pat(*low);
                self.push_static(kind.as_str());
                if let Some(hi) = high {
                    self.push_pat(*hi);
                }
                self.push_char(')');
            }
            Pat::Error => self.push_static("/* error */"),
        }
    }

    fn expand_pat_ctor(&mut self, path: &[SymId], fields: &[PatField]) {
        self.begin_frame();
        self.push_path(path);
        self.push_char('(');
        if !fields.is_empty() {
            self.begin_frame();
            self.push_soft_line();
            self.push_pat_fields(fields);
            self.push_trailing_comma();
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(')');
        self.end_group();
    }

    fn expand_pat_record(&mut self, fields: &[PatField]) {
        self.begin_frame();
        self.push_char('{');
        if !fields.is_empty() {
            self.begin_frame();
            self.push_line();
            self.push_pat_fields(fields);
            self.push_trailing_comma();
            self.end_nest();
            self.push_line();
        }
        self.push_char('}');
        self.end_group();
    }

    fn expand_pat_atom(&mut self, name: SymId, fields: &[PatField], positional: &[PatId]) {
        self.push_char('#');
        self.push_sym(name);
        if fields.is_empty()
            && let [single] = positional
            && !is_wild_atom_pat(self.arena, *single)
            && matches!(
                self.arena.pat(*single),
                Some(Pat::Or(_) | Pat::Is { .. } | Pat::Range { .. })
            )
        {
            self.push_pat(*single);
            return;
        }
        if !fields.is_empty() || !positional.is_empty() {
            self.begin_frame();
            self.push_char('(');
            self.begin_frame();
            self.push_soft_line();
            self.push_pat_fields(fields);
            for (i, &p) in positional.iter().enumerate() {
                if i > 0 || !fields.is_empty() {
                    self.push_char(',');
                    self.push_line();
                }
                self.push_pat(p);
            }
            self.push_trailing_comma();
            self.end_nest();
            self.push_soft_line();
            self.push_char(')');
            self.end_group();
        }
    }

    fn expand_pat_tuple(&mut self, items: &[PatId]) {
        self.begin_frame();
        self.push_char('(');
        if !items.is_empty() {
            self.begin_frame();
            self.push_soft_line();
            for (i, &p) in items.iter().enumerate() {
                if i > 0 {
                    self.push_char(',');
                    self.push_line();
                }
                self.push_pat(p);
            }
            if items.len() == 1 {
                self.push_char(',');
            } else {
                self.push_trailing_comma();
            }
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(')');
        self.end_group();
    }

    fn expand_pat_list(&mut self, items: &[PatId], rest: Option<SymId>) {
        self.begin_frame();
        self.push_char('[');
        if !items.is_empty() || rest.is_some() {
            self.begin_frame();
            self.push_soft_line();
            for (i, &p) in items.iter().enumerate() {
                if i > 0 {
                    self.push_char(',');
                    self.push_line();
                }
                self.push_pat(p);
            }
            if let Some(r) = rest {
                if !items.is_empty() {
                    self.push_char(',');
                    self.push_line();
                }
                self.push_static("..");
                self.push_sym(r);
            } else {
                self.push_trailing_comma();
            }
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(']');
        self.end_group();
    }

    fn push_pat_fields(&mut self, fields: &[PatField]) {
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                self.push_char(',');
                self.push_line();
            }
            self.push_sym(f.name);
            self.push_char(':');
            if let Some(p) = f.pat {
                self.push_char(' ');
                self.push_pat(p);
            }
        }
    }
}
