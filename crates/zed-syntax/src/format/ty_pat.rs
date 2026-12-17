//! Iterative type expression and pattern formatting (zero raw-source slicing).

use zed_intern::SymId;

use crate::ast::{
    ArrowParam, ExprId, Pat, PatField, PatId, RangeKind, ShapeDim, Type, TypeBound, TypeFacet,
    TypeField, TypeId,
};

use super::canon_ty_pat::{interval_union_base, is_interval_union, is_point_range};
use super::{
    Fmt, PREC_ADD, PREC_OR, TPREC_AND, TPREC_ARROW, TPREC_ATOM, TPREC_BOUNDS, TPREC_NOT,
    TPREC_POSTFIX, TPREC_UNION,
};

impl Fmt<'_> {
    fn ty_prec(&self, id: TypeId) -> u8 {
        if let Some(wrs) = self.arena.type_where_refines(id) {
            if self.arena.type_bounds(id).is_some() {
                return TPREC_BOUNDS;
            }
            return if wrs.last().is_some_and(|w| w.binder.is_some()) {
                TPREC_ATOM
            } else {
                TPREC_BOUNDS
            };
        }
        if self.arena.type_bounds(id).is_some() || self.arena.type_facets(id).is_some() {
            return TPREC_BOUNDS;
        }
        let ty = self.arena.ty(id);
        if self.arena.type_bracket_refines(id).is_some()
            || self.arena.type_matching_grammar(id).is_some()
            || is_interval_union(self.arena, ty)
        {
            return TPREC_POSTFIX;
        }
        match ty {
            Some(Type::Arrow { .. } | Type::BiMap { .. }) => TPREC_ARROW,
            Some(Type::Or(_) | Type::Diff { .. }) => TPREC_UNION,
            Some(Type::And(_)) => TPREC_AND,
            Some(Type::Not(_)) => TPREC_NOT,
            Some(Type::Range { .. }) => TPREC_POSTFIX,
            _ => TPREC_ATOM,
        }
    }

    pub(super) fn expand_ty(&mut self, id: TypeId, min_prec: u8) {
        let Some(ty) = self.arena.ty(id) else {
            return;
        };
        let parens = self.ty_prec(id) < min_prec;
        if parens {
            self.push_char('(');
        }
        self.expand_ty_where_prefixes(id);
        match ty {
            Type::Name(path) => self.push_path(path),
            Type::Apply { path, args } => {
                self.push_path(path);
                self.push_type_args(args);
            }
            Type::Atom(sym) => {
                self.push_char('#');
                self.push_sym(*sym);
            }
            Type::AtomApply { name, args } => {
                self.push_char('#');
                self.push_sym(*name);
                if self.arena.is_any_payload_atom(id) {
                    self.push_str("(..)");
                } else {
                    self.push_type_args(args);
                }
            }
            Type::AnyAtom => self.push_str("#_"),
            Type::Infer => self.push_char('_'),
            Type::Hole => self.push_char('?'),
            Type::LitInt { neg, text }
            | Type::LitRat { neg, text }
            | Type::LitFloat { neg, text } => self.push_signed_lit(*neg, *text),
            Type::LitBool(b) => self.push_str(if *b { "true" } else { "false" }),
            Type::LitString(s) => self.push_sym(*s),
            Type::Range {
                base,
                low,
                kind,
                high,
            } => self.expand_ty_range(*base, *low, *kind, *high),
            Type::Array(inner) => self.expand_ty_array(id, *inner),
            Type::Tuple(items) => self.expand_ty_tuple(id, items),
            Type::Record(fields) => self.expand_ty_record(fields),
            Type::Not(inner) => {
                self.push_char('!');
                self.push_ty(*inner, TPREC_NOT);
            }
            Type::And(items) => self.expand_ty_join(items, " & ", TPREC_NOT),
            Type::Or(items) => match interval_union_base(self.arena, items) {
                Some(base) => self.expand_ty_interval_list(base, items),
                None => self.expand_ty_join(items, " | ", TPREC_AND),
            },
            Type::Diff { base, without } => self.expand_ty_diff(*base, *without),
            Type::Arrow {
                params,
                partial,
                ret,
            } => self.expand_ty_arrow(id, params, *partial, *ret),
            Type::BiMap { key, val } => {
                self.push_ty(*key, TPREC_NOT);
                self.push_str(" <-> ");
                self.push_ty(*val, TPREC_ARROW);
            }
            Type::Error => self.push_str("/* error */"),
        }
        self.expand_ty_suffixes(id);
        if parens {
            self.push_char(')');
        }
    }

    fn expand_ty_diff(&mut self, base: TypeId, without: TypeId) {
        let base_prec = if matches!(self.arena.ty(base), Some(Type::Diff { .. })) {
            TPREC_UNION
        } else {
            TPREC_NOT
        };
        self.push_ty(base, base_prec);
        self.push_str(" \\ ");
        self.push_ty(without, TPREC_NOT);
    }

    fn expand_ty_where_prefixes(&mut self, id: TypeId) {
        if let Some(wrs) = self.arena.type_where_refines(id) {
            for wr in wrs.iter().rev() {
                if let Some(binder) = wr.binder {
                    self.push_char('(');
                    self.push_sym(binder);
                    self.push_str(": ");
                }
            }
        }
    }

    fn expand_ty_suffixes(&mut self, id: TypeId) {
        if let Some(groups) = self.arena.type_bracket_refines(id) {
            self.expand_ty_bracket_refines(groups);
        }
        if let Some(grammar_body) = self.arena.type_matching_grammar(id) {
            self.push_str(" matching grammar { ");
            self.push_sym(grammar_body);
            self.push_str(" }");
        }
        if let Some(facets) = self.arena.type_facets(id) {
            self.expand_ty_facets(facets);
        }
        if let Some(wrs) = self.arena.type_where_refines(id) {
            for wr in wrs {
                self.push_str(" where ");
                self.push_expr(wr.pred, PREC_OR, 0, false);
                if wr.binder.is_some() {
                    self.push_char(')');
                }
            }
        }
        if let Some(bounds) = self.arena.type_bounds(id) {
            self.expand_ty_bounds(bounds);
        }
    }

    fn expand_ty_array(&mut self, id: TypeId, inner: TypeId) {
        self.push_char('[');
        self.push_ty(inner, TPREC_BOUNDS);
        if let Some(dims) = self.arena.array_type_dims(id) {
            self.push_str("; ");
            for (i, d) in dims.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                self.push_shape_dim(*d);
            }
        }
        self.push_char(']');
    }

    fn push_shape_dim(&mut self, dim: ShapeDim) {
        if let Some(name) = dim.name {
            self.push_sym(name);
            self.push_str(": ");
        }
        match dim.extent {
            Some(e) => self.push_expr(e, PREC_ADD, 0, false),
            None => self.push_char('_'),
        }
    }

    fn expand_ty_facets(&mut self, facets: &[TypeFacet]) {
        for f in facets {
            self.push_str(" with ");
            self.push_sym(f.facet);
            self.push_call_args_with(&f.args, 0, |_, _| None);
        }
    }

    fn expand_ty_bounds(&mut self, bounds: &[TypeBound]) {
        self.push_str(" for ");
        for (i, b) in bounds.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_sym(b.name);
            self.push_str(" in ");
            self.push_ty(b.bound, TPREC_UNION);
        }
    }

    fn push_signed_lit(&mut self, neg: bool, text: SymId) {
        if neg {
            self.push_char('-');
        }
        self.push_sym(text);
    }

    fn expand_ty_range(
        &mut self,
        base: TypeId,
        low: Option<ExprId>,
        kind: RangeKind,
        high: Option<ExprId>,
    ) {
        self.push_ty(base, TPREC_POSTFIX);
        self.push_char('[');
        self.push_range_item(low, kind, high);
        self.push_char(']');
    }

    /// Prints a parser-desugared multi-interval refinement as `base[r1, r2, ...]`.
    fn expand_ty_interval_list(&mut self, base: TypeId, items: &[TypeId]) {
        self.push_ty(base, TPREC_POSTFIX);
        self.push_char('[');
        for (i, &it) in items.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            if let Some(Type::Range {
                low, kind, high, ..
            }) = self.arena.ty(it)
            {
                self.push_range_item(*low, *kind, *high);
            }
        }
        self.push_char(']');
    }

    pub(super) fn push_range_item(
        &mut self,
        low: Option<ExprId>,
        kind: RangeKind,
        high: Option<ExprId>,
    ) {
        if let (true, Some(point)) = (is_point_range(low, kind, high), low) {
            self.push_expr(point, PREC_ADD, 0, false);
            return;
        }
        match low {
            Some(e) => self.push_expr(e, PREC_ADD, 0, false),
            None => self.push_char('_'),
        }
        self.push_str(kind.as_str());
        if !matches!(kind, RangeKind::Open) {
            match high {
                Some(e) => self.push_expr(e, PREC_ADD, 0, false),
                None => self.push_char('_'),
            }
        }
    }

    fn expand_ty_tuple(&mut self, id: TypeId, items: &[TypeId]) {
        if self.arena.is_any_tuple_type(id) {
            self.push_str("(..)");
            return;
        }
        self.push_char('(');
        for (i, &it) in items.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_ty(it, TPREC_BOUNDS);
        }
        if items.len() == 1 {
            self.push_char(',');
        }
        self.push_char(')');
    }

    fn expand_ty_record(&mut self, fields: &[TypeField]) {
        if fields.is_empty() {
            self.push_str("{..}");
            return;
        }
        self.push_str("{ ");
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_sym(f.name);
            self.push_str(": ");
            self.push_ty(f.ty, TPREC_BOUNDS);
        }
        self.push_str(" }");
    }

    fn expand_ty_join(&mut self, items: &[TypeId], sep: &'static str, prec: u8) {
        for (i, &it) in items.iter().enumerate() {
            if i > 0 {
                self.push_str(sep);
            }
            self.push_ty(it, prec);
        }
    }

    fn expand_ty_arrow(&mut self, id: TypeId, params: &[ArrowParam], partial: bool, ret: TypeId) {
        if let Some(upper) = self.arena.arrow_domain_upper(id)
            && let [p] = params
        {
            self.push_ty(p.ty, TPREC_NOT);
            self.push_str(" .. ");
            self.push_ty(upper, TPREC_NOT);
            self.push_str(" -> ");
            self.push_ty(ret, TPREC_ARROW);
            return;
        }
        if let [p] = params
            && p.name.is_none()
            && self.arena.type_where_refines(p.ty).is_none()
            && !matches!(self.arena.ty(p.ty), Some(Type::Tuple(_)))
        {
            self.push_ty(p.ty, TPREC_NOT);
        } else {
            self.push_char('(');
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                if let Some(name) = p.name {
                    self.push_sym(name);
                    self.push_str(": ");
                }
                self.push_ty(p.ty, TPREC_BOUNDS);
            }
            self.push_char(')');
        }
        self.push_str(if partial { " ->? " } else { " -> " });
        self.push_ty(ret, TPREC_ARROW);
    }

    pub(super) fn expand_pat(&mut self, id: PatId) {
        let Some(pat) = self.arena.pat(id) else {
            return;
        };
        match pat {
            Pat::Wild => self.push_char('_'),
            Pat::Name(s) | Pat::String(s) => self.push_sym(*s),
            Pat::Bool(b) => self.push_str(if *b { "true" } else { "false" }),
            Pat::Int { neg, text } | Pat::Rat { neg, text } | Pat::Float { neg, text } => {
                self.push_signed_lit(*neg, *text);
            }
            Pat::Atom {
                name,
                fields,
                positional,
            } => self.expand_pat_atom(*name, fields, positional),
            Pat::Ctor { path, fields } => {
                self.push_path(path);
                self.push_char('(');
                self.push_pat_fields(fields);
                self.push_char(')');
            }
            Pat::Tuple(items) => self.expand_pat_tuple(items),
            Pat::List { items, rest } => self.expand_pat_list(items, *rest),
            Pat::Record(fields) => {
                self.push_str("{ ");
                self.push_pat_fields(fields);
                self.push_str(" }");
            }
            Pat::Or(alts) => {
                self.push_char('(');
                for (i, &a) in alts.iter().enumerate() {
                    if i > 0 {
                        self.push_str(" | ");
                    }
                    self.push_pat(a);
                }
                self.push_char(')');
            }
            Pat::Is { binder: None, ty }
                if matches!(self.arena.ty(*ty), Some(crate::ast::Type::AnyAtom)) =>
            {
                self.push_str("#_");
            }
            Pat::Is { binder, ty } => {
                self.push_char('(');
                if let Some(b) = binder {
                    self.push_sym(*b);
                    self.push_char(' ');
                }
                self.push_str("is ");
                self.push_ty(*ty, TPREC_UNION);
                self.push_char(')');
            }
            Pat::Range { low, kind, high } => {
                self.push_char('(');
                self.push_pat(*low);
                self.push_str(kind.as_str());
                if let Some(hi) = high {
                    self.push_pat(*hi);
                }
                self.push_char(')');
            }
            Pat::Error => self.push_str("/* error */"),
        }
    }

    fn expand_pat_atom(&mut self, name: SymId, fields: &[PatField], positional: &[PatId]) {
        self.push_char('#');
        self.push_sym(name);
        // Canonical `#p(0..=9)`, `#some(n is T)`, `#x(a | b)` without double parens.
        if fields.is_empty()
            && let [single] = positional
            && !super::canon_pat::is_wild_atom_pat(self.arena, *single)
            && matches!(
                self.arena.pat(*single),
                Some(Pat::Or(_) | Pat::Is { .. } | Pat::Range { .. })
            )
        {
            self.push_pat(*single);
            return;
        }
        if !fields.is_empty() || !positional.is_empty() {
            self.push_char('(');
            self.push_pat_fields(fields);
            for (i, &p) in positional.iter().enumerate() {
                if i > 0 || !fields.is_empty() {
                    self.push_str(", ");
                }
                self.push_pat(p);
            }
            self.push_char(')');
        }
    }

    fn expand_pat_tuple(&mut self, items: &[PatId]) {
        self.push_char('(');
        for (i, &p) in items.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_pat(p);
        }
        if items.len() == 1 {
            self.push_char(',');
        }
        self.push_char(')');
    }

    fn expand_pat_list(&mut self, items: &[PatId], rest: Option<SymId>) {
        self.push_char('[');
        for (i, &p) in items.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_pat(p);
        }
        if let Some(r) = rest {
            if !items.is_empty() {
                self.push_str(", ");
            }
            self.push_str("..");
            self.push_sym(r);
        }
        self.push_char(']');
    }

    fn push_pat_fields(&mut self, fields: &[PatField]) {
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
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
