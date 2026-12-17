//! Iterative type-expression and pattern Doc builders for [`super::canon::CanonFmt`]
//! (`R9-01b/canon-fmt`, `design/02-03 §§2–6`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{
    ArrowParam, AstArena, BracketRefineItem, ExprId, MeasureConstraint, RangeKind, ShapeDim, Type,
    TypeBound, TypeFacet, TypeField, TypeId,
};

use super::canon::CanonFmt;
use super::{
    PREC_ADD, PREC_OR, TPREC_AND, TPREC_ARROW, TPREC_ATOM, TPREC_BOUNDS, TPREC_NOT, TPREC_POSTFIX,
    TPREC_UNION,
};

impl CanonFmt<'_> {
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
                    self.push_static("(..)");
                } else {
                    self.push_type_args(args);
                }
            }
            Type::AnyAtom => self.push_static("#_"),
            Type::Infer => self.push_char('_'),
            Type::Hole => self.push_char('?'),
            Type::LitInt { neg, text }
            | Type::LitRat { neg, text }
            | Type::LitFloat { neg, text } => self.push_signed_lit(*neg, *text),
            Type::LitBool(b) => self.push_static(if *b { "true" } else { "false" }),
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
            Type::And(items) => self.expand_ty_join(items, "& ", TPREC_NOT),
            Type::Or(items) => match interval_union_base(self.arena, items) {
                Some(base) => self.expand_ty_interval_list(base, items),
                None => self.expand_ty_join(items, "| ", TPREC_AND),
            },
            Type::Diff { base, without } => self.expand_ty_diff(*base, *without),
            Type::Arrow {
                params,
                partial,
                ret,
            } => self.expand_ty_arrow(id, params, *partial, *ret),
            Type::BiMap { key, val } => {
                self.push_ty(*key, TPREC_NOT);
                self.push_static(" <-> ");
                self.push_ty(*val, TPREC_ARROW);
            }
            Type::Error => self.push_static("/* error */"),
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
        self.push_static(" \\ ");
        self.push_ty(without, TPREC_NOT);
    }

    fn expand_ty_where_prefixes(&mut self, id: TypeId) {
        if let Some(wrs) = self.arena.type_where_refines(id) {
            for wr in wrs.iter().rev() {
                if let Some(binder) = wr.binder {
                    self.push_char('(');
                    self.push_sym(binder);
                    self.push_static(": ");
                }
            }
        }
    }

    fn expand_ty_suffixes(&mut self, id: TypeId) {
        if let Some(groups) = self.arena.type_bracket_refines(id) {
            self.expand_ty_bracket_refines(groups);
        }
        if let Some(grammar_body) = self.arena.type_matching_grammar(id) {
            self.push_static(" matching grammar { ");
            self.push_sym(grammar_body);
            self.push_static(" }");
        }
        if let Some(facets) = self.arena.type_facets(id) {
            let end = self.arena.type_span(id).map_or(u32::MAX, |s| s.end.0);
            self.expand_ty_facets(facets, end);
        }
        if let Some(wrs) = self.arena.type_where_refines(id) {
            for wr in wrs {
                self.push_static(" where ");
                self.push_expr(wr.pred, PREC_OR, false);
                if wr.binder.is_some() {
                    self.push_char(')');
                }
            }
        }
        if let Some(bounds) = self.arena.type_bounds(id) {
            self.expand_ty_bounds(bounds);
        }
    }

    fn expand_ty_bracket_refines(&mut self, groups: &[Vec<BracketRefineItem>]) {
        for group in groups {
            self.push_char('[');
            for (i, item) in group.iter().enumerate() {
                if i > 0 {
                    self.push_static(", ");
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
                self.push_static(op.as_str());
                self.push_char(' ');
                self.push_expr(rhs, PREC_ADD, false);
            }
            BracketRefineItem::FloatClass { class, .. } => self.push_static(class.as_str()),
            BracketRefineItem::Measure {
                measure,
                constraint,
                ..
            } => {
                self.push_static(measure.as_str());
                self.push_char(' ');
                match constraint {
                    MeasureConstraint::Range { low, kind, high } => {
                        self.push_range_item(low, kind, high);
                    }
                    MeasureConstraint::Cmp { op, rhs } => {
                        self.push_static(op.as_str());
                        self.push_char(' ');
                        self.push_expr(rhs, PREC_ADD, false);
                    }
                }
            }
            BracketRefineItem::Range {
                low, kind, high, ..
            } => self.push_range_item(low, kind, high),
            BracketRefineItem::UnknownWord { name, .. } => self.push_sym(name),
        }
    }

    fn expand_ty_array(&mut self, id: TypeId, inner: TypeId) {
        self.push_char('[');
        self.push_ty(inner, TPREC_BOUNDS);
        if let Some(dims) = self.arena.array_type_dims(id) {
            self.push_static("; ");
            for (i, d) in dims.iter().enumerate() {
                if i > 0 {
                    self.push_static(", ");
                }
                self.push_shape_dim(*d);
            }
        }
        self.push_char(']');
    }

    fn push_shape_dim(&mut self, dim: ShapeDim) {
        if let Some(name) = dim.name {
            self.push_sym(name);
            self.push_static(": ");
        }
        match dim.extent {
            Some(e) => self.push_expr(e, PREC_ADD, false),
            None => self.push_char('_'),
        }
    }

    fn expand_ty_facets(&mut self, facets: &[TypeFacet], ty_end: u32) {
        for f in facets {
            self.push_static(" with ");
            self.push_sym(f.facet);
            self.push_call_args_with(&f.args, ty_end, |_, _| None);
        }
    }

    fn expand_ty_bounds(&mut self, bounds: &[TypeBound]) {
        self.push_static(" for ");
        for (i, b) in bounds.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
            }
            self.push_sym(b.name);
            self.push_static(" in ");
            self.push_ty(b.bound, TPREC_UNION);
        }
    }

    pub(super) fn push_signed_lit(&mut self, neg: bool, text: SymId) {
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

    /// Prints a parser-desugared multi-interval refinement in its compact
    /// written form `base[r1, r2, ...]` (identical token stream on re-parse).
    fn expand_ty_interval_list(&mut self, base: TypeId, items: &[TypeId]) {
        self.push_ty(base, TPREC_POSTFIX);
        self.push_char('[');
        for (i, &it) in items.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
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

    fn push_range_item(&mut self, low: Option<ExprId>, kind: RangeKind, high: Option<ExprId>) {
        if let (true, Some(point)) = (is_point_range(low, kind, high), low) {
            self.push_expr(point, PREC_ADD, false);
            return;
        }
        match low {
            Some(e) => self.push_expr(e, PREC_ADD, false),
            None => self.push_char('_'),
        }
        self.push_static(kind.as_str());
        if !matches!(kind, RangeKind::Open) {
            match high {
                Some(e) => self.push_expr(e, PREC_ADD, false),
                None => self.push_char('_'),
            }
        }
    }

    fn expand_ty_tuple(&mut self, id: TypeId, items: &[TypeId]) {
        if self.arena.is_any_tuple_type(id) {
            self.push_static("(..)");
            return;
        }
        self.begin_frame();
        self.push_char('(');
        if !items.is_empty() {
            self.begin_frame();
            self.push_soft_line();
            for (i, &it) in items.iter().enumerate() {
                if i > 0 {
                    self.push_char(',');
                    self.push_line();
                }
                self.push_ty(it, TPREC_BOUNDS);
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

    fn expand_ty_record(&mut self, fields: &[TypeField]) {
        if fields.is_empty() {
            self.push_static("{..}");
            return;
        }
        self.begin_frame();
        self.push_char('{');
        self.begin_frame();
        self.push_line();
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                self.push_char(',');
                self.push_line();
            }
            self.push_sym(f.name);
            self.push_static(": ");
            self.push_ty(f.ty, TPREC_BOUNDS);
        }
        self.push_trailing_comma();
        self.end_nest();
        self.push_line();
        self.push_char('}');
        self.end_group();
    }

    fn expand_ty_join(&mut self, items: &[TypeId], lead_op: &'static str, prec: u8) {
        let Some((&first, rest)) = items.split_first() else {
            return;
        };
        self.begin_frame();
        self.push_ty(first, prec);
        if !rest.is_empty() {
            self.begin_frame();
            for &it in rest {
                self.push_line();
                self.push_static(lead_op);
                self.push_ty(it, prec);
            }
            self.end_nest();
        }
        self.end_group();
    }

    fn expand_ty_arrow(&mut self, id: TypeId, params: &[ArrowParam], partial: bool, ret: TypeId) {
        if let Some(upper) = self.arena.arrow_domain_upper(id)
            && let [p] = params
        {
            self.push_ty(p.ty, TPREC_NOT);
            self.push_static(" .. ");
            self.push_ty(upper, TPREC_NOT);
            self.push_static(" -> ");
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
            self.begin_frame();
            self.push_char('(');
            if !params.is_empty() {
                self.begin_frame();
                self.push_soft_line();
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        self.push_char(',');
                        self.push_line();
                    }
                    if let Some(name) = p.name {
                        self.push_sym(name);
                        self.push_static(": ");
                    }
                    self.push_ty(p.ty, TPREC_BOUNDS);
                }
                self.push_trailing_comma();
                self.end_nest();
                self.push_soft_line();
            }
            self.push_char(')');
            self.end_group();
        }
        self.push_static(if partial { " ->? " } else { " -> " });
        self.push_ty(ret, TPREC_ARROW);
    }
}

/// Returns the shared base type when `items` is a parser-desugared compact
/// multi-interval refinement `base[r1, r2, ...]` (`>= 2` facet-free ranges over
/// one identical base [`TypeId`]); printing it back in compact form keeps the
/// token stream, and therefore every comment anchor, unchanged.
#[must_use]
pub(super) fn interval_union_base(arena: &AstArena, items: &[TypeId]) -> Option<TypeId> {
    let (&first, rest) = items.split_first()?;
    let base = plain_range_base(arena, first)?;
    let shared = !rest.is_empty()
        && rest
            .iter()
            .all(|&it| plain_range_base(arena, it) == Some(base));
    shared.then_some(base)
}

/// Returns `true` iff `ty` is a `Type::Or` printed as a compact interval list.
#[must_use]
pub(super) fn is_interval_union(arena: &AstArena, ty: Option<&Type>) -> bool {
    matches!(ty, Some(Type::Or(items)) if interval_union_base(arena, items).is_some())
}

/// Returns `true` iff a range is the parser's single-point form `k` (`low` and
/// `high` are the identical [`ExprId`] under [`RangeKind::Through`]).
#[must_use]
pub(super) fn is_point_range(low: Option<ExprId>, kind: RangeKind, high: Option<ExprId>) -> bool {
    kind == RangeKind::Through && low.is_some() && low == high
}

fn plain_range_base(arena: &AstArena, id: TypeId) -> Option<TypeId> {
    let decorated = arena.type_facets(id).is_some()
        || arena.type_bounds(id).is_some()
        || arena.type_matching_grammar(id).is_some()
        || arena.type_bracket_refines(id).is_some()
        || arena.type_where_refines(id).is_some();
    match arena.ty(id) {
        Some(Type::Range { base, .. }) if !decorated => Some(*base),
        _ => None,
    }
}
