//! Shared iterative Doc builders for parameters, call arguments, type arguments,
//! annotations, `initial` / indexed definitions, `for` comprehensions, and
//! interpolated strings (`R9-01b/canon-fmt`, `design/02-03 §§4–6`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{
    Annot, AstArena, BindTarget, BoundaryItem, CallArg, DeclId, ExprId, ForGen, IndexKey, Param,
    PatId, SortDir, StringPart, SyntaxMode, TypeArg, TypeParamDecl,
};

use super::canon::CanonFmt;
use super::dot_assign::can_pun_call_arg;
use super::{PREC_ELSE, PREC_LAMBDA, PREC_OR, TPREC_BOUNDS};

impl CanonFmt<'_> {
    pub(super) fn push_type_param_decls(&mut self, params: &[TypeParamDecl]) {
        if params.is_empty() {
            return;
        }
        self.begin_frame();
        self.push_char('(');
        self.begin_frame();
        self.push_soft_line();
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.push_char(',');
                self.push_line();
            }
            self.push_sym(p.name);
        }
        self.push_trailing_comma();
        self.end_nest();
        self.push_soft_line();
        self.push_char(')');
        self.end_group();
    }

    pub(super) fn push_type_args(&mut self, args: &[TypeArg]) {
        self.begin_frame();
        self.push_char('(');
        if !args.is_empty() {
            self.begin_frame();
            self.push_soft_line();
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    self.push_char(',');
                    self.push_line();
                }
                if let Some(name) = arg.name {
                    self.push_sym(name);
                    self.push_static(": ");
                }
                self.push_ty(arg.ty, TPREC_BOUNDS);
            }
            self.push_trailing_comma();
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(')');
        self.end_group();
    }

    pub(super) fn push_decl_params(&mut self, id: DeclId, params: &[Param]) {
        self.push_params_with(params, |arena, idx| arena.decl_param_pat(id, idx));
    }

    pub(super) fn push_expr_params(&mut self, id: ExprId, params: &[Param]) {
        self.push_params_with(params, |arena, idx| arena.expr_param_pat(id, idx));
    }

    fn push_params_with(
        &mut self,
        params: &[Param],
        pat_at: impl Fn(&AstArena, u32) -> Option<PatId>,
    ) {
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
                if self.arena.is_erased_param(p) {
                    self.push_static("@erased ");
                }
                let idx = u32::try_from(i).unwrap_or(u32::MAX);
                if let Some(pat) = pat_at(self.arena, idx) {
                    self.push_pat(pat);
                } else {
                    self.push_sym(p.name);
                }
                if let Some(ty) = p.ty {
                    self.push_static(": ");
                    self.push_ty(ty, TPREC_BOUNDS);
                }
                if let Some(def) = p.default {
                    self.push_static(" = ");
                    self.push_expr(def, PREC_LAMBDA, false);
                }
            }
            self.push_trailing_comma();
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(')');
        self.end_group();
    }

    pub(super) fn push_annot(&mut self, decl_id: DeclId, annot_idx: u32, a: &Annot) {
        self.push_char('@');
        self.push_sym(a.name);
        if a.has_parens || !a.args.is_empty() {
            self.push_call_args_with(&a.args, a.span.end.0, |arena, arg_idx| {
                arena.annot_arg_sort_dir(decl_id, annot_idx, arg_idx)
            });
        }
    }

    pub(super) fn push_expr_call_args(&mut self, id: ExprId, args: &[CallArg]) {
        let end = self.arena.expr_span(id).map_or(u32::MAX, |s| s.end.0);
        self.push_call_args_with(args, end, |arena, idx| arena.call_arg_sort_dir(id, idx));
    }

    pub(super) fn push_call_args_with(
        &mut self,
        args: &[CallArg],
        close_end: u32,
        dir_at: impl Fn(&AstArena, u32) -> Option<SortDir>,
    ) {
        self.begin_frame();
        self.push_char('(');
        if !args.is_empty() {
            self.begin_frame();
            self.push_soft_line();
            let mut prev_end = None;
            for (i, arg) in args.iter().enumerate() {
                let next_bound = args.get(i + 1).map_or(close_end, |a| a.span.start.0);
                if i > 0 {
                    self.push_line();
                }
                self.push_drain_leading(arg.span.start.0, false, prev_end, true);
                let idx = u32::try_from(i).unwrap_or(u32::MAX);
                let sort_dir = dir_at(self.arena, idx);
                let next_plain = args
                    .get(i + 1)
                    .filter(|na| {
                        na.label.is_none() && dir_at(self.arena, idx.saturating_add(1)).is_none()
                    })
                    .and_then(|na| na.value);
                if let Some(dir) = sort_dir {
                    self.push_static(dir.as_str());
                    if let Some(val) = arg.value {
                        let vp = super::prec::comma_item_min_prec_of(self.arena, val, next_plain);
                        self.push_char(' ');
                        self.push_expr(val, vp, false);
                    }
                } else if let Some(label) = arg.label {
                    self.push_sym(label);
                    self.push_char(':');
                    if let Some(val) = arg.value {
                        let pun = self.mode == SyntaxMode::DotAssign
                            && !self.has_comments_in(arg.span.start.0, arg.span.end.0)
                            && can_pun_call_arg(self.arena, self.interner, label, val);
                        if pun {
                            if let Some(sp) = self.arena.expr_span(val) {
                                self.punned_val_starts.push(sp.start.0);
                            }
                        } else {
                            let vp =
                                super::prec::comma_item_min_prec_of(self.arena, val, next_plain);
                            self.push_char(' ');
                            self.push_expr(val, vp, false);
                        }
                    }
                } else if let Some(val) = arg.value {
                    let vp = super::prec::comma_item_min_prec_of(self.arena, val, next_plain);
                    self.push_expr(val, vp, false);
                } else if arg.is_rest() {
                    self.push_static("...");
                }
                if i + 1 < args.len() {
                    self.push_char(',');
                } else if sort_dir.is_some() || !arg.is_rest() {
                    self.push_trailing_comma();
                }
                self.push_drain_trailing(arg.span.end.0, next_bound, false);
                prev_end = Some(arg.span.end.0);
            }
            self.push_drain_dangling(close_end, prev_end);
            self.end_nest();
            self.push_soft_line();
        }
        self.push_char(')');
        self.end_group();
    }

    pub(super) fn push_indexed_def(
        &mut self,
        local: bool,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
    ) {
        self.begin_frame();
        if local {
            self.push_static("local ");
        }
        self.push_sym(name);
        self.push_index_keys(keys);
        self.push_static(" = ");
        self.push_expr(value, PREC_LAMBDA, false);
        if !boundaries.is_empty() {
            self.begin_frame();
            self.push_line();
            self.push_static("with ");
            for (i, item) in boundaries.iter().enumerate() {
                if i > 0 {
                    self.push_char(',');
                    self.push_line();
                }
                self.push_sym(item.name);
                self.push_index_keys(&item.keys);
                self.push_static(" = ");
                self.push_expr(item.value, PREC_LAMBDA, false);
            }
            self.end_nest();
        }
        self.push_char(';');
        self.end_group();
    }

    pub(super) fn push_index_keys_pub(&mut self, keys: &[IndexKey]) {
        self.push_index_keys(keys);
    }

    fn push_index_keys(&mut self, keys: &[IndexKey]) {
        for key in keys {
            self.push_char('[');
            match *key {
                IndexKey::Bound { name, iter, .. } => {
                    self.push_sym(name);
                    self.push_static(" in ");
                    self.push_expr(iter, PREC_LAMBDA, false);
                }
                IndexKey::Expr { expr, .. } => {
                    self.push_expr(expr, PREC_LAMBDA, false);
                }
            }
            self.push_char(']');
        }
    }

    pub(super) fn expand_for(&mut self, gens: &[ForGen], guard: Option<ExprId>, body: ExprId) {
        self.push_static("for ");
        for (i, g) in gens.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
            }
            for (bi, b) in g.binders.iter().enumerate() {
                if bi > 0 {
                    self.push_static(" -> ");
                }
                match *b {
                    BindTarget::Name(sym) => self.push_sym(sym),
                    BindTarget::Wild => self.push_char('_'),
                }
            }
            self.push_static(" in ");
            let next_wild_arrow = gens.get(i + 1).is_some_and(|ng| {
                ng.binders.len() >= 2 && matches!(ng.binders.first(), Some(BindTarget::Wild))
            });
            let iter_prec = if next_wild_arrow && super::prec::ends_with_else_of(self.arena, g.iter)
            {
                PREC_OR
            } else {
                PREC_ELSE
            };
            self.push_expr(g.iter, iter_prec, true);
        }
        if let Some(gd) = guard {
            self.push_static(" where ");
            self.push_expr(gd, PREC_ELSE, true);
        } else if self.try_expand_for_where_match(body) {
            return;
        }
        self.push_char(' ');
        self.push_expr(body, PREC_LAMBDA, false);
    }

    pub(super) fn expand_annotated_expr(&mut self, id: ExprId, annots: &[Annot], expr: ExprId) {
        for (ai, a) in annots.iter().enumerate() {
            let annot_idx = u32::try_from(ai).unwrap_or(u32::MAX);
            self.push_char('@');
            self.push_sym(a.name);
            if a.has_parens || !a.args.is_empty() {
                self.push_call_args_with(&a.args, a.span.end.0, |arena, arg_idx| {
                    arena.annot_expr_arg_sort_dir(id, annot_idx, arg_idx)
                });
            }
            self.push_char(' ');
        }
        if super::prec::annot_operand_needs_parens(self.arena, annots, expr) {
            self.push_char('(');
            self.push_expr(expr, PREC_LAMBDA, false);
            self.push_char(')');
        } else {
            self.push_expr(expr, PREC_OR, false);
        }
    }

    pub(super) fn expand_string_interp(&mut self, parts: &[StringPart]) {
        self.push_static("\"\"\"");
        for (idx, part) in parts.iter().enumerate() {
            match *part {
                StringPart::Literal(sym) => {
                    let followed_by_hole = matches!(parts.get(idx + 1), Some(StringPart::Hole(_)));
                    self.push_interp_literal(sym, followed_by_hole);
                }
                StringPart::Hole(hole) => {
                    self.push_static("${");
                    self.push_expr(hole, PREC_LAMBDA, false);
                    self.push_char('}');
                }
            }
        }
        self.push_static("\"\"\"");
    }

    fn push_interp_literal(&mut self, sym: SymId, followed_by_hole: bool) {
        let text = self.sym(sym);
        let mut chars = text.chars().peekable();
        while let Some(ch) = chars.next() {
            match ch {
                '\n' => self.push_static("\\n"),
                '\r' => self.push_static("\\r"),
                '\t' => self.push_static("\\t"),
                '\0' => self.push_static("\\0"),
                '\\' => self.push_static("\\\\"),
                '"' => self.push_static("\\\""),
                '$' if chars.peek() == Some(&'{')
                    || (chars.peek().is_none() && followed_by_hole) =>
                {
                    self.push_static("\\$");
                }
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
        self.push_static("\\u{");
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

    /// Formats a normalized `grammar { ... }` body, keeping short grammars inline and breaking
    /// long grammars cleanly across indented lines at top-level field-label and `|` boundaries.
    pub(super) fn push_grammar_body(&mut self, grammar_body: SymId) {
        let clauses = split_grammar_clauses(self.sym(grammar_body));
        if clauses.is_empty() {
            self.push_static(" { }");
            return;
        }
        self.push_static(" {");
        self.begin_frame();
        self.push_line();
        for (idx, (start, len)) in clauses.into_iter().enumerate() {
            if idx > 0 {
                self.push_line();
            }
            self.push_sym_slice(grammar_body, start, len);
        }
        self.end_nest();
        self.push_line();
        self.push_char('}');
    }
}

fn split_grammar_clauses(body: &str) -> Vec<(u32, u32)> {
    let bytes = body.as_bytes();
    let mut clauses = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b' ' if depth == 0 => {
                let next = i + 1;
                if next < bytes.len()
                    && (bytes[next] == b'|' || starts_grammar_label(&bytes[next..]))
                {
                    if i > start {
                        clauses.push((
                            u32::try_from(start).unwrap_or(u32::MAX),
                            u32::try_from(i - start).unwrap_or(u32::MAX),
                        ));
                    }
                    start = next;
                }
            }
            _ => {}
        }
        i += 1;
    }
    if start < bytes.len() {
        clauses.push((
            u32::try_from(start).unwrap_or(u32::MAX),
            u32::try_from(bytes.len() - start).unwrap_or(u32::MAX),
        ));
    }
    clauses
}

fn starts_grammar_label(rest: &[u8]) -> bool {
    let Some(&first) = rest.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    let mut k = 1usize;
    while k < rest.len() && (rest[k].is_ascii_alphanumeric() || rest[k] == b'_') {
        k += 1;
    }
    rest.get(k) == Some(&b':')
}
