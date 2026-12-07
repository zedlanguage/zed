//! Shared iterative Doc builders for parameters, call arguments, type arguments,
//! annotations, `initial` / indexed definitions, `for` comprehensions, and
//! interpolated strings (`R9-01b/canon-fmt`, `design/02-03 §§4–6`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{
    Annot, AstArena, BindTarget, BoundaryItem, CallArg, DeclId, ExprId, ForGen, IndexKey,
    InitTarget, Param, PatId, SortDir, StringPart, TypeArg, TypeParamDecl,
};

use super::canon::CanonFmt;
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
            if p.positional {
                self.push_static("positional ");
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
                let idx = u32::try_from(i).unwrap_or(u32::MAX);
                if let Some(pat) = pat_at(self.arena, idx) {
                    self.push_pat(pat);
                } else {
                    if p.positional {
                        self.push_static("positional ");
                    }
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
                if let Some(dir) = sort_dir {
                    self.push_static(dir.as_str());
                    if let Some(val) = arg.value {
                        self.push_char(' ');
                        self.push_expr(val, PREC_LAMBDA, false);
                    }
                } else if let Some(label) = arg.label {
                    self.push_sym(label);
                    self.push_char(':');
                    if let Some(val) = arg.value {
                        self.push_char(' ');
                        self.push_expr(val, PREC_LAMBDA, false);
                    }
                } else if let Some(val) = arg.value {
                    self.push_expr(val, PREC_LAMBDA, false);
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

    pub(super) fn expand_initial(
        &mut self,
        target: &InitTarget,
        value: ExprId,
        carry_forward: bool,
    ) {
        self.push_static("initial ");
        match target {
            InitTarget::Typed { name, ty } => {
                self.push_sym(*name);
                self.push_static(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
            }
            InitTarget::Names(names) => {
                for (i, &name) in names.iter().enumerate() {
                    if i > 0 {
                        self.push_static(", ");
                    }
                    self.push_sym(name);
                }
            }
            InitTarget::FrameBoundary {
                loop_name,
                facet,
                keys,
                field,
            } => {
                self.push_sym(*loop_name);
                self.push_static("::");
                self.push_sym(*facet);
                self.push_index_keys(keys);
                self.push_char('.');
                self.push_sym(*field);
            }
            InitTarget::Indexed { name, keys } => {
                self.push_sym(*name);
                self.push_index_keys(keys);
            }
        }
        self.push_static(" = ");
        self.push_expr(value, PREC_LAMBDA, false);
        if carry_forward {
            self.push_static(" with carryForward");
        }
        self.push_char(';');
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
            self.push_expr(g.iter, PREC_ELSE, true);
        }
        if let Some(gd) = guard {
            self.push_static(" where ");
            self.push_expr(gd, PREC_ELSE, true);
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
}
