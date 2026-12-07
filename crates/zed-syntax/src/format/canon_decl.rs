//! Iterative declaration and statement Doc builders for [`super::canon::CanonFmt`]
//! (`R9-01b/canon-fmt`, `design/02-03 §§4–6`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{
    Annot, BindTarget, Decl, DeclId, Expr, ExprId, ImportKind, PushTarget, Stmt, StmtId,
    StructField, TestCase, TypeId, TypeParamDecl,
};

use super::canon::{BuildTask, CanonFmt};
use super::prec::{annot_decl_expr_needs_parens, starts_with_block_of};
use super::{PREC_ELSE, PREC_LAMBDA, PREC_OR, TPREC_BOUNDS};

impl CanonFmt<'_> {
    pub(super) fn expand_module(&mut self, decls: &[DeclId]) {
        let base = self.tasks.len();
        for (idx, &decl) in decls.iter().enumerate() {
            let span = self.arena.decl_span(decl);
            let start = span.map_or(u32::MAX, |s| s.start.0);
            let end = span.map_or(u32::MAX, |s| s.end.0);
            let next_start = decls
                .get(idx + 1)
                .and_then(|&d| self.arena.decl_span(d))
                .map_or(u32::MAX, |s| s.start.0);

            self.push_drain_leading(start, idx > 0, None, false);
            self.push_decl(decl);
            self.push_drain_trailing(end, next_start, true);
        }
        self.tasks.push(BuildTask::DrainRemaining);
        self.tasks[base..].reverse();
    }

    pub(super) fn expand_decl(&mut self, id: DeclId) {
        let Some(decl) = self.arena.decl(id) else {
            return;
        };
        let span = self.arena.decl_span(id);
        match decl {
            Decl::Import { path, kind, pin } => self.expand_import(id, path, kind, *pin),
            Decl::Struct {
                local,
                name,
                type_params,
                fields,
            } => {
                let end = span.map_or(u32::MAX, |s| s.end.0);
                self.expand_struct(id, *local, *name, type_params, fields, end);
            }
            Decl::TypeAlias {
                local,
                name,
                type_params,
                ty,
            } => {
                if *local {
                    self.push_static("local ");
                }
                self.push_static("type ");
                self.push_sym(*name);
                self.push_type_param_decls(type_params);
                self.push_static(" = ");
                self.push_ty(*ty, TPREC_BOUNDS);
                self.push_char(';');
            }
            Decl::Function { .. } | Decl::Method { .. } => self.expand_callable(id, decl),
            Decl::Bind {
                local,
                targets,
                ty,
                value,
            } => self.push_bind(*local, targets, *ty, *value),
            Decl::IndexedDef {
                local,
                name,
                keys,
                value,
                boundaries,
            } => self.push_indexed_def(*local, *name, keys, *value, boundaries),
            Decl::Push { target, value } => self.push_push(target, *value),
            Decl::Annotated {
                annots,
                decl: inner,
            } => self.expand_annotated_decl(id, annots, *inner),
            Decl::UnitAnnot(a) => {
                self.push_annot(id, 0, a);
                self.push_char(';');
            }
            Decl::Signature { local, name, ty } => {
                if *local {
                    self.push_static("local ");
                }
                self.push_sym(*name);
                self.push_static(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
                self.push_char(';');
            }
            Decl::Expr(e) => self.push_expr_stmt(*e),
            Decl::Error => self.push_static("/* error */"),
        }
    }

    fn expand_annotated_decl(&mut self, id: DeclId, annots: &[Annot], inner: DeclId) {
        for (idx, a) in annots.iter().enumerate() {
            self.push_drain_leading(a.span.start.0, false, None, false);
            self.push_annot(id, u32::try_from(idx).unwrap_or(u32::MAX), a);
            self.push_hard_line();
        }
        if let Some(inner_sp) = self.arena.decl_span(inner) {
            self.push_drain_leading(inner_sp.start.0, false, None, false);
        }
        if let Some(expr) = annot_decl_expr_needs_parens(self.arena, annots, inner) {
            self.push_char('(');
            self.push_expr(expr, PREC_LAMBDA, false);
            self.push_static(");");
        } else {
            self.push_decl(inner);
        }
    }

    fn expand_callable(&mut self, id: DeclId, decl: &Decl) {
        let decl_end = self.arena.decl_span(id).map_or(u32::MAX, |s| s.end.0);
        match decl {
            Decl::Function {
                local,
                name,
                params,
                ret_ty,
                body,
                tests,
            } => {
                if *local {
                    self.push_static("local ");
                }
                self.push_sym(*name);
                self.push_decl_params(id, params);
                if let Some(ret) = ret_ty {
                    self.push_static(" -> ");
                    self.push_ty(*ret, TPREC_BOUNDS);
                }
                self.push_fn_body(*body, tests, decl_end);
            }
            Decl::Method {
                local,
                receiver,
                name,
                params,
                ret_ty,
                body,
                tests,
            } => {
                if *local {
                    self.push_static("local ");
                }
                self.push_sym(*receiver);
                self.push_char('.');
                self.push_sym(*name);
                if !params.is_empty() {
                    self.push_decl_params(id, params);
                }
                if let Some(ret) = ret_ty {
                    self.push_static(" -> ");
                    self.push_ty(*ret, TPREC_BOUNDS);
                }
                self.push_fn_body(*body, tests, decl_end);
            }
            _ => {}
        }
    }

    pub(super) fn expand_stmt(&mut self, id: StmtId) {
        let Some(stmt) = self.arena.stmt(id) else {
            return;
        };
        match stmt {
            Stmt::Bind {
                local,
                targets,
                ty,
                value,
            } => self.push_bind(*local, targets, *ty, *value),
            Stmt::Initial {
                target,
                value,
                carry_forward,
            } => self.expand_initial(target, *value, *carry_forward),
            Stmt::While(cond) => {
                self.push_static("while ");
                self.push_expr(*cond, PREC_LAMBDA, false);
                self.push_char(';');
            }
            Stmt::Until(cond) => {
                self.push_static("until ");
                self.push_expr(*cond, PREC_LAMBDA, false);
                self.push_char(';');
            }
            Stmt::Break => self.push_static("break;"),
            Stmt::IndexedDef {
                name,
                keys,
                value,
                boundaries,
            } => self.push_indexed_def(false, *name, keys, *value, boundaries),
            Stmt::Return(vals) => {
                self.push_static("return");
                for (i, &v) in vals.iter().enumerate() {
                    self.push_static(if i == 0 { " " } else { ", " });
                    self.push_expr(v, PREC_LAMBDA, false);
                }
                self.push_char(';');
            }
            Stmt::Push { target, value } => self.push_push(target, *value),
            Stmt::Expr(e) => self.push_expr_stmt(*e),
            Stmt::Decl(d) => self.push_decl(*d),
            Stmt::Error => self.push_static("/* error */;"),
        }
    }

    fn expand_import(&mut self, id: DeclId, path: &[SymId], kind: &ImportKind, pin: Option<SymId>) {
        self.push_static("import ");
        self.push_path(path);
        match kind {
            ImportKind::Unit { alias } => {
                if let Some(a) = alias {
                    self.push_static(" as ");
                    self.push_sym(*a);
                }
            }
            ImportKind::Selective { names } => {
                self.begin_frame();
                self.push_static(".{");
                if !names.is_empty() {
                    self.begin_frame();
                    self.push_soft_line();
                    for (i, &n) in names.iter().enumerate() {
                        if i > 0 {
                            self.push_char(',');
                            self.push_line();
                        }
                        self.push_sym(n);
                    }
                    self.push_trailing_comma();
                    self.end_nest();
                    self.push_soft_line();
                }
                self.push_char('}');
                self.end_group();
            }
        }
        if let Some(p) = pin {
            self.push_static(" @");
            if let Some(annot_name) = self.arena.import_pin_annot(id) {
                self.push_sym(annot_name);
            } else {
                self.push_static("hash");
            }
            self.push_char('(');
            self.push_sym(p);
            self.push_char(')');
        }
        self.push_char(';');
    }

    fn expand_struct(
        &mut self,
        id: DeclId,
        local: bool,
        name: SymId,
        type_params: &[TypeParamDecl],
        fields: &[StructField],
        struct_end: u32,
    ) {
        self.begin_frame();
        if local {
            self.push_static("local ");
        }
        self.push_static("struct ");
        self.push_sym(name);
        self.push_type_param_decls(type_params);
        if let Some(grammar_body) = self.arena.struct_grammar(id) {
            self.push_static(" grammar { ");
            self.push_sym(grammar_body);
            self.push_static(" }");
            self.end_group();
            return;
        }
        if fields.is_empty() {
            self.push_static(" {}");
            self.end_group();
            return;
        }
        self.push_static(" {");
        self.begin_frame();
        self.push_line();
        let mut prev_end: Option<u32> = None;
        for (i, field) in fields.iter().enumerate() {
            let f_span = struct_field_span(field);
            let next_bound = fields
                .get(i + 1)
                .map_or(struct_end, |f| struct_field_span(f).start.0);
            if i > 0 {
                self.push_line();
            }
            self.push_drain_leading(f_span.start.0, false, prev_end, true);
            self.push_struct_field(field);
            if i + 1 < fields.len() {
                self.push_char(',');
            } else {
                self.push_trailing_comma();
            }
            self.push_drain_trailing(f_span.end.0, next_bound, false);
            prev_end = Some(f_span.end.0);
        }
        self.push_drain_dangling(struct_end, prev_end);
        self.end_nest();
        self.push_line();
        self.push_char('}');
        self.end_group();
    }

    fn push_struct_field(&mut self, field: &StructField) {
        match field {
            StructField::Typed {
                local,
                name,
                ty,
                default,
                ..
            } => {
                if *local {
                    self.push_static("local ");
                }
                self.push_sym(*name);
                self.push_static(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
                if let Some(def) = default {
                    self.push_static(" = ");
                    self.push_expr(*def, PREC_LAMBDA, false);
                }
            }
            StructField::Import { path, args, .. } => {
                self.push_static("import ");
                self.push_path(path);
                if !args.is_empty() {
                    self.push_type_args(args);
                }
            }
        }
    }

    fn push_bind(
        &mut self,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
    ) {
        if local {
            self.push_static("local ");
        }
        for (i, t) in targets.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
            }
            match *t {
                BindTarget::Name(sym) => self.push_sym(sym),
                BindTarget::Wild => self.push_char('_'),
            }
        }
        if let Some(t) = ty {
            self.push_static(": ");
            self.push_ty(t, TPREC_BOUNDS);
        }
        self.push_static(" = ");
        self.push_expr(value, PREC_LAMBDA, false);
        self.push_char(';');
    }

    fn push_push(&mut self, target: &PushTarget, value: ExprId) {
        self.push_path(&target.path);
        if let Some(port) = target.port {
            self.push_static("::");
            self.push_sym(port);
        }
        for &key in &target.keys {
            self.push_char('[');
            self.push_expr(key, PREC_LAMBDA, false);
            self.push_char(']');
        }
        self.push_static(" <- ");
        self.push_expr(value, PREC_LAMBDA, false);
        self.push_char(';');
    }

    fn push_expr_stmt(&mut self, id: ExprId) {
        let wrap = starts_with_block_of(self.arena, id);
        if wrap {
            self.push_char('(');
        }
        self.push_expr(id, PREC_LAMBDA, false);
        if wrap {
            self.push_char(')');
        }
        self.push_char(';');
    }

    fn push_fn_body(&mut self, body: ExprId, tests: &[TestCase], decl_end: u32) {
        if matches!(self.arena.expr(body), Some(Expr::Block { .. })) {
            self.push_char(' ');
            self.push_block_body(body);
        } else {
            self.push_static(" = ");
            self.push_expr(body, PREC_LAMBDA, false);
            if tests.is_empty() {
                self.push_char(';');
            }
        }
        if !tests.is_empty() {
            self.begin_frame();
            self.push_static(" test {");
            self.begin_frame();
            self.push_line();
            let mut prev_end: Option<u32> = None;
            for (i, case) in tests.iter().enumerate() {
                let next_bound = tests.get(i + 1).map_or(decl_end, |c| c.span.start.0);
                if i > 0 {
                    self.push_line();
                }
                self.push_drain_leading(case.span.start.0, false, prev_end, true);
                self.push_expr(case.input, PREC_OR, false);
                self.push_static(" -> ");
                self.push_expr(case.expected, PREC_ELSE, false);
                if i + 1 < tests.len() {
                    self.push_char(',');
                } else {
                    self.push_trailing_comma();
                }
                self.push_drain_trailing(case.span.end.0, next_bound, false);
                prev_end = Some(case.span.end.0);
            }
            self.push_drain_dangling(decl_end, prev_end);
            self.end_nest();
            self.push_line();
            self.push_char('}');
            self.end_group();
        }
    }
}

fn struct_field_span(field: &StructField) -> zed_span::Span {
    match field {
        StructField::Typed { span, .. } | StructField::Import { span, .. } => *span,
    }
}
