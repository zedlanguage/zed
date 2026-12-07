//! Declaration and statement formatting expansion helpers for [`super::Fmt`].

use zed_intern::SymId;

use crate::ast::{
    Annot, BindTarget, Decl, DeclId, Expr, ExprId, ImportKind, PushTarget, Stmt, StmtId,
    StructField, TestCase, TypeId, TypeParamDecl,
};

use super::prec::annot_decl_expr_needs_parens;
use super::{Fmt, PREC_ELSE, PREC_LAMBDA, PREC_OR, TPREC_BOUNDS};

impl Fmt<'_> {
    pub(super) fn expand_decl(&mut self, id: DeclId, ind: usize) {
        let Some(decl) = self.arena.decl(id) else {
            return;
        };
        match decl {
            Decl::Import { path, kind, pin } => self.expand_import(id, path, kind, *pin),
            Decl::Struct {
                local,
                name,
                type_params,
                fields,
            } => self.expand_struct(id, *local, *name, type_params, fields, ind),
            Decl::TypeAlias {
                local,
                name,
                type_params,
                ty,
            } => {
                if *local {
                    self.push_str("local ");
                }
                self.push_str("type ");
                self.push_sym(*name);
                self.push_type_param_decls(type_params);
                self.push_str(" = ");
                self.push_ty(*ty, TPREC_BOUNDS);
                self.push_char(';');
            }
            Decl::Function { .. } | Decl::Method { .. } => self.expand_callable(id, decl, ind),
            Decl::Bind {
                local,
                targets,
                ty,
                value,
            } => self.push_bind(*local, targets, *ty, *value, ind),
            Decl::IndexedDef {
                local,
                name,
                keys,
                value,
                boundaries,
            } => self.push_indexed_def(*local, *name, keys, *value, boundaries, ind),
            Decl::Push { target, value } => self.push_push(target, *value, ind),
            Decl::Annotated { annots, decl } => {
                for (idx, a) in annots.iter().enumerate() {
                    self.push_annot(id, u32::try_from(idx).unwrap_or(u32::MAX), a, ind);
                    self.push_char('\n');
                    self.push_indent(ind);
                }
                if let Some(expr) = annot_decl_expr_needs_parens(self.arena, annots, *decl) {
                    self.push_char('(');
                    self.push_expr(expr, PREC_LAMBDA, ind, false);
                    self.push_str(");");
                } else {
                    self.push_decl(*decl, ind);
                }
            }
            Decl::UnitAnnot(a) => {
                self.push_annot(id, 0, a, ind);
                self.push_char(';');
            }
            Decl::Signature { local, name, ty } => {
                if *local {
                    self.push_str("local ");
                }
                self.push_sym(*name);
                self.push_str(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
                self.push_char(';');
            }
            Decl::Expr(e) => self.push_expr_stmt(*e, ind),
            Decl::Error => self.out.push_str("/* error */"),
        }
    }

    fn expand_callable(&mut self, id: DeclId, decl: &Decl, ind: usize) {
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
                    self.push_str("local ");
                }
                self.push_sym(*name);
                self.push_decl_params(id, params, ind);
                if let Some(ret) = ret_ty {
                    self.push_str(" -> ");
                    self.push_ty(*ret, TPREC_BOUNDS);
                }
                self.push_fn_body(*body, tests, ind);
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
                    self.push_str("local ");
                }
                self.push_sym(*receiver);
                self.push_char('.');
                self.push_sym(*name);
                if !params.is_empty() {
                    self.push_decl_params(id, params, ind);
                }
                if let Some(ret) = ret_ty {
                    self.push_str(" -> ");
                    self.push_ty(*ret, TPREC_BOUNDS);
                }
                self.push_fn_body(*body, tests, ind);
            }
            _ => {}
        }
    }

    pub(super) fn expand_stmt(&mut self, id: StmtId, ind: usize) {
        let Some(stmt) = self.arena.stmt(id) else {
            return;
        };
        match stmt {
            Stmt::Bind {
                local,
                targets,
                ty,
                value,
            } => self.push_bind(*local, targets, *ty, *value, ind),
            Stmt::Initial {
                target,
                value,
                carry_forward,
            } => self.expand_initial(target, *value, *carry_forward, ind),
            Stmt::While(cond) => {
                self.push_str("while ");
                self.push_expr(*cond, PREC_LAMBDA, ind, false);
                self.push_char(';');
            }
            Stmt::Until(cond) => {
                self.push_str("until ");
                self.push_expr(*cond, PREC_LAMBDA, ind, false);
                self.push_char(';');
            }
            Stmt::Break => self.push_str("break;"),
            Stmt::IndexedDef {
                name,
                keys,
                value,
                boundaries,
            } => self.push_indexed_def(false, *name, keys, *value, boundaries, ind),
            Stmt::Return(vals) => {
                self.push_str("return");
                for (i, &v) in vals.iter().enumerate() {
                    self.push_str(if i == 0 { " " } else { ", " });
                    self.push_expr(v, PREC_LAMBDA, ind, false);
                }
                self.push_char(';');
            }
            Stmt::Push { target, value } => self.push_push(target, *value, ind),
            Stmt::Expr(e) => self.push_expr_stmt(*e, ind),
            Stmt::Decl(d) => self.push_decl(*d, ind),
            Stmt::Error => self.out.push_str("/* error */;"),
        }
    }

    fn push_target(&mut self, target: &PushTarget, ind: usize) {
        self.push_path(&target.path);
        if let Some(port) = target.port {
            self.push_str("::");
            self.push_sym(port);
        }
        for &key in &target.keys {
            self.push_char('[');
            self.push_expr(key, PREC_LAMBDA, ind, false);
            self.push_char(']');
        }
    }

    fn push_targets(&mut self, targets: &[BindTarget]) {
        for (i, t) in targets.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            match *t {
                BindTarget::Name(sym) => self.push_sym(sym),
                BindTarget::Wild => self.push_char('_'),
            }
        }
    }

    fn push_type_param_decls(&mut self, params: &[TypeParamDecl]) {
        if params.is_empty() {
            return;
        }
        self.push_char('(');
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            if p.positional {
                self.push_str("positional ");
            }
            self.push_sym(p.name);
        }
        self.push_char(')');
    }

    fn push_bind(
        &mut self,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        ind: usize,
    ) {
        if local {
            self.push_str("local ");
        }
        self.push_targets(targets);
        if let Some(t) = ty {
            self.push_str(": ");
            self.push_ty(t, TPREC_BOUNDS);
        }
        self.push_str(" = ");
        self.push_expr(value, PREC_LAMBDA, ind, false);
        self.push_char(';');
    }

    fn push_push(&mut self, target: &PushTarget, value: ExprId, ind: usize) {
        self.push_target(target, ind);
        self.push_str(" <- ");
        self.push_expr(value, PREC_LAMBDA, ind, false);
        self.push_char(';');
    }

    fn push_annot(&mut self, decl_id: DeclId, annot_idx: u32, a: &Annot, ind: usize) {
        self.push_char('@');
        self.push_sym(a.name);
        if a.has_parens || !a.args.is_empty() {
            self.push_annot_call_args(decl_id, annot_idx, &a.args, ind);
        }
    }

    fn expand_import(&mut self, id: DeclId, path: &[SymId], kind: &ImportKind, pin: Option<SymId>) {
        self.push_str("import ");
        self.push_path(path);
        match kind {
            ImportKind::Unit { alias } => {
                if let Some(a) = alias {
                    self.push_str(" as ");
                    self.push_sym(*a);
                }
            }
            ImportKind::Selective { names } => {
                self.push_str(".{");
                for (i, &n) in names.iter().enumerate() {
                    if i > 0 {
                        self.push_str(", ");
                    }
                    self.push_sym(n);
                }
                self.push_char('}');
            }
        }
        if let Some(p) = pin {
            self.push_str(" @");
            if let Some(annot_name) = self.arena.import_pin_annot(id) {
                self.push_sym(annot_name);
            } else {
                self.push_str("hash");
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
        ind: usize,
    ) {
        if local {
            self.push_str("local ");
        }
        self.push_str("struct ");
        self.push_sym(name);
        self.push_type_param_decls(type_params);
        if let Some(grammar_body) = self.arena.struct_grammar(id) {
            self.push_str(" grammar { ");
            self.push_sym(grammar_body);
            self.push_str(" }");
            return;
        }
        self.push_str(" { ");
        for (i, field) in fields.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            match field {
                StructField::Typed {
                    local: fl,
                    name: fnm,
                    ty,
                    default,
                    ..
                } => {
                    if *fl {
                        self.push_str("local ");
                    }
                    self.push_sym(*fnm);
                    self.push_str(": ");
                    self.push_ty(*ty, TPREC_BOUNDS);
                    if let Some(def) = default {
                        self.push_str(" = ");
                        self.push_expr(*def, PREC_LAMBDA, ind, false);
                    }
                }
                StructField::Import { path, args, .. } => {
                    self.push_str("import ");
                    self.push_path(path);
                    if !args.is_empty() {
                        self.push_type_args(args);
                    }
                }
            }
        }
        self.push_str(" }");
    }

    fn push_expr_stmt(&mut self, id: ExprId, ind: usize) {
        let wrap = self.starts_with_block(id);
        if wrap {
            self.push_char('(');
        }
        self.push_expr(id, PREC_LAMBDA, ind, false);
        if wrap {
            self.push_char(')');
        }
        self.push_char(';');
    }

    fn push_fn_body(&mut self, body: ExprId, tests: &[TestCase], ind: usize) {
        if matches!(self.arena.expr(body), Some(Expr::Block { .. })) {
            self.push_char(' ');
            self.push_expr(body, PREC_LAMBDA, ind, false);
        } else {
            self.push_str(" = ");
            self.push_expr(body, PREC_LAMBDA, ind, false);
            if tests.is_empty() {
                self.push_char(';');
            }
        }
        if !tests.is_empty() {
            self.push_str(" test { ");
            for (i, case) in tests.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                // `PREC_OR` keeps parens around `(x else #a) -> y`.
                self.push_expr(case.input, PREC_OR, ind, false);
                self.push_str(" -> ");
                self.push_expr(case.expected, PREC_ELSE, ind, false);
            }
            self.push_str(" }");
        }
    }
}
