//! Minimal-parentheses lossless formatter operating directly on [`AstArena`].
//!
//! Never slices raw source text (`&""[span]` panics are impossible by
//! construction), handles dedicated [`Expr::InfixCall`] precedence and
//! head-safety cleanly, and guarantees `parse(format(ast)) == ast` round-trip.

mod expr;
mod ty_pat;

use std::fmt::Write;

use zed_intern::{Interner, SymId};

use crate::ast::{
    Annot, AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, ImportKind, Param, PatId,
    PushTarget, Stmt, StmtId, StructField, TestCase, TypeArg, TypeId, TypeParamDecl,
};

pub(super) const PREC_LAMBDA: u8 = 0;
pub(super) const PREC_ELSE: u8 = 1;
pub(super) const PREC_OR: u8 = 2;
pub(super) const PREC_AND: u8 = 4;
pub(super) const PREC_EQ: u8 = 6;
pub(super) const PREC_REL: u8 = 8;
pub(super) const PREC_REDUCE: u8 = 10;
pub(super) const PREC_RANGE: u8 = 12;
pub(super) const PREC_INFIX: u8 = 14;
pub(super) const PREC_ADD: u8 = 16;
pub(super) const PREC_MUL: u8 = 18;
pub(super) const PREC_PREFIX: u8 = 20;
pub(super) const PREC_POW: u8 = 22;
pub(super) const PREC_POSTFIX: u8 = 24;
pub(super) const PREC_ATOM: u8 = 26;

pub(super) const TPREC_ARROW: u8 = 1;
pub(super) const TPREC_UNION: u8 = 2;
pub(super) const TPREC_AND: u8 = 3;
pub(super) const TPREC_NOT: u8 = 4;
pub(super) const TPREC_POSTFIX: u8 = 5;
pub(super) const TPREC_ATOM: u8 = 6;

/// Formats a complete module (slice of top-level [`DeclId`]s).
#[must_use]
pub fn format_module(arena: &AstArena, interner: &Interner, decls: &[DeclId]) -> String {
    let mut f = Fmt::new(arena, interner);
    for (idx, &decl) in decls.iter().enumerate() {
        if idx > 0 {
            f.out.push('\n');
        }
        f.decl(decl, 0);
        f.out.push('\n');
    }
    f.out
}

/// Formats a single expression with minimal required parentheses.
#[must_use]
pub fn format_expr(arena: &AstArena, interner: &Interner, id: ExprId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.expr(id, PREC_LAMBDA, 0, false);
    f.out
}

/// Formats a single type expression (including `Type::Range` with literal bounds,
/// never requiring raw source text).
#[must_use]
pub fn format_type(arena: &AstArena, interner: &Interner, id: TypeId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.ty(id, TPREC_ARROW);
    f.out
}

/// Formats a single pattern.
#[must_use]
pub fn format_pat(arena: &AstArena, interner: &Interner, id: PatId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.pat(id);
    f.out
}

/// Formats a single statement.
#[must_use]
pub fn format_stmt(arena: &AstArena, interner: &Interner, id: StmtId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.stmt(id, 0);
    f.out
}

pub(super) struct Fmt<'a> {
    pub(super) arena: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) out: String,
}

impl<'a> Fmt<'a> {
    fn new(arena: &'a AstArena, interner: &'a Interner) -> Self {
        Self {
            arena,
            interner,
            out: String::new(),
        }
    }

    pub(super) fn sym(&self, id: SymId) -> &'a str {
        self.interner.resolve(id).unwrap_or("_")
    }

    pub(super) fn indent(&mut self, level: usize) {
        for _ in 0..level {
            self.out.push_str("  ");
        }
    }

    pub(super) fn path(&mut self, segs: &[SymId]) {
        for (i, &s) in segs.iter().enumerate() {
            if i > 0 {
                self.out.push('.');
            }
            self.out.push_str(self.sym(s));
        }
    }

    fn push_target(&mut self, target: &PushTarget) {
        self.path(&target.path);
        if let Some(port) = target.port {
            self.out.push_str("::");
            self.out.push_str(self.sym(port));
        }
    }

    fn targets(&mut self, targets: &[BindTarget]) {
        for (i, t) in targets.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            match *t {
                BindTarget::Name(sym) => self.out.push_str(self.sym(sym)),
                BindTarget::Wild => self.out.push('_'),
            }
        }
    }

    fn type_param_decls(&mut self, params: &[TypeParamDecl]) {
        if params.is_empty() {
            return;
        }
        self.out.push('(');
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            if p.positional {
                self.out.push_str("positional ");
            }
            self.out.push_str(self.sym(p.name));
        }
        self.out.push(')');
    }

    pub(super) fn type_args(&mut self, args: &[TypeArg]) {
        self.out.push('(');
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            if let Some(name) = arg.name {
                self.out.push_str(self.sym(name));
                self.out.push_str(": ");
            }
            self.ty(arg.ty, TPREC_ARROW);
        }
        self.out.push(')');
    }

    pub(super) fn params(&mut self, params: &[Param], ind: usize) {
        self.out.push('(');
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            if p.positional {
                self.out.push_str("positional ");
            }
            self.out.push_str(self.sym(p.name));
            if let Some(ty) = p.ty {
                self.out.push_str(": ");
                self.ty(ty, TPREC_ARROW);
            }
            if let Some(def) = p.default {
                self.out.push_str(" = ");
                self.expr(def, PREC_LAMBDA, ind, false);
            }
        }
        self.out.push(')');
    }

    pub(super) fn call_args(&mut self, args: &[CallArg], ind: usize) {
        self.out.push('(');
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            if let Some(label) = arg.label {
                self.out.push_str(self.sym(label));
                self.out.push(':');
                if let Some(val) = arg.value {
                    self.out.push(' ');
                    self.expr(val, PREC_LAMBDA, ind, false);
                }
            } else if let Some(val) = arg.value {
                self.expr(val, PREC_LAMBDA, ind, false);
            }
        }
        self.out.push(')');
    }

    fn decl(&mut self, id: DeclId, ind: usize) {
        let Some(decl) = self.arena.decl(id) else {
            return;
        };
        match decl {
            Decl::Import { path, kind, pin } => self.decl_import(path, kind, *pin),
            Decl::Struct {
                local,
                name,
                type_params,
                fields,
            } => self.decl_struct(*local, *name, type_params, fields, ind),
            Decl::TypeAlias {
                local,
                name,
                type_params,
                ty,
            } => {
                if *local {
                    self.out.push_str("local ");
                }
                self.out.push_str("type ");
                self.out.push_str(self.sym(*name));
                self.type_param_decls(type_params);
                self.out.push_str(" = ");
                self.ty(*ty, TPREC_ARROW);
                self.out.push(';');
            }
            Decl::Function {
                local,
                name,
                params,
                ret_ty,
                body,
                tests,
            } => {
                if *local {
                    self.out.push_str("local ");
                }
                self.out.push_str(self.sym(*name));
                self.params(params, ind);
                if let Some(ret) = ret_ty {
                    self.out.push_str(" -> ");
                    self.ty(*ret, TPREC_ARROW);
                }
                self.fn_body(*body, tests, ind);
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
                    self.out.push_str("local ");
                }
                self.out.push_str(self.sym(*receiver));
                self.out.push('.');
                self.out.push_str(self.sym(*name));
                if !params.is_empty() {
                    self.params(params, ind);
                }
                if let Some(ret) = ret_ty {
                    self.out.push_str(" -> ");
                    self.ty(*ret, TPREC_ARROW);
                }
                self.fn_body(*body, tests, ind);
            }
            Decl::Bind {
                local,
                targets,
                ty,
                value,
            } => {
                if *local {
                    self.out.push_str("local ");
                }
                self.targets(targets);
                if let Some(t) = ty {
                    self.out.push_str(": ");
                    self.ty(*t, TPREC_ARROW);
                }
                self.out.push_str(" = ");
                self.expr(*value, PREC_LAMBDA, ind, false);
                self.out.push(';');
            }
            Decl::Push { target, value } => {
                self.push_target(target);
                self.out.push_str(" <- ");
                self.expr(*value, PREC_LAMBDA, ind, false);
                self.out.push(';');
            }
            Decl::Annotated { annots, decl } => {
                for a in annots {
                    self.annot(a, ind);
                    self.out.push('\n');
                    self.indent(ind);
                }
                self.decl(*decl, ind);
            }
            Decl::UnitAnnot(a) => {
                self.annot(a, ind);
                self.out.push(';');
            }
            Decl::Signature { local, name, ty } => {
                if *local {
                    self.out.push_str("local ");
                }
                self.out.push_str(self.sym(*name));
                self.out.push_str(": ");
                self.ty(*ty, TPREC_ARROW);
                self.out.push(';');
            }
            Decl::Expr(e) => self.expr_stmt(*e, ind),
            Decl::Error => self.out.push_str("/* error */"),
        }
    }

    fn annot(&mut self, a: &Annot, ind: usize) {
        self.out.push('@');
        self.out.push_str(self.sym(a.name));
        if a.has_parens || !a.args.is_empty() {
            self.call_args(&a.args, ind);
        }
    }

    fn decl_import(&mut self, path: &[SymId], kind: &ImportKind, pin: Option<SymId>) {
        self.out.push_str("import ");
        self.path(path);
        match kind {
            ImportKind::Unit { alias } => {
                if let Some(a) = alias {
                    self.out.push_str(" as ");
                    self.out.push_str(self.sym(*a));
                }
            }
            ImportKind::Selective { names } => {
                self.out.push_str(".{");
                for (i, &n) in names.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.out.push_str(self.sym(n));
                }
                self.out.push('}');
            }
        }
        if let Some(p) = pin {
            let _ = write!(self.out, " @hash({})", self.sym(p));
        }
        self.out.push(';');
    }

    fn decl_struct(
        &mut self,
        local: bool,
        name: SymId,
        type_params: &[TypeParamDecl],
        fields: &[StructField],
        ind: usize,
    ) {
        if local {
            self.out.push_str("local ");
        }
        self.out.push_str("struct ");
        self.out.push_str(self.sym(name));
        self.type_param_decls(type_params);
        self.out.push_str(" { ");
        for (i, field) in fields.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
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
                        self.out.push_str("local ");
                    }
                    self.out.push_str(self.sym(*fnm));
                    self.out.push_str(": ");
                    self.ty(*ty, TPREC_ARROW);
                    if let Some(def) = default {
                        self.out.push_str(" = ");
                        self.expr(*def, PREC_LAMBDA, ind, false);
                    }
                }
                StructField::Import { path, args, .. } => {
                    self.out.push_str("import ");
                    self.path(path);
                    if !args.is_empty() {
                        self.type_args(args);
                    }
                }
            }
        }
        self.out.push_str(" }");
    }

    fn expr_stmt(&mut self, id: ExprId, ind: usize) {
        let wrap = self.starts_with_block(id);
        if wrap {
            self.out.push('(');
        }
        self.expr(id, PREC_LAMBDA, ind, false);
        if wrap {
            self.out.push(')');
        }
        self.out.push(';');
    }

    fn fn_body(&mut self, body: ExprId, tests: &[TestCase], ind: usize) {
        if matches!(self.arena.expr(body), Some(Expr::Block { .. })) {
            self.out.push(' ');
            self.expr(body, PREC_LAMBDA, ind, false);
        } else {
            self.out.push_str(" = ");
            self.expr(body, PREC_LAMBDA, ind, false);
            if tests.is_empty() {
                self.out.push(';');
            }
        }
        if !tests.is_empty() {
            self.out.push_str(" test { ");
            for (i, case) in tests.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(", ");
                }
                self.expr(case.input, PREC_ELSE, ind, false);
                self.out.push_str(" -> ");
                self.expr(case.expected, PREC_ELSE, ind, false);
            }
            self.out.push_str(" }");
        }
    }

    pub(super) fn stmt(&mut self, id: StmtId, ind: usize) {
        let Some(stmt) = self.arena.stmt(id) else {
            return;
        };
        match stmt {
            Stmt::Bind { targets, ty, value } => {
                self.targets(targets);
                if let Some(t) = ty {
                    self.out.push_str(": ");
                    self.ty(*t, TPREC_ARROW);
                }
                self.out.push_str(" = ");
                self.expr(*value, PREC_LAMBDA, ind, false);
                self.out.push(';');
            }
            Stmt::Return(vals) => {
                self.out.push_str("return");
                for (i, &v) in vals.iter().enumerate() {
                    self.out.push_str(if i == 0 { " " } else { ", " });
                    self.expr(v, PREC_LAMBDA, ind, false);
                }
                self.out.push(';');
            }
            Stmt::Push { target, value } => {
                self.push_target(target);
                self.out.push_str(" <- ");
                self.expr(*value, PREC_LAMBDA, ind, false);
                self.out.push(';');
            }
            Stmt::Expr(e) => self.expr_stmt(*e, ind),
            Stmt::Decl(d) => self.decl(*d, ind),
            Stmt::Error => self.out.push_str("/* error */;"),
        }
    }
}
