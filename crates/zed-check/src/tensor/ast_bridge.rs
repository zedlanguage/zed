//! Strictly iterative AST bridge auditing dependent tensor shapes `[T; d1, ..., dk]`
//! and per-level finite unit maps `with units(["u0", ...])` across parsed Zed modules
//! (`R6-02a/tensor-shape`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{ShapeUnifier, TensorShape};
use zed_intern::Interner;
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, InitTarget, Stmt, StringPart,
    StructField, Type, TypeFacet, TypeId as AstTypeId,
};

use crate::unit_check::UnitCheckEnv;

use super::E_TENSOR_LEVEL_UNIT_ERROR;
use super::ast_domain::{
    DomainFiniteness, UnitsFacetArg, classify_level_domain, extract_units_facet_arg,
};
use super::lower::{SizeVarScope, lower_shape_dims};
use super::units::LevelUnitMap;

/// Summary produced by [`check_ast_tensor_shapes`] over a parsed Zed module.
#[derive(Clone, Debug, Default)]
pub struct AstTensorCheckReport {
    /// Dependent `[T; d1, ..., dk]` shapes validated across declarations and types.
    pub shapes: Vec<TensorShape>,
    /// Per-level finite unit maps validated on domain types.
    pub level_unit_maps: Vec<LevelUnitMap>,
    /// Diagnostics collected across all audited tensor shapes and level unit maps.
    pub diagnostics: Vec<DiagDoc>,
}

/// Audits every dependent tensor shape `[T; d1, ..., dk]` and per-level
/// `with units(["u0", ...])` map across `top_decls` using strictly iterative queues
/// (`O(|AST|)`, zero native recursion).
pub fn check_ast_tensor_shapes(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &mut Interner,
) -> AstTensorCheckReport {
    let mut walker = AstTensorWalker {
        env,
        ast,
        interner,
        report: AstTensorCheckReport::default(),
        decl_work: top_decls.iter().copied().rev().collect(),
        type_work: Vec::new(),
        expr_work: Vec::new(),
    };
    walker.drain_all();
    walker.report
}

struct AstTensorWalker<'a> {
    env: &'a mut UnitCheckEnv,
    ast: &'a AstArena,
    interner: &'a mut Interner,
    report: AstTensorCheckReport,
    decl_work: Vec<DeclId>,
    type_work: Vec<AstTypeId>,
    expr_work: Vec<ExprId>,
}

impl<'a> AstTensorWalker<'a> {
    fn drain_all(&mut self) {
        let ast = self.ast;
        while !self.decl_work.is_empty() || !self.type_work.is_empty() || !self.expr_work.is_empty()
        {
            while let Some(did) = self.decl_work.pop() {
                if let Some(decl) = ast.decl(did) {
                    self.push_decl(decl);
                }
            }
            while let Some(tid) = self.type_work.pop() {
                self.visit_type(tid);
            }
            while let Some(eid) = self.expr_work.pop() {
                if let Some(expr) = ast.expr(eid) {
                    self.push_expr(expr);
                }
            }
        }
    }

    fn push_decl(&mut self, decl: &'a Decl) {
        match decl {
            Decl::Annotated { decl: inner, .. } => self.decl_work.push(*inner),
            Decl::Function {
                params,
                ret_ty,
                body,
                tests,
                ..
            }
            | Decl::Method {
                params,
                ret_ty,
                body,
                tests,
                ..
            } => {
                for p in params.iter().rev() {
                    self.type_work.extend(p.ty);
                    self.expr_work.extend(p.default);
                }
                self.type_work.extend(*ret_ty);
                self.expr_work.push(*body);
                for tc in tests.iter().rev() {
                    self.expr_work.push(tc.expected);
                    self.expr_work.push(tc.input);
                }
            }
            Decl::Struct { fields, .. } => {
                for f in fields.iter().rev() {
                    match f {
                        StructField::Typed { ty, default, .. } => {
                            self.type_work.push(*ty);
                            self.expr_work.extend(*default);
                        }
                        StructField::Import { args, .. } => {
                            for a in args.iter().rev() {
                                self.type_work.push(a.ty);
                            }
                        }
                    }
                }
            }
            Decl::TypeAlias { ty, .. } | Decl::Signature { ty, .. } => self.type_work.push(*ty),
            Decl::Bind { ty, value, .. } => {
                self.type_work.extend(*ty);
                self.expr_work.push(*value);
            }
            Decl::Expr(e) | Decl::Push { value: e, .. } | Decl::IndexedDef { value: e, .. } => {
                self.expr_work.push(*e);
            }
            Decl::Import { .. }
            | Decl::Interface { .. }
            | Decl::Law { .. }
            | Decl::Proof { .. }
            | Decl::UnitAnnot(_)
            | Decl::Error => {}
        }
    }

    fn visit_type(&mut self, tid: AstTypeId) {
        let ast = self.ast;
        if let Some(dims) = ast.array_type_dims(tid) {
            let mut unifier = ShapeUnifier::new();
            let mut scope = SizeVarScope::new();
            match lower_shape_dims(dims, ast, self.interner, &mut unifier, &mut scope) {
                Ok(shape) => self.report.shapes.push(shape),
                Err(ds) => self.report.diagnostics.extend(ds),
            }
        }
        if let Some(facets) = ast.type_facets(tid) {
            self.check_level_unit_facets(tid, facets);
        }
        if let Some(ty) = ast.ty(tid) {
            push_child_types(ty, &mut self.type_work);
        }
    }

    fn check_level_unit_facets(&mut self, tid: AstTypeId, facets: &[TypeFacet]) {
        for f in facets {
            let name = self.interner.resolve(f.facet).unwrap_or("");
            if name != "units" {
                continue;
            }
            let raw_list = match extract_units_facet_arg(self.ast, &f.args, self.interner) {
                UnitsFacetArg::ScalarOrOther => continue,
                UnitsFacetArg::Invalid(msg) => {
                    self.report.diagnostics.push(DiagDoc::error(
                        E_TENSOR_LEVEL_UNIT_ERROR,
                        f.span,
                        msg,
                    ));
                    continue;
                }
                UnitsFacetArg::List(list) => list,
            };
            let expected_len = match classify_level_domain(tid, self.ast, self.interner) {
                DomainFiniteness::Exact(k) => Some(k),
                DomainFiniteness::FiniteNominal => None,
                DomainFiniteness::Invalid(msg) => {
                    self.report.diagnostics.push(DiagDoc::error(
                        E_TENSOR_LEVEL_UNIT_ERROR,
                        f.span,
                        msg,
                    ));
                    continue;
                }
            };
            let refs: Vec<&str> = raw_list.iter().map(String::as_str).collect();
            match LevelUnitMap::from_unit_texts(
                self.env,
                &refs,
                None,
                expected_len,
                self.interner,
                f.span,
            ) {
                Ok(map) => self.report.level_unit_maps.push(map),
                Err(d) => self.report.diagnostics.push(*d),
            }
        }
    }

    fn push_expr(&mut self, expr: &'a Expr) {
        match expr {
            Expr::Block { stmts, tail } => self.push_block(stmts, *tail),
            Expr::Unary { operand: e, .. }
            | Expr::Field { receiver: e, .. }
            | Expr::SafeField { receiver: e, .. }
            | Expr::ReadFacet { receiver: e, .. }
            | Expr::Annotated { expr: e, .. }
            | Expr::Loop { body: e, .. } => self.expr_work.push(*e),
            Expr::Binary { lhs, rhs, .. }
            | Expr::InfixCall { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => self.expr_work.extend([*rhs, *lhs]),
            Expr::Is { expr, ty, .. } => {
                self.type_work.push(*ty);
                self.expr_work.push(*expr);
            }
            Expr::Range { start, end, .. } => {
                self.expr_work.extend(*end);
                self.expr_work.push(*start);
            }
            Expr::Call { callee: c, args }
            | Expr::MethodCall {
                receiver: c, args, ..
            }
            | Expr::MutMethodCall {
                receiver: c, args, ..
            }
            | Expr::WithFacet { base: c, args, .. } => push_call(*c, args, &mut self.expr_work),
            Expr::Without { base, args, .. } => {
                push_call(*base, args.as_deref().unwrap_or(&[]), &mut self.expr_work);
            }
            Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
                self.expr_work.extend(xs.iter().rev().copied());
            }
            Expr::Record(fields) => push_rec(fields, &mut self.expr_work),
            Expr::Display(disp) => push_display(disp, &mut self.expr_work),
            Expr::StringInterp { parts, .. } => push_interp(parts, &mut self.expr_work),
            Expr::Lambda { params, body } => self.push_lambda(params, *body),
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.expr_work.extend(*else_branch);
                self.expr_work.extend([*then_branch, *cond]);
            }
            Expr::Else { expr, arms } => push_else(*expr, arms, &mut self.expr_work),
            Expr::Match { scrutinee, arms } => push_match(*scrutinee, arms, &mut self.expr_work),
            Expr::With { base, updates } => push_with(*base, updates, &mut self.expr_work),
            Expr::For { gens, guard, body } => push_for(gens, *guard, *body, &mut self.expr_work),
            Expr::Remap(r) => r.for_each_child_expr_rev(|c| self.expr_work.push(c)),
            Expr::Int(_)
            | Expr::Rat(_)
            | Expr::Float(_)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Name(_)
            | Expr::This
            | Expr::Atom(_)
            | Expr::OpFunc(_)
            | Expr::Hole
            | Expr::Error => {}
        }
    }

    fn push_lambda(&mut self, params: &[zed_syntax::ast::Param], body: ExprId) {
        for p in params.iter().rev() {
            self.type_work.extend(p.ty);
            self.expr_work.extend(p.default);
        }
        self.expr_work.push(body);
    }

    fn push_block(&mut self, stmts: &[zed_syntax::ast::StmtId], tail: Option<ExprId>) {
        self.expr_work.extend(tail);
        let ast = self.ast;
        for &sid in stmts.iter().rev() {
            if let Some(st) = ast.stmt(sid) {
                match st {
                    Stmt::Bind { ty, value, .. } => {
                        self.type_work.extend(*ty);
                        self.expr_work.push(*value);
                    }
                    Stmt::Initial { target, value, .. } => {
                        if let InitTarget::Typed { ty, .. } = target {
                            self.type_work.push(*ty);
                        }
                        self.expr_work.push(*value);
                    }
                    Stmt::Decl(did) => self.decl_work.push(*did),
                    Stmt::While(e)
                    | Stmt::Until(e)
                    | Stmt::Expr(e)
                    | Stmt::Push { value: e, .. }
                    | Stmt::Emit { value: e, .. }
                    | Stmt::IndexedDef { value: e, .. } => self.expr_work.push(*e),
                    Stmt::Return(es) => self.expr_work.extend(es.iter().rev().copied()),
                    Stmt::Break | Stmt::Error => {}
                }
            }
        }
    }
}

fn push_call(c: ExprId, args: &[CallArg], work: &mut Vec<ExprId>) {
    for a in args.iter().rev() {
        work.extend(a.value);
    }
    work.push(c);
}

fn push_rec(fields: &[zed_syntax::ast::RecordField], work: &mut Vec<ExprId>) {
    for f in fields.iter().rev() {
        work.extend(f.value);
    }
}

fn push_interp(parts: &[StringPart], work: &mut Vec<ExprId>) {
    for p in parts.iter().rev() {
        if let StringPart::Hole(e) = p {
            work.push(*e);
        }
    }
}

fn push_else(expr: ExprId, arms: &[zed_syntax::ast::ElseArm], work: &mut Vec<ExprId>) {
    for arm in arms.iter().rev() {
        work.push(arm.body);
    }
    work.push(expr);
}

fn push_match(scrutinee: ExprId, arms: &[zed_syntax::ast::MatchArm], work: &mut Vec<ExprId>) {
    for arm in arms.iter().rev() {
        work.push(arm.body);
        work.extend(arm.guard);
    }
    work.push(scrutinee);
}

fn push_with(base: ExprId, updates: &[zed_syntax::ast::FieldUpdate], work: &mut Vec<ExprId>) {
    for u in updates.iter().rev() {
        work.push(u.value);
    }
    work.push(base);
}

fn push_for(
    gens: &[zed_syntax::ast::ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    work: &mut Vec<ExprId>,
) {
    work.push(body);
    work.extend(guard);
    for g in gens.iter().rev() {
        work.push(g.iter);
    }
}

fn push_display(disp: &DisplayExpr, work: &mut Vec<ExprId>) {
    match disp {
        DisplayExpr::Empty => {}
        DisplayExpr::Set(xs) => work.extend(xs.iter().rev().copied()),
        DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs) => {
            for &(k, v) in pairs.iter().rev() {
                work.push(v);
                work.push(k);
            }
        }
    }
}

fn push_child_types(ty: &Type, stack: &mut Vec<AstTypeId>) {
    match ty {
        Type::Apply { args, .. } | Type::AtomApply { args, .. } => {
            for a in args.iter().rev() {
                stack.push(a.ty);
            }
        }
        Type::Arrow { params, ret, .. } => {
            stack.push(*ret);
            for p in params.iter().rev() {
                stack.push(p.ty);
            }
        }
        Type::Array(inner) | Type::Not(inner) | Type::Range { base: inner, .. } => {
            stack.push(*inner);
        }
        Type::Tuple(xs) | Type::And(xs) | Type::Or(xs) => {
            stack.extend(xs.iter().rev().copied());
        }
        Type::Record(fields) => {
            for f in fields.iter().rev() {
                stack.push(f.ty);
            }
        }
        Type::Diff { base, without }
        | Type::BiMap {
            key: base,
            val: without,
        } => {
            stack.push(*without);
            stack.push(*base);
        }
        Type::Name(_)
        | Type::Atom(_)
        | Type::AnyAtom
        | Type::Infer
        | Type::LitInt { .. }
        | Type::LitRat { .. }
        | Type::LitFloat { .. }
        | Type::LitBool(_)
        | Type::LitString(_)
        | Type::Hole
        | Type::Error => {}
    }
}

#[cfg(test)]
mod slice_d4_cov_tests {
    use super::*;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    #[test]
    fn ast_bridge_walks_annotated_remap_for_with_interp_and_return() {
        let src = r#"            @pure
            walk_all(xs: [int], r: { a: int }) = {
                local w = xs.where(x -> x > 0);
                local s = "val=${xs[0]}";
                local u = r with { a = 1 };
                local f = for x in xs { x + 1 };
                if true { return (w, s, u, f) };
                (w, s, u, f)
            };
"#;
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
        let _ = check_ast_tensor_shapes(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);
    }
}
