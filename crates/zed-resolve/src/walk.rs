//! Explicit iterative worklist resolver for declarations and statements.

use zed_ds::DenseMap;
use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, ExprId, Param, PatId, StmtId, StructField, TestCase,
    TypeId, TypeParamDecl,
};

use crate::model::{
    DefId, DefKind, Namespace, Resolution, ResolveError, ScopeKind, UnitId, Visibility,
};
use crate::scopes::LexicalEnv;
use crate::units::UnitGraph;
use crate::walk_expr::push_annot_args;

pub(crate) const MAX_TYPO_SUGGESTIONS: usize = 3;

/// Mutable resolution pass state shared across the iterative worklist.
pub(crate) struct WalkCtx<'a> {
    pub(crate) arena: &'a AstArena,
    pub(crate) interner: &'a StringInterner,
    pub(crate) units: &'a UnitGraph,
    pub(crate) unit: UnitId,
    pub(crate) env: &'a mut LexicalEnv,
    pub(crate) expr_res: DenseMap<u32, Resolution>,
    pub(crate) type_res: DenseMap<u32, Resolution>,
    pub(crate) pat_res: DenseMap<u32, Resolution>,
    pub(crate) decl_defs: DenseMap<u32, DefId>,
    pub(crate) errors: Vec<ResolveError>,
}

pub(crate) enum Work {
    Decl {
        id: DeclId,
        is_top: bool,
    },
    Stmt(StmtId),
    Expr(ExprId),
    Type(TypeId),
    Pat {
        id: PatId,
        allow_or_rebind: bool,
    },
    BindPatVar {
        pat_id: Option<PatId>,
        name: SymId,
        span: Span,
        allow_or_rebind: bool,
    },
    BindLocal {
        target: BindTarget,
        span: Span,
    },
    BindParam(Param),
    DefineParam {
        name: SymId,
        span: Span,
    },
    BindTypeParam(TypeParamDecl),
    ResolveAnnots(DeclId),
    ResolvePun {
        name: SymId,
        span: Span,
    },
    PropagateCall {
        call_id: ExprId,
        callee: ExprId,
    },
    EnterScope {
        kind: ScopeKind,
        span: Span,
    },
    ExitScope,
}

impl WalkCtx<'_> {
    /// Resolves top-level declarations iteratively without native recursion.
    pub(crate) fn resolve_top_decls(&mut self, top_decls: &[DeclId]) {
        let mut work = Vec::with_capacity(top_decls.len().saturating_mul(2));
        for &id in top_decls.iter().rev() {
            work.push(Work::Decl { id, is_top: true });
        }
        self.drain_work(&mut work);
    }

    fn drain_work(&mut self, work: &mut Vec<Work>) {
        while let Some(item) = work.pop() {
            match item {
                Work::Decl { id, is_top } => self.step_decl(id, is_top, work),
                Work::Stmt(id) => self.step_stmt(id, work),
                Work::Expr(id) => self.step_expr(id, work),
                Work::Type(id) => self.step_type(id, work),
                Work::Pat {
                    id,
                    allow_or_rebind,
                } => self.step_pat(id, allow_or_rebind, work),
                Work::BindPatVar {
                    pat_id,
                    name,
                    span,
                    allow_or_rebind,
                } => self.bind_pat_var(pat_id, name, span, allow_or_rebind),
                Work::BindLocal { target, span } => self.step_bind_local(target, span),
                Work::BindParam(param) => self.step_bind_param(param, work),
                Work::DefineParam { name, span } => self.step_define_param(name, span),
                Work::BindTypeParam(tp) => self.step_bind_type_param(tp),
                Work::ResolveAnnots(decl_id) => self.step_resolve_annots(decl_id, work),
                Work::ResolvePun { name, span } => {
                    let _ = self.resolve_value_ref(name, span);
                }
                Work::PropagateCall { call_id, callee } => {
                    if let Some(res) = self.expr_res.get(callee.0).cloned()
                        && matches!(res, Resolution::Single(_) | Resolution::Overload(_))
                    {
                        let _ = self.expr_res.insert(call_id.0, res);
                    }
                }
                Work::EnterScope { kind, span } => {
                    let _ = self.env.enter_scope(kind, self.unit, span);
                }
                Work::ExitScope => self.env.exit_scope(),
            }
        }
    }

    fn step_decl(&mut self, id: DeclId, is_top: bool, work: &mut Vec<Work>) {
        let Some(decl) = self.arena.decl(id) else {
            return;
        };
        let span = self.arena.decl_span(id).unwrap_or_else(Span::synthetic);
        match decl {
            Decl::Annotated { decl: inner, .. } => {
                self.step_annotated_decl(id, *inner, is_top, work);
            }
            Decl::Function {
                local,
                name,
                params,
                ret_ty,
                body,
                tests,
            } => {
                if !is_top {
                    self.bind_nested_value(*name, DefKind::Func, *local, span, true, id);
                }
                self.schedule_callable(
                    ScopeKind::Function,
                    params,
                    *ret_ty,
                    *body,
                    tests,
                    &[],
                    span,
                    work,
                );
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
                self.step_method_decl(
                    id,
                    *local,
                    *receiver,
                    *name,
                    params,
                    *ret_ty,
                    *body,
                    tests,
                    &[],
                    is_top,
                    span,
                    work,
                );
            }
            Decl::Struct {
                local,
                name,
                type_params,
                fields,
            } => self.step_struct_decl(id, *local, *name, type_params, fields, is_top, span, work),
            Decl::TypeAlias {
                local,
                name,
                type_params,
                ty,
            } => self.step_type_alias_decl(id, *local, *name, type_params, *ty, is_top, span, work),
            Decl::Bind {
                targets, ty, value, ..
            } => push_bind_decl(targets, *ty, *value, is_top, span, work),
            Decl::Push { target, value } => {
                work.push(Work::Expr(*value));
                self.check_push_target_root(&target.path, span);
            }
            Decl::Signature { ty, .. } => work.push(Work::Type(*ty)),
            Decl::UnitAnnot(annot) => push_annot_args(annot, work),
            Decl::Expr(expr) => work.push(Work::Expr(*expr)),
            Decl::Import { .. } | Decl::Error => {}
        }
    }

    fn step_annotated_decl(
        &mut self,
        annot_id: DeclId,
        first_inner: DeclId,
        is_top: bool,
        work: &mut Vec<Work>,
    ) {
        let mut annot_ids = vec![annot_id];
        let mut inner_id = first_inner;
        while let Some(Decl::Annotated { decl, .. }) = self.arena.decl(inner_id) {
            annot_ids.push(inner_id);
            inner_id = *decl;
        }
        let span = self
            .arena
            .decl_span(inner_id)
            .unwrap_or_else(Span::synthetic);
        match self.arena.decl(inner_id) {
            Some(Decl::Function {
                local,
                name,
                params,
                ret_ty,
                body,
                tests,
            }) => {
                if !is_top {
                    self.bind_nested_value(*name, DefKind::Func, *local, span, true, inner_id);
                }
                self.schedule_callable(
                    ScopeKind::Function,
                    params,
                    *ret_ty,
                    *body,
                    tests,
                    &annot_ids,
                    span,
                    work,
                );
            }
            Some(Decl::Method {
                local,
                receiver,
                name,
                params,
                ret_ty,
                body,
                tests,
            }) => {
                self.step_method_decl(
                    inner_id, *local, *receiver, *name, params, *ret_ty, *body, tests, &annot_ids,
                    is_top, span, work,
                );
            }
            _ => {
                for &ad in annot_ids.iter().rev() {
                    work.push(Work::ResolveAnnots(ad));
                }
                work.push(Work::Decl {
                    id: inner_id,
                    is_top,
                });
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "method resolution shares all fields of Decl::Method plus annotation hook"
    )]
    fn step_method_decl(
        &mut self,
        id: DeclId,
        local: bool,
        receiver: SymId,
        name: SymId,
        params: &[Param],
        ret_ty: Option<TypeId>,
        body: ExprId,
        tests: &[TestCase],
        annot_decls: &[DeclId],
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top {
            let kind = DefKind::Method { receiver };
            self.bind_nested_value(name, kind, local, span, true, id);
        }
        if self.env.lookup_type(receiver).is_none() {
            let suggestions =
                self.env
                    .suggest_type_typos(self.interner, receiver, MAX_TYPO_SUGGESTIONS);
            self.errors.push(ResolveError::UnresolvedName {
                name: receiver,
                namespace: Namespace::Type,
                span,
                suggestions,
            });
        }
        self.schedule_callable(
            ScopeKind::Method,
            params,
            ret_ty,
            body,
            tests,
            annot_decls,
            span,
            work,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "struct declaration helper receives extracted fields without re-querying arena"
    )]
    fn step_struct_decl(
        &mut self,
        id: DeclId,
        local: bool,
        name: SymId,
        type_params: &[TypeParamDecl],
        fields: &[StructField],
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top {
            self.bind_nested_type(name, DefKind::Struct, local, span, id);
        }
        work.push(Work::ExitScope);
        for field in fields.iter().rev() {
            match field {
                StructField::Typed { ty, default, .. } => {
                    if let Some(expr) = default {
                        work.push(Work::Expr(*expr));
                    }
                    work.push(Work::Type(*ty));
                }
                StructField::Import {
                    path,
                    args,
                    span: fspan,
                } => {
                    for arg in args.iter().rev() {
                        work.push(Work::Type(arg.ty));
                    }
                    let _ = self.resolve_type_path(path, *fspan);
                }
            }
        }
        for tp in type_params.iter().rev() {
            work.push(Work::BindTypeParam(*tp));
        }
        work.push(Work::EnterScope {
            kind: ScopeKind::Struct,
            span,
        });
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "type-alias helper receives extracted fields without re-querying arena"
    )]
    fn step_type_alias_decl(
        &mut self,
        id: DeclId,
        local: bool,
        name: SymId,
        type_params: &[TypeParamDecl],
        ty: TypeId,
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top {
            self.bind_nested_type(name, DefKind::Type, local, span, id);
        }
        work.push(Work::ExitScope);
        work.push(Work::Type(ty));
        for tp in type_params.iter().rev() {
            work.push(Work::BindTypeParam(*tp));
        }
        work.push(Work::EnterScope {
            kind: ScopeKind::TypeAlias,
            span,
        });
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shared callable worklist scheduler for Function and Method declarations"
    )]
    fn schedule_callable(
        &mut self,
        kind: ScopeKind,
        params: &[Param],
        ret_ty: Option<TypeId>,
        body: ExprId,
        tests: &[TestCase],
        annot_decls: &[DeclId],
        span: Span,
        work: &mut Vec<Work>,
    ) {
        for tc in tests.iter().rev() {
            work.push(Work::Expr(tc.expected));
            work.push(Work::Expr(tc.input));
        }
        work.push(Work::ExitScope);
        work.push(Work::Expr(body));
        for &ad in annot_decls.iter().rev() {
            work.push(Work::ResolveAnnots(ad));
        }
        if let Some(rt) = ret_ty {
            work.push(Work::Type(rt));
        }
        for p in params.iter().rev() {
            work.push(Work::BindParam(*p));
        }
        work.push(Work::EnterScope { kind, span });
    }

    fn bind_nested_value(
        &mut self,
        name: SymId,
        kind: DefKind,
        local: bool,
        span: Span,
        overloadable: bool,
        decl_id: DeclId,
    ) {
        let vis = if local {
            Visibility::Local
        } else {
            Visibility::Public
        };
        match self
            .env
            .define_value(name, kind, vis, span, false, overloadable)
        {
            Ok(def_id) => {
                let _ = self.decl_defs.insert(decl_id.0, def_id);
            }
            Err(err) => self.errors.push(err),
        }
    }

    fn bind_nested_type(
        &mut self,
        name: SymId,
        kind: DefKind,
        local: bool,
        span: Span,
        decl_id: DeclId,
    ) {
        let vis = if local {
            Visibility::Local
        } else {
            Visibility::Public
        };
        match self.env.define_type(name, kind, vis, span, false) {
            Ok(def_id) => {
                let _ = self.decl_defs.insert(decl_id.0, def_id);
            }
            Err(err) => self.errors.push(err),
        }
    }
}

fn push_bind_decl(
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
    is_top: bool,
    span: Span,
    work: &mut Vec<Work>,
) {
    if !is_top {
        for target in targets.iter().rev() {
            work.push(Work::BindLocal {
                target: *target,
                span,
            });
        }
    }
    work.push(Work::Expr(value));
    if let Some(ty_id) = ty {
        work.push(Work::Type(ty_id));
    }
}
