//! Explicit iterative worklist resolver for declarations and statements.

use std::collections::BTreeMap;

use zed_ds::DenseMap;
use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, ExprId, Param, PatId, StmtId, StructField, TestCase,
    TypeId, TypeParamDecl,
};

use crate::imports::{bind_single_import, import_decl_to_spec};
use crate::model::{DefId, DefKind, Namespace, Resolution, ResolveError, ScopeKind, UnitId};
use crate::scopes::LexicalEnv;
use crate::units::UnitGraph;
use crate::walk_expr::{push_annot_args, push_bind_decl};
use crate::walk_gen::push_indexed_def;

pub(crate) const MAX_TYPO_SUGGESTIONS: usize = 3;

#[derive(Clone, Copy, Debug)]
pub(crate) enum PunSite {
    CallArg { expr: ExprId, idx: u32 },
    RecordField { expr: ExprId, idx: u32 },
    Annot,
}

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
    pub(crate) decl_all_defs: DenseMap<u32, Vec<DefId>>,
    pub(crate) recorded_decl_defs: Vec<Option<DeclId>>,
    pub(crate) call_arg_pun_res: BTreeMap<(u32, u32), Resolution>,
    pub(crate) record_field_pun_res: BTreeMap<(u32, u32), Resolution>,
    pub(crate) struct_import_res: BTreeMap<(u32, u32), Resolution>,
    pub(crate) prelude_struct_defs: zed_hash::FastHashSet<DefId>,
    pub(crate) base_def_idx: usize,
    pub(crate) read_defs: Vec<bool>,
    pub(crate) marked_prefix: zed_hash::FastHashMap<u32, u32>,
    pub(crate) pending_active: zed_hash::FastHashMap<u32, Vec<(u32, DefId)>>,
    pub(crate) must_read_defs: Vec<DefId>,
    pub(crate) scope_must_read_marks: Vec<usize>,
    pub(crate) active_decl_counts: Vec<u32>,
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
        must_read: bool,
    },
    BindParam(Param),
    DefineParam {
        name: SymId,
        span: Span,
    },
    BindTypeParam(TypeParamDecl),
    ResolveAnnots(DeclId),
    ResolvePun {
        site: PunSite,
        name: SymId,
        span: Span,
    },
    PropagateCall {
        call_id: ExprId,
        callee: ExprId,
    },
    EnterDeclBody(DefId),
    LeaveDeclBody(DefId),
    EnterScope {
        kind: ScopeKind,
        span: Span,
    },
    ExitScope,
}

impl WalkCtx<'_> {
    pub(crate) fn record_decl_def(&mut self, decl_id: DeclId, def_id: DefId) {
        let _ = self.decl_defs.insert(decl_id.0, def_id);
        let list = self.decl_all_defs.get_or_insert_with(decl_id.0, Vec::new);
        if let Some(rel) = def_id.index().checked_sub(self.base_def_idx) {
            if rel >= self.recorded_decl_defs.len() {
                self.recorded_decl_defs.resize(rel + 1, None);
            }
            if self.recorded_decl_defs[rel] == Some(decl_id) {
                return;
            }
            self.recorded_decl_defs[rel] = Some(decl_id);
        }
        list.push(def_id);
    }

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
                Work::BindLocal {
                    target,
                    span,
                    must_read,
                } => self.step_bind_local(target, span, must_read),
                Work::BindParam(param) => self.step_bind_param(param, work),
                Work::DefineParam { name, span } => self.step_define_param(name, span),
                Work::BindTypeParam(tp) => self.step_bind_type_param(tp),
                Work::ResolveAnnots(decl_id) => self.step_resolve_annots(decl_id, work),
                Work::ResolvePun { site, name, span } => {
                    let res = self.resolve_value_ref(name, span);
                    match site {
                        PunSite::CallArg { expr, idx } => {
                            let _ = self.call_arg_pun_res.insert((expr.0, idx), res);
                        }
                        PunSite::RecordField { expr, idx } => {
                            let _ = self.record_field_pun_res.insert((expr.0, idx), res);
                        }
                        PunSite::Annot => {}
                    }
                }
                Work::PropagateCall { call_id, callee } => {
                    if let Some(&res) = self.expr_res.get(callee.0)
                        && matches!(res, Resolution::Single(_) | Resolution::Overload(_))
                    {
                        let _ = self.expr_res.insert(call_id.0, res);
                    }
                }
                Work::EnterDeclBody(def_id) => self.enter_active_decl(def_id),
                Work::LeaveDeclBody(def_id) => self.leave_active_decl(def_id),
                Work::EnterScope { kind, span } => self.enter_tracked_scope(kind, span),
                Work::ExitScope => self.exit_tracked_scope(),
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
            } => self.step_fn_decl(
                id, *local, *name, params, *ret_ty, *body, tests, is_top, span, work,
            ),
            Decl::Method {
                local,
                receiver,
                name,
                params,
                ret_ty,
                body,
                tests,
            } => self.step_method_decl(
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
            ),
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
            Decl::IndexedDef {
                name,
                keys,
                value,
                boundaries,
                ..
            } => push_indexed_def(*name, keys, *value, boundaries, is_top, span, work),
            Decl::Push { target, value } => {
                work.push(Work::Expr(*value));
                for &k in target.keys.iter().rev() {
                    work.push(Work::Expr(k));
                }
                self.check_push_target_root(&target.path, span);
            }
            Decl::Signature { ty, .. } => work.push(Work::Type(*ty)),
            Decl::UnitAnnot(annot) => push_annot_args(annot, work),
            Decl::Expr(expr) => work.push(Work::Expr(*expr)),
            Decl::Import { path, kind, pin } if !is_top => {
                let spec = import_decl_to_spec(path, kind, *pin, span);
                bind_single_import(self, &spec);
            }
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
                let owner = if is_top {
                    None
                } else {
                    self.bind_nested_value(*name, DefKind::Func, *local, span, true, inner_id)
                };
                self.schedule_callable(
                    ScopeKind::Function,
                    params,
                    *ret_ty,
                    *body,
                    tests,
                    &annot_ids,
                    owner,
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
        let owner = if is_top {
            None
        } else {
            let kind = DefKind::Method { receiver };
            self.bind_nested_value(name, kind, local, span, true, id)
        };
        match self.env.lookup_type_checked(receiver) {
            Ok(Some(def_id)) => self.mark_def_read(def_id),
            Err(candidates) => self.errors.push(ResolveError::AmbiguousName {
                name: receiver,
                span,
                candidates,
            }),
            Ok(None) => {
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
        }
        self.schedule_callable(
            ScopeKind::Method,
            params,
            ret_ty,
            body,
            tests,
            annot_decls,
            owner,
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
        let owner_def = if is_top {
            None
        } else {
            self.bind_nested_type(name, DefKind::Struct, local, span, id)
        };
        if let Some(def_id) = owner_def {
            work.push(Work::LeaveDeclBody(def_id));
            self.enter_active_decl(def_id);
        }
        work.push(Work::ExitScope);
        for (f_idx, field) in fields.iter().enumerate().rev() {
            match field {
                StructField::Typed {
                    name: fname,
                    ty,
                    default,
                    span: fspan,
                    ..
                } => {
                    work.push(Work::BindLocal {
                        target: BindTarget::Name(*fname),
                        span: *fspan,
                        must_read: false,
                    });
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
                    let res = self.resolve_type_path(path, *fspan);
                    let idx = u32::try_from(f_idx).unwrap_or(u32::MAX);
                    let _ = self.struct_import_res.insert((id.0, idx), res);
                }
            }
        }
        if let Some(def_id) = owner_def {
            self.leave_active_decl(def_id);
        }
        for tp in type_params.iter().rev() {
            work.push(Work::BindTypeParam(*tp));
        }
        work.push(Work::EnterScope {
            kind: ScopeKind::Struct,
            span,
        });
        if let Some(def_id) = owner_def {
            work.push(Work::EnterDeclBody(def_id));
        }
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
        let owner_def = if is_top {
            None
        } else {
            self.bind_nested_type(name, DefKind::Type, local, span, id)
        };
        if let Some(def_id) = owner_def {
            work.push(Work::LeaveDeclBody(def_id));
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
        if let Some(def_id) = owner_def {
            work.push(Work::EnterDeclBody(def_id));
        }
    }
}
