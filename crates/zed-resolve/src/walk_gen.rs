//! Iterative resolver scheduling helpers for generation `loop`, `for`,
//! `initial`, and `IndexedDef` AST nodes (`design/03-04 §4.1–§4.4`).

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, BoundaryItem, Decl, DeclId, DisplayExpr, ElseArm, Expr, ExprId, ForGen, IndexKey,
    InitTarget, MatchArm, Param, Stmt, StmtId, TypeId, primed_base_name,
};

use crate::model::{DefId, DefKind, ScopeKind, Visibility};
use crate::walk::{WalkCtx, Work};

pub(crate) fn push_for(
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    span: Span,
    work: &mut Vec<Work>,
) {
    work.push(Work::ExitScope);
    work.push(Work::Expr(body));
    if let Some(g) = guard {
        work.push(Work::Expr(g));
    }
    for clause in gens.iter().rev() {
        for b in clause.binders.iter().rev() {
            work.push(Work::BindLocal {
                target: *b,
                span: clause.span,
                must_read: false,
            });
        }
        work.push(Work::Expr(clause.iter));
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::ForLoop,
        span,
    });
}

impl WalkCtx<'_> {
    /// Returns `true` when the innermost callable-bounded lexical scope chain
    /// contains an active `ForLoop` (`loop` or `for`) scope.
    pub(crate) fn in_for_or_loop_scope(&self) -> bool {
        let mut cur = Some(self.env.current_scope());
        while let Some(sid) = cur {
            let Some(scope) = self.env.scopes.get(sid) else {
                break;
            };
            match scope.kind {
                ScopeKind::ForLoop => return true,
                ScopeKind::Function
                | ScopeKind::Method
                | ScopeKind::Lambda
                | ScopeKind::Unit
                | ScopeKind::Prelude => return false,
                ScopeKind::Block
                | ScopeKind::MatchArm
                | ScopeKind::Struct
                | ScopeKind::TypeAlias => {
                    cur = scope.parent;
                }
            }
        }
        false
    }

    /// Schedules a `Stmt::Bind` or non-top `Decl::Bind`, pre-binding a single
    /// loop name (`walk = loop t { ... }`) with active-body self-read tracking
    /// and exempting non-`local` primed updates (`p'`) inside an enclosing loop.
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards local/must_read/span/worklist context from Stmt::Bind and Decl::Bind"
    )]
    pub(crate) fn push_scoped_bind(
        &mut self,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        default_must_read: bool,
        meta: Option<&zed_syntax::DotBindMeta>,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        let dot_assign = self.is_dot_assign();
        if let [BindTarget::Name(loop_sym)] = targets
            && matches!(self.arena.expr(value), Some(Expr::Loop { .. }))
        {
            let exposed = dot_assign && meta.is_some_and(|m| m.target_exposed(0));
            let is_primed = primed_base_name(self.interner, *loop_sym).is_some();
            let must_read = if dot_assign {
                !exposed && !is_primed
            } else {
                default_must_read && (local || !is_primed)
            };
            if let Some(def_id) = self.define_loop_self_local(*loop_sym, span, must_read) {
                work.push(Work::LeaveDeclBody(def_id));
                work.push(Work::Expr(value));
                work.push(Work::EnterDeclBody(def_id));
                if let Some(ty_id) = ty {
                    work.push(Work::Type(ty_id));
                }
                return;
            }
        }

        let mut in_loop: Option<bool> = None;
        for (idx, target) in targets.iter().enumerate().rev() {
            let exposed = dot_assign && meta.is_some_and(|m| m.target_exposed(idx));
            let is_primed_update = (dot_assign || !local)
                && matches!(
                    target,
                    BindTarget::Name(sym) if primed_base_name(self.interner, *sym).is_some()
                )
                && *in_loop.get_or_insert_with(|| self.in_for_or_loop_scope());
            let must_read = if dot_assign {
                !exposed && !is_primed_update
            } else {
                default_must_read && !is_primed_update
            };
            work.push(Work::BindLocal {
                target: *target,
                span,
                must_read,
            });
        }
        work.push(Work::Expr(value));
        if let Some(ty_id) = ty {
            work.push(Work::Type(ty_id));
        }
    }

    fn define_loop_self_local(&mut self, sym: SymId, span: Span, must_read: bool) -> Option<DefId> {
        match self
            .env
            .define_value(sym, DefKind::Local, Visibility::Local, span, false, false)
        {
            Ok(def_id) => {
                if must_read {
                    self.record_must_read(def_id, sym);
                }
                Some(def_id)
            }
            Err(err) => {
                self.errors.push(err);
                None
            }
        }
    }

    /// Resolves an `Expr::Loop`, marking top-level non-`local` bindings
    /// (primed updates and exported step-locals) `must_read: false` while
    /// keeping `local` bindings and nested-block temporaries `must_read: true`.
    pub(crate) fn step_loop_expr(
        &mut self,
        step_var: Option<SymId>,
        body: ExprId,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        let Some(Expr::Block { stmts, tail }) = self.arena.expr(body) else {
            work.push(Work::ExitScope);
            work.push(Work::Expr(body));
            if let Some(t) = step_var {
                work.push(Work::BindLocal {
                    target: BindTarget::Name(t),
                    span,
                    must_read: false,
                });
            }
            work.push(Work::EnterScope {
                kind: ScopeKind::ForLoop,
                span,
            });
            return;
        };

        let stmts_vec: Vec<StmtId> = stmts.clone();
        let tail_opt = *tail;
        let body_span = self.arena.expr_span(body).unwrap_or(span);
        self.enter_tracked_scope(ScopeKind::ForLoop, span);
        if let Some(t) = step_var {
            self.step_bind_local(BindTarget::Name(t), span, false);
        }
        self.prebind_loop_block_fns(&stmts_vec, body_span);
        let first_keyed = self.collect_first_keyed_loop_inits(&stmts_vec);

        work.push(Work::ExitScope);
        if let Some(t_expr) = tail_opt {
            work.push(Work::Expr(t_expr));
        }
        for &sid in stmts_vec.iter().rev() {
            self.push_loop_top_stmt(sid, &first_keyed, work);
        }
    }

    fn collect_first_keyed_loop_inits(&self, stmts: &[StmtId]) -> zed_hash::FastHashSet<StmtId> {
        let mut unkeyed = zed_hash::FastHashSet::default();
        for &sid in stmts {
            if let Some(Stmt::Initial { target, .. }) = self.arena.stmt(sid) {
                match target {
                    InitTarget::Typed { name, .. } => {
                        unkeyed.insert(*name);
                    }
                    InitTarget::Names(ns) => unkeyed.extend(ns.iter().copied()),
                    _ => {}
                }
            }
        }
        let mut seen = zed_hash::FastHashSet::default();
        let mut out = zed_hash::FastHashSet::default();
        for &sid in stmts {
            if let Some(Stmt::Initial { target, .. }) = self.arena.stmt(sid) {
                let sym = match target {
                    InitTarget::FrameBoundary { field, .. } => Some(*field),
                    InitTarget::Indexed { name, .. } => Some(*name),
                    _ => None,
                };
                if let Some(s) = sym
                    && !unkeyed.contains(&s)
                    && seen.insert(s)
                {
                    out.insert(sid);
                }
            }
        }
        out
    }

    fn prebind_loop_block_fns(&mut self, stmts: &[StmtId], fallback_span: Span) {
        for &stmt_id in stmts {
            let Some(Stmt::Decl(raw_decl)) = self.arena.stmt(stmt_id) else {
                continue;
            };
            let mut decl_id: DeclId = *raw_decl;
            while let Some(Decl::Annotated { decl, .. }) = self.arena.decl(decl_id) {
                decl_id = *decl;
            }
            if let Some(Decl::Function { local, name, .. }) = self.arena.decl(decl_id) {
                let dspan = self.arena.decl_span(decl_id).unwrap_or(fallback_span);
                let _ = self.bind_nested_value(*name, DefKind::Func, *local, dspan, true, decl_id);
            }
        }
    }

    fn push_loop_top_stmt(
        &mut self,
        sid: StmtId,
        first_keyed: &zed_hash::FastHashSet<StmtId>,
        work: &mut Vec<Work>,
    ) {
        let Some(stmt) = self.arena.stmt(sid) else {
            return;
        };
        let span = self.arena.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind {
                local,
                targets,
                ty,
                value,
            } => {
                let local_flag = *local;
                let targets_vec = targets.clone();
                let ty_opt = *ty;
                let val_expr = *value;
                let meta = self.arena.stmt_dot_meta(sid);
                self.push_scoped_bind(
                    local_flag,
                    &targets_vec,
                    ty_opt,
                    val_expr,
                    local_flag,
                    meta,
                    span,
                    work,
                );
            }
            Stmt::Decl(did) => {
                if !self.is_dot_assign()
                    && let Some(Decl::Bind {
                        local: false,
                        targets,
                        ty,
                        value,
                    }) = self.arena.decl(*did)
                {
                    let dspan = self.arena.decl_span(*did).unwrap_or(span);
                    let targets_vec = targets.clone();
                    let ty_opt = *ty;
                    let val_expr = *value;
                    self.push_scoped_bind(
                        false,
                        &targets_vec,
                        ty_opt,
                        val_expr,
                        false,
                        None,
                        dspan,
                        work,
                    );
                } else {
                    work.push(Work::Stmt(sid));
                }
            }
            Stmt::Initial { target, value, .. } if first_keyed.contains(&sid) => {
                let sym = match target {
                    InitTarget::FrameBoundary { field, .. } => Some(*field),
                    InitTarget::Indexed { name, .. } => Some(*name),
                    _ => None,
                };
                if let Some(s) = sym {
                    work.push(Work::BindLocal {
                        target: BindTarget::Name(s),
                        span,
                        must_read: false,
                    });
                }
                push_initial(target, *value, span, work);
            }
            _ => work.push(Work::Stmt(sid)),
        }
    }
}

pub(crate) fn push_initial(target: &InitTarget, value: ExprId, span: Span, work: &mut Vec<Work>) {
    match target {
        InitTarget::Typed { name, ty } => {
            work.push(Work::BindLocal {
                target: BindTarget::Name(*name),
                span,
                must_read: false,
            });
            work.push(Work::Expr(value));
            work.push(Work::Type(*ty));
        }
        InitTarget::Names(names) => {
            for &name in names.iter().rev() {
                work.push(Work::BindLocal {
                    target: BindTarget::Name(name),
                    span,
                    must_read: false,
                });
            }
            work.push(Work::Expr(value));
        }
        InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
            push_scoped_index_body(keys, value, span, work);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "indexed-def scheduler forwards AST fields plus top-level/must-read flags"
)]
pub(crate) fn push_indexed_def(
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    is_top: bool,
    must_read: bool,
    span: Span,
    work: &mut Vec<Work>,
) {
    for b in boundaries.iter().rev() {
        push_scoped_index_body(&b.keys, b.value, b.span, work);
    }
    push_scoped_index_body(keys, value, span, work);
    if !is_top {
        work.push(Work::BindLocal {
            target: BindTarget::Name(name),
            span,
            must_read,
        });
    }
}

fn push_scoped_index_body(keys: &[IndexKey], value: ExprId, span: Span, work: &mut Vec<Work>) {
    work.push(Work::ExitScope);
    work.push(Work::Expr(value));
    for key in keys.iter().rev() {
        match *key {
            IndexKey::Bound {
                name,
                iter,
                span: kspan,
            } => {
                work.push(Work::BindLocal {
                    target: BindTarget::Name(name),
                    span: kspan,
                    must_read: false,
                });
                work.push(Work::Expr(iter));
            }
            IndexKey::Expr { expr, .. } => work.push(Work::Expr(expr)),
        }
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::Block,
        span,
    });
}

pub(crate) fn push_display_expr(display: &DisplayExpr, work: &mut Vec<Work>) {
    match display {
        DisplayExpr::Empty => {}
        DisplayExpr::Set(items) => {
            for &item in items.iter().rev() {
                work.push(Work::Expr(item));
            }
        }
        DisplayExpr::Map(entries) => {
            for &(k, v) in entries.iter().rev() {
                work.push(Work::Expr(v));
                work.push(Work::Expr(k));
            }
        }
    }
}

impl WalkCtx<'_> {
    pub(crate) fn push_lambda_with_pats(
        &self,
        expr_id: ExprId,
        params: &[Param],
        body: ExprId,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        work.push(Work::ExitScope);
        work.push(Work::Expr(body));
        for (idx, p) in params.iter().enumerate().rev() {
            let pidx = u32::try_from(idx).unwrap_or(u32::MAX);
            if let Some(pat_id) = self.arena.expr_param_pat(expr_id, pidx) {
                work.push(Work::Pat {
                    id: pat_id,
                    allow_or_rebind: false,
                });
                if let Some(ty) = p.ty {
                    work.push(Work::Type(ty));
                }
            } else {
                work.push(Work::BindParam(*p));
            }
        }
        work.push(Work::EnterScope {
            kind: ScopeKind::Lambda,
            span,
        });
    }
}

pub(crate) fn push_else(expr: ExprId, arms: &[ElseArm], work: &mut Vec<Work>) {
    for arm in arms.iter().rev() {
        work.push(Work::ExitScope);
        work.push(Work::Expr(arm.body));
        if let Some(pat) = arm.pat {
            work.push(Work::Pat {
                id: pat,
                allow_or_rebind: false,
            });
        }
        work.push(Work::EnterScope {
            kind: ScopeKind::MatchArm,
            span: arm.span,
        });
    }
    work.push(Work::Expr(expr));
}

pub(crate) fn push_match(scrutinee: ExprId, arms: &[MatchArm], work: &mut Vec<Work>) {
    for arm in arms.iter().rev() {
        work.push(Work::ExitScope);
        work.push(Work::Expr(arm.body));
        if let Some(guard) = arm.guard {
            work.push(Work::Expr(guard));
        }
        work.push(Work::Pat {
            id: arm.pat,
            allow_or_rebind: false,
        });
        work.push(Work::EnterScope {
            kind: ScopeKind::MatchArm,
            span: arm.span,
        });
    }
    work.push(Work::Expr(scrutinee));
}
