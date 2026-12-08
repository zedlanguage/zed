//! Default-local / dot-exposed block binding helpers (`R9-04`) for [`WalkCtx`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, BoundaryItem, BracketRefineItem, DeclId, ExprId, IndexKey, InitTarget,
    MeasureConstraint, StmtId, TypeId, TypeParamDecl,
};
use zed_syntax::{DotBindMeta, SyntaxMode};

use crate::model::{DefKind, ScopeKind};
use crate::walk::{WalkCtx, Work};
use crate::walk_expr::push_bind_decl;
use crate::walk_gen::{push_indexed_def, push_initial};

impl WalkCtx<'_> {
    /// Returns `true` when this unit was parsed in default-local / dot-exposed mode.
    #[must_use]
    pub(crate) fn is_dot_assign(&self) -> bool {
        self.arena.syntax_mode() == SyntaxMode::DotAssign
    }

    /// Binds an acknowledged port-push target (`[.]ack = port <- v;`) in `DotAssign` mode.
    pub(crate) fn push_ack_binding(
        &self,
        ack: Option<(SymId, bool)>,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if self.is_dot_assign()
            && let Some((sym, exposed)) = ack
        {
            work.push(Work::BindLocal {
                target: BindTarget::Name(sym),
                span,
                must_read: !exposed,
            });
        }
    }

    /// Schedules a `Stmt::Initial`, enforcing `must_read` on bare (non-exposed)
    /// `Typed`/`Names` loop-state variables in `DotAssign` mode.
    pub(crate) fn push_stmt_initial(
        &self,
        id: StmtId,
        target: &InitTarget,
        value: ExprId,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !self.is_dot_assign() {
            push_initial(target, value, span, work);
            return;
        }
        let meta = self.arena.stmt_dot_meta(id);
        match target {
            InitTarget::Typed { name, ty } => {
                let exposed = meta.is_some_and(|m| m.target_exposed(0));
                work.push(Work::BindLocal {
                    target: BindTarget::Name(*name),
                    span,
                    must_read: !exposed,
                });
                work.push(Work::Expr(value));
                work.push(Work::Type(*ty));
            }
            InitTarget::Names(names) => {
                for (idx, &name) in names.iter().enumerate().rev() {
                    let exposed = meta.is_some_and(|m| m.target_exposed(idx));
                    work.push(Work::BindLocal {
                        target: BindTarget::Name(name),
                        span,
                        must_read: !exposed,
                    });
                }
                work.push(Work::Expr(value));
            }
            _ => push_initial(target, value, span, work),
        }
    }

    /// Schedules a `Decl::Bind`, preserving top-level behavior while applying
    /// per-target dot-exposure and primed-update rules to non-top bindings.
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards Decl::Bind fields with DeclId metadata lookup"
    )]
    pub(crate) fn step_decl_bind(
        &mut self,
        id: DeclId,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top && self.is_dot_assign() {
            let meta = self.arena.decl_dot_meta(id);
            self.push_scoped_bind(local, targets, ty, value, true, meta, span, work);
        } else {
            push_bind_decl(targets, ty, value, is_top, span, work);
        }
    }

    /// Schedules a `Stmt::IndexedDef` or `Decl::IndexedDef` with `DotAssign` exposure rules.
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards IndexedDef AST fields and optional DotBindMeta"
    )]
    pub(crate) fn step_indexed_def_with_meta(
        &self,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        is_top: bool,
        meta: Option<&DotBindMeta>,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        let exposed = meta.is_some_and(|m| m.target_exposed(0));
        let must_read = !is_top && self.is_dot_assign() && !exposed;
        push_indexed_def(name, keys, value, boundaries, is_top, must_read, span, work);
    }

    /// Schedules a `Decl::Push`, binding any non-top `DotAssign` ack target.
    pub(crate) fn step_decl_push(
        &mut self,
        id: DeclId,
        target: &zed_syntax::ast::PushTarget,
        value: ExprId,
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top {
            self.push_ack_binding(self.arena.decl_ack_target(id), span, work);
        }
        work.push(Work::Expr(value));
        for &k in target.keys.iter().rev() {
            work.push(Work::Expr(k));
        }
        self.check_push_target_root(&target.path, span);
    }

    /// Schedules a `Decl::TypeAlias` declaration.
    #[expect(
        clippy::too_many_arguments,
        reason = "type-alias helper receives extracted fields without re-querying arena"
    )]
    pub(crate) fn step_type_alias_decl(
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
            local.then(|| self.decl_defs.get(id.0).copied()).flatten()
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

    /// Schedules resolution of an arrow parameter type, binding `pname` when
    /// an unnamed `TypeWhere` (`where pred`) clause references it.
    pub(crate) fn push_arrow_param_type(
        &self,
        pname: Option<SymId>,
        ty: TypeId,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if let Some(name) = pname
            && self
                .arena
                .type_where_refines(ty)
                .is_some_and(|ws| ws.iter().any(|w| w.binder.is_none()))
        {
            work.push(Work::ExitScope);
            work.push(Work::Type(ty));
            work.push(Work::BindLocal {
                target: BindTarget::Name(name),
                span,
                must_read: false,
            });
            work.push(Work::EnterScope {
                kind: ScopeKind::Block,
                span,
            });
        } else {
            work.push(Work::Type(ty));
        }
    }

    /// Schedules resolution of bracket refinement bound expressions and `where`
    /// predicate scopes attached to type node `id`.
    pub(crate) fn push_type_refine_work(&mut self, id: TypeId, work: &mut Vec<Work>) {
        let arena = self.arena;
        if let Some(wrs) = arena.type_where_refines(id) {
            for wr in wrs.iter().rev() {
                if let Some(binder) = wr.binder {
                    work.push(Work::ExitScope);
                    work.push(Work::Expr(wr.pred));
                    work.push(Work::BindLocal {
                        target: BindTarget::Name(binder),
                        span: wr.span,
                        must_read: false,
                    });
                    work.push(Work::EnterScope {
                        kind: ScopeKind::Block,
                        span: wr.span,
                    });
                } else {
                    work.push(Work::Expr(wr.pred));
                }
            }
        }
        if let Some(groups) = arena.type_bracket_refines(id) {
            for group in groups.iter().rev() {
                for item in group.iter().rev() {
                    match *item {
                        BracketRefineItem::Cmp { rhs, .. } => work.push(Work::Expr(rhs)),
                        BracketRefineItem::Measure {
                            constraint: MeasureConstraint::Cmp { rhs, .. },
                            ..
                        } => work.push(Work::Expr(rhs)),
                        BracketRefineItem::Measure {
                            constraint: MeasureConstraint::Range { low, high, .. },
                            ..
                        }
                        | BracketRefineItem::Range { low, high, .. } => {
                            if let Some(h) = high {
                                work.push(Work::Expr(h));
                            }
                            if let Some(l) = low {
                                work.push(Work::Expr(l));
                            }
                        }
                        BracketRefineItem::FloatClass { .. } => {}
                        BracketRefineItem::UnknownWord { name, .. } => {
                            if let Ok(Some(res)) = self.env.lookup_value_checked(name) {
                                self.mark_resolution_read(res);
                            }
                        }
                    }
                }
            }
        }
    }
}
