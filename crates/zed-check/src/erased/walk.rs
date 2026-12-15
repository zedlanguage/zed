//! Strictly iterative `O(V + E)` explicit-stack worklist driver, lexically
//! scoped variable/erased/callable-origin tracking, and helper resolution
//! routines for `@erased`.

#![forbid(unsafe_code)]

mod arguments;
mod block_origin;
pub(super) mod call_purity;
pub(super) mod origin;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BoundaryItem, DeclId, ExprId, IndexKey, PatId, PushTarget, StmtId, TypeId,
};

use crate::struct_import::ScopedStructMap;

pub(super) use super::arrow::{resolve_fn_type_aliases, type_contains_arrow};
pub(super) use super::index::ErasedIndex;
use super::model::{ErasedRefusal, SpecContext};
pub(super) use super::recv::{
    RecvKind, infer_receiver_kind, infer_receiver_struct, resolve_index_kinds, step_pat,
};
pub(super) use super::recv_block::audit_struct_defaults;
use super::struct_coerce::{
    CapturedBinding, check_struct_to_record_coercion, snapshot_struct_captures,
};
use super::type_scope::ScopedTypeAliasMap;
use super::walk_step::{step_expr, step_nested_decl, step_stmt};

pub(super) use self::call_purity::{
    body_spec_context, check_empty_struct_default, check_impure_name_use, push_annot_tasks,
    push_expr_with_target, push_scoped_params, step_bind_targets, step_call, step_method_call,
    step_record_fields,
};
pub(super) use self::origin::{
    CallableOrigin, expr_callable_origin, nested_decl_origin, param_origin,
};
pub(super) use arguments::push_call_arg;

/// Mutable state threaded through the explicit-stack AST walk.
pub(super) struct WalkState<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) index: &'a ErasedIndex,
    pub(super) struct_scope: ScopedStructMap<'a>,
    pub(super) type_scope: ScopedTypeAliasMap<'a>,
    pub(super) var_structs: FastHashMap<SymId, Option<RecvKind>>,
    pub(super) scope_undo: Vec<(SymId, Option<Option<RecvKind>>)>,
    pub(super) scope_marks: Vec<usize>,
    pub(super) local_erased_items: FastHashSet<SymId>,
    pub(super) erased_undo: Vec<(SymId, bool)>,
    pub(super) erased_marks: Vec<usize>,
    pub(super) local_origins: FastHashMap<SymId, CallableOrigin>,
    pub(super) origin_undo: Vec<(SymId, Option<CallableOrigin>)>,
    pub(super) origin_marks: Vec<usize>,
    pub(super) local_fn_decls: FastHashMap<SymId, Option<DeclId>>,
    pub(super) fn_decl_undo: Vec<(SymId, Option<Option<DeclId>>)>,
    pub(super) fn_decl_marks: Vec<usize>,
    pub(super) struct_default_origins: FastHashMap<(DeclId, SymId), CallableOrigin>,
    pub(super) struct_default_captures: FastHashMap<(DeclId, SymId), Vec<CapturedBinding>>,
    pub(super) origin_epoch: u64,
    pub(super) origin_cache: FastHashMap<ExprId, (u64, CallableOrigin)>,
    pub(super) ret_origin_cache: FastHashMap<ExprId, (u64, CallableOrigin)>,
    pub(super) fn_ctx: SpecContext,
    pub(super) fn_ret_struct: Option<DeclId>,
    pub(super) fn_ret_ty: Option<TypeId>,
    pub(super) this_struct: Option<DeclId>,
    pub(super) spec_reads_verified: usize,
    pub(super) refusals: &'a mut Vec<ErasedRefusal>,
}

impl<'a> WalkState<'a> {
    pub(super) fn new(
        ast: &'a AstArena,
        interner: &'a Interner,
        index: &'a ErasedIndex,
        spec_reads_verified: usize,
        refusals: &'a mut Vec<ErasedRefusal>,
    ) -> Self {
        Self {
            ast,
            interner,
            index,
            struct_scope: ScopedStructMap::from_top(&index.top_structs),
            type_scope: ScopedTypeAliasMap::from_top(&index.top_type_targets),
            var_structs: FastHashMap::default(),
            scope_undo: Vec::new(),
            scope_marks: Vec::new(),
            local_erased_items: FastHashSet::default(),
            erased_undo: Vec::new(),
            erased_marks: Vec::new(),
            local_origins: FastHashMap::default(),
            origin_undo: Vec::new(),
            origin_marks: Vec::new(),
            local_fn_decls: FastHashMap::default(),
            fn_decl_undo: Vec::new(),
            fn_decl_marks: Vec::new(),
            struct_default_origins: FastHashMap::default(),
            struct_default_captures: FastHashMap::default(),
            origin_epoch: 0,
            origin_cache: FastHashMap::default(),
            ret_origin_cache: FastHashMap::default(),
            fn_ctx: SpecContext::Runtime,
            fn_ret_struct: None,
            fn_ret_ty: None,
            this_struct: None,
            spec_reads_verified,
            refusals,
        }
    }

    pub(super) fn bind_local(
        &mut self,
        sym: SymId,
        struct_ty: Option<RecvKind>,
        is_erased: bool,
        origin: CallableOrigin,
    ) {
        self.bind_local_inner(sym, struct_ty, is_erased, origin, None);
    }

    pub(super) fn bind_local_fn(
        &mut self,
        sym: SymId,
        decl_id: DeclId,
        is_erased: bool,
        origin: CallableOrigin,
    ) {
        self.bind_local_inner(sym, None, is_erased, origin, Some(decl_id));
    }

    fn bind_local_inner(
        &mut self,
        sym: SymId,
        struct_ty: Option<RecvKind>,
        is_erased: bool,
        origin: CallableOrigin,
        fn_decl: Option<DeclId>,
    ) {
        let prev_struct = self.var_structs.insert(sym, struct_ty);
        self.scope_undo.push((sym, prev_struct));

        let prev_erased = self.local_erased_items.contains(&sym);
        if is_erased {
            self.local_erased_items.insert(sym);
        } else {
            self.local_erased_items.remove(&sym);
        }
        self.erased_undo.push((sym, prev_erased));

        let prev_origin = self.local_origins.insert(sym, origin);
        self.origin_undo.push((sym, prev_origin));

        let prev_fn = self.local_fn_decls.insert(sym, fn_decl);
        self.fn_decl_undo.push((sym, prev_fn));
        self.origin_epoch = self.origin_epoch.wrapping_add(1);
    }

    pub(super) fn bind_struct(&mut self, sym: SymId, decl_id: DeclId) {
        self.struct_scope.bind(sym, decl_id);
        self.type_scope.bind_struct(sym, decl_id);
        if let Some(prev) = self.var_structs.remove(&sym) {
            self.scope_undo.push((sym, Some(prev)));
        }
        let prev_fn = self.local_fn_decls.insert(sym, None);
        self.fn_decl_undo.push((sym, prev_fn));
        self.origin_epoch = self.origin_epoch.wrapping_add(1);
    }

    pub(super) fn bind_type_alias(&mut self, sym: SymId, decl_id: DeclId) {
        self.type_scope.bind_alias(sym, decl_id);
        self.origin_epoch = self.origin_epoch.wrapping_add(1);
    }

    pub(super) fn snapshot_struct_captures(&mut self, struct_decl: DeclId) {
        snapshot_struct_captures(self, struct_decl);
    }

    pub(super) fn resolve_callee_fn_decl(&self, sym: SymId) -> Option<(DeclId, bool)> {
        if let Some(&local_slot) = self.local_fn_decls.get(&sym) {
            return local_slot.map(|d| (d, true));
        }
        self.index
            .top_fn_decls
            .get(&sym)
            .copied()
            .flatten()
            .map(|d| (d, false))
    }

    pub(super) fn enter_scope(&mut self) {
        self.scope_marks.push(self.scope_undo.len());
        self.erased_marks.push(self.erased_undo.len());
        self.origin_marks.push(self.origin_undo.len());
        self.fn_decl_marks.push(self.fn_decl_undo.len());
        self.struct_scope.push_scope();
        self.type_scope.push_scope();
    }

    pub(super) fn pop_scope(&mut self) {
        let mut changed = self.struct_scope.pop_scope() | self.type_scope.pop_scope();
        restore_opt_map(
            &mut self.var_structs,
            &mut self.scope_undo,
            &mut self.scope_marks,
        );
        if let Some(mark) = self.erased_marks.pop() {
            while self.erased_undo.len() > mark {
                if let Some((sym, prev)) = self.erased_undo.pop() {
                    if prev {
                        self.local_erased_items.insert(sym);
                    } else {
                        self.local_erased_items.remove(&sym);
                    }
                }
            }
        }
        if restore_opt_map(
            &mut self.local_origins,
            &mut self.origin_undo,
            &mut self.origin_marks,
        ) {
            changed = true;
        }
        restore_opt_map(
            &mut self.local_fn_decls,
            &mut self.fn_decl_undo,
            &mut self.fn_decl_marks,
        );
        if changed {
            self.origin_epoch = self.origin_epoch.wrapping_add(1);
        }
    }

    pub(super) fn callable_origin_of_name(&self, sym: SymId) -> CallableOrigin {
        if let Some(&origin) = self.local_origins.get(&sym) {
            return origin;
        }
        if self.index.is_top_impure_sym(self.interner, sym) {
            CallableOrigin::Impure
        } else {
            CallableOrigin::KnownPure
        }
    }

    pub(super) fn is_impure_method_call(&self, method: SymId) -> bool {
        if let Some(&origin) = self.local_origins.get(&method)
            && matches!(origin, CallableOrigin::Impure | CallableOrigin::UnknownFn)
        {
            return true;
        }
        self.index.is_top_impure_sym(self.interner, method)
    }
}

fn restore_opt_map<V>(
    map: &mut FastHashMap<SymId, V>,
    undo: &mut Vec<(SymId, Option<V>)>,
    marks: &mut Vec<usize>,
) -> bool {
    let Some(mark) = marks.pop() else {
        return false;
    };
    let changed = undo.len() > mark;
    while undo.len() > mark {
        if let Some((sym, prev)) = undo.pop() {
            match prev {
                Some(v) => {
                    map.insert(sym, v);
                }
                None => {
                    map.remove(&sym);
                }
            }
        }
    }
    changed
}

pub(super) enum WalkTask {
    Expr(ExprId, SpecContext),
    TargetExpr(ExprId, SpecContext, DeclId),
    Stmt(StmtId, SpecContext),
    Pat(PatId, SpecContext, Option<RecvKind>, CallableOrigin),
    Decl(DeclId, SpecContext),
    BindLocal(SymId, Option<RecvKind>, bool, CallableOrigin),
    BindLocalFn(SymId, DeclId, bool, CallableOrigin),
    BindLocalFromExpr(SymId, Option<RecvKind>, bool, ExprId),
    BindForElem(SymId, ExprId),
    CheckCoercion(ExprId, TypeId, SpecContext),
    EnterScope,
    PopScope,
    SetFnCtx(SpecContext, Option<DeclId>, Option<TypeId>),
}

pub(super) fn walk_expr(state: &mut WalkState<'_>, root: ExprId, ctx: SpecContext) {
    walk_expr_with_target(state, root, ctx, None);
}

pub(super) fn walk_expr_with_target(
    state: &mut WalkState<'_>,
    root: ExprId,
    ctx: SpecContext,
    target_struct: Option<DeclId>,
) {
    let mut stack = Vec::new();
    push_expr_with_target(&mut stack, root, ctx, target_struct);
    run_worklist(state, &mut stack);
}

pub(super) fn walk_annots(state: &mut WalkState<'_>, annots: &[Annot], fallback: SpecContext) {
    let mut stack = Vec::new();
    push_annot_tasks(&mut stack, annots, state.interner, fallback);
    run_worklist(state, &mut stack);
}

pub(super) fn walk_tasks(state: &mut WalkState<'_>, mut stack: Vec<WalkTask>) {
    run_worklist(state, &mut stack);
}

pub(super) fn walk_top_push(
    state: &mut WalkState<'_>,
    target: &PushTarget,
    value: ExprId,
    span: Span,
    ctx: SpecContext,
) {
    let mut stack = Vec::new();
    push_push_stmt_tasks(state, &mut stack, target, value, span, ctx);
    walk_tasks(state, stack);
}

pub(super) fn walk_top_indexed_def(
    state: &mut WalkState<'_>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    ctx: SpecContext,
) {
    let mut stack = Vec::new();
    push_indexed_def_tasks(&mut stack, keys, value, boundaries, ctx);
    walk_tasks(state, stack);
}

pub(super) fn push_index_keys(stack: &mut Vec<WalkTask>, keys: &[IndexKey], ctx: SpecContext) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => stack.push(WalkTask::Expr(iter, ctx)),
            IndexKey::Expr { expr, .. } => stack.push(WalkTask::Expr(expr, ctx)),
        }
    }
}

pub(super) fn push_indexed_def_tasks(
    stack: &mut Vec<WalkTask>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    ctx: SpecContext,
) {
    for b in boundaries {
        push_index_keys(stack, &b.keys, ctx);
        stack.push(WalkTask::Expr(b.value, ctx));
    }
    push_index_keys(stack, keys, ctx);
    stack.push(WalkTask::Expr(value, ctx));
}

pub(super) fn push_push_stmt_tasks(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    target: &PushTarget,
    value: ExprId,
    span: Span,
    ctx: SpecContext,
) {
    if ctx.requires_pure_expr() {
        state.refusals.push(ErasedRefusal::ImpureExpr {
            span,
            construct: "port push `<-`".to_owned(),
        });
    }
    for &k in &target.keys {
        stack.push(WalkTask::Expr(k, ctx));
    }
    stack.push(WalkTask::Expr(value, ctx));
}

fn run_worklist(state: &mut WalkState<'_>, stack: &mut Vec<WalkTask>) {
    while let Some(task) = stack.pop() {
        match task {
            WalkTask::Expr(id, ctx) => step_expr(state, stack, id, ctx, None),
            WalkTask::TargetExpr(id, ctx, target) => {
                step_expr(state, stack, id, ctx, Some(target));
            }
            WalkTask::Stmt(id, ctx) => step_stmt(state, stack, id, ctx),
            WalkTask::Pat(id, ctx, recv_kind, origin) => {
                step_pat(state, stack, id, ctx, recv_kind, origin);
            }
            WalkTask::Decl(id, ctx) => step_nested_decl(state, stack, id, ctx),
            WalkTask::BindLocal(sym, struct_ty, is_erased, origin) => {
                state.bind_local(sym, struct_ty, is_erased, origin);
            }
            WalkTask::BindLocalFn(sym, decl_id, is_erased, origin) => {
                state.bind_local_fn(sym, decl_id, is_erased, origin);
            }
            WalkTask::BindLocalFromExpr(sym, struct_ty, erased, expr_id) => {
                let origin = expr_callable_origin(state, expr_id);
                state.bind_local(sym, struct_ty, erased, origin);
            }
            WalkTask::BindForElem(sym, iter_expr) => {
                let elem_kind = match infer_receiver_kind(state, iter_expr) {
                    Some(RecvKind::ArrayOf(s)) => Some(RecvKind::Struct(s)),
                    _ => None,
                };
                let elem_origin = expr_callable_origin(state, iter_expr);
                state.bind_local(sym, elem_kind, false, elem_origin);
            }
            WalkTask::CheckCoercion(expr_id, target_ty, ctx) => {
                let span = state.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
                let kind = infer_receiver_kind(state, expr_id);
                check_struct_to_record_coercion(state, target_ty, true, None, kind, span, ctx);
            }
            WalkTask::EnterScope => state.enter_scope(),
            WalkTask::PopScope => state.pop_scope(),
            WalkTask::SetFnCtx(fc, ret_s, ret_ty) => {
                state.fn_ctx = fc;
                state.fn_ret_struct = ret_s;
                state.fn_ret_ty = ret_ty;
            }
        }
    }
}

pub(super) fn check_field_read(
    state: &mut WalkState<'_>,
    receiver_kind: Option<RecvKind>,
    field: SymId,
    span: Span,
    ctx: SpecContext,
) {
    let Some(owner) = state.index.owner_for_erased_field(receiver_kind, field) else {
        return;
    };
    if ctx.allows_erased_read() {
        state.spec_reads_verified += 1;
        return;
    }
    state.refusals.push(ErasedRefusal::RuntimeRead {
        span,
        owner: sym_str(state.interner, owner).to_owned(),
        field: sym_str(state.interner, field).to_owned(),
        is_field: true,
    });
}

pub(super) fn step_remap_expr(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    r: &zed_syntax::ast::RemapClause,
    ctx: SpecContext,
) {
    if ctx.requires_pure_expr()
        && let Some(red) = r.reducer
        && expr_callable_origin(state, red) != CallableOrigin::KnownPure
    {
        let span = state.ast.expr_span(red).unwrap_or_else(Span::synthetic);
        let construct = "remap reducer with non-pure or unknown effect".to_owned();
        state
            .refusals
            .push(ErasedRefusal::ImpureExpr { span, construct });
    }
    stack.push(WalkTask::PopScope);
    if let Some(red) = r.reducer {
        stack.push(WalkTask::Expr(red, ctx));
    }
    stack.push(WalkTask::Expr(r.out_val, ctx));
    for k in r.out_keys.iter().rev() {
        stack.push(WalkTask::Expr(k.expr, ctx));
    }
    if let Some(sym) = r.val_binder.name {
        stack.push(WalkTask::BindForElem(sym, r.source));
    }
    for sym in r.key_binders.iter().rev().filter_map(|kb| kb.name) {
        stack.push(WalkTask::BindLocal(
            sym,
            None,
            false,
            CallableOrigin::KnownPure,
        ));
    }
    stack.push(WalkTask::Expr(r.source, ctx));
    stack.push(WalkTask::EnterScope);
}

pub(super) use super::walk_step::{check_item_read, sym_str};
