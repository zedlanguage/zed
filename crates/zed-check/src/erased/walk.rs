//! Strictly iterative `O(V + E)` explicit-stack worklist driver, lexically
//! scoped variable/erased/callable-origin tracking, and helper resolution
//! routines for `@erased`.

#![forbid(unsafe_code)]

mod block_origin;
pub(super) mod call_purity;
pub(super) mod origin;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BoundaryItem, CallArg, DeclId, ExprId, IndexKey, Param, PatId, PushTarget,
    RecordField, StmtId,
};

use super::model::{ErasedRefusal, SpecContext};
pub(super) use super::recv::{
    RecvKind, infer_receiver_kind, infer_receiver_struct, resolve_index_kinds, resolve_type_kind,
    step_pat,
};
use super::walk_step::{step_expr, step_nested_decl, step_stmt};
use super::{is_builtin_impure_name, supplied_struct_fields};

pub(super) use self::call_purity::{
    audit_struct_defaults, body_spec_context, check_empty_struct_default, check_impure_name_use,
    push_annot_tasks, push_call_arg, push_expr_with_target, push_scoped_params, step_bind_targets,
    step_call, step_method_call, step_record_fields,
};
pub(super) use self::origin::{
    CallableOrigin, expr_callable_origin, nested_decl_origin, param_origin,
    resolve_fn_type_aliases, type_contains_arrow,
};

/// Read-only index of `@erased` declarations, struct fields, return shapes,
/// function type aliases, and transitively impure callables.
#[derive(Default)]
pub(super) struct ErasedIndex {
    pub(super) erased_fields: FastHashSet<(SymId, SymId)>,
    pub(super) erased_field_any_owner: FastHashMap<SymId, SymId>,
    pub(super) erased_items: FastHashSet<SymId>,
    pub(super) struct_names: FastHashSet<SymId>,
    pub(super) field_kinds: FastHashMap<(SymId, SymId), RecvKind>,
    pub(super) fn_return_kinds: FastHashMap<SymId, Option<RecvKind>>,
    pub(super) method_return_kinds: FastHashMap<(SymId, SymId), Option<RecvKind>>,
    pub(super) fn_type_aliases: FastHashSet<SymId>,
    pub(super) user_top_free_names: FastHashSet<SymId>,
    pub(super) impure_callables: FastHashSet<SymId>,
    pub(super) impure_exprs: FastHashSet<ExprId>,
    pub(super) impure_nested_decls: FastHashSet<DeclId>,
    pub(super) expr_captured_vars: FastHashMap<ExprId, Vec<SymId>>,
    pub(super) decl_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_field_order: FastHashMap<SymId, Vec<SymId>>,
    pub(super) impure_struct_defaults: FastHashMap<SymId, FastHashSet<SymId>>,
    pub(super) struct_declared_fields: FastHashSet<(SymId, SymId)>,
    pub(super) arrow_fields: FastHashSet<(SymId, SymId)>,
}

impl ErasedIndex {
    pub(super) fn owner_for_erased_field(
        &self,
        receiver_kind: Option<RecvKind>,
        field: SymId,
    ) -> Option<SymId> {
        match receiver_kind {
            Some(RecvKind::Struct(struct_sym)) => self
                .erased_fields
                .contains(&(struct_sym, field))
                .then_some(struct_sym),
            Some(RecvKind::AnonRecord) => None,
            Some(RecvKind::ArrayOf(_)) | None => self.erased_field_any_owner.get(&field).copied(),
        }
    }

    /// Returns `true` iff `target_struct` is known and explicitly marks `field`
    /// as `@erased`. Anonymous/untyped records NEVER receive `@erased` privilege.
    pub(super) fn is_erased_record_field(
        &self,
        target_struct: Option<SymId>,
        field: SymId,
    ) -> bool {
        target_struct.is_some_and(|s| self.erased_fields.contains(&(s, field)))
    }

    /// Returns `true` iff unshadowed top-level / built-in symbol `sym` directly
    /// or transitively performs an external effect (`readsExternal || writesExternal`).
    pub(super) fn is_top_impure_sym(&self, interner: &Interner, sym: SymId) -> bool {
        if self.impure_callables.contains(&sym) {
            return true;
        }
        !self.user_top_free_names.contains(&sym) && is_builtin_impure_name(interner, sym)
    }

    /// Returns the first field name on `struct_sym` whose default expression is
    /// impure and is NOT explicitly supplied by `args` (canonical named-before-positional).
    pub(super) fn first_unsupplied_impure_default(
        &self,
        struct_sym: SymId,
        args: &[CallArg],
    ) -> Option<SymId> {
        let impure = self.impure_struct_defaults.get(&struct_sym)?;
        let order = self
            .struct_field_order
            .get(&struct_sym)
            .map_or(&[][..], Vec::as_slice);
        let supplied = supplied_struct_fields(order, args);
        order
            .iter()
            .copied()
            .find(|f| impure.contains(f) && !supplied.contains(f))
    }

    /// Returns the first field name on `struct_sym` whose default expression is
    /// impure and is omitted from record literal `fields`.
    pub(super) fn first_omitted_record_impure_default(
        &self,
        struct_sym: SymId,
        fields: &[RecordField],
    ) -> Option<SymId> {
        let impure = self.impure_struct_defaults.get(&struct_sym)?;
        let order = self
            .struct_field_order
            .get(&struct_sym)
            .map_or(&[][..], Vec::as_slice);
        order
            .iter()
            .copied()
            .find(|f| impure.contains(f) && !fields.iter().any(|rf| rf.name == *f))
    }
}

/// Mutable state threaded through the explicit-stack AST walk.
pub(super) struct WalkState<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) index: &'a ErasedIndex,
    pub(super) var_structs: FastHashMap<SymId, Option<RecvKind>>,
    pub(super) scope_undo: Vec<(SymId, Option<Option<RecvKind>>)>,
    pub(super) scope_marks: Vec<usize>,
    pub(super) local_erased_items: FastHashSet<SymId>,
    pub(super) erased_undo: Vec<(SymId, bool)>,
    pub(super) erased_marks: Vec<usize>,
    pub(super) local_origins: FastHashMap<SymId, CallableOrigin>,
    pub(super) origin_undo: Vec<(SymId, Option<CallableOrigin>)>,
    pub(super) origin_marks: Vec<usize>,
    pub(super) origin_epoch: u64,
    pub(super) origin_cache: FastHashMap<ExprId, (u64, CallableOrigin)>,
    pub(super) ret_origin_cache: FastHashMap<ExprId, (u64, CallableOrigin)>,
    pub(super) fn_ctx: SpecContext,
    pub(super) fn_ret_struct: Option<SymId>,
    pub(super) this_struct: Option<SymId>,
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
            var_structs: FastHashMap::default(),
            scope_undo: Vec::new(),
            scope_marks: Vec::new(),
            local_erased_items: FastHashSet::default(),
            erased_undo: Vec::new(),
            erased_marks: Vec::new(),
            local_origins: FastHashMap::default(),
            origin_undo: Vec::new(),
            origin_marks: Vec::new(),
            origin_epoch: 0,
            origin_cache: FastHashMap::default(),
            ret_origin_cache: FastHashMap::default(),
            fn_ctx: SpecContext::Runtime,
            fn_ret_struct: None,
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
        self.origin_epoch = self.origin_epoch.wrapping_add(1);
    }

    pub(super) fn enter_scope(&mut self) {
        self.scope_marks.push(self.scope_undo.len());
        self.erased_marks.push(self.erased_undo.len());
        self.origin_marks.push(self.origin_undo.len());
    }

    pub(super) fn pop_scope(&mut self) {
        if let Some(mark) = self.scope_marks.pop() {
            while self.scope_undo.len() > mark {
                if let Some((sym, prev)) = self.scope_undo.pop() {
                    match prev {
                        Some(s) => {
                            self.var_structs.insert(sym, s);
                        }
                        None => {
                            self.var_structs.remove(&sym);
                        }
                    }
                }
            }
        }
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
        if let Some(mark) = self.origin_marks.pop() {
            let mut changed = false;
            while self.origin_undo.len() > mark {
                if let Some((sym, prev)) = self.origin_undo.pop() {
                    changed = true;
                    match prev {
                        Some(o) => {
                            self.local_origins.insert(sym, o);
                        }
                        None => {
                            self.local_origins.remove(&sym);
                        }
                    }
                }
            }
            if changed {
                self.origin_epoch = self.origin_epoch.wrapping_add(1);
            }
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

pub(super) enum WalkTask {
    Expr(ExprId, SpecContext),
    TargetExpr(ExprId, SpecContext, SymId),
    Stmt(StmtId, SpecContext),
    Pat(PatId, SpecContext, Option<RecvKind>, CallableOrigin),
    Decl(DeclId, SpecContext),
    BindLocal(SymId, Option<RecvKind>, bool, CallableOrigin),
    BindForElem(SymId, ExprId),
    EnterScope,
    PopScope,
    SetFnCtx(SpecContext, Option<SymId>),
}

pub(super) fn walk_expr(state: &mut WalkState<'_>, root: ExprId, ctx: SpecContext) {
    walk_expr_with_target(state, root, ctx, None);
}

pub(super) fn walk_expr_with_target(
    state: &mut WalkState<'_>,
    root: ExprId,
    ctx: SpecContext,
    target_struct: Option<SymId>,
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

pub(super) fn walk_param_defaults(state: &mut WalkState<'_>, params: &[Param], ctx: SpecContext) {
    for p in params {
        if let Some(def) = p.default {
            let tgt = match p
                .ty
                .and_then(|t| resolve_type_kind(state.ast, state.index, t))
            {
                Some(RecvKind::Struct(s)) => Some(s),
                _ => None,
            };
            walk_expr_with_target(state, def, ctx, tgt);
        }
    }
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
            WalkTask::BindForElem(sym, iter_expr) => {
                let elem_kind = match infer_receiver_kind(state, iter_expr) {
                    Some(RecvKind::ArrayOf(s)) => Some(RecvKind::Struct(s)),
                    _ => None,
                };
                let elem_origin = expr_callable_origin(state, iter_expr);
                state.bind_local(sym, elem_kind, false, elem_origin);
            }
            WalkTask::EnterScope => state.enter_scope(),
            WalkTask::PopScope => state.pop_scope(),
            WalkTask::SetFnCtx(fc, ret_s) => {
                state.fn_ctx = fc;
                state.fn_ret_struct = ret_s;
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

pub(super) fn check_item_read(state: &mut WalkState<'_>, sym: SymId, span: Span, ctx: SpecContext) {
    let (is_erased, owner) = if state.local_erased_items.contains(&sym) {
        (true, "local")
    } else if state.var_structs.contains_key(&sym) {
        (false, "")
    } else if state.index.erased_items.contains(&sym) {
        (true, "unit")
    } else {
        (false, "")
    };
    if !is_erased {
        return;
    }
    if ctx.allows_erased_read() {
        state.spec_reads_verified += 1;
        return;
    }
    state.refusals.push(ErasedRefusal::RuntimeRead {
        span,
        owner: owner.to_owned(),
        field: sym_str(state.interner, sym).to_owned(),
        is_field: false,
    });
}

pub(super) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}
