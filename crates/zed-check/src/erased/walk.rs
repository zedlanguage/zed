//! Strictly iterative `O(V + E)` explicit-stack worklist driver, lexically
//! scoped variable-struct tracking, and helper resolution routines for `@erased`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, BoundaryItem, DeclId, Expr, ExprId, IndexKey, Param, PatId,
    PushTarget, RecordField, StmtId, TypeId,
};

use super::model::{ErasedRefusal, SpecContext};
use super::purity::is_builtin_impure_name;
pub(super) use super::recv::{
    RecvKind, infer_receiver_kind, infer_receiver_struct, resolve_index_kinds, resolve_type_kind,
};
use super::walk_step::{step_expr, step_nested_decl, step_pat, step_stmt};

/// Read-only index of `@erased` declarations, struct fields, return shapes, and
/// transitively impure callables.
#[derive(Default)]
pub(super) struct ErasedIndex {
    pub(super) erased_fields: FastHashSet<(SymId, SymId)>,
    pub(super) erased_field_any_owner: FastHashMap<SymId, SymId>,
    pub(super) erased_items: FastHashSet<SymId>,
    pub(super) struct_names: FastHashSet<SymId>,
    pub(super) field_kinds: FastHashMap<(SymId, SymId), RecvKind>,
    pub(super) fn_return_kinds: FastHashMap<SymId, Option<RecvKind>>,
    pub(super) method_return_kinds: FastHashMap<(SymId, SymId), Option<RecvKind>>,
    pub(super) impure_callables: FastHashSet<SymId>,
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

    /// Returns `true` iff calling `sym` directly or transitively performs an
    /// external effect (`readsExternal || writesExternal`).
    pub(super) fn is_impure_call(&self, interner: &Interner, sym: SymId) -> bool {
        is_builtin_impure_name(interner, sym) || self.impure_callables.contains(&sym)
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
    pub(super) this_struct: Option<SymId>,
    pub(super) spec_reads_verified: usize,
    pub(super) refusals: &'a mut Vec<ErasedRefusal>,
}

impl WalkState<'_> {
    pub(super) fn bind_var_struct(&mut self, sym: SymId, struct_ty: Option<RecvKind>) {
        let prev = self.var_structs.insert(sym, struct_ty);
        self.scope_undo.push((sym, prev));
    }

    pub(super) fn enter_scope(&mut self) {
        self.scope_marks.push(self.scope_undo.len());
    }

    pub(super) fn pop_scope(&mut self) {
        let Some(mark) = self.scope_marks.pop() else {
            return;
        };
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
}

pub(super) enum WalkTask {
    Expr(ExprId, SpecContext),
    Record(ExprId, SpecContext, Option<SymId>),
    Stmt(StmtId, SpecContext),
    Pat(PatId, SpecContext, Option<RecvKind>),
    Decl(DeclId, SpecContext),
    BindVar(SymId, Option<RecvKind>),
    BindForElem(SymId, ExprId),
    EnterScope,
    PopScope,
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
    let task = if matches!(state.ast.expr(root), Some(Expr::Record(_))) {
        WalkTask::Record(root, ctx, target_struct)
    } else {
        WalkTask::Expr(root, ctx)
    };
    let mut stack = vec![task];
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
            walk_expr(state, def, ctx);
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
            WalkTask::Expr(id, ctx) => step_expr(state, stack, id, ctx),
            WalkTask::Record(id, ctx, target) => {
                if let Some(Expr::Record(fields)) = state.ast.expr(id) {
                    step_record_fields(state, stack, fields, ctx, target);
                }
            }
            WalkTask::Stmt(id, ctx) => step_stmt(state, stack, id, ctx),
            WalkTask::Pat(id, ctx, recv_kind) => step_pat(state, stack, id, ctx, recv_kind),
            WalkTask::Decl(id, ctx) => step_nested_decl(state, stack, id, ctx),
            WalkTask::BindVar(sym, struct_ty) => state.bind_var_struct(sym, struct_ty),
            WalkTask::BindForElem(sym, iter_expr) => {
                let elem_kind = match infer_receiver_kind(state, iter_expr) {
                    Some(RecvKind::ArrayOf(s)) => Some(RecvKind::Struct(s)),
                    _ => None,
                };
                state.bind_var_struct(sym, elem_kind);
            }
            WalkTask::EnterScope => state.enter_scope(),
            WalkTask::PopScope => state.pop_scope(),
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
    if state.var_structs.contains_key(&sym) || !state.index.erased_items.contains(&sym) {
        return;
    }
    if ctx.allows_erased_read() {
        state.spec_reads_verified += 1;
        return;
    }
    state.refusals.push(ErasedRefusal::RuntimeRead {
        span,
        owner: "unit".to_owned(),
        field: sym_str(state.interner, sym).to_owned(),
        is_field: false,
    });
}

/// Returns a specification context ONLY for annotations whose annotated body
/// itself is specification-only (`@erased`, `@law`, `@proof`).
///
/// `@ensure` and `@invariant` validate their own arguments in specification
/// context via [`push_annot_tasks`] while keeping the annotated runtime body in
/// its enclosing context (`design/04-06 §5`).
pub(super) fn body_spec_context(annots: &[Annot], interner: &Interner) -> Option<SpecContext> {
    for a in annots {
        match interner.resolve(a.name).unwrap_or("") {
            "erased" => return Some(SpecContext::ErasedExpr),
            "law" => return Some(SpecContext::Law),
            "proof" => return Some(SpecContext::Proof),
            _ => {}
        }
    }
    None
}

fn single_annot_arg_context(a: &Annot, interner: &Interner) -> Option<SpecContext> {
    match interner.resolve(a.name).unwrap_or("") {
        "ensure" => Some(SpecContext::Ensure),
        "invariant" => Some(SpecContext::Invariant),
        "law" => Some(SpecContext::Law),
        "proof" => Some(SpecContext::Proof),
        "erased" => Some(SpecContext::ErasedExpr),
        _ => None,
    }
}

pub(super) fn push_annot_tasks(
    stack: &mut Vec<WalkTask>,
    annots: &[Annot],
    interner: &Interner,
    fallback: SpecContext,
) {
    for a in annots {
        let name = interner.resolve(a.name).unwrap_or("");
        if name == "erased" {
            continue;
        }
        let ctx = single_annot_arg_context(a, interner).unwrap_or(fallback);
        for arg in &a.args {
            if let Some(v) = arg.value {
                stack.push(WalkTask::Expr(v, ctx));
            }
        }
    }
}

pub(super) fn step_record_fields(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    fields: &[RecordField],
    ctx: SpecContext,
    target_struct: Option<SymId>,
) {
    for f in fields {
        let fctx = if state.index.is_erased_record_field(target_struct, f.name) {
            SpecContext::ErasedExpr
        } else {
            ctx
        };
        if let Some(v) = f.value {
            stack.push(WalkTask::Expr(v, fctx));
        } else {
            check_item_read(state, f.name, f.span, fctx);
        }
    }
}

pub(super) fn step_bind_targets(
    state: &WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
    ctx: SpecContext,
) {
    let explicit_kind = ty.and_then(|t| resolve_type_kind(state.ast, state.index, t));
    let explicit_struct = match explicit_kind {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    };
    let single_kind = explicit_kind.or_else(|| infer_receiver_kind(state, value));
    let is_single = targets.len() == 1;
    for target in targets {
        if let BindTarget::Name(sym) = target {
            let bound = if is_single { single_kind } else { None };
            stack.push(WalkTask::BindVar(*sym, bound));
        }
    }
    if matches!(state.ast.expr(value), Some(Expr::Record(_))) {
        stack.push(WalkTask::Record(value, ctx, explicit_struct));
    } else {
        stack.push(WalkTask::Expr(value, ctx));
    }
}

pub(super) fn push_scoped_params(
    state: &WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    params: &[Param],
    body: ExprId,
    ctx: SpecContext,
) {
    stack.push(WalkTask::PopScope);
    stack.push(WalkTask::Expr(body, ctx));
    for p in params {
        let p_kind =
            p.ty.and_then(|t| resolve_type_kind(state.ast, state.index, t));
        stack.push(WalkTask::BindVar(p.name, p_kind));
    }
    stack.push(WalkTask::EnterScope);
    for p in params {
        if let Some(def) = p.default {
            stack.push(WalkTask::Expr(def, ctx));
        }
    }
}

pub(super) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}
