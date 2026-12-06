//! Strictly iterative `O(V + E)` explicit-stack worklist driver, lexically
//! scoped variable-struct tracking, and helper resolution routines for `@erased`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, DeclId, Expr, ExprId, Param, PatId, RecordField, StmtId, Type,
    TypeId,
};

use super::model::{ErasedRefusal, SpecContext};
use super::walk_step::{step_expr, step_nested_decl, step_pat, step_stmt};

/// Read-only index of `@erased` declarations, struct fields, and return types.
#[derive(Default)]
pub(super) struct ErasedIndex {
    pub(super) erased_fields: FastHashSet<(SymId, SymId)>,
    pub(super) erased_field_any_owner: FastHashMap<SymId, SymId>,
    pub(super) non_erased_fields: FastHashSet<SymId>,
    pub(super) erased_items: FastHashSet<SymId>,
    pub(super) struct_names: FastHashSet<SymId>,
    pub(super) fn_return_structs: FastHashMap<SymId, SymId>,
    pub(super) method_return_structs: FastHashMap<(SymId, SymId), SymId>,
}

impl ErasedIndex {
    pub(super) fn owner_for_erased_field(
        &self,
        receiver_struct: Option<SymId>,
        field: SymId,
    ) -> Option<SymId> {
        if let Some(struct_sym) = receiver_struct {
            return self
                .erased_fields
                .contains(&(struct_sym, field))
                .then_some(struct_sym);
        }
        if !self.non_erased_fields.contains(&field) {
            return self.erased_field_any_owner.get(&field).copied();
        }
        None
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
}

/// Mutable state threaded through the explicit-stack AST walk.
pub(super) struct WalkState<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) index: &'a ErasedIndex,
    pub(super) var_structs: FastHashMap<SymId, SymId>,
    pub(super) scope_undo: Vec<(SymId, Option<SymId>)>,
    pub(super) this_struct: Option<SymId>,
    pub(super) spec_reads_verified: usize,
    pub(super) refusals: &'a mut Vec<ErasedRefusal>,
}

impl WalkState<'_> {
    pub(super) fn bind_var_struct(&mut self, sym: SymId, struct_ty: Option<SymId>) {
        let prev = match struct_ty {
            Some(s) => self.var_structs.insert(sym, s),
            None => self.var_structs.remove(&sym),
        };
        self.scope_undo.push((sym, prev));
    }

    pub(super) fn pop_scope(&mut self, mark: usize) {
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
    Pat(PatId, SpecContext, Option<SymId>),
    Decl(DeclId, SpecContext),
    BindVar(SymId, Option<SymId>),
    PopScope(usize),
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
            WalkTask::Pat(id, ctx, struct_ty) => step_pat(state, stack, id, ctx, struct_ty),
            WalkTask::Decl(id, ctx) => step_nested_decl(state, stack, id, ctx),
            WalkTask::BindVar(sym, struct_ty) => state.bind_var_struct(sym, struct_ty),
            WalkTask::PopScope(mark) => state.pop_scope(mark),
        }
    }
}

pub(super) fn check_field_read(
    state: &mut WalkState<'_>,
    receiver_struct: Option<SymId>,
    field: SymId,
    span: Span,
    ctx: SpecContext,
) {
    let Some(owner) = state.index.owner_for_erased_field(receiver_struct, field) else {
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
    if !state.index.erased_items.contains(&sym) {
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

pub(super) fn infer_receiver_struct(state: &WalkState<'_>, root: ExprId) -> Option<SymId> {
    let mut pending: Vec<(ExprId, Vec<SymId>)> = vec![(root, Vec::new())];
    let mut resolved: Option<SymId> = None;
    while let Some((expr_id, mut methods)) = pending.pop() {
        let leaf = match state.ast.expr(expr_id)? {
            Expr::This => state.this_struct,
            Expr::Name(sym) => state.var_structs.get(sym).copied(),
            Expr::Call { callee, .. } => match state.ast.expr(*callee) {
                Some(Expr::Name(sym)) if state.index.struct_names.contains(sym) => Some(*sym),
                Some(Expr::Name(sym)) => state.index.fn_return_structs.get(sym).copied(),
                _ => None,
            },
            Expr::MethodCall {
                receiver, method, ..
            } => {
                methods.push(*method);
                pending.push((*receiver, methods));
                continue;
            }
            Expr::Block { tail: Some(t), .. }
            | Expr::With { base: t, .. }
            | Expr::WithFacet { base: t, .. }
            | Expr::Annotated { expr: t, .. } => {
                pending.push((*t, methods));
                continue;
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(el) = else_branch {
                    pending.push((*el, methods.clone()));
                }
                pending.push((*then_branch, methods));
                continue;
            }
            _ => None,
        };
        let mut sym = leaf?;
        while let Some(method) = methods.pop() {
            sym = *state.index.method_return_structs.get(&(sym, method))?;
        }
        match resolved {
            None => resolved = Some(sym),
            Some(prev) if prev != sym => return None,
            Some(_) => {}
        }
    }
    resolved
}

pub(super) fn named_type_sym(ast: &AstArena, ty_id: TypeId) -> Option<SymId> {
    match ast.ty(ty_id)? {
        Type::Name(path) | Type::Apply { path, .. } => path.last().copied(),
        _ => None,
    }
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
    let explicit_struct = ty
        .and_then(|t| named_type_sym(state.ast, t))
        .filter(|s| state.index.struct_names.contains(s));
    let single_struct = explicit_struct.or_else(|| infer_receiver_struct(state, value));
    let is_single = targets.len() == 1;
    for target in targets {
        if let BindTarget::Name(sym) = target {
            let bound = if is_single { single_struct } else { None };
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
    stack.push(WalkTask::PopScope(state.scope_undo.len()));
    stack.push(WalkTask::Expr(body, ctx));
    for p in params {
        let p_struct =
            p.ty.and_then(|t| named_type_sym(state.ast, t))
                .filter(|s| state.index.struct_names.contains(s));
        stack.push(WalkTask::BindVar(p.name, p_struct));
    }
    for p in params {
        if let Some(def) = p.default {
            stack.push(WalkTask::Expr(def, ctx));
        }
    }
}

pub(super) fn is_impure_io_name(interner: &Interner, sym: SymId) -> bool {
    matches!(
        interner.resolve(sym).unwrap_or(""),
        "print" | "println" | "readPort" | "writePort" | "send" | "recv"
    )
}

pub(super) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}
