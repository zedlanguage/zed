//! Static callable-effect origins, arrow-type detection, and epoch-memoized
//! `O(V + E)` expression origin classification for [`super::WalkState`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, CallArg, DeclId, DisplayExpr, Expr, ExprId, Param, Type, TypeArg, TypeId,
};

use crate::struct_import::ScopedStructMap;

pub(in super::super) use super::super::nested_decls::resolve_fn_type_aliases;
use super::block_origin::{
    has_omitted_record_impure_arrow_default, has_unsupplied_impure_arrow_default,
    push_origin_children, step_block_origin, step_branch_origin, step_loop_origin, step_ret_origin,
};
use super::{ErasedIndex, RecvKind, WalkState};

/// Static effect origin tracked per local binding and expression inside `@erased`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in super::super) enum CallableOrigin {
    /// Known pure data value or statically known pure callable.
    KnownPure,
    /// Non-function-typed parameter or opaque data result: safe as data,
    /// refused if invoked directly as a callee inside a pure specification.
    UnknownParam,
    /// Function-typed parameter or unknown-effect callable value: refused if
    /// invoked directly OR passed to a higher-order function in a pure context.
    UnknownFn,
    /// Known impure callable (user impure helper, impure builtin, or impure closure).
    Impure,
}

impl CallableOrigin {
    pub(in super::super) const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Impure, _) | (_, Self::Impure) => Self::Impure,
            (Self::UnknownFn, _) | (_, Self::UnknownFn) => Self::UnknownFn,
            (Self::UnknownParam, _) | (_, Self::UnknownParam) => Self::UnknownParam,
            (Self::KnownPure, Self::KnownPure) => Self::KnownPure,
        }
    }
}

/// Returns `true` iff `root` is or contains a function arrow type (`Type::Arrow`)
/// or inferred placeholder (`Type::Infer`), resolving unit/scoped struct types
/// and type aliases iteratively.
pub(in super::super) fn type_contains_arrow(
    ast: &AstArena,
    index: &ErasedIndex,
    struct_scope: Option<&ScopedStructMap>,
    root: TypeId,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Arrow { .. } | Type::Infer => return true,
            Type::Name(path) => {
                if name_has_arrow(index, struct_scope, path.last().copied()) {
                    return true;
                }
            }
            Type::Apply { path, args } => {
                if name_has_arrow(index, struct_scope, path.last().copied()) {
                    return true;
                }
                push_type_args(args, &mut stack);
            }
            Type::AtomApply { args, .. } => push_type_args(args, &mut stack),
            Type::Array(inner) | Type::Not(inner) | Type::Range { base: inner, .. } => {
                stack.push(*inner);
            }
            Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
                stack.extend(items.iter().copied());
            }
            Type::Record(fields) => {
                for f in fields {
                    stack.push(f.ty);
                }
            }
            Type::Diff { base, without } => {
                stack.push(*base);
                stack.push(*without);
            }
            _ => {}
        }
    }
    false
}

fn name_has_arrow(
    index: &ErasedIndex,
    struct_scope: Option<&ScopedStructMap>,
    sym: Option<SymId>,
) -> bool {
    let Some(s) = sym else {
        return false;
    };
    if let Some(scope) = struct_scope
        && let Some(did) = scope.get(s)
    {
        return index.arrow_struct_decls.contains(&did);
    }
    index.fn_type_aliases.contains(&s)
}

pub(in super::super) fn push_type_args(args: &[TypeArg], stack: &mut Vec<TypeId>) {
    for a in args {
        stack.push(a.ty);
    }
}

/// Determines the default [`CallableOrigin`] of a parameter declaration.
/// Untyped lambda parameters (`param.ty.is_none()`) fail closed as [`CallableOrigin::UnknownFn`]
/// (`R6-R7-U3`).
pub(in super::super) fn param_origin(
    ast: &AstArena,
    index: &ErasedIndex,
    struct_scope: &ScopedStructMap,
    param: &Param,
    is_lambda: bool,
) -> CallableOrigin {
    match param.ty {
        None if is_lambda => CallableOrigin::UnknownFn,
        None => CallableOrigin::UnknownParam,
        Some(tid) if type_contains_arrow(ast, index, Some(struct_scope), tid) => {
            CallableOrigin::UnknownFn
        }
        Some(_) => CallableOrigin::UnknownParam,
    }
}

/// Computes the [`CallableOrigin`] of a nested function/method from its
/// precomputed purity flags and captured outer variables.
pub(in super::super) fn nested_decl_origin(
    state: &WalkState<'_>,
    decl_id: DeclId,
) -> CallableOrigin {
    if state.index.impure_nested_decls.contains(&decl_id) {
        return CallableOrigin::Impure;
    }
    captured_vars_origin(state, state.index.decl_captured_vars.get(&decl_id))
}

fn captured_vars_origin(state: &WalkState<'_>, vars: Option<&Vec<SymId>>) -> CallableOrigin {
    let mut acc = CallableOrigin::KnownPure;
    if let Some(captured) = vars {
        for &sym in captured {
            match state.callable_origin_of_name(sym) {
                CallableOrigin::Impure => return CallableOrigin::Impure,
                CallableOrigin::UnknownFn => acc = CallableOrigin::UnknownFn,
                CallableOrigin::KnownPure | CallableOrigin::UnknownParam => {}
            }
        }
    }
    acc
}

pub(super) enum OriginFrame {
    Eval(ExprId),
    Finish(ExprId, CallableOrigin, usize),
    RetEval(ExprId),
    RetFinish(ExprId, CallableOrigin, usize),
}

/// Strictly iterative epoch-memoized `O(V + E)` classifier of an expression's
/// [`CallableOrigin`] within the current lexical scope.
pub(in super::super) fn expr_callable_origin(
    state: &mut WalkState<'_>,
    root: ExprId,
) -> CallableOrigin {
    let epoch = state.origin_epoch;
    if let Some(&(ep, cached)) = state.origin_cache.get(&root)
        && ep == epoch
    {
        return cached;
    }
    let mut frames = vec![OriginFrame::Eval(root)];
    let mut vals: Vec<CallableOrigin> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    let mut ret_kids: Vec<ExprId> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            OriginFrame::Eval(eid) => {
                if let Some(&(ep, cached)) = state.origin_cache.get(&eid)
                    && ep == epoch
                {
                    vals.push(cached);
                    continue;
                }
                kids.clear();
                ret_kids.clear();
                let base = match state.ast.expr(eid) {
                    Some(expr) => step_expr_origin(state, eid, expr, &mut kids, &mut ret_kids),
                    None => CallableOrigin::KnownPure,
                };
                if kids.is_empty() && ret_kids.is_empty() {
                    state.origin_cache.insert(eid, (epoch, base));
                    vals.push(base);
                } else {
                    push_origin_children(&mut frames, eid, base, &kids, &ret_kids, false);
                }
            }
            OriginFrame::Finish(eid, base, n) => {
                let acc = join_drained_origins(&mut vals, base, n);
                state.origin_cache.insert(eid, (epoch, acc));
                vals.push(acc);
            }
            OriginFrame::RetEval(eid) => {
                if let Some(&(ep, cached)) = state.ret_origin_cache.get(&eid)
                    && ep == epoch
                {
                    vals.push(cached);
                    continue;
                }
                kids.clear();
                ret_kids.clear();
                if let Some(expr) = state.ast.expr(eid) {
                    step_ret_origin(state, expr, &mut kids, &mut ret_kids);
                }
                if kids.is_empty() && ret_kids.is_empty() {
                    state
                        .ret_origin_cache
                        .insert(eid, (epoch, CallableOrigin::KnownPure));
                    vals.push(CallableOrigin::KnownPure);
                } else {
                    push_origin_children(
                        &mut frames,
                        eid,
                        CallableOrigin::KnownPure,
                        &kids,
                        &ret_kids,
                        true,
                    );
                }
            }
            OriginFrame::RetFinish(eid, base, n) => {
                let acc = join_drained_origins(&mut vals, base, n);
                state.ret_origin_cache.insert(eid, (epoch, acc));
                vals.push(acc);
            }
        }
    }
    vals.pop().unwrap_or(CallableOrigin::KnownPure)
}

fn join_drained_origins(
    vals: &mut Vec<CallableOrigin>,
    mut acc: CallableOrigin,
    n: usize,
) -> CallableOrigin {
    let start = vals.len().saturating_sub(n);
    for v in vals.drain(start..) {
        acc = acc.join(v);
    }
    acc
}

fn step_expr_origin(
    state: &WalkState<'_>,
    eid: ExprId,
    expr: &Expr,
    kids: &mut Vec<ExprId>,
    ret_kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    match expr {
        Expr::Name(sym) => state.callable_origin_of_name(*sym),
        Expr::This => CallableOrigin::UnknownParam,
        Expr::Lambda { .. } => {
            if state.index.impure_exprs.contains(&eid) {
                CallableOrigin::Impure
            } else {
                captured_vars_origin(state, state.index.expr_captured_vars.get(&eid))
            }
        }
        Expr::If { .. } | Expr::Match { .. } | Expr::Else { .. } | Expr::For { .. } => {
            step_branch_origin(state, expr, kids)
        }
        Expr::Block { stmts, tail } => step_block_origin(state, stmts, *tail, kids, ret_kids),
        Expr::Array(items) | Expr::Tuple(items) => {
            kids.extend(items.iter().copied());
            CallableOrigin::KnownPure
        }
        Expr::Record(fields) => step_record_origin(state, fields, kids),
        Expr::Display(disp) => step_display_origin(disp, kids),
        Expr::With { base, updates } => {
            kids.push(*base);
            kids.extend(updates.iter().map(|u| u.value));
            CallableOrigin::KnownPure
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            step_field_origin(state, *receiver, *field, kids)
        }
        Expr::Index { receiver, .. }
        | Expr::Annotated { expr: receiver, .. }
        | Expr::WithFacet { base: receiver, .. }
        | Expr::Without { base: receiver, .. } => {
            kids.push(*receiver);
            CallableOrigin::KnownPure
        }
        Expr::Call { callee, args } => step_call_origin(state, *callee, args, kids),
        Expr::InfixCall { op, lhs, rhs } => step_infix_origin(state, *op, *lhs, *rhs, kids),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => step_method_origin(state, *receiver, *method, args, kids),
        Expr::MutMethodCall { .. } => CallableOrigin::Impure,
        Expr::Loop { body, .. } => step_loop_origin(state, *body, kids),
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Float(_)
        | Expr::String(_)
        | Expr::StringInterp { .. }
        | Expr::Bool(_)
        | Expr::Atom(_)
        | Expr::Unary { .. }
        | Expr::Binary { .. }
        | Expr::Is { .. }
        | Expr::Range { .. }
        | Expr::ParBool { .. }
        | Expr::ReadFacet { .. }
        | Expr::OpFunc(_)
        | Expr::Error => CallableOrigin::KnownPure,
    }
}

fn step_infix_origin(
    state: &WalkState<'_>,
    op: SymId,
    lhs: ExprId,
    rhs: ExprId,
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    kids.push(lhs);
    kids.push(rhs);
    state
        .callable_origin_of_name(op)
        .join(CallableOrigin::UnknownParam)
}

fn step_method_origin(
    state: &WalkState<'_>,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    if state.is_impure_method_call(method) {
        return CallableOrigin::Impure;
    }
    kids.push(receiver);
    collect_arg_origins(state, args, kids).join(CallableOrigin::UnknownParam)
}

fn step_record_origin(
    state: &WalkState<'_>,
    fields: &[zed_syntax::ast::RecordField],
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    let mut res = CallableOrigin::KnownPure;
    for f in fields {
        if let Some(v) = f.value {
            kids.push(v);
        } else {
            res = res.join(state.callable_origin_of_name(f.name));
        }
    }
    res
}

fn step_display_origin(disp: &DisplayExpr, kids: &mut Vec<ExprId>) -> CallableOrigin {
    match disp {
        DisplayExpr::Empty => {}
        DisplayExpr::Set(items) => kids.extend(items.iter().copied()),
        DisplayExpr::Map(pairs) => {
            for &(k, v) in pairs {
                kids.push(k);
                kids.push(v);
            }
        }
    }
    CallableOrigin::KnownPure
}

fn step_field_origin(
    state: &WalkState<'_>,
    receiver: ExprId,
    field: SymId,
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    let recv_struct = match state.ast.expr(receiver) {
        Some(Expr::Name(sym)) => match state.var_structs.get(sym).copied().flatten() {
            Some(RecvKind::Struct(s)) => Some(s),
            _ => None,
        },
        Some(Expr::This) => state.this_struct,
        _ => None,
    };
    if let Some(s) = recv_struct
        && state.index.struct_declared_fields.contains(&(s, field))
        && !state.index.arrow_fields.contains(&(s, field))
    {
        return CallableOrigin::UnknownParam;
    }
    kids.push(receiver);
    CallableOrigin::KnownPure
}

fn step_call_origin(
    state: &WalkState<'_>,
    callee: ExprId,
    args: &[CallArg],
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    match state.ast.expr(callee) {
        Some(Expr::Lambda { params, body }) => {
            if state.index.impure_exprs.contains(&callee) {
                return CallableOrigin::Impure;
            }
            let cap = captured_vars_origin(state, state.index.expr_captured_vars.get(&callee));
            if params.is_empty() {
                kids.push(*body);
                return cap;
            }
            collect_arg_origins(state, args, kids)
                .join(cap)
                .join(CallableOrigin::UnknownParam)
        }
        Some(Expr::Name(sym)) => {
            let ctor_decl = (!state.var_structs.contains_key(sym))
                .then(|| state.struct_scope.get(*sym))
                .flatten();
            let base = if let Some(decl_id) = ctor_decl {
                if has_unsupplied_impure_arrow_default(state.index, decl_id, args) {
                    CallableOrigin::Impure
                } else {
                    CallableOrigin::KnownPure
                }
            } else {
                state
                    .callable_origin_of_name(*sym)
                    .join(CallableOrigin::UnknownParam)
            };
            base.join(collect_arg_origins(state, args, kids))
        }
        _ => {
            kids.push(callee);
            collect_arg_origins(state, args, kids).join(CallableOrigin::UnknownParam)
        }
    }
}

pub(super) fn collect_arg_origins(
    state: &WalkState<'_>,
    args: &[CallArg],
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    let mut res = CallableOrigin::KnownPure;
    for a in args {
        if let Some(v) = a.value {
            kids.push(v);
        } else if let Some(lbl) = a.label {
            res = res.join(state.callable_origin_of_name(lbl));
        }
    }
    res
}

pub(super) fn record_target_has_impure_default(
    state: &WalkState<'_>,
    explicit_struct: Option<DeclId>,
    value: ExprId,
) -> bool {
    explicit_struct.is_some_and(|d| match state.ast.expr(value) {
        Some(Expr::Record(fields)) => {
            has_omitted_record_impure_arrow_default(state.index, d, fields)
        }
        Some(Expr::Display(DisplayExpr::Empty)) => {
            has_omitted_record_impure_arrow_default(state.index, d, &[])
        }
        Some(Expr::Block { stmts, tail: None }) if stmts.is_empty() => {
            has_omitted_record_impure_arrow_default(state.index, d, &[])
        }
        _ => false,
    })
}
