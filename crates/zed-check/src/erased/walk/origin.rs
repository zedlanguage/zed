//! Static callable-effect origins, arrow-type detection, and epoch-memoized
//! `O(V + E)` expression origin classification for [`super::WalkState`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_syntax::ast::{CallArg, DeclId, DisplayExpr, Expr, ExprId, Param};

use super::super::type_scope::{ScopedTypeAliasMap, TypeTarget};

use super::super::arrow::{type_contains_arrow, unsupplied_ctor_default_origin};
use super::super::recv_block::step_ret_origin;
use super::block_origin::{
    push_block_origin_frames, push_origin_children, step_branch_origin, step_loop_origin,
};
use super::{ErasedIndex, RecvKind, WalkState, infer_receiver_struct};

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

/// Determines the default [`CallableOrigin`] of a parameter declaration.
/// Untyped lambda parameters (`param.ty.is_none()`) fail closed as [`CallableOrigin::UnknownFn`]
/// (`R6-R7-U3`).
pub(in super::super) fn param_origin(
    ast: &zed_syntax::ast::AstArena,
    index: &ErasedIndex,
    type_scope: &ScopedTypeAliasMap<'_>,
    param: &Param,
    is_lambda: bool,
) -> CallableOrigin {
    match param.ty {
        None if is_lambda => CallableOrigin::UnknownFn,
        None => CallableOrigin::UnknownParam,
        Some(tid) if type_contains_arrow(ast, index, Some(type_scope), tid) => {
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

pub(in super::super) fn captured_vars_origin(
    state: &WalkState<'_>,
    vars: Option<&Vec<SymId>>,
) -> CallableOrigin {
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
    PushStructScope,
    BindType(SymId, TypeTarget),
    PopStructScope,
}

struct OriginMachine {
    frames: Vec<OriginFrame>,
    vals: Vec<CallableOrigin>,
    kids: Vec<ExprId>,
    ret_kids: Vec<ExprId>,
    temp_struct_depth: usize,
    temp_var_undo: Vec<(SymId, Option<RecvKind>)>,
    temp_var_marks: Vec<usize>,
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
    let mut m = OriginMachine {
        frames: vec![OriginFrame::Eval(root)],
        vals: Vec::new(),
        kids: Vec::new(),
        ret_kids: Vec::new(),
        temp_struct_depth: 0,
        temp_var_undo: Vec::new(),
        temp_var_marks: Vec::new(),
    };
    while let Some(frame) = m.frames.pop() {
        step_origin_frame(state, epoch, &mut m, frame);
    }
    m.vals.pop().unwrap_or(CallableOrigin::KnownPure)
}

fn step_origin_frame(
    state: &mut WalkState<'_>,
    epoch: u64,
    m: &mut OriginMachine,
    frame: OriginFrame,
) {
    let cache_ok = m.temp_struct_depth == 0;
    match frame {
        OriginFrame::PushStructScope => {
            state.struct_scope.push_scope();
            state.type_scope.push_scope();
            m.temp_var_marks.push(m.temp_var_undo.len());
            m.temp_struct_depth += 1;
        }
        OriginFrame::BindType(sym, target) => match target {
            TypeTarget::Struct(did) => {
                state.struct_scope.bind(sym, did);
                state.type_scope.bind_struct(sym, did);
                if let Some(prev) = state.var_structs.remove(&sym) {
                    m.temp_var_undo.push((sym, prev));
                }
            }
            TypeTarget::Alias(did) => state.type_scope.bind_alias(sym, did),
        },
        OriginFrame::PopStructScope => {
            let _ = state.struct_scope.pop_scope();
            let _ = state.type_scope.pop_scope();
            m.temp_struct_depth = m.temp_struct_depth.saturating_sub(1);
            if let Some(mark) = m.temp_var_marks.pop() {
                while m.temp_var_undo.len() > mark {
                    if let Some((sym, prev)) = m.temp_var_undo.pop() {
                        state.var_structs.insert(sym, prev);
                    }
                }
            }
        }
        OriginFrame::Eval(eid) => step_eval_origin_frame(state, epoch, cache_ok, m, eid),
        OriginFrame::Finish(eid, base, n) => {
            let acc = join_drained_origins(&mut m.vals, base, n);
            if cache_ok {
                state.origin_cache.insert(eid, (epoch, acc));
            }
            m.vals.push(acc);
        }
        OriginFrame::RetEval(eid) => step_ret_origin_frame(state, epoch, cache_ok, m, eid),
        OriginFrame::RetFinish(eid, base, n) => {
            let acc = join_drained_origins(&mut m.vals, base, n);
            if cache_ok {
                state.ret_origin_cache.insert(eid, (epoch, acc));
            }
            m.vals.push(acc);
        }
    }
}

fn step_eval_origin_frame(
    state: &mut WalkState<'_>,
    epoch: u64,
    cache_ok: bool,
    m: &mut OriginMachine,
    eid: ExprId,
) {
    if cache_ok
        && let Some(&(ep, cached)) = state.origin_cache.get(&eid)
        && ep == epoch
    {
        m.vals.push(cached);
        return;
    }
    if let Some(Expr::Block { stmts, tail }) = state.ast.expr(eid) {
        push_block_origin_frames(
            state,
            eid,
            stmts,
            *tail,
            &mut m.frames,
            &mut m.vals,
            epoch,
            cache_ok,
        );
        return;
    }
    m.kids.clear();
    m.ret_kids.clear();
    let base = match state.ast.expr(eid) {
        Some(expr) => step_expr_origin(state, eid, expr, &mut m.kids),
        None => CallableOrigin::KnownPure,
    };
    if m.kids.is_empty() && m.ret_kids.is_empty() {
        if cache_ok {
            state.origin_cache.insert(eid, (epoch, base));
        }
        m.vals.push(base);
    } else {
        push_origin_children(&mut m.frames, eid, base, &m.kids, &m.ret_kids, false);
    }
}

fn step_ret_origin_frame(
    state: &mut WalkState<'_>,
    epoch: u64,
    cache_ok: bool,
    m: &mut OriginMachine,
    eid: ExprId,
) {
    if cache_ok
        && let Some(&(ep, cached)) = state.ret_origin_cache.get(&eid)
        && ep == epoch
    {
        m.vals.push(cached);
        return;
    }
    m.kids.clear();
    m.ret_kids.clear();
    if let Some(expr) = state.ast.expr(eid) {
        step_ret_origin(state, expr, &mut m.kids, &mut m.ret_kids);
    }
    if m.kids.is_empty() && m.ret_kids.is_empty() {
        if cache_ok {
            state
                .ret_origin_cache
                .insert(eid, (epoch, CallableOrigin::KnownPure));
        }
        m.vals.push(CallableOrigin::KnownPure);
    } else {
        push_origin_children(
            &mut m.frames,
            eid,
            CallableOrigin::KnownPure,
            &m.kids,
            &m.ret_kids,
            true,
        );
    }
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
) -> CallableOrigin {
    match expr {
        Expr::Name(sym) => state.callable_origin_of_name(*sym),
        Expr::This => {
            if state
                .this_struct
                .is_some_and(|d| state.index.arrow_struct_decls.contains(&d))
            {
                CallableOrigin::UnknownFn
            } else {
                CallableOrigin::UnknownParam
            }
        }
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
        Expr::Block { .. } => CallableOrigin::KnownPure,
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
        Expr::Remap(r) => {
            r.for_each_child_expr(|c| kids.push(c));
            CallableOrigin::KnownPure
        }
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
        | Expr::Hole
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
        DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs) => {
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
    let recv_struct = infer_receiver_struct(state, receiver);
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
                unsupplied_ctor_default_origin(state, decl_id, args)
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
