//! Exhaustive opaque dependency propagation helpers for non-algebraic AST
//! expression forms in [`super::extract`], guaranteeing zero dropped coordinate
//! or value-parameter dependencies.

use zed_domains::KeyExpr;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{
    BindTarget, CallArg, ElseArm, Expr, ExprId, FieldUpdate, ForGen, MatchArm, Param, RecordField,
    Stmt, StmtId,
};

use crate::witness::algebra::opaque_empty;
use crate::witness::extract::{Frame, resolve_sym_only};
use crate::witness::{
    WitnessContext, canonical_verified_call_key, resolved_expr_def, stable_verified_call_id,
};

/// Pushes frames evaluating a call argument list (including punned `name:`
/// shorthands) onto `work` in reverse evaluation order, returning the pushed
/// item count.
pub(crate) fn push_call_args(
    ctx: &WitnessContext<'_>,
    args: &[CallArg],
    locals: &FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
) -> usize {
    let mut count = 0usize;
    for arg in args.iter().rev() {
        if let Some(expr_id) = arg.value {
            work.push(Frame::Eval(expr_id));
            count += 1;
        } else if let Some(sym) = arg.label {
            work.push(Frame::PushVal(resolve_sym_only(ctx, sym, locals)));
            count += 1;
        }
    }
    count
}

/// Pushes an `OpaqueCombine` over `children` in reverse evaluation order.
pub(crate) fn push_opaque_children(work: &mut Vec<Frame>, children: &[ExprId]) {
    work.push(Frame::OpaqueCombine {
        arity: children.len(),
        depends_on_value: false,
    });
    for &c in children.iter().rev() {
        work.push(Frame::Eval(c));
    }
}

/// Dispatches `receiver.method(args...)` as an opaque dependency combiner.
pub(crate) fn dispatch_method_call(
    ctx: &WitnessContext<'_>,
    receiver: ExprId,
    args: &[CallArg],
    locals: &FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
) {
    let arity = 1 + args
        .iter()
        .filter(|a| a.value.is_some() || a.label.is_some())
        .count();
    work.push(Frame::OpaqueCombine {
        arity,
        depends_on_value: false,
    });
    let _ = push_call_args(ctx, args, locals, work);
    work.push(Frame::Eval(receiver));
}

/// Dispatches a record display `{ f: e, pun: }` preserving punned fields.
pub(crate) fn dispatch_record(
    ctx: &WitnessContext<'_>,
    fields: &[RecordField],
    locals: &FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
) {
    work.push(Frame::OpaqueCombine {
        arity: fields.len(),
        depends_on_value: false,
    });
    for field in fields.iter().rev() {
        if let Some(val_expr) = field.value {
            work.push(Frame::Eval(val_expr));
        } else {
            work.push(Frame::PushVal(resolve_sym_only(ctx, field.name, locals)));
        }
    }
}

/// Dispatches `base else #atom -> body ...` preserving all child dependencies.
pub(crate) fn dispatch_else(base: ExprId, arms: &[ElseArm], work: &mut Vec<Frame>) {
    let mut children = Vec::with_capacity(1 + arms.len());
    children.push(base);
    children.extend(arms.iter().map(|a| a.body));
    push_opaque_children(work, &children);
}

/// Dispatches `match scrutinee { arms... }` preserving scrutinee, guards, and bodies.
pub(crate) fn dispatch_match(scrutinee: ExprId, arms: &[MatchArm], work: &mut Vec<Frame>) {
    let mut children = Vec::with_capacity(1 + arms.len() * 2);
    children.push(scrutinee);
    for arm in arms {
        if let Some(g) = arm.guard {
            children.push(g);
        }
        children.push(arm.body);
    }
    push_opaque_children(work, &children);
}

/// Dispatches `base with { field = val, ... }` preserving base and update expressions.
pub(crate) fn dispatch_with(base: ExprId, updates: &[FieldUpdate], work: &mut Vec<Frame>) {
    let mut children = Vec::with_capacity(1 + updates.len());
    children.push(base);
    children.extend(updates.iter().map(|u| u.value));
    push_opaque_children(work, &children);
}

/// Dispatches `for ... [where guard] { body }` preserving iterators, guard, and body.
pub(crate) fn dispatch_for(
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    work: &mut Vec<Frame>,
) {
    let mut children = Vec::with_capacity(gens.len() + 2);
    children.extend(gens.iter().map(|g| g.iter));
    if let Some(g) = guard {
        children.push(g);
    }
    children.push(body);
    push_opaque_children(work, &children);
}

/// Dispatches a nested lambda `params -> body`, shadowing parameter names while
/// preserving free outer key/value dependencies.
pub(crate) fn dispatch_nested_lambda(
    params: &[Param],
    body: ExprId,
    locals: &mut FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
) {
    let mut saved = Vec::with_capacity(params.len());
    let mut defaults = Vec::new();
    for p in params {
        if let Some(def_e) = p.default {
            defaults.push(def_e);
        }
        saved.push((p.name, locals.insert(p.name, opaque_empty())));
    }
    work.push(Frame::OpaqueCombine {
        arity: 1 + defaults.len(),
        depends_on_value: false,
    });
    work.push(Frame::BlockRestore(saved));
    work.push(Frame::Eval(body));
    for def_e in defaults.into_iter().rev() {
        work.push(Frame::Eval(def_e));
    }
}

/// Dispatches `callee(args...)` including `#tag(...)`, `@injective` calls, punned
/// arguments, and opaque higher-order callees.
pub(crate) fn dispatch_call(
    ctx: &WitnessContext<'_>,
    callee: ExprId,
    args: &[CallArg],
    locals: &FastHashMap<SymId, KeyExpr>,
    targets: &mut Vec<(u32, String)>,
    work: &mut Vec<Frame>,
    vals: &mut Vec<KeyExpr>,
) {
    let arg_count = args
        .iter()
        .filter(|a| a.value.is_some() || a.label.is_some())
        .count();
    if let Some(Expr::Atom(tag_sym)) = ctx.ast.expr(callee) {
        if arg_count == 0 {
            vals.push(KeyExpr::ConstTag(tag_sym.0));
            return;
        }
        work.push(Frame::Tag(tag_sym.0));
        if arg_count > 1 {
            work.push(Frame::Tuple(arg_count));
        }
        let _ = push_call_args(ctx, args, locals, work);
        return;
    }
    if let Some(def_id) = resolved_expr_def(ctx.resolved, callee)
        && let Some(info) = ctx.injective_fns.get(&def_id)
    {
        let target_id = stable_verified_call_id(info, ctx.interner);
        targets.push((target_id, canonical_verified_call_key(info, ctx.interner)));
        work.push(Frame::VerifiedCall {
            target_id,
            arity: arg_count,
            grade: info.grade,
            bijective: info.bijective,
        });
        let _ = push_call_args(ctx, args, locals, work);
        return;
    }
    work.push(Frame::OpaqueCombine {
        arity: 1 + arg_count,
        depends_on_value: false,
    });
    let _ = push_call_args(ctx, args, locals, work);
    work.push(Frame::Eval(callee));
}

/// Dispatches `receiver.field`, handling `unique` key-parameter projections while
/// respecting `locals` shadowing.
pub(crate) fn dispatch_field(
    ctx: &WitnessContext<'_>,
    receiver: ExprId,
    field: SymId,
    locals: &FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
    vals: &mut Vec<KeyExpr>,
) {
    if let Some(Expr::Name(sym)) = ctx.ast.expr(receiver)
        && !locals.contains_key(sym)
    {
        let resolved_def = resolved_expr_def(ctx.resolved, receiver);
        for (idx, &(k_sym, k_def, k_ty)) in ctx.key_params.iter().enumerate() {
            let same = match (resolved_def, k_def) {
                (Some(a), Some(b)) => a == b,
                _ => *sym == k_sym,
            };
            if same && let Some(info) = ctx.unique_fields.get(&(k_ty, field)) {
                vals.push(KeyExpr::UniqueField {
                    field_id: info.field.0,
                    receiver_coord: idx as u32,
                    grade: info.grade,
                    transactional: info.transactional,
                });
                return;
            }
        }
    }
    push_opaque_children(work, &[receiver]);
}

enum BlockStep {
    Single(SymId, ExprId),
    Multi(Vec<SymId>, ExprId),
    Discard(ExprId),
}

/// Dispatches `{ stmts; tail? }` with single-target pure aliases and multi-target
/// conservative shadowing bindings.
pub(crate) fn dispatch_block(
    ctx: &WitnessContext<'_>,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    locals: &FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
    vals: &mut Vec<KeyExpr>,
) {
    let mut saved: Vec<(SymId, Option<KeyExpr>)> = Vec::new();
    let mut steps: Vec<BlockStep> = Vec::new();
    let mut effective_tail = tail;
    for &sid in stmts {
        match ctx.ast.stmt(sid) {
            Some(Stmt::Return(ret_es)) => {
                if let [ret_e] = ret_es.as_slice()
                    && !expr_contains_return(ctx.ast, *ret_e)
                {
                    effective_tail = Some(*ret_e);
                    break;
                }
                vals.push(opaque_empty());
                return;
            }
            Some(Stmt::Bind { targets, value, .. }) => {
                if expr_contains_return(ctx.ast, *value) {
                    vals.push(opaque_empty());
                    return;
                }
                push_bind_step(targets, *value, locals, &mut saved, &mut steps);
            }
            Some(Stmt::Expr(e)) => {
                if expr_contains_return(ctx.ast, *e) {
                    vals.push(opaque_empty());
                    return;
                }
                steps.push(BlockStep::Discard(*e));
            }
            _ => {}
        }
    }
    if effective_tail.is_some_and(|t| expr_contains_return(ctx.ast, t)) {
        vals.push(opaque_empty());
        return;
    }
    work.push(Frame::BlockRestore(saved));
    if let Some(t) = effective_tail {
        work.push(Frame::Eval(t));
    } else {
        vals.push(opaque_empty());
    }
    for step in steps.into_iter().rev() {
        match step {
            BlockStep::Single(name, val_expr) => {
                work.push(Frame::BindLocal { name });
                work.push(Frame::Eval(val_expr));
            }
            BlockStep::Multi(names, val_expr) => {
                work.push(Frame::BindMulti { names });
                work.push(Frame::Eval(val_expr));
            }
            BlockStep::Discard(val_expr) => {
                work.push(Frame::DropTop);
                work.push(Frame::Eval(val_expr));
            }
        }
    }
}

fn push_bind_step(
    targets: &[BindTarget],
    value: ExprId,
    locals: &FastHashMap<SymId, KeyExpr>,
    saved: &mut Vec<(SymId, Option<KeyExpr>)>,
    steps: &mut Vec<BlockStep>,
) {
    if targets.len() == 1 {
        if let BindTarget::Name(sym) = targets[0] {
            saved.push((sym, locals.get(&sym).cloned()));
            steps.push(BlockStep::Single(sym, value));
        } else {
            steps.push(BlockStep::Discard(value));
        }
        return;
    }
    let mut names = Vec::new();
    for t in targets {
        if let BindTarget::Name(sym) = t {
            saved.push((*sym, locals.get(sym).cloned()));
            names.push(*sym);
        }
    }
    if names.is_empty() {
        steps.push(BlockStep::Discard(value));
    } else {
        steps.push(BlockStep::Multi(names, value));
    }
}

/// Returns `true` iff `root` contains any `Stmt::Return` outside nested lambdas.
fn expr_contains_return(ast: &zed_syntax::ast::AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    let mut kids = Vec::new();
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else { continue };
        match expr {
            Expr::Lambda { .. } => {}
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if push_stmt_return_check(ast, sid, &mut stack) {
                        return true;
                    }
                }
            }
            _ => {
                kids.clear();
                crate::effects::walk::push_non_block_children(expr, &mut kids);
                stack.extend(kids.iter().copied());
            }
        }
    }
    false
}

fn push_stmt_return_check(
    ast: &zed_syntax::ast::AstArena,
    sid: StmtId,
    stack: &mut Vec<ExprId>,
) -> bool {
    match ast.stmt(sid) {
        Some(Stmt::Return(_)) => true,
        Some(
            Stmt::Bind { value, .. }
            | Stmt::Initial { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value)
            | Stmt::Push { value, .. }
            | Stmt::Expr(value),
        ) => {
            stack.push(*value);
            false
        }
        Some(Stmt::IndexedDef { value, .. }) => {
            stack.push(*value);
            false
        }
        _ => false,
    }
}
