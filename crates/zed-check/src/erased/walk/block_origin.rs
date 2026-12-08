//! Block-return and control-flow `Stmt::Return` callable-origin resolution
//! for [`super::origin::expr_callable_origin`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InitTarget, RecordField, Stmt,
    StmtId,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::erased::supplied_struct_fields;

use super::super::nested_decls::collect_callable_pat_binders;
use super::super::walk_step::push_nested_decl_exprs;
use super::origin::{CallableOrigin, OriginFrame, nested_decl_origin};
use super::{ErasedIndex, WalkState, infer_receiver_struct};

#[derive(Clone, Copy)]
enum BlockLocal {
    Expr(ExprId),
    NestedDecl(DeclId),
}

/// Resolves a block's returned callable origin across local bindings, nested
/// functions, `Stmt::Return` statements, and control-flow subexpressions
/// (`If`/`Match`/`Else`/`Loop`/`For`/inner blocks) while stopping at inner
/// function/lambda boundaries.
pub(super) fn step_block_origin(
    state: &WalkState<'_>,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    kids: &mut Vec<ExprId>,
    ret_kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    if stmts.is_empty() {
        if let Some(t) = tail {
            kids.push(t);
        }
        return CallableOrigin::KnownPure;
    }
    let mut locals: FastHashMap<SymId, BlockLocal> = FastHashMap::default();
    let mut res = CallableOrigin::KnownPure;
    for &sid in stmts {
        match state.ast.stmt(sid) {
            Some(Stmt::Bind { targets, value, .. }) => {
                record_bind_targets(targets, *value, &mut locals);
                ret_kids.push(*value);
            }
            Some(Stmt::Initial { target, value, .. }) => {
                match target {
                    InitTarget::Typed { name, .. } => {
                        locals.insert(*name, BlockLocal::Expr(*value));
                    }
                    InitTarget::Names(names) => {
                        for &n in names {
                            locals.insert(n, BlockLocal::Expr(*value));
                        }
                    }
                    InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
                }
                ret_kids.push(*value);
            }
            Some(Stmt::Decl(did)) => record_block_decl_local(state, *did, &mut locals, ret_kids),
            Some(Stmt::Return(vals)) => {
                for &v in vals {
                    res = res.join(resolve_block_val(state, v, &locals, stmts.len(), kids));
                }
            }
            Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e) | Stmt::Push { value: e, .. }) => {
                ret_kids.push(*e);
            }
            _ => {}
        }
    }
    if let Some(t) = tail {
        res = res.join(resolve_block_val(state, t, &locals, stmts.len(), kids));
    }
    res
}

/// Collects direct `Stmt::Return` value origins and child control-flow
/// expressions for [`OriginFrame::RetEval`], strictly stopping at inner
/// `Expr::Lambda` and `Decl::Function`/`Decl::Method` boundaries.
pub(super) fn step_ret_origin(
    state: &WalkState<'_>,
    expr: &Expr,
    val_kids: &mut Vec<ExprId>,
    ret_kids: &mut Vec<ExprId>,
) {
    match expr {
        Expr::Lambda { .. } => {}
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                step_ret_stmt(state, sid, val_kids, ret_kids);
            }
            if let Some(t) = tail {
                ret_kids.push(*t);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            ret_kids.push(*cond);
            ret_kids.push(*then_branch);
            if let Some(el) = else_branch {
                ret_kids.push(*el);
            }
        }
        Expr::Match { scrutinee, arms } => {
            ret_kids.push(*scrutinee);
            for arm in arms {
                if let Some(g) = arm.guard {
                    ret_kids.push(g);
                }
                ret_kids.push(arm.body);
            }
        }
        Expr::Else { expr: inner, arms } => {
            ret_kids.push(*inner);
            for arm in arms {
                ret_kids.push(arm.body);
            }
        }
        Expr::Loop { body, .. } => ret_kids.push(*body),
        Expr::For { gens, guard, body } => {
            for g in gens {
                ret_kids.push(g.iter);
            }
            if let Some(g) = guard {
                ret_kids.push(*g);
            }
            ret_kids.push(*body);
        }
        Expr::Annotated { expr: inner, .. } => ret_kids.push(*inner),
        _ => {}
    }
}

fn step_ret_stmt(
    state: &WalkState<'_>,
    sid: StmtId,
    val_kids: &mut Vec<ExprId>,
    ret_kids: &mut Vec<ExprId>,
) {
    match state.ast.stmt(sid) {
        Some(Stmt::Return(vals)) => val_kids.extend(vals.iter().copied()),
        Some(
            Stmt::Expr(e)
            | Stmt::Bind { value: e, .. }
            | Stmt::Initial { value: e, .. }
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::Push { value: e, .. },
        ) => ret_kids.push(*e),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = state.ast.decl(cur) {
                cur = *decl;
            }
            if let Some(Decl::Expr(e) | Decl::Bind { value: e, .. } | Decl::Push { value: e, .. }) =
                state.ast.decl(cur)
            {
                ret_kids.push(*e);
            }
        }
        _ => {}
    }
}

/// Pushes child evaluation and return-origin frames onto `frames` for `eid`.
pub(super) fn push_origin_children(
    frames: &mut Vec<OriginFrame>,
    eid: ExprId,
    base: CallableOrigin,
    kids: &[ExprId],
    ret_kids: &[ExprId],
    is_ret: bool,
) {
    let total = kids.len() + ret_kids.len();
    if is_ret {
        frames.push(OriginFrame::RetFinish(eid, base, total));
    } else {
        frames.push(OriginFrame::Finish(eid, base, total));
    }
    for &rk in ret_kids.iter().rev() {
        frames.push(OriginFrame::RetEval(rk));
    }
    for &k in kids.iter().rev() {
        frames.push(OriginFrame::Eval(k));
    }
}

fn record_bind_targets(
    targets: &[BindTarget],
    value: ExprId,
    locals: &mut FastHashMap<SymId, BlockLocal>,
) {
    for t in targets {
        if let BindTarget::Name(sym) = t {
            locals.insert(*sym, BlockLocal::Expr(value));
        }
    }
}

fn record_block_decl_local(
    state: &WalkState<'_>,
    mut cur: DeclId,
    locals: &mut FastHashMap<SymId, BlockLocal>,
    ret_kids: &mut Vec<ExprId>,
) {
    while let Some(Decl::Annotated { decl, .. }) = state.ast.decl(cur) {
        cur = *decl;
    }
    match state.ast.decl(cur) {
        Some(Decl::Bind { targets, value, .. }) => {
            record_bind_targets(targets, *value, locals);
            ret_kids.push(*value);
        }
        Some(Decl::Expr(e) | Decl::Push { value: e, .. }) => ret_kids.push(*e),
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            locals.insert(*name, BlockLocal::NestedDecl(cur));
        }
        _ => {}
    }
}

fn is_scalar_origin_expr(expr: Option<&Expr>) -> bool {
    matches!(
        expr,
        Some(
            Expr::Int(_)
                | Expr::Rat(_)
                | Expr::Float(_)
                | Expr::String(_)
                | Expr::Bool(_)
                | Expr::Atom(_)
                | Expr::Unary { .. }
                | Expr::Binary { .. }
                | Expr::Range { .. }
                | Expr::Is { .. }
                | Expr::StringInterp { .. }
        )
    )
}

fn resolve_block_val(
    state: &WalkState<'_>,
    mut cur: ExprId,
    locals: &FastHashMap<SymId, BlockLocal>,
    max_hops: usize,
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    for _ in 0..=max_hops {
        if let Some(Expr::Name(sym)) = state.ast.expr(cur)
            && let Some(&entry) = locals.get(sym)
        {
            match entry {
                BlockLocal::Expr(next) => {
                    cur = next;
                    continue;
                }
                BlockLocal::NestedDecl(did) => return nested_decl_origin(state, did),
            }
        }
        break;
    }
    if is_scalar_origin_expr(state.ast.expr(cur)) {
        return CallableOrigin::KnownPure;
    }
    kids.push(cur);
    let mut res = CallableOrigin::KnownPure;
    if !matches!(state.ast.expr(cur), Some(Expr::Name(_))) {
        for &entry in locals.values() {
            match entry {
                BlockLocal::Expr(e) => kids.push(e),
                BlockLocal::NestedDecl(did) => res = res.join(nested_decl_origin(state, did)),
            }
        }
    }
    res
}

/// Classifies the state/result callable origin of an `Expr::Loop` body by
/// collecting initializers, bindings, primed pushes, returns, and tail exprs.
pub(super) fn step_loop_origin(
    state: &WalkState<'_>,
    body: ExprId,
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    let Some(Expr::Block { stmts, tail }) = state.ast.expr(body) else {
        kids.push(body);
        return CallableOrigin::KnownPure;
    };
    let mut res = CallableOrigin::KnownPure;
    for &sid in stmts {
        match state.ast.stmt(sid) {
            Some(
                Stmt::Initial { value, .. } | Stmt::Bind { value, .. } | Stmt::Push { value, .. },
            ) => kids.push(*value),
            Some(Stmt::Return(vals)) => kids.extend(vals.iter().copied()),
            Some(Stmt::Decl(did)) => {
                let mut cur = *did;
                while let Some(Decl::Annotated { decl, .. }) = state.ast.decl(cur) {
                    cur = *decl;
                }
                match state.ast.decl(cur) {
                    Some(Decl::Bind { value, .. } | Decl::Push { value, .. }) => kids.push(*value),
                    Some(Decl::Function { .. } | Decl::Method { .. }) => {
                        res = res.join(nested_decl_origin(state, cur));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    if let Some(t) = tail {
        kids.push(*t);
    }
    res
}

pub(super) fn has_unsupplied_impure_arrow_default(
    index: &ErasedIndex,
    struct_decl: DeclId,
    args: &[CallArg],
) -> bool {
    let Some(impure) = index.impure_struct_defaults.get(&struct_decl) else {
        return false;
    };
    let order = index
        .struct_field_order
        .get(&struct_decl)
        .map_or(&[][..], Vec::as_slice);
    let supplied = supplied_struct_fields(order, args);
    order.iter().any(|f| {
        impure.contains(f)
            && !supplied.contains(f)
            && index.arrow_fields.contains(&(struct_decl, *f))
    })
}

pub(super) fn has_omitted_record_impure_arrow_default(
    index: &ErasedIndex,
    struct_decl: DeclId,
    fields: &[RecordField],
) -> bool {
    let Some(impure) = index.impure_struct_defaults.get(&struct_decl) else {
        return false;
    };
    let order = index
        .struct_field_order
        .get(&struct_decl)
        .map_or(&[][..], Vec::as_slice);
    order.iter().any(|f| {
        impure.contains(f)
            && !fields.iter().any(|rf| rf.name == *f)
            && index.arrow_fields.contains(&(struct_decl, *f))
    })
}

pub(super) fn step_branch_origin(
    state: &WalkState<'_>,
    expr: &Expr,
    kids: &mut Vec<ExprId>,
) -> CallableOrigin {
    match expr {
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => {
            kids.push(*then_branch);
            if let Some(el) = else_branch {
                kids.push(*el);
            }
        }
        Expr::Match { scrutinee, arms } => {
            let scrut_struct = infer_receiver_struct(state, *scrutinee);
            let mut need_scrut = false;
            let mut binders = Vec::new();
            for arm in arms {
                kids.push(arm.body);
                if need_scrut || is_scalar_origin_expr(state.ast.expr(arm.body)) {
                    continue;
                }
                binders.clear();
                collect_callable_pat_binders(state, arm.pat, scrut_struct, &mut binders);
                if !binders.is_empty() && expr_references_any_sym(state.ast, arm.body, &binders) {
                    need_scrut = true;
                }
            }
            if need_scrut {
                kids.push(*scrutinee);
            }
        }
        Expr::Else { expr: inner, arms } => {
            kids.push(*inner);
            kids.extend(arms.iter().map(|a| a.body));
        }
        Expr::For { gens, body, .. } => {
            kids.extend(gens.iter().map(|g| g.iter));
            kids.push(*body);
        }
        _ => {}
    }
    CallableOrigin::KnownPure
}

fn expr_references_any_sym(ast: &AstArena, root: ExprId, syms: &[SymId]) -> bool {
    const MAX_SCAN: usize = 64;
    let mut stack = vec![root];
    let mut kids = Vec::new();
    let mut steps = 0usize;
    while let Some(eid) = stack.pop() {
        if steps >= MAX_SCAN {
            return true;
        }
        steps += 1;
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Name(s) if syms.contains(s) => return true,
            Expr::Call { args, .. }
            | Expr::MethodCall { args, .. }
            | Expr::MutMethodCall { args, .. }
                if args
                    .iter()
                    .any(|a| a.value.is_none() && a.label.is_some_and(|l| syms.contains(&l))) =>
            {
                return true;
            }
            Expr::Record(fs)
                if fs
                    .iter()
                    .any(|f| f.value.is_none() && syms.contains(&f.name)) =>
            {
                return true;
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                        push_nested_decl_exprs(ast, *did, &mut stack);
                    } else {
                        push_stmt_body_exprs(ast, sid, &mut stack);
                    }
                }
                continue;
            }
            Expr::Lambda { params, body } => {
                stack.push(*body);
                stack.extend(params.iter().filter_map(|p| p.default));
                continue;
            }
            _ => {}
        }
        kids.clear();
        push_non_block_children(expr, &mut kids);
        stack.extend(kids.iter().copied());
    }
    false
}
