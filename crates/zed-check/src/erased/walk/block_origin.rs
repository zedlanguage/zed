//! Block-return and control-flow `Stmt::Return` callable-origin resolution
//! for [`super::origin::expr_callable_origin`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Stmt, StmtId};

use super::super::arrow::expr_references_any_sym;
use super::super::nested_decls::collect_callable_pat_binders;
use super::origin::{CallableOrigin, OriginFrame, nested_decl_origin};
use super::{WalkState, infer_receiver_struct};

#[derive(Clone, Copy)]
enum BlockLocal {
    Expr(ExprId, usize),
    NestedDecl(DeclId),
}

/// Plans origin-evaluation frames for an `Expr::Block`, sequentially bringing
/// block-local `Decl::Struct` declarations into scope for every statement and
/// tail expression that follows them (`R6-R8-U2`).
#[expect(
    clippy::too_many_arguments,
    reason = "single block-origin planner threads state, cache key, and frame/value stacks"
)]
pub(super) fn push_block_origin_frames(
    state: &mut WalkState<'_>,
    eid: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    frames: &mut Vec<OriginFrame>,
    vals: &mut Vec<CallableOrigin>,
    epoch: u64,
    cache_ok: bool,
) {
    if stmts.is_empty() {
        if let Some(t) = tail {
            push_origin_children(frames, eid, CallableOrigin::KnownPure, &[t], &[], false);
        } else {
            if cache_ok {
                state
                    .origin_cache
                    .insert(eid, (epoch, CallableOrigin::KnownPure));
            }
            vals.push(CallableOrigin::KnownPure);
        }
        return;
    }
    let mut locals: FastHashMap<SymId, BlockLocal> = FastHashMap::default();
    let mut block_structs: Vec<(SymId, DeclId)> = Vec::new();
    let mut kids: Vec<(ExprId, bool, usize)> = Vec::new();
    let mut res = CallableOrigin::KnownPure;
    for &sid in stmts {
        scan_block_stmt_origin(
            state,
            sid,
            stmts.len(),
            &mut locals,
            &mut block_structs,
            &mut kids,
            &mut res,
        );
    }
    if let Some(t) = tail {
        let prefix = block_structs.len();
        res = res.join(resolve_block_val(
            state,
            t,
            prefix,
            &locals,
            stmts.len(),
            &mut kids,
        ));
    }
    emit_block_origin_frames(
        state,
        eid,
        res,
        &block_structs,
        &kids,
        frames,
        vals,
        epoch,
        cache_ok,
    );
}

fn scan_block_stmt_origin(
    state: &WalkState<'_>,
    sid: StmtId,
    stmt_count: usize,
    locals: &mut FastHashMap<SymId, BlockLocal>,
    block_structs: &mut Vec<(SymId, DeclId)>,
    kids: &mut Vec<(ExprId, bool, usize)>,
    res: &mut CallableOrigin,
) {
    let prefix = block_structs.len();
    match state.ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            record_bind_targets(targets, *value, prefix, locals);
            kids.push((*value, true, prefix));
        }
        Some(Stmt::Initial { target, value, .. }) => {
            match target {
                InitTarget::Typed { name, .. } => {
                    locals.insert(*name, BlockLocal::Expr(*value, prefix));
                }
                InitTarget::Names(names) => {
                    for &n in names {
                        locals.insert(n, BlockLocal::Expr(*value, prefix));
                    }
                }
                InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
            }
            kids.push((*value, true, prefix));
        }
        Some(Stmt::Decl(did)) => {
            record_block_decl_local(state, *did, prefix, locals, block_structs, kids);
        }
        Some(Stmt::Return(vals_e)) => {
            for &v in vals_e {
                *res = res.join(resolve_block_val(
                    state, v, prefix, locals, stmt_count, kids,
                ));
            }
        }
        Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e) | Stmt::Push { value: e, .. }) => {
            kids.push((*e, true, prefix));
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits block finish, struct-scope, and child origin frames together"
)]
fn emit_block_origin_frames(
    state: &mut WalkState<'_>,
    eid: ExprId,
    res: CallableOrigin,
    block_structs: &[(SymId, DeclId)],
    kids: &[(ExprId, bool, usize)],
    frames: &mut Vec<OriginFrame>,
    vals: &mut Vec<CallableOrigin>,
    epoch: u64,
    cache_ok: bool,
) {
    if kids.is_empty() {
        if cache_ok {
            state.origin_cache.insert(eid, (epoch, res));
        }
        vals.push(res);
        return;
    }
    frames.push(OriginFrame::Finish(eid, res, kids.len()));
    if block_structs.is_empty() {
        for &(k, is_ret, _) in kids.iter().rev() {
            frames.push(if is_ret {
                OriginFrame::RetEval(k)
            } else {
                OriginFrame::Eval(k)
            });
        }
        return;
    }
    frames.push(OriginFrame::PopStructScope);
    for level in (0..=block_structs.len()).rev() {
        for &(k, is_ret, pfx) in kids.iter().rev() {
            if pfx == level {
                frames.push(if is_ret {
                    OriginFrame::RetEval(k)
                } else {
                    OriginFrame::Eval(k)
                });
            }
        }
        if level > 0 {
            let (sname, sdid) = block_structs[level - 1];
            frames.push(OriginFrame::BindStruct(sname, sdid));
        }
    }
    frames.push(OriginFrame::PushStructScope);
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
    prefix: usize,
    locals: &mut FastHashMap<SymId, BlockLocal>,
) {
    for t in targets {
        if let BindTarget::Name(sym) = t {
            locals.insert(*sym, BlockLocal::Expr(value, prefix));
        }
    }
}

fn record_block_decl_local(
    state: &WalkState<'_>,
    mut cur: DeclId,
    prefix: usize,
    locals: &mut FastHashMap<SymId, BlockLocal>,
    block_structs: &mut Vec<(SymId, DeclId)>,
    kids: &mut Vec<(ExprId, bool, usize)>,
) {
    while let Some(Decl::Annotated { decl, .. }) = state.ast.decl(cur) {
        cur = *decl;
    }
    match state.ast.decl(cur) {
        Some(Decl::Bind { targets, value, .. }) => {
            record_bind_targets(targets, *value, prefix, locals);
            kids.push((*value, true, prefix));
        }
        Some(Decl::Expr(e) | Decl::Push { value: e, .. }) => kids.push((*e, true, prefix)),
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            locals.insert(*name, BlockLocal::NestedDecl(cur));
        }
        Some(Decl::Struct { name, .. }) => {
            block_structs.push((*name, cur));
            locals.remove(name);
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
    mut cur_prefix: usize,
    locals: &FastHashMap<SymId, BlockLocal>,
    max_hops: usize,
    kids: &mut Vec<(ExprId, bool, usize)>,
) -> CallableOrigin {
    for _ in 0..=max_hops {
        if let Some(Expr::Name(sym)) = state.ast.expr(cur)
            && let Some(&entry) = locals.get(sym)
        {
            match entry {
                BlockLocal::Expr(next, pfx) => {
                    cur = next;
                    cur_prefix = pfx;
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
    kids.push((cur, false, cur_prefix));
    let mut res = CallableOrigin::KnownPure;
    if !matches!(state.ast.expr(cur), Some(Expr::Name(_))) {
        for &entry in locals.values() {
            match entry {
                BlockLocal::Expr(e, pfx) => kids.push((e, false, pfx)),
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
