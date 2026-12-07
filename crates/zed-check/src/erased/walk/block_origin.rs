//! Block-return and control-flow `Stmt::Return` callable-origin resolution
//! for [`super::origin::expr_callable_origin`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InitTarget, RecordField, Stmt,
    StmtId, Type, TypeId,
};

use crate::erased::supplied_struct_fields;

use super::origin::{
    CallableOrigin, OriginFrame, nested_decl_origin, push_type_args, type_contains_arrow,
};
use super::{ErasedIndex, WalkState};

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
    let is_scalar = matches!(
        state.ast.expr(cur),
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
    );
    if is_scalar {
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
    struct_sym: SymId,
    args: &[CallArg],
) -> bool {
    let Some(impure) = index.impure_struct_defaults.get(&struct_sym) else {
        return false;
    };
    let order = index
        .struct_field_order
        .get(&struct_sym)
        .map_or(&[][..], Vec::as_slice);
    let supplied = supplied_struct_fields(order, args);
    order.iter().any(|f| {
        impure.contains(f)
            && !supplied.contains(f)
            && index.arrow_fields.contains(&(struct_sym, *f))
    })
}

pub(super) fn has_omitted_record_impure_arrow_default(
    index: &ErasedIndex,
    struct_sym: SymId,
    fields: &[RecordField],
) -> bool {
    let Some(impure) = index.impure_struct_defaults.get(&struct_sym) else {
        return false;
    };
    let order = index
        .struct_field_order
        .get(&struct_sym)
        .map_or(&[][..], Vec::as_slice);
    order.iter().any(|f| {
        impure.contains(f)
            && !fields.iter().any(|rf| rf.name == *f)
            && index.arrow_fields.contains(&(struct_sym, *f))
    })
}

/// Resolves chained top-level function type aliases and arrow-bearing struct
/// types in `O(V + E)` via reverse-dependency worklist, regardless of
/// declaration order, and populates per-field arrow metadata.
pub(in super::super) fn resolve_fn_type_aliases(
    ast: &AstArena,
    index: &mut ErasedIndex,
    aliases: &[(SymId, TypeId)],
    struct_fields: &[(SymId, SymId, TypeId)],
) {
    let mut rev_deps: FastHashMap<SymId, Vec<SymId>> = FastHashMap::default();
    let mut work: Vec<SymId> = Vec::new();
    let mut direct_refs: Vec<SymId> = Vec::new();
    for &(owner, ty_id) in aliases {
        direct_refs.clear();
        if collect_type_arrow_deps(ast, ty_id, &mut direct_refs) {
            if index.fn_type_aliases.insert(owner) {
                work.push(owner);
            }
        } else {
            for &dep in &direct_refs {
                rev_deps.entry(dep).or_default().push(owner);
            }
        }
    }
    for &(struct_name, field_name, field_ty) in struct_fields {
        index
            .struct_declared_fields
            .insert((struct_name, field_name));
        direct_refs.clear();
        if collect_type_arrow_deps(ast, field_ty, &mut direct_refs) {
            if index.fn_type_aliases.insert(struct_name) {
                work.push(struct_name);
            }
        } else {
            for &dep in &direct_refs {
                rev_deps.entry(dep).or_default().push(struct_name);
            }
        }
    }
    while let Some(sym) = work.pop() {
        if let Some(dependents) = rev_deps.get(&sym) {
            for &dep in dependents {
                if index.fn_type_aliases.insert(dep) {
                    work.push(dep);
                }
            }
        }
    }
    for &(struct_name, field_name, field_ty) in struct_fields {
        if type_contains_arrow(ast, index, field_ty) {
            index.arrow_fields.insert((struct_name, field_name));
        }
    }
}

fn collect_type_arrow_deps(ast: &AstArena, root: TypeId, refs: &mut Vec<SymId>) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Arrow { .. } => return true,
            Type::Name(path) => refs.extend(path.last().copied()),
            Type::Apply { path, args } => {
                refs.extend(path.last().copied());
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

pub(super) fn step_branch_origin(expr: &Expr, kids: &mut Vec<ExprId>) -> CallableOrigin {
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
        Expr::Match { arms, .. } => kids.extend(arms.iter().map(|a| a.body)),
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
