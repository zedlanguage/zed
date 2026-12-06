//! Strictly `O(|AST| + V + E)` SCC pre-pass discovering Form 0 (functionally
//! empty) callables before body checking so forward-declared, nested local,
//! overloaded, `loop`-bodied, and mutually recursive effect-only helpers are
//! recognized as statement-only calls.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt, analyze_loop_syntax, primed_base_name,
};

use crate::effects::{
    is_builtin_or_unresolved_callee, is_builtin_write_sink_name, push_non_block_children,
    push_stmt_body_exprs,
};
use crate::env::TypeEnv;

struct PrepassIndex {
    candidates: Vec<(DefId, ExprId)>,
    def_to_idx: FastHashMap<DefId, u32>,
    method_defs_by_name: FastHashMap<SymId, Vec<u32>>,
}

/// Marks every top-level and nested function/method whose body is Form 0
/// in `env.blocks.empty_defs` in strictly `O(|AST| + V + E)`.
pub(crate) fn precollect_empty_callables(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let idx = collect_callable_candidates(ast, top_decls, resolved);
    if idx.candidates.is_empty() {
        return;
    }
    let mut non_empty = vec![false; idx.candidates.len()];
    let mut g = DiGraphBuilder::with_nodes(idx.candidates.len());
    for (i, &(_, body)) in idx.candidates.iter().enumerate() {
        let u = DsNodeId(u32::try_from(i).unwrap_or(u32::MAX));
        if !scan_empty_candidate_body(ast, resolved, interner, &idx, u, body, &mut g) {
            non_empty[i] = true;
        }
    }
    let graph = g.build();
    let sccs = tarjan_scc(&graph);
    for comp in &sccs.components {
        let any = comp.iter().any(|&u| {
            non_empty[u.index()] || graph.successors(u).iter().any(|&s| non_empty[s.index()])
        });
        if any {
            for &u in comp {
                non_empty[u.index()] = true;
            }
        }
    }
    for (i, &(def_id, _)) in idx.candidates.iter().enumerate() {
        if !non_empty[i] {
            env.blocks.empty_defs.insert(def_id);
        }
    }
}

fn collect_callable_candidates(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> PrepassIndex {
    let mut decl_work: Vec<DeclId> = top_decls.to_vec();
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut idx = PrepassIndex {
        candidates: Vec::new(),
        def_to_idx: FastHashMap::default(),
        method_defs_by_name: FastHashMap::default(),
    };
    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some(did) = decl_work.pop() {
            collect_decl_candidate(ast, resolved, did, &mut idx, &mut expr_work);
        }
        while let Some(eid) = expr_work.pop() {
            collect_expr_nested_decls(ast, eid, &mut decl_work, &mut expr_work);
        }
    }
    idx
}

fn collect_decl_candidate(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    mut did: DeclId,
    idx: &mut PrepassIndex,
    expr_work: &mut Vec<ExprId>,
) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            if let Some(def_id) = resolved.decl_def(did) {
                let cidx = u32::try_from(idx.candidates.len()).unwrap_or(u32::MAX);
                idx.candidates.push((def_id, *body));
                idx.def_to_idx.insert(def_id, cidx);
                if let Some(Decl::Method { name, .. }) = ast.decl(did) {
                    idx.method_defs_by_name.entry(*name).or_default().push(cidx);
                }
            }
            for p in params {
                if let Some(d) = p.default {
                    expr_work.push(d);
                }
            }
            expr_work.push(*body);
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. }) => {
            expr_work.push(*value);
        }
        Some(Decl::Push { target, value }) => {
            expr_work.push(*value);
            expr_work.extend(target.keys.iter().copied());
        }
        _ => {}
    }
}

fn collect_expr_nested_decls(
    ast: &AstArena,
    eid: ExprId,
    decl_work: &mut Vec<DeclId>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            for p in params {
                if let Some(d) = p.default {
                    expr_work.push(d);
                }
            }
            expr_work.push(*body);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_work.push(*t);
            }
            for &sid in stmts {
                if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                    decl_work.push(*did);
                } else {
                    push_stmt_body_exprs(ast, sid, expr_work);
                }
            }
        }
        _ => push_non_block_children(expr, expr_work),
    }
}

fn scan_empty_candidate_body(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    idx: &PrepassIndex,
    owner: DsNodeId,
    root: ExprId,
    g: &mut DiGraphBuilder,
) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match ast.expr(eid) {
            Some(Expr::Block { stmts, tail }) => {
                if let Some(t) = tail
                    && !check_stmt_only_dep(ast, resolved, interner, idx, owner, *t, &mut stack, g)
                {
                    return false;
                }
                if !scan_empty_block_stmts(
                    ast, resolved, interner, idx, owner, stmts, &mut stack, g,
                ) {
                    return false;
                }
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                stack.push(*then_branch);
                if let Some(eb) = else_branch {
                    stack.push(*eb);
                }
            }
            Some(Expr::Match { arms, .. }) => {
                if arms.is_empty() {
                    return false;
                }
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            Some(Expr::For { body, .. }) => stack.push(*body),
            Some(Expr::Loop { body, .. }) => {
                let summary = analyze_loop_syntax(ast, interner, eid);
                let local_hidden: FastHashSet<SymId> =
                    summary.local_hidden.iter().copied().collect();
                let has_exposed = summary.gen_vars.iter().any(|gv| !local_hidden.contains(gv))
                    || summary.step_locals.iter().any(|sl| !sl.local);
                if has_exposed {
                    return false;
                }
                stack.push(*body);
            }
            _ => return false,
        }
    }
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "statement emptiness scanner threads ast, resolution, interner, candidate index, owner, stmts, stack, and graph"
)]
fn scan_empty_block_stmts(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    idx: &PrepassIndex,
    owner: DsNodeId,
    stmts: &[zed_syntax::ast::StmtId],
    stack: &mut Vec<ExprId>,
    g: &mut DiGraphBuilder,
) -> bool {
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Bind {
                local: false,
                targets,
                ..
            }) => {
                let exposed = targets.iter().any(|t| {
                    matches!(t, BindTarget::Name(s) if primed_base_name(interner, *s).is_none())
                });
                if exposed {
                    return false;
                }
            }
            Some(Stmt::Return(_) | Stmt::IndexedDef { .. }) => return false,
            Some(Stmt::Expr(e)) => {
                if !check_stmt_only_dep(ast, resolved, interner, idx, owner, *e, stack, g) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "empty-candidate dependency checker threads ast, resolution, interner, candidate index, owner, expr, stack, and graph"
)]
fn check_stmt_only_dep(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    idx: &PrepassIndex,
    owner: DsNodeId,
    eid: ExprId,
    stack: &mut Vec<ExprId>,
    g: &mut DiGraphBuilder,
) -> bool {
    match ast.expr(eid) {
        Some(
            Expr::Block { .. }
            | Expr::If { .. }
            | Expr::Match { .. }
            | Expr::For { .. }
            | Expr::Loop { .. },
        ) => {
            stack.push(eid);
            true
        }
        Some(Expr::MutMethodCall { .. }) => true,
        Some(Expr::Call { callee, .. }) => {
            check_call_stmt_only_dep(ast, resolved, interner, idx, owner, *callee, g)
        }
        Some(Expr::MethodCall { method, .. }) => {
            if let Some(cands) = idx.method_defs_by_name.get(method)
                && !cands.is_empty()
            {
                for &dst in cands {
                    g.add_edge(owner, DsNodeId(dst));
                }
                return true;
            }
            interner
                .resolve(*method)
                .is_some_and(|m| is_builtin_write_sink_name(m) || matches!(m, "send" | "emit"))
        }
        _ => false,
    }
}

fn check_call_stmt_only_dep(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    idx: &PrepassIndex,
    owner: DsNodeId,
    callee: ExprId,
    g: &mut DiGraphBuilder,
) -> bool {
    match resolved.expr_resolution(callee) {
        Some(Resolution::Single(d)) => {
            if let Some(&dst) = idx.def_to_idx.get(d) {
                g.add_edge(owner, DsNodeId(dst));
                return true;
            }
            if !is_builtin_or_unresolved_callee(resolved, callee) {
                return false;
            }
        }
        Some(Resolution::Overload(set_id)) => {
            let cands = resolved.overload_candidates(*set_id);
            if !cands.is_empty() && cands.iter().all(|d| idx.def_to_idx.contains_key(d)) {
                for &d in cands {
                    if let Some(&dst) = idx.def_to_idx.get(&d) {
                        g.add_edge(owner, DsNodeId(dst));
                    }
                }
                return true;
            }
            return false;
        }
        None | Some(Resolution::Error) => {}
        Some(Resolution::Ufcs { .. } | Resolution::UnitQual(_)) => return false,
    }
    matches!(ast.expr(callee), Some(Expr::Name(s)) if interner
        .resolve(*s)
        .is_some_and(|n| is_builtin_write_sink_name(n) || n == "emit"))
}

/// Strictly iterative Form-0 fallback for expressions not yet classified by
/// `finish_uniform_block` during main SCC checking (such as top-level
/// `Decl::IndexedDef` and boundary key expressions checked in the post-pass).
pub(super) fn is_unclassified_empty_expr(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
) -> bool {
    let mut stack = vec![root];
    let mut saw_block = false;
    while let Some(eid) = stack.pop() {
        match ast.expr(eid) {
            Some(Expr::Block { stmts, tail }) => {
                saw_block = true;
                stack.extend(*tail);
                if !push_unclassified_empty_stmts(ast, interner, stmts, &mut stack) {
                    return false;
                }
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                stack.push(*then_branch);
                stack.extend(*else_branch);
            }
            Some(Expr::Match { arms, .. }) if !arms.is_empty() => {
                stack.extend(arms.iter().map(|a| a.body));
            }
            Some(Expr::For { body, .. }) => stack.push(*body),
            Some(Expr::Call { callee, .. })
                if is_known_empty_call(env, ast, resolved, interner, *callee) => {}
            _ => return false,
        }
    }
    saw_block
}

fn push_unclassified_empty_stmts(
    ast: &AstArena,
    interner: &Interner,
    stmts: &[zed_syntax::ast::StmtId],
    stack: &mut Vec<ExprId>,
) -> bool {
    let has_exposed = |targets: &[BindTarget]| {
        targets
            .iter()
            .any(|t| matches!(t, BindTarget::Name(s) if primed_base_name(interner, *s).is_none()))
    };
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Bind {
                local: false,
                targets,
                ..
            }) if has_exposed(targets) => return false,
            Some(Stmt::Return(_) | Stmt::IndexedDef { .. }) => return false,
            Some(Stmt::Expr(e)) => stack.push(*e),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                    did = *decl;
                }
                if let Some(Decl::Bind {
                    local: false,
                    targets,
                    ..
                }) = ast.decl(did)
                    && has_exposed(targets)
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn is_known_empty_call(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    callee: ExprId,
) -> bool {
    match resolved.expr_resolution(callee) {
        Some(Resolution::Single(d)) if env.blocks.empty_defs.contains(d) => return true,
        Some(Resolution::Overload(set_id)) => {
            let cands = resolved.overload_candidates(*set_id);
            return !cands.is_empty() && cands.iter().all(|d| env.blocks.empty_defs.contains(d));
        }
        _ => {}
    }
    is_builtin_or_unresolved_callee(resolved, callee)
        && matches!(ast.expr(callee), Some(Expr::Name(s)) if interner
            .resolve(*s)
            .is_some_and(|n| is_builtin_write_sink_name(n) || n == "emit"))
}
