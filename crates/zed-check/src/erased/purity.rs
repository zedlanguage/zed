//! Strictly iterative `O(V + E)` transitive purity analysis for `@erased`
//! specification expressions (`design/04-06 §5`).
//!
//! Computes the transitive closure of top-level functions, methods, and bindings
//! that directly or transitively perform external reads/writes (`<-` port pushes,
//! mutating `*.method` calls, or external I/O builtins) so `@erased` bodies
//! fail closed on impure user helpers as well as direct builtins.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget,
    PushTarget, Stmt, StmtId,
};

use crate::effects::{is_builtin_write_sink_name, push_non_block_children, push_stmt_body_exprs};

/// Returns `true` iff `sym` names an external-effect built-in (`readsExternal`
/// or `writesExternal`) forbidden inside `@erased` specification expressions.
pub(super) fn is_builtin_impure_name(interner: &Interner, sym: SymId) -> bool {
    let name = interner.resolve(sym).unwrap_or("");
    if is_builtin_write_sink_name(name) {
        return true;
    }
    matches!(
        name,
        "readPort"
            | "writePort"
            | "send"
            | "recv"
            | "randomBytes"
            | "rand"
            | "random"
            | "envVar"
            | "getEnv"
            | "now"
            | "wallTime"
            | "systemZone"
            | "clock"
            | "monoTime"
            | "instant"
            | "readFile"
            | "readDir"
            | "storeRead"
            | "storeGet"
            | "spawn"
            | "run"
            | "connect"
            | "listen"
    )
}

fn is_primed_loop_push(target: &PushTarget, interner: &Interner) -> bool {
    target.port.is_none()
        && target.path.len() == 1
        && target
            .path
            .first()
            .and_then(|&s| interner.resolve(s))
            .is_some_and(|n| n.ends_with('\''))
}

fn extract_top_decl_roots(ast: &AstArena, raw_id: DeclId) -> Option<(Vec<SymId>, Vec<ExprId>)> {
    let mut cur = raw_id;
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
        cur = *decl;
    }
    match ast.decl(cur) {
        Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) => {
            let mut rs = Vec::with_capacity(params.len() + 1);
            rs.push(*body);
            for p in params {
                if let Some(def) = p.default {
                    rs.push(def);
                }
            }
            Some((vec![*name], rs))
        }
        Some(Decl::Bind { targets, value, .. }) => {
            let syms: Vec<SymId> = targets
                .iter()
                .filter_map(|t| match t {
                    BindTarget::Name(s) => Some(*s),
                    _ => None,
                })
                .collect();
            (!syms.is_empty()).then(|| (syms, vec![*value]))
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            let mut rs = vec![*value];
            push_indexed_def_exprs(keys, boundaries, &mut rs);
            Some((vec![*name], rs))
        }
        _ => None,
    }
}

/// Computes all top-level callable and binding names in `top_decls` that
/// directly or transitively perform external effects in `O(V + E)` time.
pub(super) fn collect_impure_callables(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> FastHashSet<SymId> {
    let mut impure: FastHashSet<SymId> = FastHashSet::default();
    let mut callers_of: FastHashMap<SymId, Vec<SymId>> = FastHashMap::default();
    let mut worklist: Vec<SymId> = Vec::new();
    let mut expr_stack: Vec<ExprId> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();

    for &raw_id in top_decls {
        let Some((owner_syms, roots)) = extract_top_decl_roots(ast, raw_id) else {
            continue;
        };
        let direct = scan_body_effects(
            ast,
            interner,
            &roots,
            &owner_syms,
            &mut callers_of,
            &mut expr_stack,
            &mut kids,
        );
        if direct {
            for sym in owner_syms {
                if impure.insert(sym) {
                    worklist.push(sym);
                }
            }
        }
    }

    while let Some(callee) = worklist.pop() {
        if let Some(callers) = callers_of.get(&callee) {
            for &caller in callers {
                if impure.insert(caller) {
                    worklist.push(caller);
                }
            }
        }
    }
    impure
}

fn push_indexed_key_exprs(keys: &[IndexKey], out: &mut Vec<ExprId>) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
}

fn push_indexed_def_exprs(keys: &[IndexKey], boundaries: &[BoundaryItem], out: &mut Vec<ExprId>) {
    push_indexed_key_exprs(keys, out);
    for b in boundaries {
        push_indexed_key_exprs(&b.keys, out);
        out.push(b.value);
    }
}

fn collect_stmt_purity(
    ast: &AstArena,
    sid: StmtId,
    interner: &Interner,
    out: &mut Vec<ExprId>,
    direct_impure: &mut bool,
) {
    match ast.stmt(sid) {
        Some(Stmt::Push { target, .. }) if !is_primed_loop_push(target, interner) => {
            *direct_impure = true;
        }
        Some(Stmt::Initial {
            target: InitTarget::Indexed { keys, .. } | InitTarget::FrameBoundary { keys, .. },
            ..
        }) => push_indexed_key_exprs(keys, out),
        Some(Stmt::IndexedDef {
            keys, boundaries, ..
        }) => push_indexed_def_exprs(keys, boundaries, out),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
                cur = *decl;
            }
            match ast.decl(cur) {
                Some(Decl::Push { target, .. }) if !is_primed_loop_push(target, interner) => {
                    *direct_impure = true;
                }
                Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                    out.push(*body);
                    for p in params {
                        if let Some(def) = p.default {
                            out.push(def);
                        }
                    }
                }
                Some(Decl::IndexedDef {
                    keys, boundaries, ..
                }) => push_indexed_def_exprs(keys, boundaries, out),
                _ => {}
            }
        }
        _ => {}
    }
    push_stmt_body_exprs(ast, sid, out);
}

fn scan_body_effects(
    ast: &AstArena,
    interner: &Interner,
    roots: &[ExprId],
    owners: &[SymId],
    callers_of: &mut FastHashMap<SymId, Vec<SymId>>,
    stack: &mut Vec<ExprId>,
    kids: &mut Vec<ExprId>,
) -> bool {
    let mut direct_impure = false;
    stack.clear();
    stack.extend(roots.iter().copied());
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Call { callee, .. } => {
                if let Some(Expr::Name(sym)) = ast.expr(*callee) {
                    record_callee_or_impure(interner, *sym, owners, callers_of, &mut direct_impure);
                }
            }
            Expr::MethodCall { method, .. } => {
                record_callee_or_impure(interner, *method, owners, callers_of, &mut direct_impure);
            }
            Expr::InfixCall { op, .. } => {
                record_callee_or_impure(interner, *op, owners, callers_of, &mut direct_impure);
            }
            Expr::MutMethodCall { .. } => direct_impure = true,
            Expr::Lambda { params, body } => {
                stack.push(*body);
                for p in params {
                    if let Some(def) = p.default {
                        stack.push(def);
                    }
                }
                continue;
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    kids.clear();
                    collect_stmt_purity(ast, sid, interner, kids, &mut direct_impure);
                    stack.extend(kids.iter().copied());
                }
                continue;
            }
            _ => {}
        }
        kids.clear();
        push_non_block_children(expr, kids);
        stack.extend(kids.iter().copied());
    }
    direct_impure
}

fn record_callee_or_impure(
    interner: &Interner,
    callee: SymId,
    owners: &[SymId],
    callers_of: &mut FastHashMap<SymId, Vec<SymId>>,
    direct_impure: &mut bool,
) {
    if is_builtin_impure_name(interner, callee) {
        *direct_impure = true;
    } else {
        for &o in owners {
            callers_of.entry(callee).or_default().push(o);
        }
    }
}
