//! Syntactic and transitive purity analysis (`O(V + E)` reverse BFS) for
//! compile-time R1 partial evaluation (`zed-stage`).

use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt, Type, TypeId};
use zed_zir::Purity;

use crate::ast_walk::push_expr_children;

/// Returns `true` when `root` uses only pure R1 syntactic constructs (no port
/// pushes, unsupported statements, or impure forms).
pub(crate) fn is_expr_syntactically_pure(ast: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            return false;
        };
        match expr {
            Expr::Int(_)
            | Expr::Float(_)
            | Expr::Rat(_)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Atom(_)
            | Expr::Name(_) => {}
            Expr::Unary { operand, .. } | Expr::Is { expr: operand, .. } => stack.push(*operand),
            Expr::Binary { lhs, rhs, .. } => stack.extend([*lhs, *rhs]),
            Expr::StringInterp { parts, .. } => {
                stack.extend(parts.iter().filter_map(|p| match *p {
                    zed_syntax::ast::StringPart::Hole(h) => Some(h),
                    zed_syntax::ast::StringPart::Literal(_) => None,
                }));
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.extend([*cond, *then_branch]);
                stack.extend(*else_branch);
            }
            Expr::Call { callee, args } => {
                stack.push(*callee);
                stack.extend(args.iter().filter_map(|a| a.value));
            }
            Expr::Block { stmts, tail } => {
                stack.extend(*tail);
                for &sid in stmts {
                    match ast.stmt(sid) {
                        Some(Stmt::Bind { value, .. } | Stmt::Expr(value)) => stack.push(*value),
                        Some(Stmt::Return(es)) => stack.extend(es.iter().copied()),
                        _ => return false,
                    }
                }
            }
            _ => return false,
        }
    }
    true
}

/// Propagates impurity transitively across call edges in `O(V + E)` via reverse
/// BFS so `foo(x) = impure_fn(x)` is never classified [`Purity::Pure`].
pub(crate) fn propagate_transitive_impurity(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    funcs: &mut FastHashMap<DefId, (DeclId, Vec<SymId>, ExprId)>,
    purity: &mut FastHashMap<DefId, Purity>,
) {
    let mut callers_of: FastHashMap<DefId, Vec<DefId>> = FastHashMap::default();
    let mut worklist: VecDeque<DefId> = VecDeque::new();
    let mut visited: FastHashSet<DefId> = FastHashSet::default();
    let candidates: Vec<(DefId, DeclId, ExprId)> =
        funcs.iter().map(|(&d, &(did, _, b))| (d, did, b)).collect();

    for (fn_def, decl_id, body) in candidates {
        let mut stack = vec![body];
        let mut is_impure = false;
        if let Some(Decl::Function { params, ret_ty, .. } | Decl::Method { params, ret_ty, .. }) =
            ast.decl(decl_id)
        {
            stack.extend(params.iter().filter_map(|p| p.default));
            if let Some(ret_id) = *ret_ty
                && ast_type_contains_atom(ast, ret_id, interner, "stackOverflow")
            {
                is_impure = true;
            }
        }
        while let Some(eid) = stack.pop() {
            match ast.expr(eid) {
                Some(Expr::Call { callee, .. }) => {
                    let res = resolved
                        .expr_resolution(eid)
                        .or_else(|| resolved.expr_resolution(*callee));
                    if !record_call_purity_edges(
                        fn_def,
                        res,
                        resolved,
                        interner,
                        funcs,
                        &mut callers_of,
                    ) {
                        is_impure = true;
                    }
                }
                Some(Expr::StringInterp { .. }) => {
                    if !record_call_purity_edges(
                        fn_def,
                        resolved.expr_resolution(eid),
                        resolved,
                        interner,
                        funcs,
                        &mut callers_of,
                    ) {
                        is_impure = true;
                    }
                }
                _ => {}
            }
            push_expr_children(ast, eid, &mut stack);
        }
        if is_impure && visited.insert(fn_def) {
            worklist.push_back(fn_def);
        }
    }

    while let Some(bad) = worklist.pop_front() {
        purity.insert(bad, Purity::Impure);
        funcs.remove(&bad);
        if let Some(callers) = callers_of.get(&bad) {
            for &caller in callers {
                if visited.insert(caller) {
                    worklist.push_back(caller);
                }
            }
        }
    }
}

fn record_call_purity_edges(
    caller: DefId,
    res: Option<&Resolution>,
    resolved: &ResolvedUnit,
    interner: &Interner,
    funcs: &FastHashMap<DefId, (DeclId, Vec<SymId>, ExprId)>,
    callers_of: &mut FastHashMap<DefId, Vec<DefId>>,
) -> bool {
    let check_target = |callee: DefId, callers: &mut FastHashMap<DefId, Vec<DefId>>| -> bool {
        if funcs.contains_key(&callee) {
            callers.entry(callee).or_default().push(caller);
            true
        } else {
            is_pure_prelude_def(resolved, interner, callee)
        }
    };
    match res {
        Some(Resolution::Single(d)) => check_target(*d, callers_of),
        Some(Resolution::Overload(oid)) => resolved.overloads.get(*oid).is_some_and(|os| {
            !os.candidates.is_empty() && os.candidates.iter().all(|&d| check_target(d, callers_of))
        }),
        _ => false,
    }
}

fn is_pure_prelude_def(resolved: &ResolvedUnit, interner: &Interner, def_id: DefId) -> bool {
    resolved.defs.get(def_id).is_some_and(|info| {
        matches!(info.kind, DefKind::Prelude { is_func: true })
            && matches!(
                interner.resolve(info.name),
                Some("abs" | "min" | "max" | "len" | "Utf8String")
            )
    })
}

fn ast_type_contains_atom(
    ast: &AstArena,
    root: TypeId,
    interner: &Interner,
    atom_name: &str,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(Type::Atom(sym) | Type::AtomApply { name: sym, .. })
                if interner.resolve(*sym) == Some(atom_name) =>
            {
                return true;
            }
            Some(Type::Or(xs) | Type::And(xs) | Type::Tuple(xs)) => {
                stack.extend(xs.iter().copied());
            }
            Some(Type::Record(fields)) => {
                for f in fields {
                    stack.push(f.ty);
                }
            }
            Some(Type::Diff { base, .. }) => stack.push(*base),
            _ => {}
        }
    }
    false
}
