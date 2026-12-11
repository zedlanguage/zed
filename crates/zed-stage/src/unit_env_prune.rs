//! Dead-arm and built-in collection/remap resolve-error pruning plus pruned
//! `AstArena` synthesis for `PreSpecZir` / `KernelOracle` elaboration.

use zed_check::TypedUnit;
use zed_check::cone::KnownFacts;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{ResolveError, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId, PatId, Stmt, StmtId, TypeId as AstTypeId};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::purity::is_expr_syntactically_pure;

const BUILTIN_COLL_METHODS: &[&str] = &[
    "push",
    "pop",
    "set",
    "slice",
    "get",
    "remove",
    "contains",
    "insert",
    "union",
    "inter",
    "diff",
    "concat",
    "len",
    "count",
    "keys",
    "values",
    "rekey",
    "reindex",
    "inverse",
    "image",
    "group",
    "where",
    "whereTop",
    "discard",
    "discardTopDown",
    "map",
];

const BUILTIN_COLL_FIELDS: &[&str] = &["len", "count", "keys", "values", "inverse", "image"];

/// Returns `true` when block statement `sid` requires residualization in `eval_r1`
/// (multi-target/record destructuring, or an exposed binding in a Form 2 tail-less block).
pub(crate) fn block_stmt_is_nonstatic(ast: &AstArena, sid: StmtId, no_tail: bool) -> bool {
    let exposes = ast.stmt_dot_meta(sid).is_some_and(|m| m.any_exposed())
        || matches!(ast.stmt(sid), Some(Stmt::Bind { local: false, .. }));
    if no_tail && ast.syntax_mode() == zed_syntax::SyntaxMode::DotAssign && exposes {
        return true;
    }
    let Some(Stmt::Bind { targets, .. }) = ast.stmt(sid) else {
        return false;
    };
    let is_rec = ast
        .stmt_dot_meta(sid)
        .is_some_and(|m| matches!(m.destruct, zed_syntax::BindDestructShape::Record { .. }));
    targets.len() != 1 || is_rec
}

/// Prunes `ResolveError::UnresolvedName` entries that either were accepted by
/// `zed-check` as built-in collection/remap operations or lie strictly inside a
/// dead branch arm pruned by `GuardSelect`.
pub(crate) fn prune_resolved_builtin_method_errors(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
    pruned_dead_exprs: &[ExprId],
    resolved: &mut ResolvedUnit,
) {
    if resolved.errors.is_empty() {
        return;
    }
    zed_check::elab::prune_uniform_excused_resolve_errors(ast, typed, interner, resolved);
    let dead_spans: Vec<Span> = pruned_dead_exprs
        .iter()
        .filter_map(|&e| ast.expr_span(e))
        .collect();
    let err_spans: FastHashSet<Span> = resolved
        .errors
        .iter()
        .filter_map(|e| match e {
            ResolveError::UnresolvedName { span, .. } => Some(*span),
            _ => None,
        })
        .collect();
    if err_spans.is_empty() {
        return;
    }
    let ok_spans = collect_resolved_builtin_spans(ast, typed, interner, &err_spans);
    resolved.errors.retain(|e| {
        let ResolveError::UnresolvedName { span, .. } = e else {
            return true;
        };
        if ok_spans.contains(span) || zed_check::r7_env::is_resolved_builtin_span(typed, *span) {
            return false;
        }
        !dead_spans.iter().any(|ds| span_contains(*ds, *span))
    });
}

fn span_contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
}

fn collect_resolved_builtin_spans(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
    err_spans: &FastHashSet<Span>,
) -> FastHashSet<Span> {
    let mut ok_spans: FastHashSet<Span> = FastHashSet::default();
    for (raw_id, _) in typed.expr_types.iter() {
        let eid = ExprId(raw_id);
        let Some(span) = ast.expr_span(eid) else {
            continue;
        };
        if typed.remap_plan(eid).is_some()
            || zed_check::r7_env::is_resolved_builtin_span(typed, span)
        {
            if err_spans.contains(&span) {
                ok_spans.insert(span);
            }
            continue;
        }
        if !err_spans.contains(&span) {
            continue;
        }
        let (recv, sym, allowed) = match ast.expr(eid) {
            Some(Expr::MethodCall {
                receiver, method, ..
            }) => (*receiver, *method, BUILTIN_COLL_METHODS),
            Some(
                Expr::Field {
                    receiver, field, ..
                }
                | Expr::SafeField {
                    receiver, field, ..
                },
            ) => (*receiver, *field, BUILTIN_COLL_FIELDS),
            _ => continue,
        };
        if typed
            .expr_type(recv)
            .is_some_and(|rty| type_contains_collection(&typed.arena, rty))
            && interner.resolve(sym).is_some_and(|n| allowed.contains(&n))
        {
            ok_spans.insert(span);
        }
    }
    ok_spans
}

/// Builds a cloned [`AstArena`] preserving every existing AST handle index
/// (`ExprId`, `StmtId`, `DeclId`, `TypeId`, `PatId`) while replacing each
/// statically decided `GuardSelect` `Expr::If` with its single live branch so
/// unchecked dead arms are never traversed during ZIR or kernel elaboration.
pub(crate) fn build_pruned_ast_for_elab(
    ast: &AstArena,
    pruned_if_arms: &FastHashMap<ExprId, bool>,
    known: &KnownFacts,
    typed: &TypedUnit,
) -> Option<AstArena> {
    if pruned_if_arms.is_empty() {
        return None;
    }
    let mut out = AstArena::new();
    out.set_syntax_mode(ast.syntax_mode());
    let mut extra_exprs: Vec<(Expr, Span)> = Vec::new();
    let mut extra_stmts: Vec<(Stmt, Span)> = Vec::new();
    let base_expr_count = ast.expr_count();
    let base_stmt_count = ast.stmt_count();

    for i in 0..base_expr_count {
        let eid = ExprId(i as u32);
        let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Some(&take_then) = pruned_if_arms.get(&eid)
            && let Expr::If {
                cond,
                then_branch,
                else_branch,
            } = expr
        {
            let tail = if take_then {
                Some(*then_branch)
            } else {
                *else_branch
            };
            if cond_may_bubble_atom(*cond, known, typed) {
                let replacement = if let Some(live) = tail {
                    Expr::If {
                        cond: *cond,
                        then_branch: live,
                        else_branch: Some(live),
                    }
                } else {
                    let unit_id = ExprId((base_expr_count + extra_exprs.len()) as u32);
                    extra_exprs.push((Expr::Tuple(Vec::new()), span));
                    Expr::If {
                        cond: *cond,
                        then_branch: unit_id,
                        else_branch: None,
                    }
                };
                let _ = out.alloc_expr(replacement, span);
            } else {
                let stmts = if cond_is_impure_runtime(ast, *cond, known) {
                    let sid = StmtId((base_stmt_count + extra_stmts.len()) as u32);
                    let cspan = ast.expr_span(*cond).unwrap_or(span);
                    extra_stmts.push((Stmt::Expr(*cond), cspan));
                    vec![sid]
                } else {
                    Vec::new()
                };
                let _ = out.alloc_expr(Expr::Block { stmts, tail }, span);
            }
        } else {
            let new_id = out.alloc_expr(expr.clone(), span);
            out.set_if_style(new_id, ast.if_style(eid));
        }
    }
    for (expr, span) in extra_exprs {
        let _ = out.alloc_expr(expr, span);
    }
    copy_non_expr_arenas(ast, &mut out, extra_stmts);
    Some(out)
}

fn copy_non_expr_arenas(ast: &AstArena, out: &mut AstArena, extra_stmts: Vec<(Stmt, Span)>) {
    for i in 0..ast.type_count() {
        let tid = AstTypeId(i as u32);
        if let Some(ty) = ast.ty(tid) {
            let _ = out.alloc_type(
                ty.clone(),
                ast.type_span(tid).unwrap_or_else(Span::synthetic),
            );
        }
    }
    for i in 0..ast.pat_count() {
        let pid = PatId(i as u32);
        if let Some(pat) = ast.pat(pid) {
            let _ = out.alloc_pat(
                pat.clone(),
                ast.pat_span(pid).unwrap_or_else(Span::synthetic),
            );
        }
    }
    for i in 0..ast.stmt_count() {
        let sid = StmtId(i as u32);
        if let Some(stmt) = ast.stmt(sid) {
            let new_sid = out.alloc_stmt(
                stmt.clone(),
                ast.stmt_span(sid).unwrap_or_else(Span::synthetic),
            );
            if let Some(meta) = ast.stmt_dot_meta(sid) {
                out.set_stmt_dot_meta(new_sid, meta.clone());
            }
        }
    }
    for (stmt, span) in extra_stmts {
        let _ = out.alloc_stmt(stmt, span);
    }
    for i in 0..ast.decl_count() {
        let did = DeclId(i as u32);
        if let Some(decl) = ast.decl(did) {
            let new_id = out.alloc_decl(
                decl.clone(),
                ast.decl_span(did).unwrap_or_else(Span::synthetic),
            );
            if let Some(annot) = ast.import_pin_annot(did) {
                out.set_import_pin_annot(new_id, annot);
            }
            if let Some(meta) = ast.decl_dot_meta(did) {
                out.set_decl_dot_meta(new_id, meta.clone());
            }
        }
    }
}

fn cond_may_bubble_atom(cond: ExprId, known: &KnownFacts, typed: &TypedUnit) -> bool {
    !known.const_exprs.contains_key(&cond.0)
        && typed
            .expr_type(cond)
            .is_some_and(|cty| type_may_contain_atoms(&typed.arena, cty))
}

fn cond_is_impure_runtime(ast: &AstArena, cond: ExprId, known: &KnownFacts) -> bool {
    !known.const_exprs.contains_key(&cond.0) && !is_expr_syntactically_pure(ast, cond)
}

fn type_may_contain_atoms(arena: &TypeArena, root: TypeId) -> bool {
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if !visited.insert(tid) {
            continue;
        }
        match arena.get(tid) {
            Some(
                TypeNode::Atom(_)
                | TypeNode::AtomPayload { .. }
                | TypeNode::AnyAtom
                | TypeNode::Any
                | TypeNode::Neg(_),
            ) => return true,
            Some(TypeNode::Union(xs) | TypeNode::Inter(xs)) => stack.extend(xs.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    false
}

pub(crate) fn type_contains_collection(arena: &TypeArena, root: TypeId) -> bool {
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if !visited.insert(tid) {
            continue;
        }
        match arena.get(tid) {
            Some(
                TypeNode::Array { .. }
                | TypeNode::Morphism { .. }
                | TypeNode::Set(_)
                | TypeNode::Bytes
                | TypeNode::Range { .. },
            ) => return true,
            Some(TypeNode::Union(xs) | TypeNode::Inter(xs)) => stack.extend(xs.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use zed_check::check_unit;
    use zed_intern::Interner;
    use zed_resolve::{Namespace, PreludeConfig, ResolveError, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::ast::Decl;
    use zed_syntax::parse_module;

    use super::*;

    #[test]
    fn prunes_builtin_method_field_and_remap_errors_and_preserves_impure_conds() {
        let mut interner = Interner::new();
        let src = "\
f(xs: [int], m: Map(int, int)) -> int = {
    a = xs.push(1);
    b = m.rekey(k -> k);
    c = rekey(m, k -> k);
    d = m.inverse;
    e = m.len;
    len(a) + len(b) + len(c) + len(d) + e
};
";
        let parsed = parse_module(FileId(91), src, &mut interner);
        let prelude = PreludeConfig::standard(&mut interner);
        let mut resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            None,
        );

        let dummy_name = interner.intern("rekey");
        for i in 0..parsed.arena.expr_count() {
            let eid = ExprId(i as u32);
            if let Some(sp) = parsed.arena.expr_span(eid)
                && matches!(
                    parsed.arena.expr(eid),
                    Some(Expr::MethodCall { .. } | Expr::Field { .. } | Expr::Call { .. })
                )
            {
                resolved.errors.push(ResolveError::UnresolvedName {
                    name: dummy_name,
                    namespace: Namespace::Value,
                    span: sp,
                    suggestions: Vec::new(),
                });
                if let Some(Expr::Call { callee, .. }) = parsed.arena.expr(eid)
                    && let Some(csp) = parsed.arena.expr_span(*callee)
                {
                    resolved.errors.push(ResolveError::UnresolvedName {
                        name: dummy_name,
                        namespace: Namespace::Value,
                        span: csp,
                        suggestions: Vec::new(),
                    });
                }
            }
        }
        resolved.errors.push(ResolveError::DuplicateDef {
            name: dummy_name,
            namespace: Namespace::Value,
            first: Span::synthetic(),
            second: Span::synthetic(),
        });
        let err_spans: FastHashSet<Span> = resolved
            .errors
            .iter()
            .filter_map(|e| match e {
                ResolveError::UnresolvedName { span, .. } => Some(*span),
                _ => None,
            })
            .collect();
        let ok = collect_resolved_builtin_spans(&parsed.arena, &typed, &interner, &err_spans);
        assert!(!ok.is_empty());
        prune_resolved_builtin_method_errors(&parsed.arena, &typed, &interner, &[], &mut resolved);
        assert!(
            resolved
                .errors
                .iter()
                .any(|e| matches!(e, ResolveError::DuplicateDef { .. }))
        );

        let mut arena = AstArena::new();
        let sp = Span::synthetic();
        let c_impure = arena.alloc_expr(Expr::Tuple(vec![]), sp);
        let c_atom = arena.alloc_expr(Expr::Bool(true), sp);
        let t_expr = arena.alloc_expr(Expr::Bool(true), sp);
        let e_expr = arena.alloc_expr(Expr::Bool(false), sp);
        let if_imp = arena.alloc_expr(
            Expr::If {
                cond: c_impure,
                then_branch: t_expr,
                else_branch: Some(e_expr),
            },
            sp,
        );
        let if_atom = arena.alloc_expr(
            Expr::If {
                cond: c_atom,
                then_branch: t_expr,
                else_branch: Some(e_expr),
            },
            sp,
        );
        let if_atom_unit = arena.alloc_expr(
            Expr::If {
                cond: c_atom,
                then_branch: t_expr,
                else_branch: None,
            },
            sp,
        );
        let decl_id = arena.alloc_decl(Decl::Expr(if_imp), sp);
        arena.set_import_pin_annot(decl_id, dummy_name);
        let err_sym = interner.intern("e");
        let err_atom = typed.arena.atom(err_sym);
        let payload_atom = typed.arena.atom_payload(err_sym, typed.arena.int_ty);
        let neg_int = typed.arena.neg(typed.arena.int_ty);
        let u_ty = typed.arena.union(vec![typed.arena.bool_ty, err_atom]);
        let i_ty = typed.arena.inter(vec![u_ty, typed.arena.any]);
        let d_ty = typed.arena.intern(TypeNode::Diff(i_ty, typed.arena.int_ty));
        let dup_u = typed.arena.intern(TypeNode::Union(
            vec![typed.arena.int_ty, typed.arena.int_ty].into_boxed_slice(),
        ));
        assert!(!type_may_contain_atoms(&typed.arena, dup_u));
        assert!(type_may_contain_atoms(&typed.arena, payload_atom));
        assert!(type_may_contain_atoms(&typed.arena, typed.arena.any_atom));
        assert!(type_may_contain_atoms(&typed.arena, neg_int));
        typed.expr_types.insert(c_atom.0, d_ty);
        assert!(type_may_contain_atoms(&typed.arena, d_ty));
        let mut pruned = FastHashMap::default();
        pruned.insert(if_imp, true);
        pruned.insert(if_atom, false);
        pruned.insert(if_atom_unit, false);
        let out = build_pruned_ast_for_elab(&arena, &pruned, &KnownFacts::default(), &typed)
            .expect("pruned arena");
        assert_eq!(out.stmt_count(), 1);
        assert!(matches!(out.expr(if_atom), Some(Expr::If { .. })));
        assert!(matches!(
            out.expr(if_atom_unit),
            Some(Expr::If {
                else_branch: None,
                ..
            })
        ));
        assert_eq!(out.import_pin_annot(decl_id), Some(dummy_name));
    }
}
