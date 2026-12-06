//! Exhaustive iterative AST traversal helpers for static sequence order
//! soundness: lambda control-flow rejection, callable early-return collection,
//! callback-atom scanning, and closed order-key export validation (`R3-02b2`).

use zed_resolve::{DefId, DefKind, ResolvedUnit};
use zed_syntax::ast::{AstArena, Expr, ExprId, Stmt};
use zed_types::extract_atoms;

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::lattice::SeqOrderFact;

/// Pushes every direct child expression of `expr` within the same callable
/// return scope onto `stack` (100% exhaustive on [`Expr`], skipping nested
/// [`Expr::Lambda`] bodies because `return` inside a lambda targets the lambda).
pub(crate) fn push_expr_children(expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Float(_)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::Name(_)
        | Expr::This
        | Expr::Atom(_)
        | Expr::OpFunc(_)
        | Expr::Error
        | Expr::Lambda { .. }
        | Expr::Block { .. } => {}
        Expr::Unary { operand, .. }
        | Expr::Annotated { expr: operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        } => stack.push(*operand),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => stack.extend([*lhs, *rhs]),
        Expr::Range { start, end, .. } => {
            stack.push(*start);
            stack.extend(end.iter().copied());
        }
        Expr::Tuple(elems)
        | Expr::Array(elems)
        | Expr::ParBool {
            operands: elems, ..
        } => {
            stack.extend(elems.iter().copied());
        }
        Expr::StringInterp { parts, .. } => push_interp_children(parts, stack),
        Expr::Display(d) => push_display_children(d, stack),
        Expr::Call { callee, args } => {
            stack.push(*callee);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => {
            stack.push(*receiver);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::Record(fields) => stack.extend(fields.iter().filter_map(|f| f.value)),
        Expr::With { base, updates } => {
            stack.push(*base);
            stack.extend(updates.iter().map(|u| u.value));
        }
        Expr::If { .. }
        | Expr::Else { .. }
        | Expr::Match { .. }
        | Expr::For { .. }
        | Expr::Loop { .. } => push_ctrl_children(expr, stack),
    }
}

fn push_ctrl_children(expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.extend([*cond, *then_branch]);
            stack.extend(else_branch.iter().copied());
        }
        Expr::Else { expr: base, arms } => {
            stack.push(*base);
            stack.extend(arms.iter().map(|a| a.body));
        }
        Expr::Match { scrutinee, arms } => {
            stack.push(*scrutinee);
            for arm in arms {
                stack.extend(arm.guard.iter().copied());
                stack.push(arm.body);
            }
        }
        Expr::For { gens, guard, body } => {
            stack.extend(gens.iter().map(|g| g.iter));
            stack.extend(guard.iter().copied());
            stack.push(*body);
        }
        Expr::Loop { body, .. } => stack.push(*body),
        _ => {}
    }
}

fn push_interp_children(parts: &[zed_syntax::ast::StringPart], stack: &mut Vec<ExprId>) {
    for p in parts {
        if let zed_syntax::ast::StringPart::Hole(h) = *p {
            stack.push(h);
        }
    }
}

fn push_display_children(d: &zed_syntax::ast::DisplayExpr, stack: &mut Vec<ExprId>) {
    match d {
        zed_syntax::ast::DisplayExpr::Empty => {}
        zed_syntax::ast::DisplayExpr::Set(elems) => stack.extend(elems.iter().copied()),
        zed_syntax::ast::DisplayExpr::Map(entries) => {
            for &(k, v) in entries {
                stack.push(k);
                stack.push(v);
            }
        }
    }
}

/// Returns `true` iff `root` contains any block statement (`Stmt::Return`,
/// `Stmt::Push`, `Stmt::Decl`, discarded `Stmt::Expr`, or `Stmt::Error`) that
/// `witness::extract_key_expr` would ignore or drop.
pub(crate) fn contains_control_or_discarded_stmt(ast: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Block { stmts, tail } = expr {
            for &sid in stmts {
                match ast.stmt(sid) {
                    Some(Stmt::Bind { value, .. }) => stack.push(*value),
                    Some(
                        Stmt::Return(_)
                        | Stmt::Push { .. }
                        | Stmt::Initial { .. }
                        | Stmt::While(_)
                        | Stmt::Until(_)
                        | Stmt::Break
                        | Stmt::IndexedDef { .. }
                        | Stmt::Decl(_)
                        | Stmt::Expr(_)
                        | Stmt::Error,
                    )
                    | None => return true,
                }
            }
            stack.extend(tail.iter().copied());
        } else {
            push_expr_children(expr, &mut stack);
        }
    }
    false
}

/// Iteratively walks every reachable expression in callable `body` (excluding
/// nested lambdas and local declarations) to collect all single-value `return`
/// expressions plus whether any non-single-value `return` was encountered.
pub(crate) fn collect_callable_returns(ast: &AstArena, body: ExprId) -> (Vec<ExprId>, bool) {
    let mut returns = Vec::new();
    let mut has_non_single = false;
    let mut stack = vec![body];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Block { stmts, tail } = expr {
            stack.extend(tail.iter().copied());
            for &sid in stmts {
                match ast.stmt(sid) {
                    Some(Stmt::Return(exprs)) => {
                        if exprs.len() == 1 {
                            returns.push(exprs[0]);
                        } else {
                            has_non_single = true;
                        }
                        stack.extend(exprs.iter().copied());
                    }
                    Some(stmt) => push_stmt_non_return_exprs(stmt, &mut stack),
                    None => {}
                }
            }
        } else {
            push_expr_children(expr, &mut stack);
        }
    }
    (returns, has_non_single)
}

/// Returns `true` iff `key_expr` is a lambda whose body contains any
/// sub-expression whose checked type carries a failure/result atom (e.g.
/// `x -> { _ = 1 div x; x }`).
pub(crate) fn callback_body_has_atoms(env: &mut TypeEnv, ast: &AstArena, key_expr: ExprId) -> bool {
    let Some(Expr::Lambda { body, .. }) = ast.expr(key_expr) else {
        return false;
    };
    let mut stack = vec![*body];
    while let Some(eid) = stack.pop() {
        if let Some(ty) = env.expr_types.get(eid.0).copied()
            && extract_atoms(&mut env.arena, ty) != env.arena.never
        {
            return true;
        }
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Block { stmts, tail } = expr {
            stack.extend(tail.iter().copied());
            for &sid in stmts {
                match ast.stmt(sid) {
                    Some(Stmt::Return(es)) => stack.extend(es.iter().copied()),
                    Some(stmt) => push_stmt_non_return_exprs(stmt, &mut stack),
                    None => {}
                }
            }
        } else {
            push_expr_children(expr, &mut stack);
        }
    }
    false
}

/// Returns `true` iff `root` (including nested blocks, local declarations, and
/// nested capturing lambdas) may reference `(param_sym, param_def)`.
pub(crate) fn expr_uses_param(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    param_sym: zed_intern::SymId,
    param_def: Option<DefId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Name(sym) => {
                if let (Some(pd), Some(ed)) = (
                    param_def,
                    crate::witness::resolved_expr_def(inputs.resolved, eid),
                ) {
                    if pd == ed {
                        return true;
                    }
                } else if *sym == param_sym {
                    return true;
                }
            }
            Expr::Lambda { params, body } => {
                if param_def.is_some() || !params.iter().any(|p| p.name == param_sym) {
                    stack.push(*body);
                }
            }
            Expr::Block { stmts, tail } => {
                stack.extend(tail.iter().copied());
                for &sid in stmts {
                    match inputs.ast.stmt(sid) {
                        Some(Stmt::Return(es)) => stack.extend(es.iter().copied()),
                        Some(Stmt::Decl(_)) => return true,
                        Some(stmt) => push_stmt_non_return_exprs(stmt, &mut stack),
                        None => {}
                    }
                }
            }
            Expr::Call { callee, args } => {
                if args
                    .iter()
                    .any(|a| a.value.is_none() && a.label == Some(param_sym))
                {
                    return true;
                }
                stack.push(*callee);
                stack.extend(args.iter().filter_map(|a| a.value));
            }
            Expr::MethodCall { receiver, args, .. }
            | Expr::MutMethodCall { receiver, args, .. } => {
                if args
                    .iter()
                    .any(|a| a.value.is_none() && a.label == Some(param_sym))
                {
                    return true;
                }
                stack.push(*receiver);
                stack.extend(args.iter().filter_map(|a| a.value));
            }
            _ => push_expr_children(expr, &mut stack),
        }
    }
    false
}

fn push_stmt_non_return_exprs(stmt: &Stmt, stack: &mut Vec<ExprId>) {
    match stmt {
        Stmt::Bind { value: e, .. } | Stmt::While(e) | Stmt::Until(e) | Stmt::Expr(e) => {
            stack.push(*e);
        }
        Stmt::Push { target, value } => {
            stack.extend(target.keys.iter().copied());
            stack.push(*value);
        }
        Stmt::Initial { target, value, .. } => {
            if let zed_syntax::ast::InitTarget::FrameBoundary { keys, .. }
            | zed_syntax::ast::InitTarget::Indexed { keys, .. } = target
            {
                push_index_key_exprs(keys, stack);
            }
            stack.push(*value);
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            push_index_key_exprs(keys, stack);
            stack.push(*value);
            for b in boundaries {
                push_index_key_exprs(&b.keys, stack);
                stack.push(b.value);
            }
        }
        Stmt::Return(_) | Stmt::Break | Stmt::Decl(_) | Stmt::Error => {}
    }
}

fn push_index_key_exprs(keys: &[zed_syntax::ast::IndexKey], stack: &mut Vec<ExprId>) {
    for key in keys {
        match *key {
            zed_syntax::ast::IndexKey::Bound { iter, .. } => stack.push(iter),
            zed_syntax::ast::IndexKey::Expr { expr, .. } => stack.push(expr),
        }
    }
}

/// Returns `true` iff `fact` may be soundly exported as a callable return order
/// summary across arbitrary call sites (i.e., contains no opaque `lambda:`/`expr:`
/// key and no `fn:*#<def>` referencing a callee parameter or non-top-level local).
pub(crate) fn is_exportable_order_fact(resolved: &ResolvedUnit, fact: &SeqOrderFact) -> bool {
    match fact {
        SeqOrderFact::Trivial => true,
        SeqOrderFact::Unknown => false,
        SeqOrderFact::Ordered(rel) => is_closed_canonical_key(resolved, &rel.key_id.canonical),
    }
}

fn is_closed_canonical_key(resolved: &ResolvedUnit, root: &str) -> bool {
    let mut stack = vec![root];
    while let Some(key) = stack.pop() {
        if key.starts_with("lambda:") || key.starts_with("expr:") {
            return false;
        }
        if let Some(rest) = key.strip_prefix("fn:") {
            if !is_closed_fn_key(resolved, rest) {
                return false;
            }
            continue;
        }
        if let Some(inner) = key.strip_prefix("chunk(").and_then(|s| s.strip_suffix(')')) {
            stack.push(inner);
            continue;
        }
        if let Some(inner) = key
            .strip_prefix("tuple:(")
            .and_then(|s| s.strip_suffix(')'))
        {
            push_top_level_tuple_parts(inner, &mut stack);
        }
    }
    true
}

fn is_closed_fn_key(resolved: &ResolvedUnit, rest: &str) -> bool {
    rest.rsplit_once('#')
        .and_then(|(_, s)| s.parse::<u32>().ok())
        .and_then(|raw| resolved.defs.get(DefId(raw)))
        .is_some_and(|info| {
            matches!(info.kind, DefKind::Prelude { is_func: true })
                || (info.is_top
                    && matches!(
                        info.kind,
                        DefKind::Func | DefKind::Method { .. } | DefKind::Import { .. }
                    ))
        })
}

fn push_top_level_tuple_parts<'a>(inner: &'a str, stack: &mut Vec<&'a str>) {
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                stack.push(&inner[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < inner.len() {
        stack.push(&inner[start..]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::ast::Decl;

    #[test]
    fn walks_loop_initial_indexed_push_and_interp_returns() {
        let src = "\
f(n: int) -> int = {
    r = { a: n, b: 1 }; r2 = r with { a = n }; e = (n div 1) else #divByZero -> 0;
    fs = for k in 0..<n where k > 0 { k }; d0 = {}; d1 = {1, n}; d2 = { 1 -> n };
    pb = (@after(r) (n > 0)) &&& (n < 10); mt = match n { k where k > 0 -> k, _ -> 0 };
    rg = 0..=n; wf = n with unit(#m); sf = r?.a; l = (x: int) -> x + n;
    w = loop t { initial x = 0; initial w::frames[t - 1].x = 1; dp[k in 0..<n] = k with dp[0] = 0; hist'[t] <- x; msg = \"r=${{ return 7; }}\"; until t >= n; };
    if pb { return 1, 2; } else { 0 }
};
g1(u: int) -> int = f(u:); g2(u: int) -> int = 1.abs(u:); g3(u: int) -> int = { local h() -> int = 0; 0 };
";
        let mut interner = Interner::new();
        let (parsed, resolved, _) = crate::check_module_source(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let mut bodies = Vec::new();
        for &d in &parsed.top_decls {
            if let Some(Decl::Function { body, .. }) = parsed.arena.decl(d) {
                bodies.push(*body);
            }
        }
        let (rets, non_single) = collect_callable_returns(&parsed.arena, bodies[0]);
        assert!(non_single && rets.len() == 1);
        let mut parts = Vec::new();
        push_top_level_tuple_parts("id,tuple:(field:a,field:b)", &mut parts);
        push_top_level_tuple_parts("", &mut parts);
        assert_eq!(parts, vec!["id", "tuple:(field:a,field:b)"]);
        assert!(!contains_control_or_discarded_stmt(
            &parsed.arena,
            ExprId(9999)
        ));
        assert_eq!(
            collect_callable_returns(&parsed.arena, ExprId(9999)),
            (Vec::new(), false)
        );
        let (n_sym, u_sym, no_sym) = (
            interner.intern("n"),
            interner.intern("u"),
            interner.intern("no"),
        );
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(src),
        };
        assert!(
            expr_uses_param(&inputs, bodies[0], n_sym, None)
                && !expr_uses_param(&inputs, bodies[0], no_sym, None)
        );
        assert!(!expr_uses_param(&inputs, ExprId(9999), n_sym, None));
        for &b in &bodies[1..] {
            assert!(expr_uses_param(&inputs, b, u_sym, None));
        }
        assert!(!expr_uses_param(&inputs, bodies[1], no_sym, None));
        assert!(!expr_uses_param(&inputs, bodies[2], no_sym, None));
        let f_id = resolved.decl_def(parsed.top_decls[0]).map_or(0, |d| d.0);
        assert!(
            !is_closed_canonical_key(&resolved, "lambda:x")
                && !is_closed_canonical_key(&resolved, "expr:1")
        );
        assert!(is_closed_canonical_key(
            &resolved,
            &format!("chunk(tuple:(id,fn:f#{f_id}))")
        ));
        assert!(!is_closed_canonical_key(&resolved, "fn:bad#9999"));
    }
}
