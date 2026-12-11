//! Iterative, zero-recursion AST traversal helpers shared by `agent_query` and `agent_edit`.

use zed_syntax::ast::{
    AstArena, BoundaryItem, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt,
    StmtId, StructField,
};

use crate::agent_handles::unwrap_annotated;

/// Worklist item for iterative traversal of [`AstArena`] nodes.
pub(crate) enum WalkItem {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
}

/// Collects every [`ExprId`] reachable from `root` using an explicit heap stack.
pub(crate) fn collect_decl_exprs_iter(arena: &AstArena, root: DeclId, out: &mut Vec<ExprId>) {
    let mut stack = vec![WalkItem::Decl(root)];
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Decl(did) => push_decl_children(arena, did, &mut stack),
            WalkItem::Stmt(sid) => push_stmt_children(arena, sid, &mut stack),
            WalkItem::Expr(eid) => {
                out.push(eid);
                push_expr_children(arena, eid, &mut stack);
            }
        }
    }
}

pub(crate) fn push_decl_children(arena: &AstArena, did: DeclId, stack: &mut Vec<WalkItem>) {
    let inner = unwrap_annotated(arena, did);
    match arena.decl(inner) {
        Some(
            Decl::Function {
                params,
                body,
                tests,
                ..
            }
            | Decl::Method {
                params,
                body,
                tests,
                ..
            },
        ) => {
            for p in params {
                if let Some(def) = p.default {
                    stack.push(WalkItem::Expr(def));
                }
            }
            stack.push(WalkItem::Expr(*body));
            for t in tests {
                stack.push(WalkItem::Expr(t.input));
                stack.push(WalkItem::Expr(t.expected));
            }
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value)) => stack.push(WalkItem::Expr(*value)),
        Some(Decl::Push { target, value }) => {
            stack.extend(target.keys.iter().copied().map(WalkItem::Expr));
            stack.push(WalkItem::Expr(*value));
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_children(keys, *value, boundaries, stack),
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(def), ..
                } = f
                {
                    stack.push(WalkItem::Expr(*def));
                }
            }
        }
        _ => {}
    }
}

fn push_index_keys(keys: &[IndexKey], stack: &mut Vec<WalkItem>) {
    for key in keys {
        match *key {
            IndexKey::Bound { iter, .. } => stack.push(WalkItem::Expr(iter)),
            IndexKey::Expr { expr, .. } => stack.push(WalkItem::Expr(expr)),
        }
    }
}

fn push_indexed_def_children(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    stack: &mut Vec<WalkItem>,
) {
    push_index_keys(keys, stack);
    stack.push(WalkItem::Expr(value));
    for b in boundaries {
        push_index_keys(&b.keys, stack);
        stack.push(WalkItem::Expr(b.value));
    }
}

pub(crate) fn push_stmt_children(arena: &AstArena, sid: StmtId, stack: &mut Vec<WalkItem>) {
    match arena.stmt(sid) {
        Some(
            Stmt::Bind { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value)
            | Stmt::Expr(value)
            | Stmt::Emit {
                target: None,
                value,
            },
        ) => {
            stack.push(WalkItem::Expr(*value));
        }
        Some(Stmt::Initial { target, value, .. }) => {
            if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                target
            {
                push_index_keys(keys, stack);
            }
            stack.push(WalkItem::Expr(*value));
        }
        Some(Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_children(keys, *value, boundaries, stack),
        Some(
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            },
        ) => {
            stack.extend(target.keys.iter().copied().map(WalkItem::Expr));
            stack.push(WalkItem::Expr(*value));
        }
        Some(Stmt::Return(vals)) => {
            for &v in vals {
                stack.push(WalkItem::Expr(v));
            }
        }
        Some(Stmt::Decl(did)) => stack.push(WalkItem::Decl(*did)),
        Some(Stmt::Break | Stmt::Error) | None => {}
    }
}

pub(crate) fn push_expr_children(arena: &AstArena, eid: ExprId, stack: &mut Vec<WalkItem>) {
    let Some(expr) = arena.expr(eid) else {
        return;
    };
    match expr {
        Expr::Unary { operand, .. } => stack.push(WalkItem::Expr(*operand)),
        Expr::Is { expr: inner, .. } => stack.push(WalkItem::Expr(*inner)),
        Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
            stack.push(WalkItem::Expr(*lhs));
            stack.push(WalkItem::Expr(*rhs));
        }
        Expr::Range { start, end, .. } => {
            stack.push(WalkItem::Expr(*start));
            stack.extend(end.map(WalkItem::Expr));
        }
        Expr::Call { callee, args } => {
            stack.push(WalkItem::Expr(*callee));
            push_call_args(args, stack);
        }
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => {
            stack.push(WalkItem::Expr(*receiver));
            push_call_args(args, stack);
        }
        Expr::Without { base, args, .. } => {
            stack.push(WalkItem::Expr(*base));
            if let Some(args) = args {
                push_call_args(args, stack);
            }
        }
        Expr::Field { receiver, .. }
        | Expr::SafeField { receiver, .. }
        | Expr::ReadFacet { receiver, .. } => {
            stack.push(WalkItem::Expr(*receiver));
        }
        Expr::Index { receiver, index } => {
            stack.push(WalkItem::Expr(*receiver));
            stack.push(WalkItem::Expr(*index));
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            stack.extend(items.iter().copied().map(WalkItem::Expr));
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let zed_syntax::ast::StringPart::Hole(h) = *p {
                    stack.push(WalkItem::Expr(h));
                }
            }
        }
        Expr::Display(d) => match d {
            zed_syntax::ast::DisplayExpr::Empty => {}
            zed_syntax::ast::DisplayExpr::Set(items) => {
                stack.extend(items.iter().copied().map(WalkItem::Expr));
            }
            zed_syntax::ast::DisplayExpr::Map(entries) => {
                for &(k, v) in entries {
                    stack.push(WalkItem::Expr(k));
                    stack.push(WalkItem::Expr(v));
                }
            }
        },
        Expr::Record(fields) => {
            stack.extend(fields.iter().filter_map(|f| f.value).map(WalkItem::Expr));
        }
        _ => push_ctrl_expr_children(expr, stack),
    }
}

fn push_call_args(args: &[CallArg], stack: &mut Vec<WalkItem>) {
    stack.extend(args.iter().filter_map(|a| a.value).map(WalkItem::Expr));
}

fn push_ctrl_expr_children(expr: &Expr, stack: &mut Vec<WalkItem>) {
    match expr {
        Expr::Block { stmts, tail } => {
            stack.extend(stmts.iter().copied().map(WalkItem::Stmt));
            stack.extend(tail.map(WalkItem::Expr));
        }
        Expr::Lambda { params, body } => {
            stack.extend(params.iter().filter_map(|p| p.default).map(WalkItem::Expr));
            stack.push(WalkItem::Expr(*body));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(WalkItem::Expr(*cond));
            stack.push(WalkItem::Expr(*then_branch));
            stack.extend(else_branch.map(WalkItem::Expr));
        }
        Expr::Else { expr: inner, arms } => {
            stack.push(WalkItem::Expr(*inner));
            stack.extend(arms.iter().map(|arm| WalkItem::Expr(arm.body)));
        }
        Expr::Match { scrutinee, arms } => {
            stack.push(WalkItem::Expr(*scrutinee));
            for arm in arms {
                stack.extend(arm.guard.map(WalkItem::Expr));
                stack.push(WalkItem::Expr(arm.body));
            }
        }
        Expr::With { base, updates } => {
            stack.push(WalkItem::Expr(*base));
            stack.extend(updates.iter().map(|u| WalkItem::Expr(u.value)));
        }
        Expr::For { gens, guard, body } => {
            stack.extend(gens.iter().map(|g| WalkItem::Expr(g.iter)));
            stack.extend(guard.map(WalkItem::Expr));
            stack.push(WalkItem::Expr(*body));
        }
        Expr::Loop { body, .. } => stack.push(WalkItem::Expr(*body)),
        Expr::Remap(r) => r.for_each_child_expr(|c| stack.push(WalkItem::Expr(c))),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::parser::parse_module;

    #[test]
    fn agent_walker_collects_indexed_def_and_keyed_initial_push_exprs() {
        let src = r#"
cdf[i in 0..<10] = i + 1 with cdf[-1] = 42;
f(w: int, a: int) {
  loop t {
    initial x = 5;
    initial w::frames[6].pos = 12;
    initial a[7] = 8;
    a[9] <- 10;
    @note a[13] <- 14;
    emit (16 without names);
    emit a[17] <- (18 without units(19));
    local sub[j in 0..<2] = j with sub[-1] = 15;
    p[k in 0..<3] = k with p[-2] = 11;
    while t < 99;
    if t == 1 { break; };
    until t > 1;
  }
}
struct S { x: int = 20 }
g(r: { x: int }, n: int) -> int {
  local d0 = {};
  local d1 = {21, 22};
  local d2 = { 23 -> 24 };
  local s = "v=${25}";
  local t = (26, [27]);
  local rg = 28..=29;
  local l = (k: int = 30) -> k + r?.x + (r::tag);
  local w = r with { x = 31 };
  local e = (n div 1) else #divByZero -> 32;
  local m = match n { k where k > 33 -> 34, _ -> 35 };
  local fs = for i in 0..<36 where i > 37 { 38 };
  return l(39) + w.x + e + m + fs.len() + d0.len() + d1.len() + d2.len() + s.len() + t[0] + rg.len();
}
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let mut cdf_out = Vec::new();
        collect_decl_exprs_iter(&parsed.arena, parsed.top_decls[0], &mut cdf_out);
        let mut f_out = Vec::new();
        collect_decl_exprs_iter(&parsed.arena, parsed.top_decls[1], &mut f_out);
        let int_lits = |ids: &[ExprId]| -> Vec<&str> {
            ids.iter()
                .filter_map(|&id| match parsed.arena.expr(id) {
                    Some(Expr::Int(s)) => interner.resolve(*s),
                    _ => None,
                })
                .collect()
        };
        let cdf_lits = int_lits(&cdf_out);
        assert!(
            cdf_lits.contains(&"10") && cdf_lits.contains(&"42"),
            "{cdf_lits:?}"
        );
        let f_lits = int_lits(&f_out);
        for lit in ["7", "8", "9", "10", "3", "11", "16", "17", "18", "19"] {
            assert!(f_lits.contains(&lit), "missing `{lit}` in {f_lits:?}");
        }
        let mut s_out = Vec::new();
        collect_decl_exprs_iter(&parsed.arena, parsed.top_decls[2], &mut s_out);
        assert!(int_lits(&s_out).contains(&"20"));
        let mut g_out = Vec::new();
        collect_decl_exprs_iter(&parsed.arena, parsed.top_decls[3], &mut g_out);
        let g_lits = int_lits(&g_out);
        for lit in [
            "21", "23", "25", "26", "28", "30", "31", "32", "34", "38", "39",
        ] {
            assert!(g_lits.contains(&lit), "missing `{lit}` in {g_lits:?}");
        }
    }
}
