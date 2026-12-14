//! Deterministic single-site AST mutation collector for `zedc test --mutate`.
//!
//! Emits canonical source replacements over pure testable functions/methods
//! covering arithmetic (`+`/`-`/`*`), comparison (`<`/`<=`/`>`/`>=`/`==`/`!=`),
//! boolean (`&&`/`||`/`!`), constants (`0`/`1`), and guard negation (`if` /
//! `match` guards) while excluding `test_*`/`prop_*` harnesses, inline `test`
//! tables, `@foreign` declarations, and impure port-pushing functions.

#![forbid(unsafe_code)]

use zed_driver::SyntaxMode;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, Expr, ExprId, Stmt, StmtId, UnaryOp};

/// One deterministic single-site mutation splice on source bytes `[start..end)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct MutationSite {
    pub(super) rule: &'static str,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) replacement: String,
}

const fn binary_mutation(op: BinOp) -> Option<(&'static str, &'static str, &'static str)> {
    match op {
        BinOp::Lt => Some(("H1", "<", "<=")),
        BinOp::Le => Some(("H1", "<=", "<")),
        BinOp::Gt => Some(("H1", ">", ">=")),
        BinOp::Ge => Some(("H1", ">=", ">")),
        BinOp::Eq => Some(("H1", "==", "!=")),
        BinOp::Ne => Some(("H1", "!=", "==")),
        BinOp::And => Some(("H7", "&&", "||")),
        BinOp::Or => Some(("H7", "||", "&&")),
        BinOp::Add => Some(("H10", "+", "-")),
        BinOp::Sub => Some(("H10", "-", "+")),
        BinOp::Mul => Some(("H10", "*", "+")),
        _ => None,
    }
}

/// Collects all deterministic single-site mutations across pure testable
/// functions and methods in `source`, sorted by `(start, end, rule, replacement)`.
pub(super) fn collect_mutation_sites(source: &str, mode: SyntaxMode) -> Vec<MutationSite> {
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module_with_mode(FileId(0), source, &mut interner, mode);
    let ast = &parsed.arena;
    let mut sites = Vec::new();
    for &raw_id in &parsed.top_decls {
        if has_foreign_annot(ast, raw_id, &interner) {
            continue;
        }
        let inner = crate::doc_commands::unwrap_annotated_id(ast, raw_id);
        let (name_sym, params, body) = match ast.decl(inner) {
            Some(Decl::Function {
                name, params, body, ..
            })
            | Some(Decl::Method {
                name, params, body, ..
            }) => (*name, params.as_slice(), *body),
            _ => continue,
        };
        let fname = interner.resolve_or_empty(name_sym);
        if fname.starts_with("test_") || fname.starts_with("prop_") || fname.starts_with("__zed_u")
        {
            continue;
        }
        let has_main_args = params.iter().any(|p| {
            p.ty.is_some_and(|t| zed_syntax::format_type(ast, &interner, t) == "MainArgs")
        });
        if has_main_args || body_has_port_push(ast, body) {
            continue;
        }
        collect_body_sites(ast, &interner, source, body, &mut sites);
    }
    sites.sort_by(|a, b| {
        (a.start, a.end, a.rule, &a.replacement).cmp(&(b.start, b.end, b.rule, &b.replacement))
    });
    sites.dedup_by(|a, b| a.start == b.start && a.end == b.end && a.replacement == b.replacement);
    sites
}

fn has_foreign_annot(ast: &AstArena, mut id: DeclId, interner: &Interner) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(id) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("foreign"))
        {
            return true;
        }
        id = *decl;
    }
    false
}

enum WalkNode {
    Expr(ExprId),
    Stmt(StmtId),
}

fn body_has_port_push(ast: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![WalkNode::Expr(root)];
    while let Some(node) = stack.pop() {
        match node {
            WalkNode::Expr(eid) => push_expr_kids(ast, eid, &mut stack),
            WalkNode::Stmt(sid) => {
                if matches!(
                    ast.stmt(sid),
                    Some(
                        Stmt::Push { .. }
                            | Stmt::Emit {
                                target: Some(_),
                                ..
                            }
                    )
                ) {
                    return true;
                }
                push_stmt_kids(ast, sid, &mut stack);
            }
        }
    }
    false
}

fn collect_body_sites(
    ast: &AstArena,
    interner: &Interner,
    source: &str,
    root: ExprId,
    sites: &mut Vec<MutationSite>,
) {
    let mut stack = vec![WalkNode::Expr(root)];
    while let Some(node) = stack.pop() {
        match node {
            WalkNode::Expr(eid) => {
                emit_expr_site(ast, interner, source, eid, sites);
                push_expr_kids(ast, eid, &mut stack);
            }
            WalkNode::Stmt(sid) => push_stmt_kids(ast, sid, &mut stack),
        }
    }
}

fn emit_expr_site(
    ast: &AstArena,
    interner: &Interner,
    source: &str,
    eid: ExprId,
    sites: &mut Vec<MutationSite>,
) {
    match ast.expr(eid) {
        Some(Expr::Binary { op, lhs, rhs }) => {
            if let Some((rule, tok, repl)) = binary_mutation(*op) {
                let lo = ast.expr_span(*lhs).map_or(0, |s| s.end.as_usize());
                let hi = ast.expr_span(*rhs).map_or(0, |s| s.start.as_usize());
                if let Some(rel) = source
                    .get(lo..hi)
                    .and_then(|g| find_binop_outside_comments(g, tok))
                {
                    sites.push(MutationSite {
                        rule,
                        start: lo + rel,
                        end: lo + rel + tok.len(),
                        replacement: repl.to_owned(),
                    });
                }
            }
        }
        Some(Expr::Unary {
            op: UnaryOp::Not,
            operand,
        }) => {
            if let (Some(sp), Some(osp)) = (ast.expr_span(eid), ast.expr_span(*operand))
                && let Some(inner) = source.get(osp.start.as_usize()..osp.end.as_usize())
            {
                sites.push(MutationSite {
                    rule: "M_NOT",
                    start: sp.start.as_usize(),
                    end: sp.end.as_usize(),
                    replacement: format!("({inner})"),
                });
            }
        }
        Some(Expr::Int(sym)) => {
            if let Some(sp) = ast.expr_span(eid) {
                let repl = match interner.resolve(*sym) {
                    Some("0") => Some("1"),
                    Some("1") => Some("0"),
                    _ => None,
                };
                if let Some(r) = repl {
                    sites.push(MutationSite {
                        rule: "M_CONST",
                        start: sp.start.as_usize(),
                        end: sp.end.as_usize(),
                        replacement: r.to_owned(),
                    });
                }
            }
        }
        Some(Expr::If { cond, .. }) => push_guard_negation(ast, source, *cond, sites),
        Some(Expr::Match { arms, .. }) => {
            for arm in arms {
                if let Some(g) = arm.guard {
                    push_guard_negation(ast, source, g, sites);
                }
            }
        }
        _ => {}
    }
}

fn find_binop_outside_comments(gap: &str, tok: &str) -> Option<usize> {
    let b = gap.as_bytes();
    let tb = tok.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'/' {
            i += 2;
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i + 1 < b.len() && depth > 0 {
                if b[i] == b'/' && b[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && b[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if b[i..].starts_with(tb) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn push_guard_negation(ast: &AstArena, source: &str, guard: ExprId, sites: &mut Vec<MutationSite>) {
    if let Some(sp) = ast.expr_span(guard)
        && let Some(raw) = source.get(sp.start.as_usize()..sp.end.as_usize())
    {
        sites.push(MutationSite {
            rule: "M_GUARD",
            start: sp.start.as_usize(),
            end: sp.end.as_usize(),
            replacement: format!("!({raw})"),
        });
    }
}

fn push_expr_kids(ast: &AstArena, eid: ExprId, stack: &mut Vec<WalkNode>) {
    let Some(expr) = ast.expr(eid) else { return };
    match expr {
        Expr::Binary { lhs, rhs, .. } => {
            stack.push(WalkNode::Expr(*rhs));
            stack.push(WalkNode::Expr(*lhs));
        }
        Expr::Unary { operand, .. }
        | Expr::Lambda { body: operand, .. }
        | Expr::WithFacet { base: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        } => stack.push(WalkNode::Expr(*operand)),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.extend(else_branch.iter().copied().map(WalkNode::Expr));
            stack.push(WalkNode::Expr(*then_branch));
            stack.push(WalkNode::Expr(*cond));
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                stack.push(WalkNode::Expr(arm.body));
                stack.extend(arm.guard.iter().copied().map(WalkNode::Expr));
            }
            stack.push(WalkNode::Expr(*scrutinee));
        }
        Expr::Block { stmts, tail } => {
            stack.extend(tail.iter().copied().map(WalkNode::Expr));
            stack.extend(stmts.iter().rev().copied().map(WalkNode::Stmt));
        }
        Expr::Call {
            callee: head, args, ..
        }
        | Expr::MethodCall {
            receiver: head,
            args,
            ..
        }
        | Expr::MutMethodCall {
            receiver: head,
            args,
            ..
        } => {
            stack.extend(
                args.iter()
                    .rev()
                    .filter_map(|a| a.value)
                    .map(WalkNode::Expr),
            );
            stack.push(WalkNode::Expr(*head));
        }
        other => push_expr_kids_ext(other, stack),
    }
}

fn push_expr_kids_ext(expr: &Expr, stack: &mut Vec<WalkNode>) {
    match expr {
        Expr::Else { expr, arms } => {
            stack.extend(arms.iter().rev().map(|a| WalkNode::Expr(a.body)));
            stack.push(WalkNode::Expr(*expr));
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
            stack.extend(xs.iter().rev().copied().map(WalkNode::Expr));
        }
        Expr::With { base, updates } => {
            stack.extend(updates.iter().rev().map(|u| WalkNode::Expr(u.value)));
            stack.push(WalkNode::Expr(*base));
        }
        Expr::Index { receiver, index }
        | Expr::InfixCall {
            lhs: receiver,
            rhs: index,
            ..
        } => {
            stack.push(WalkNode::Expr(*index));
            stack.push(WalkNode::Expr(*receiver));
        }
        Expr::Loop { body, .. }
        | Expr::Is { expr: body, .. }
        | Expr::ReadFacet { receiver: body, .. }
        | Expr::Without { base: body, .. }
        | Expr::Annotated { expr: body, .. } => stack.push(WalkNode::Expr(*body)),
        Expr::For { gens, guard, body } => {
            stack.push(WalkNode::Expr(*body));
            stack.extend(guard.iter().copied().map(WalkNode::Expr));
            stack.extend(gens.iter().rev().map(|g| WalkNode::Expr(g.iter)));
        }
        Expr::Range { start, end, .. } => {
            stack.extend(end.iter().copied().map(WalkNode::Expr));
            stack.push(WalkNode::Expr(*start));
        }
        Expr::Record(fields) => {
            stack.extend(
                fields
                    .iter()
                    .rev()
                    .filter_map(|f| f.value)
                    .map(WalkNode::Expr),
            );
        }
        _ => {}
    }
}

fn push_stmt_kids(ast: &AstArena, sid: StmtId, stack: &mut Vec<WalkNode>) {
    match ast.stmt(sid) {
        Some(
            Stmt::Bind { value, .. }
            | Stmt::Initial { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value)
            | Stmt::Expr(value)
            | Stmt::Push { value, .. }
            | Stmt::Emit { value, .. },
        ) => stack.push(WalkNode::Expr(*value)),
        Some(Stmt::Return(exprs)) => {
            stack.extend(exprs.iter().rev().copied().map(WalkNode::Expr));
        }
        Some(Stmt::IndexedDef {
            value, boundaries, ..
        }) => {
            stack.extend(boundaries.iter().rev().map(|b| WalkNode::Expr(b.value)));
            stack.push(WalkNode::Expr(*value));
        }
        Some(Stmt::Decl(did)) => {
            if let Some(Decl::Function { body, .. } | Decl::Bind { value: body, .. }) =
                ast.decl(*did)
            {
                stack.push(WalkNode::Expr(*body));
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collect_mutation_sites_covers_all_ops_exprs_and_exclusions() {
        let src = r#"
@foreign("c")
ext(x: Int) -> Int = x;
test_skip(x: Int) -> Int = x + 1;
prop_skip(x: Int) -> Int = x + 1;
main_skip(a: MainArgs) -> Int = 0;
pure_all(x: Int, y: Int, b: Bool, arr: Array[Int]) -> Int = {
    let a = if x < y && x <= y || x > y && x >= y { x + y - 1 * 0 } else { x / 2 };
    let c = if x == y || x != y && !b { arr[0] } else { 1 };
    let d = match c {
        n if n > 0 => n + 1,
        _ => 0,
    };
    let rec = { x: a + 1, y: c };
    let tup = (rec.x, rec.y, d);
    let f = |z: Int| z + 1;
    let mut acc = f(tup.0);
    for i in 0..3 { acc = acc + i; }
    while acc < 10 { acc = acc + 1; }
    acc
};
"#;
        let sites = collect_mutation_sites(src, SyntaxMode::DotAssign);
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H1" && s.replacement == "<=")
        );
        assert!(sites.iter().any(|s| s.rule == "H1" && s.replacement == "<"));
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H1" && s.replacement == ">=")
        );
        assert!(sites.iter().any(|s| s.rule == "H1" && s.replacement == ">"));
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H1" && s.replacement == "!=")
        );
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H1" && s.replacement == "==")
        );
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H7" && s.replacement == "||")
        );
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H7" && s.replacement == "&&")
        );
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H10" && s.replacement == "-")
        );
        assert!(
            sites
                .iter()
                .any(|s| s.rule == "H10" && s.replacement == "+")
        );
        assert!(binary_mutation(BinOp::Div).is_none());
        assert_eq!(
            find_binop_outside_comments(
                " // +
 /* /* + */ x */ + ",
                "+"
            ),
            Some(23)
        );
        assert_eq!(find_binop_outside_comments("no op here", "+"), None);
    }
}
