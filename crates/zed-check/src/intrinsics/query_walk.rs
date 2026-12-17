//! Strictly iterative AST expression walk validating `@equivalent`-gated
//! `target::has_intrinsic("<id>")` and `target::intrinsics` query positions
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.5`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption};
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, BoundaryItem, Decl, DeclId, DisplayExpr, Expr, ExprId, IndexKey, InitTarget,
    Stmt, StringPart, StructField, UnaryOp,
};

use super::{
    E_INTRINSIC_SIGNATURE_MISMATCH, E_TARGET_QUERY_REQUIRES_EQUIVALENT, is_target_intrinsics_expr,
    parse_target_has_intrinsic_call,
};

#[derive(Clone, Copy)]
struct QueryWalkFrame {
    expr: ExprId,
    in_equiv_cond: bool,
}

fn push_f(stack: &mut Vec<QueryWalkFrame>, expr: ExprId, in_equiv_cond: bool) {
    stack.push(QueryWalkFrame {
        expr,
        in_equiv_cond,
    });
}

fn push_equiv_guard_repair(diags: &mut Vec<DiagDoc>, span: Span, query_desc: &str) {
    let repair = RepairOption::single(
        span,
        format!(
            "@equivalent(inputs: gen, cases: []) if {query_desc} {{ fast_path() }} else {{ fallback_path() }}"
        ),
        "wrap target intrinsic query inside an `@equivalent(...)` switch",
    );
    diags.push(
        DiagDoc::error(
            E_TARGET_QUERY_REQUIRES_EQUIVALENT,
            span,
            format!(
                "`{query_desc}` is permitted exclusively inside an `@equivalent(...)` switch condition"
            ),
        )
        .with_repair(repair),
    );
}

/// Walks every expression reachable from top-level or nested `raw_decl`,
/// enforcing `@equivalent(...)` gating on all `target::has_intrinsic` and
/// `target::intrinsics` queries.
pub(super) fn walk_decl_target_queries(
    ast: &AstArena,
    interner: &Interner,
    raw_decl: DeclId,
    diags: &mut Vec<DiagDoc>,
) {
    let mut stack = Vec::new();
    push_decl_queries(ast, interner, raw_decl, &mut stack);
    drain_query_walk(ast, interner, &mut stack, diags);
}

fn drain_query_walk(
    ast: &AstArena,
    interner: &Interner,
    stack: &mut Vec<QueryWalkFrame>,
    diags: &mut Vec<DiagDoc>,
) {
    while let Some(frame) = stack.pop() {
        let Some(expr) = ast.expr(frame.expr) else {
            continue;
        };
        let span = ast.expr_span(frame.expr).unwrap_or_else(Span::synthetic);
        match expr {
            Expr::Annotated {
                annots,
                expr: inner,
            } => {
                if annots
                    .iter()
                    .any(|a| interner.resolve(a.name) == Some("equivalent"))
                {
                    push_equiv_annotated_expr(ast, *inner, stack);
                } else {
                    push_f(stack, *inner, frame.in_equiv_cond);
                }
            }
            Expr::Call { callee, args } => {
                step_call_target_query(ast, interner, *callee, args, span, frame, stack, diags);
            }
            Expr::ReadFacet { receiver, .. } => {
                if is_target_intrinsics_expr(ast, interner, frame.expr) {
                    if !frame.in_equiv_cond {
                        push_equiv_guard_repair(diags, span, "target::intrinsics");
                    }
                } else {
                    push_f(stack, *receiver, false);
                }
            }
            Expr::Unary { op, operand } => {
                push_f(stack, *operand, frame.in_equiv_cond && *op == UnaryOp::Not);
            }
            Expr::Binary { op, lhs, rhs } => {
                let c = frame.in_equiv_cond && matches!(op, BinOp::And | BinOp::Or);
                push_f(stack, *lhs, c);
                push_f(stack, *rhs, c);
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                push_f(stack, *cond, false);
                push_opt_pair(stack, *then_branch, *else_branch);
            }
            Expr::Match { scrutinee, arms } => push_match_children(*scrutinee, arms, stack),
            Expr::Block { stmts, tail } => {
                tail.iter().for_each(|t| push_f(stack, *t, false));
                push_block_stmts_for_queries(ast, interner, stmts, stack);
            }
            other => push_expr_children_for_queries(other, stack),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "call query helper checks target::has_intrinsic and pushes call children"
)]
fn step_call_target_query(
    ast: &AstArena,
    interner: &Interner,
    callee: ExprId,
    args: &[zed_syntax::ast::CallArg],
    span: Span,
    frame: QueryWalkFrame,
    stack: &mut Vec<QueryWalkFrame>,
    diags: &mut Vec<DiagDoc>,
) {
    if let Some(res) = parse_target_has_intrinsic_call(ast, interner, callee, args) {
        if !frame.in_equiv_cond {
            let desc = match &res {
                Ok(id) => format!("target::has_intrinsic(\"{}\")", id.canonical_name()),
                Err(_) => "target::has_intrinsic(...)".to_owned(),
            };
            push_equiv_guard_repair(diags, span, &desc);
        }
        if let Err(msg) = res {
            diags.push(DiagDoc::error(E_INTRINSIC_SIGNATURE_MISMATCH, span, msg));
        }
        return;
    }
    push_f(stack, callee, false);
    for v in args.iter().filter_map(|a| a.value) {
        push_f(stack, v, false);
    }
}

fn push_equiv_annotated_expr(ast: &AstArena, target: ExprId, stack: &mut Vec<QueryWalkFrame>) {
    let mut inner = target;
    loop {
        match ast.expr(inner) {
            Some(Expr::Annotated { expr: e, .. }) => inner = *e,
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => inner = *t,
            _ => break,
        }
    }
    match ast.expr(inner) {
        Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) => {
            push_f(stack, *then_branch, false);
            if let Some(eb) = else_branch {
                push_f(stack, *eb, false);
            }
            push_f(stack, *cond, true);
        }
        Some(Expr::Match { scrutinee, arms }) => {
            for arm in arms {
                push_f(stack, arm.body, false);
                if let Some(g) = arm.guard {
                    push_f(stack, g, true);
                }
            }
            push_f(stack, *scrutinee, true);
        }
        _ => push_f(stack, inner, false),
    }
}

fn push_expr_children_for_queries(expr: &Expr, stack: &mut Vec<QueryWalkFrame>) {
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
        | Expr::Call { .. }
        | Expr::ReadFacet { .. }
        | Expr::Annotated { .. }
        | Expr::Unary { .. }
        | Expr::Binary { .. }
        | Expr::If { .. }
        | Expr::Match { .. }
        | Expr::Block { .. }
        | Expr::Hole
        | Expr::Error => {}
        Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            push_f(stack, *lhs, false);
            push_f(stack, *rhs, false);
        }
        Expr::Range { start, end, .. } => push_opt_pair(stack, *start, *end),
        Expr::Is { expr: b, .. }
        | Expr::Field { receiver: b, .. }
        | Expr::SafeField { receiver: b, .. }
        | Expr::Loop { body: b, .. } => push_f(stack, *b, false),
        Expr::Lambda { params, body } => {
            params
                .iter()
                .filter_map(|p| p.default)
                .for_each(|d| push_f(stack, d, false));
            push_f(stack, *body, false);
        }
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => push_base_and_args(*receiver, args, stack),
        Expr::Without { base, args, .. } => {
            push_base_and_args(*base, args.as_deref().unwrap_or(&[]), stack);
        }
        Expr::With { base, updates } => {
            push_f(stack, *base, false);
            updates.iter().for_each(|u| push_f(stack, u.value, false));
        }
        Expr::Else { expr, arms } => {
            push_f(stack, *expr, false);
            arms.iter().for_each(|a| push_f(stack, a.body, false));
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
            xs.iter().for_each(|&x| push_f(stack, x, false));
        }
        Expr::Record(fs) => {
            fs.iter()
                .filter_map(|f| f.value)
                .for_each(|v| push_f(stack, v, false));
        }
        Expr::Display(disp) => push_display_children(disp, stack),
        Expr::StringInterp { parts, .. } => parts.iter().for_each(|p| {
            if let StringPart::Hole(e) = p {
                push_f(stack, *e, false);
            }
        }),
        Expr::For { gens, guard, body } => push_for_children(gens, *guard, *body, stack),
        Expr::Remap(r) => r.for_each_child_expr(|c| push_f(stack, c, false)),
    }
}

fn push_base_and_args(
    base: ExprId,
    args: &[zed_syntax::ast::CallArg],
    stack: &mut Vec<QueryWalkFrame>,
) {
    push_f(stack, base, false);
    args.iter()
        .filter_map(|a| a.value)
        .for_each(|v| push_f(stack, v, false));
}

fn push_opt_pair(stack: &mut Vec<QueryWalkFrame>, first: ExprId, opt: Option<ExprId>) {
    push_f(stack, first, false);
    if let Some(e) = opt {
        push_f(stack, e, false);
    }
}

fn push_match_children(
    scrutinee: ExprId,
    arms: &[zed_syntax::ast::MatchArm],
    stack: &mut Vec<QueryWalkFrame>,
) {
    push_f(stack, scrutinee, false);
    for a in arms {
        if let Some(g) = a.guard {
            push_f(stack, g, false);
        }
        push_f(stack, a.body, false);
    }
}

fn push_for_children(
    gens: &[zed_syntax::ast::ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    stack: &mut Vec<QueryWalkFrame>,
) {
    for g in gens {
        push_f(stack, g.iter, false);
    }
    if let Some(gd) = guard {
        push_f(stack, gd, false);
    }
    push_f(stack, body, false);
}

fn push_display_children(disp: &DisplayExpr, stack: &mut Vec<QueryWalkFrame>) {
    match disp {
        DisplayExpr::Empty => {}
        DisplayExpr::Set(xs) => xs.iter().for_each(|&x| push_f(stack, x, false)),
        DisplayExpr::Map(kvs) | DisplayExpr::BiMap(kvs) => kvs.iter().for_each(|&(k, v)| {
            push_f(stack, k, false);
            push_f(stack, v, false);
        }),
    }
}

fn push_index_keys(keys: &[IndexKey], stack: &mut Vec<QueryWalkFrame>) {
    for k in keys {
        match k {
            IndexKey::Bound { iter, .. } => push_f(stack, *iter, false),
            IndexKey::Expr { expr, .. } => push_f(stack, *expr, false),
        }
    }
}

fn push_boundaries(boundaries: &[BoundaryItem], stack: &mut Vec<QueryWalkFrame>) {
    for b in boundaries {
        push_index_keys(&b.keys, stack);
        push_f(stack, b.value, false);
    }
}

fn push_block_stmts_for_queries(
    ast: &AstArena,
    interner: &Interner,
    stmts: &[zed_syntax::ast::StmtId],
    stack: &mut Vec<QueryWalkFrame>,
) {
    let mut decls = Vec::new();
    for &sid in stmts {
        let Some(stmt) = ast.stmt(sid) else {
            continue;
        };
        match stmt {
            Stmt::Expr(e)
            | Stmt::Bind { value: e, .. }
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::Emit {
                target: None,
                value: e,
            } => {
                push_f(stack, *e, false);
            }
            Stmt::Initial { target, value, .. } => {
                push_f(stack, *value, false);
                if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                    target
                {
                    push_index_keys(keys, stack);
                }
            }
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            } => {
                push_f(stack, *value, false);
                target.keys.iter().for_each(|&k| push_f(stack, k, false));
            }
            Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            } => {
                push_f(stack, *value, false);
                push_index_keys(keys, stack);
                push_boundaries(boundaries, stack);
            }
            Stmt::Return(es) => es.iter().for_each(|&e| push_f(stack, e, false)),
            Stmt::Decl(did) => decls.push(*did),
            Stmt::Break | Stmt::Error => {}
        }
    }
    for did in decls {
        push_decl_queries(ast, interner, did, stack);
    }
}

fn push_maybe_equiv(ast: &AstArena, e: ExprId, has_equiv: bool, stack: &mut Vec<QueryWalkFrame>) {
    if has_equiv {
        push_equiv_annotated_expr(ast, e, stack);
    } else {
        push_f(stack, e, false);
    }
}

fn push_decl_queries(
    ast: &AstArena,
    interner: &Interner,
    raw_did: DeclId,
    stack: &mut Vec<QueryWalkFrame>,
) {
    let (mut cur, mut has_equiv) = (raw_did, false);
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
        has_equiv |= annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("equivalent"));
        cur = *decl;
    }
    let Some(decl) = ast.decl(cur) else { return };
    match decl {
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
        } => {
            params
                .iter()
                .filter_map(|p| p.default)
                .for_each(|d| push_f(stack, d, false));
            for tc in tests {
                push_f(stack, tc.input, false);
                push_f(stack, tc.expected, false);
            }
            push_maybe_equiv(ast, *body, has_equiv, stack);
        }
        Decl::Bind { value: e, .. } | Decl::Expr(e) => push_maybe_equiv(ast, *e, has_equiv, stack),
        Decl::Interface { .. } | Decl::Law { .. } | Decl::Proof { .. } => {}
        Decl::Push { target, value } => {
            push_f(stack, *value, false);
            target.keys.iter().for_each(|&k| push_f(stack, k, false));
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            push_f(stack, *value, false);
            push_index_keys(keys, stack);
            push_boundaries(boundaries, stack);
        }
        Decl::Struct { fields, .. } => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(e), ..
                } = f
                {
                    push_f(stack, *e, false);
                }
            }
        }
        Decl::TypeAlias { .. }
        | Decl::Import { .. }
        | Decl::Annotated { .. }
        | Decl::UnitAnnot(_)
        | Decl::Signature { .. }
        | Decl::Error => {}
    }
}
