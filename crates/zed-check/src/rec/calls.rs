//! Static classification of calls through values whose unfolded type contains
//! a negative recursive occurrence (`design/03-04 §4.6`, `R4-02a/rec-scc`).
//!
//! Strictly iterative `O(V + E)` unit walk with `O(1)` `TypeArena::contains_mu`
//! fast-skip and memoized `has_negative_recursive_occurrence` caching.

use zed_hash::FastHashMap;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BoundaryItem, Decl, DeclId, DisplayExpr, Expr, ExprId, IndexKey, Stmt, StringPart,
    StructField,
};
use zed_types::{TypeId, has_negative_recursive_occurrence};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::make_non_total_call;

/// Static reason why a call site is classified as potentially non-terminating.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NonTotalReason {
    /// Callee's unfolded type contains a negative recursive `Mu` occurrence
    /// (e.g. `type Loop = (Loop) -> int` or `type Visitor = (Node, Visitor) -> int`).
    NegativeRecursiveType,
}

/// Call site statically classified as potentially non-terminating for downstream
/// `R4-02a/descent-table`, `R4-02a/term-verify`, and scheduler demand-honesty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonTotalCallSite {
    /// Call expression handle (`Expr::Call` or `Expr::MethodCall`).
    pub call_expr: ExprId,
    /// Enclosing top-level function/method/binding definition, if any.
    pub enclosing_def: Option<DefId>,
    /// Synthesized callee type containing the negative recursive occurrence.
    pub callee_ty: TypeId,
    /// Source span of the call site.
    pub span: Span,
    /// Reason this call is statically non-total.
    pub reason: NonTotalReason,
}

/// Walks every top-level declaration iteratively and records all calls through
/// values whose unfolded type contains a negative recursive occurrence.
pub(crate) fn collect_negative_rec_call_sites(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    if env.rec.negative_rec_defs.is_empty() {
        return;
    }
    let mut neg_cache: FastHashMap<TypeId, bool> = FastHashMap::default();
    let mut work: Vec<(ExprId, Option<DefId>)> = Vec::new();
    let mut found = Vec::new();

    for &decl_id in top_decls {
        let mut inner = decl_id;
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(inner) {
            inner = *decl;
        }
        let enclosing = inputs.resolved.decl_def(inner);
        push_decl_exprs(inputs.ast, decl_id, enclosing, &mut work);
    }

    while let Some((eid, enclosing)) = work.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        if let Expr::Call { callee, .. } = expr
            && env.selected_calls.get(eid.0).is_none()
            && let Some(&callee_ty) = env.expr_types.get(callee.0)
            && is_neg_rec_cached(&env.arena, callee_ty, &mut neg_cache)
        {
            let span = inputs.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            found.push(make_non_total_call(
                eid,
                enclosing,
                callee_ty,
                span,
                NonTotalReason::NegativeRecursiveType,
            ));
        }
        push_expr_children_with_owner(inputs.ast, eid, enclosing, &mut work);
    }

    found.sort_by_key(|site| (site.span.start.0, site.call_expr.0));
    env.rec.non_total_calls.extend(found);
}

fn is_neg_rec_cached(
    arena: &zed_types::TypeArena,
    ty: TypeId,
    cache: &mut FastHashMap<TypeId, bool>,
) -> bool {
    if !arena.contains_mu(ty) {
        return false;
    }
    if let Some(&cached) = cache.get(&ty) {
        return cached;
    }
    let res = has_negative_recursive_occurrence(arena, ty);
    cache.insert(ty, res);
    res
}

pub(crate) fn push_decl_exprs(
    ast: &AstArena,
    mut id: DeclId,
    owner: Option<DefId>,
    work: &mut Vec<(ExprId, Option<DefId>)>,
) {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(id) {
        for a in annots {
            for arg in &a.args {
                if let Some(e) = arg.value {
                    work.push((e, owner));
                }
            }
        }
        id = *decl;
    }
    match ast.decl(id) {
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
                if let Some(e) = p.default {
                    work.push((e, owner));
                }
            }
            work.push((*body, owner));
            for tc in tests {
                work.push((tc.input, owner));
                work.push((tc.expected, owner));
            }
        }
        Some(Decl::Bind { value, .. } | Decl::Push { value, .. }) => work.push((*value, owner)),
        Some(Decl::Expr(e)) => work.push((*e, owner)),
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_exprs(keys, *value, boundaries, owner, work),
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(e), ..
                } = f
                {
                    work.push((*e, owner));
                }
            }
        }
        Some(Decl::UnitAnnot(a)) => {
            for arg in &a.args {
                if let Some(e) = arg.value {
                    work.push((e, owner));
                }
            }
        }
        _ => {}
    }
}

fn push_indexed_def_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    owner: Option<DefId>,
    work: &mut Vec<(ExprId, Option<DefId>)>,
) {
    push_index_keys_owned(keys, owner, work);
    work.push((value, owner));
    for b in boundaries {
        push_index_keys_owned(&b.keys, owner, work);
        work.push((b.value, owner));
    }
}

fn push_index_keys_owned(
    keys: &[IndexKey],
    owner: Option<DefId>,
    work: &mut Vec<(ExprId, Option<DefId>)>,
) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => work.push((iter, owner)),
            IndexKey::Expr { expr, .. } => work.push((expr, owner)),
        }
    }
}

pub(crate) fn push_expr_children_with_owner(
    ast: &AstArena,
    eid: ExprId,
    owner: Option<DefId>,
    work: &mut Vec<(ExprId, Option<DefId>)>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Loop { body: operand, .. } => work.push((*operand, owner)),
        Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
            work.push((*lhs, owner));
            work.push((*rhs, owner));
        }
        Expr::Index { receiver, index } => {
            work.push((*receiver, owner));
            work.push((*index, owner));
        }
        Expr::Range { start, end, .. } => {
            work.push((*start, owner));
            if let Some(e) = end {
                work.push((*e, owner));
            }
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::Display(DisplayExpr::Set(xs)) => {
            work.extend(xs.iter().map(|&e| (e, owner)));
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(h) = *p {
                    work.push((h, owner));
                }
            }
        }
        Expr::Display(DisplayExpr::Map(es)) => {
            for &(k, v) in es {
                work.push((k, owner));
                work.push((v, owner));
            }
        }
        Expr::Record(fs) => work.extend(fs.iter().filter_map(|f| f.value.map(|e| (e, owner)))),
        Expr::With { base, updates } => {
            work.push((*base, owner));
            work.extend(updates.iter().map(|u| (u.value, owner)));
        }
        Expr::Call { callee, args } => {
            work.push((*callee, owner));
            work.extend(args.iter().filter_map(|a| a.value.map(|e| (e, owner))));
        }
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            work.push((*receiver, owner));
            work.extend(args.iter().filter_map(|a| a.value.map(|e| (e, owner))));
        }
        Expr::WithFacet { base, args, .. } => {
            work.push((*base, owner));
            work.extend(args.iter().filter_map(|a| a.value.map(|e| (e, owner))));
        }
        other => push_compound_owned(ast, other, owner, work),
    }
}

fn push_compound_owned(
    ast: &AstArena,
    expr: &Expr,
    owner: Option<DefId>,
    work: &mut Vec<(ExprId, Option<DefId>)>,
) {
    match expr {
        Expr::Lambda { params, body } => {
            work.extend(params.iter().filter_map(|p| p.default.map(|e| (e, owner))));
            work.push((*body, owner));
        }
        Expr::Without { base, args, .. } => {
            work.push((*base, owner));
            work.extend(
                args.iter()
                    .flatten()
                    .filter_map(|x| x.value.map(|e| (e, owner))),
            );
        }
        Expr::Block { stmts, tail } => {
            stmts
                .iter()
                .for_each(|&sid| push_stmt_exprs(ast, sid, owner, work));
            work.extend(tail.map(|t| (t, owner)));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.extend([(*cond, owner), (*then_branch, owner)]);
            work.extend(else_branch.map(|eb| (eb, owner)));
        }
        Expr::Else { expr, arms } => {
            work.push((*expr, owner));
            work.extend(arms.iter().map(|a| (a.body, owner)));
        }
        Expr::Match { scrutinee, arms } => {
            work.push((*scrutinee, owner));
            for a in arms {
                if let Some(g) = a.guard {
                    work.push((g, owner));
                }
                work.push((a.body, owner));
            }
        }
        Expr::For { gens, guard, body } => {
            work.extend(gens.iter().map(|g| (g.iter, owner)));
            if let Some(g) = guard {
                work.push((*g, owner));
            }
            work.push((*body, owner));
        }
        Expr::ParBool { operands, .. } => {
            work.extend(operands.iter().map(|&e| (e, owner)));
        }
        Expr::Annotated { annots, expr } => {
            work.push((*expr, owner));
            for a in annots {
                work.extend(
                    a.args
                        .iter()
                        .filter_map(|arg| arg.value.map(|e| (e, owner))),
                );
            }
        }
        Expr::Remap(r) => r.for_each_child_expr(|c| work.push((c, owner))),
        Expr::Int(_) | Expr::Unary { .. } | Expr::Is { .. } | Expr::Field { .. } => {}
        Expr::Name(_) | Expr::SafeField { .. } | Expr::ReadFacet { .. } | Expr::Loop { .. } => {}
        Expr::Bool(_) | Expr::Binary { .. } | Expr::InfixCall { .. } | Expr::Index { .. } => {}
        Expr::Atom(_) | Expr::Range { .. } | Expr::Tuple(_) | Expr::Array(_) => {}
        Expr::String(_) | Expr::StringInterp { .. } | Expr::Record(_) | Expr::With { .. } => {}
        Expr::This | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::MutMethodCall { .. } => {}
        Expr::Rat(_)
        | Expr::Float(_)
        | Expr::OpFunc(_)
        | Expr::Hole
        | Expr::Error
        | Expr::Display(_)
        | Expr::WithFacet { .. } => {}
    }
}

fn push_stmt_exprs(
    ast: &AstArena,
    sid: zed_syntax::ast::StmtId,
    owner: Option<DefId>,
    work: &mut Vec<(ExprId, Option<DefId>)>,
) {
    match ast.stmt(sid) {
        Some(
            Stmt::Bind { value, .. }
            | Stmt::Expr(value)
            | Stmt::Push { value, .. }
            | Stmt::Initial { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value),
        ) => work.push((*value, owner)),
        Some(Stmt::Return(vals)) => work.extend(vals.iter().map(|&e| (e, owner))),
        Some(Stmt::Decl(did)) => push_decl_exprs(ast, *did, owner, work),
        Some(Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_exprs(keys, *value, boundaries, owner, work),
        _ => {}
    }
}
