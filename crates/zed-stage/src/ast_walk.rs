//! Complete iterative AST expression, statement, and declaration walker for
//! dependency discovery and transitive purity analysis (`zed-stage`).

use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{
    AstArena, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
};

/// Unwraps outer `Decl::Annotated` wrappers to reach the inner declaration.
#[must_use]
pub(crate) fn unwrap_decl_id(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

/// Pushes every direct child [`ExprId`] of `eid` onto `stack`, covering every
/// AST `Expr`, `Stmt`, and nested `Decl` form iteratively.
pub(crate) fn push_expr_children(ast: &AstArena, eid: ExprId, s: &mut Vec<ExprId>) {
    use Expr as E;
    let Some(expr) = ast.expr(eid) else { return };
    match expr {
        E::Unary { operand: e, .. }
        | E::Is { expr: e, .. }
        | E::Field { receiver: e, .. }
        | E::SafeField { receiver: e, .. }
        | E::ReadFacet { receiver: e, .. } => s.push(*e),
        E::Binary { lhs: a, rhs: b, .. }
        | E::InfixCall { lhs: a, rhs: b, .. }
        | E::Index {
            receiver: a,
            index: b,
        } => s.extend([*a, *b]),
        E::Range { start, end, .. } => s.extend([*start].into_iter().chain(*end)),
        E::Call { callee: c, args }
        | E::MethodCall {
            receiver: c, args, ..
        }
        | E::MutMethodCall {
            receiver: c, args, ..
        }
        | E::WithFacet { base: c, args, .. } => {
            s.extend([*c].into_iter().chain(args.iter().filter_map(|a| a.value)));
        }
        E::Without { base: c, args, .. } => {
            s.extend(
                [*c].into_iter()
                    .chain(args.iter().flatten().filter_map(|a| a.value)),
            );
        }
        E::Tuple(xs) | E::Array(xs) | E::ParBool { operands: xs, .. } => {
            s.extend(xs.iter().copied());
        }
        E::Annotated { annots, expr } => {
            s.push(*expr);
            for a in annots {
                s.extend(a.args.iter().filter_map(|arg| arg.value));
            }
        }
        E::StringInterp { parts, .. } => push_interp_children(parts, s),
        E::Display(d) => push_display_children(d, s),
        E::Record(fs) => s.extend(fs.iter().filter_map(|f| f.value)),
        E::Lambda { params, body } => {
            s.extend(params.iter().filter_map(|p| p.default).chain([*body]));
        }
        E::If {
            cond: c,
            then_branch: t,
            else_branch: e,
        } => s.extend([*c, *t].into_iter().chain(*e)),
        E::Else { expr, arms } => s.extend([*expr].into_iter().chain(arms.iter().map(|a| a.body))),
        E::Match { scrutinee, arms } => {
            s.push(*scrutinee);
            for arm in arms {
                s.extend(arm.guard.into_iter().chain([arm.body]));
            }
        }
        E::With { base, updates } => {
            s.extend([*base].into_iter().chain(updates.iter().map(|u| u.value)))
        }
        E::For { gens, guard, body } => {
            s.extend(gens.iter().map(|g| g.iter).chain(*guard).chain([*body]));
        }
        E::Remap(r) => r.for_each_child_expr(|c| s.push(c)),
        E::Loop { body, .. } => s.push(*body),
        E::Block { stmts, tail } => {
            s.extend(*tail);
            for &sid in stmts {
                push_stmt_children(ast, sid, s);
            }
        }
        E::Int(_) | E::Rat(_) | E::Float(_) | E::String(_) | E::Bool(_) => {}
        E::Name(_) | E::This | E::Atom(_) | E::OpFunc(_) | E::Hole | E::Error => {}
    }
}

fn push_interp_children(parts: &[zed_syntax::ast::StringPart], stack: &mut Vec<ExprId>) {
    for part in parts {
        if let zed_syntax::ast::StringPart::Hole(h) = *part {
            stack.push(h);
        }
    }
}

fn push_display_children(display: &zed_syntax::ast::DisplayExpr, stack: &mut Vec<ExprId>) {
    match display {
        zed_syntax::ast::DisplayExpr::Empty => {}
        zed_syntax::ast::DisplayExpr::Set(xs) => stack.extend(xs.iter().copied()),
        zed_syntax::ast::DisplayExpr::Map(es) | zed_syntax::ast::DisplayExpr::BiMap(es) => {
            for &(k, v) in es {
                stack.push(k);
                stack.push(v);
            }
        }
    }
}

fn push_index_keys(keys: &[IndexKey], stack: &mut Vec<ExprId>) {
    for key in keys {
        match *key {
            IndexKey::Bound { iter, .. } => stack.push(iter),
            IndexKey::Expr { expr, .. } => stack.push(expr),
        }
    }
}

fn push_indexed_def_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    stack: &mut Vec<ExprId>,
) {
    push_index_keys(keys, stack);
    stack.push(value);
    for b in boundaries {
        push_index_keys(&b.keys, stack);
        stack.push(b.value);
    }
}

fn push_stmt_children(ast: &AstArena, sid: StmtId, stack: &mut Vec<ExprId>) {
    match ast.stmt(sid) {
        Some(
            Stmt::Bind { value, .. } | Stmt::While(value) | Stmt::Until(value) | Stmt::Expr(value),
        ) => {
            stack.push(*value);
        }
        Some(Stmt::Initial { target, value, .. }) => {
            if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                target
            {
                push_index_keys(keys, stack);
            }
            stack.push(*value);
        }
        Some(Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_exprs(keys, *value, boundaries, stack),
        Some(
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            },
        ) => {
            stack.extend(target.keys.iter().copied());
            stack.push(*value);
        }
        Some(Stmt::Emit {
            target: None,
            value,
        }) => stack.push(*value),
        Some(Stmt::Return(es)) => stack.extend(es.iter().copied()),
        Some(Stmt::Decl(did)) => push_decl_exprs(ast, *did, stack),
        Some(Stmt::Break | Stmt::Error) | None => {}
    }
}

pub(crate) fn push_decl_exprs(ast: &AstArena, decl_id: DeclId, stack: &mut Vec<ExprId>) {
    let inner = unwrap_decl_id(ast, decl_id);
    match ast.decl(inner) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            stack.extend(params.iter().filter_map(|p| p.default));
            stack.push(*body);
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value)) => stack.push(*value),
        Some(Decl::Push { target, value }) => {
            stack.extend(target.keys.iter().copied());
            stack.push(*value);
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_exprs(keys, *value, boundaries, stack),
        _ => {}
    }
}

/// Collects every resolved [`DefId`] referenced anywhere inside `root`
/// (including overload-set, UFCS, and punned call/record resolutions).
pub(crate) fn collect_expr_def_refs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    root: ExprId,
    out: &mut Vec<DefId>,
) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        collect_resolution_defs(resolved, eid, out);
        collect_pun_defs(ast, resolved, eid, out);
        push_expr_children(ast, eid, &mut stack);
    }
}

/// Appends resolved shorthand call arguments and record fields for this expression.
pub(crate) fn collect_pun_defs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    eid: ExprId,
    out: &mut Vec<DefId>,
) {
    let call_args = match ast.expr(eid) {
        Some(
            Expr::Call { args, .. }
            | Expr::MethodCall { args, .. }
            | Expr::MutMethodCall { args, .. }
            | Expr::WithFacet { args, .. },
        ) => Some(args.as_slice()),
        Some(Expr::Without { args, .. }) => args.as_deref(),
        Some(Expr::Record(fields)) => {
            for (idx, field) in fields.iter().enumerate() {
                if field.value.is_none()
                    && let Some(res) = resolved.record_field_pun_resolution(eid, idx)
                {
                    push_res_defs(resolved, res, out);
                }
            }
            None
        }
        _ => None,
    };
    if let Some(args) = call_args {
        for (idx, arg) in args.iter().enumerate() {
            if arg.value.is_none()
                && let Some(res) = resolved.call_arg_pun_resolution(eid, idx)
            {
                push_res_defs(resolved, res, out);
            }
        }
    }
}

/// Appends every resolved [`DefId`] attached to expression `eid`.
pub(crate) fn collect_resolution_defs(resolved: &ResolvedUnit, eid: ExprId, out: &mut Vec<DefId>) {
    if let Some(res) = resolved.expr_resolution(eid) {
        push_res_defs(resolved, res, out);
    }
}

fn push_res_defs(resolved: &ResolvedUnit, res: &Resolution, out: &mut Vec<DefId>) {
    match res {
        Resolution::Single(d) => out.push(*d),
        Resolution::Overload(oid)
        | Resolution::Ufcs {
            candidates: oid, ..
        } => {
            if let Some(os) = resolved.overloads.get(*oid) {
                out.extend(os.candidates.iter().copied());
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::parser::parse_module;

    #[test]
    fn stage_walker_traverses_indexed_def_push_keys_and_punned_mut_facet_args() {
        let src = r#"
h1() = 1;
h2() = 2;
h3() = 3;
h4() = 4;
cdf[i in 0..<h1()] = i + h2() with cdf[h3()] = h4();
f(w: int, a: int, bound_arg: int) {
  w = loop t {
    initial x = h1();
    initial w::frames[h2()].pos = h3();
    initial a[h1()] = h2();
    a[h3()] <- h4();
    @note a[h1()] <- h2();
    sub[k in 0..<h1()] = k + h2() with sub[h3()] = h4();
    .arr[k in 0..<h1()] = k + h2() with arr[h3()] = h4();
    w*.bump(bound_arg:);
    while t < 4;
    if t == 2 { break; };
    until t > 1;
  };
  w::frames with bound(bound_arg:)
}
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let resolved = resolve_unit(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let mut cdf_exprs = Vec::new();
        push_decl_exprs(&parsed.arena, parsed.top_decls[4], &mut cdf_exprs);
        assert!(
            cdf_exprs.len() >= 4,
            "expected keys + value + boundary exprs"
        );

        let mut refs = Vec::new();
        let mut f_exprs = Vec::new();
        push_decl_exprs(&parsed.arena, parsed.top_decls[5], &mut f_exprs);
        for eid in f_exprs {
            collect_expr_def_refs(&parsed.arena, &resolved, eid, &mut refs);
        }
        let names: Vec<&str> = refs
            .iter()
            .filter_map(|d| resolved.def(*d).and_then(|i| interner.resolve(i.name)))
            .collect();
        for expected in ["h1", "h2", "h3", "h4", "bound_arg"] {
            assert!(
                names.contains(&expected),
                "expected stage ref `{expected}`, got {names:?}"
            );
        }
    }

    #[test]
    fn push_expr_children_covers_remap_and_empty_display() {
        use zed_span::Span;
        use zed_syntax::ast::{AstArena, DisplayExpr, Expr, RemapClause};
        let mut arena = AstArena::new();
        let sp = Span::synthetic();
        let base = arena.alloc_expr(Expr::Bool(true), sp);
        let val = arena.alloc_expr(Expr::Bool(false), sp);
        let remap = arena.alloc_expr(
            Expr::Remap(RemapClause {
                source: base,
                key_binders: Vec::new(),
                input_tupled: false,
                val_binder: zed_syntax::ast::RemapBinder {
                    name: None,
                    span: sp,
                },
                out_keys: Vec::new(),
                output_tupled: false,
                val_label: None,
                out_val: val,
                reducer: None,
            }),
            sp,
        );
        let disp = arena.alloc_expr(Expr::Display(DisplayExpr::Empty), sp);
        let mut stack = Vec::new();
        push_expr_children(&arena, remap, &mut stack);
        assert!(stack.contains(&base) && stack.contains(&val));
        stack.clear();
        push_expr_children(&arena, disp, &mut stack);
        assert!(stack.is_empty());
    }
}
