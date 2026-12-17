//! Exhaustive, strictly iterative AST callee dependency collector for
//! [`super::emit_items_in_scc_order`] (`O(V + E)`, zero `_` wildcards over
//! [`Expr`], [`Stmt`], [`Decl`], [`InitTarget`], or [`IndexKey`]).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::Expr::{
    Annotated, Array, Atom, Binary, Block, Bool, Call, Display, Else, Error, Field, Float, For, If,
    Index, InfixCall, Int, Is, Lambda, Loop, Match, MethodCall, MutMethodCall, Name, OpFunc,
    ParBool, Range, Rat, ReadFacet, Record, SafeField, String as StrLit, StringInterp, This, Tuple,
    Unary, With, WithFacet, Without,
};
use zed_syntax::ast::{
    AstArena, BoundaryItem, CallArg, Decl, DeclId, DisplayExpr, ExprId, ForGen, IndexKey,
    InitTarget, MatchArm, RecordField, Stmt, StmtId, StringPart,
};

use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;

#[derive(Default)]
pub(super) struct CalleeDeps {
    pub(super) defs: Vec<DefId>,
    pub(super) pun_syms: Vec<SymId>,
}

pub(super) fn collect_direct_callees(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    root: ExprId,
    out: &mut CalleeDeps,
) {
    let mut expr_work = vec![root];
    let mut stmt_work: Vec<StmtId> = Vec::new();
    while !expr_work.is_empty() || !stmt_work.is_empty() {
        while let Some(sid) = stmt_work.pop() {
            push_stmt_children(ast, sid, &mut expr_work);
        }
        if let Some(eid) = expr_work.pop() {
            if let Some(def_id) = typed.selected_call(eid) {
                out.defs.push(def_id);
                if let Some(sinfo) = typed.struct_info(def_id) {
                    expr_work.extend(sinfo.fields.iter().filter_map(|f| f.default));
                }
            }
            if let Some(plans) = typed.interp_holes(eid) {
                out.defs.extend(plans.iter().filter_map(|p| p.callee));
            }
            if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid) {
                out.defs.push(*def_id);
            }
            push_expr_children(ast, eid, &mut expr_work, &mut stmt_work, &mut out.pun_syms);
        }
    }
}

fn push_stmt_children(ast: &AstArena, sid: StmtId, exprs: &mut Vec<ExprId>) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Bind { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Emit {
            target: None,
            value,
        }
        | Stmt::Expr(value) => {
            exprs.push(*value);
        }
        Stmt::Initial { target, value, .. } => {
            match target {
                InitTarget::Typed { .. } | InitTarget::Names(_) => {}
                InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                    push_index_keys(keys, exprs);
                }
            }
            exprs.push(*value);
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            push_indexed_def_children(keys, *value, boundaries, exprs);
        }
        Stmt::Return(es) => exprs.extend(es.iter().copied()),
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            exprs.extend(target.keys.iter().copied());
            exprs.push(*value);
        }
        Stmt::Decl(did) => push_nested_decl(ast, *did, exprs),
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_nested_decl(ast: &AstArena, raw_id: DeclId, exprs: &mut Vec<ExprId>) {
    let did = unwrap_annotated(ast, raw_id);
    let Some(decl) = ast.decl(did) else {
        return;
    };
    match decl {
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            exprs.extend(params.iter().filter_map(|p| p.default));
            exprs.push(*body);
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => exprs.push(*value),
        Decl::Push { target, value } => {
            exprs.extend(target.keys.iter().copied());
            exprs.push(*value);
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_def_children(keys, *value, boundaries, exprs),
        Decl::Struct { .. }
        | Decl::TypeAlias { .. }
        | Decl::Interface { .. }
        | Decl::Law { .. }
        | Decl::Proof { .. }
        | Decl::Import { .. }
        | Decl::Annotated { .. }
        | Decl::UnitAnnot(_)
        | Decl::Signature { .. }
        | Decl::Error => {}
    }
}

fn push_indexed_def_children(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    exprs: &mut Vec<ExprId>,
) {
    push_index_keys(keys, exprs);
    exprs.push(value);
    for b in boundaries {
        push_index_keys(&b.keys, exprs);
        exprs.push(b.value);
    }
}

fn push_index_keys(keys: &[IndexKey], exprs: &mut Vec<ExprId>) {
    for key in keys {
        match key {
            IndexKey::Bound { iter, .. } => exprs.push(*iter),
            IndexKey::Expr { expr, .. } => exprs.push(*expr),
        }
    }
}

fn push_call(callee: ExprId, args: &[CallArg], exprs: &mut Vec<ExprId>, pun_syms: &mut Vec<SymId>) {
    exprs.push(callee);
    for a in args {
        if let Some(v) = a.value {
            exprs.push(v);
        } else {
            pun_syms.extend(a.label);
        }
    }
}

fn push_record_fields(fields: &[RecordField], exprs: &mut Vec<ExprId>, pun_syms: &mut Vec<SymId>) {
    for f in fields {
        if let Some(v) = f.value {
            exprs.push(v);
        } else {
            pun_syms.push(f.name);
        }
    }
}

fn push_match_arms(scrutinee: ExprId, arms: &[MatchArm], exprs: &mut Vec<ExprId>) {
    exprs.push(scrutinee);
    for a in arms {
        exprs.extend(a.guard);
        exprs.push(a.body);
    }
}

fn push_for_children(
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    exprs: &mut Vec<ExprId>,
) {
    exprs.extend(gens.iter().map(|g| g.iter));
    exprs.extend(guard);
    exprs.push(body);
}

fn push_interp_holes(parts: &[StringPart], exprs: &mut Vec<ExprId>) {
    exprs.extend(parts.iter().filter_map(|p| match *p {
        StringPart::Hole(h) => Some(h),
        StringPart::Literal(_) => None,
    }));
}

fn push_expr_children(
    ast: &AstArena,
    eid: ExprId,
    exprs: &mut Vec<ExprId>,
    stmts: &mut Vec<StmtId>,
    pun_syms: &mut Vec<SymId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Int(_)
        | Rat(_)
        | Float(_)
        | StrLit(_)
        | Bool(_)
        | Name(_)
        | This
        | Atom(_)
        | Display(DisplayExpr::Empty)
        | OpFunc(_)
        | zed_syntax::ast::Expr::Hole
        | Error => {}
        Unary { operand: e, .. }
        | Is { expr: e, .. }
        | Field { receiver: e, .. }
        | SafeField { receiver: e, .. }
        | ReadFacet { receiver: e, .. }
        | Without { base: e, .. }
        | Loop { body: e, .. }
        | Annotated { expr: e, .. } => exprs.push(*e),
        Binary { lhs: a, rhs: b, .. }
        | InfixCall { lhs: a, rhs: b, .. }
        | Index {
            receiver: a,
            index: b,
        } => exprs.extend([*a, *b]),
        Range { start, end, .. } => exprs.extend(std::iter::once(*start).chain(*end)),
        Tuple(xs) | Array(xs) | ParBool { operands: xs, .. } | Display(DisplayExpr::Set(xs)) => {
            exprs.extend(xs.iter().copied());
        }
        Display(DisplayExpr::Map(es) | DisplayExpr::BiMap(es)) => {
            exprs.extend(es.iter().flat_map(|&(k, v)| [k, v]))
        }
        StringInterp { parts, .. } => push_interp_holes(parts, exprs),
        Record(fs) => push_record_fields(fs, exprs, pun_syms),
        With { base, updates } => {
            exprs.extend(std::iter::once(*base).chain(updates.iter().map(|u| u.value)));
        }
        Call { callee: r, args }
        | MethodCall {
            receiver: r, args, ..
        }
        | MutMethodCall {
            receiver: r, args, ..
        }
        | WithFacet { base: r, args, .. } => push_call(*r, args, exprs, pun_syms),
        Block { stmts: bs, tail } => {
            stmts.extend(bs.iter().copied());
            exprs.extend(*tail);
        }
        Lambda { params, body } => {
            exprs.extend(
                params
                    .iter()
                    .filter_map(|p| p.default)
                    .chain(std::iter::once(*body)),
            );
        }
        If {
            cond: c,
            then_branch: t,
            else_branch: e,
        } => exprs.extend([*c, *t].into_iter().chain(*e)),
        Else { expr: b, arms } => {
            exprs.extend(std::iter::once(*b).chain(arms.iter().map(|a| a.body)));
        }
        Match { scrutinee, arms } => push_match_arms(*scrutinee, arms, exprs),
        For { gens, guard, body } => push_for_children(gens, *guard, *body, exprs),
        zed_syntax::ast::Expr::Remap(r) => r.for_each_child_expr(|c| exprs.push(c)),
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::ast::{Decl, DeclId, ExprId, StmtId};

    use super::*;
    use crate::check_module_source;

    #[test]
    fn callees_exhaustive_stmt_and_nested_decl_forms() {
        let src = r#"
h(x: int) -> int = x + 1;
top(n: int) -> int {
    type LocalAlias = int;
    local _r = loop i {
        while i < 1;
        initial a[0] = h(n);
        a[k in 0..<h(n)] = h(k) with a[-1] = h(0);
        a'[0] <- h(i);
        break;
    };
    @checked local _p = h(n);
    @checked top::out <- h(n);
    h(n)
}
empty_blk() -> int {
    break;
}
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
        let h_def = resolved.decl_def(parsed.top_decls[0]);
        let mut deps = CalleeDeps::default();
        for &did in &parsed.top_decls[1..] {
            if let Some(Decl::Function { body, .. }) = parsed.arena.decl(did) {
                collect_direct_callees(&parsed.arena, &resolved, &typed, *body, &mut deps);
            }
        }
        let h_hits = h_def.map_or(0, |hd| deps.defs.iter().filter(|&&d| d == hd).count());
        assert_eq!(
            h_hits, 24,
            "expected exact 24 callees of h (incl. 9 from Stmt::IndexedDef), got {h_hits}"
        );
        let mut exprs = Vec::new();
        let mut stmts = Vec::new();
        let mut puns = Vec::new();
        push_stmt_children(&parsed.arena, StmtId(99_999), &mut exprs);
        push_nested_decl(&parsed.arena, DeclId(99_999), &mut exprs);
        push_expr_children(
            &parsed.arena,
            ExprId(99_999),
            &mut exprs,
            &mut stmts,
            &mut puns,
        );
        assert!(exprs.is_empty());
    }
}
