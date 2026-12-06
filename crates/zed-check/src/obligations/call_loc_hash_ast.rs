//! Compound, aggregate, loop, and miscellaneous AST expression hashers backing
//! [`super::call_loc_hash`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, BoundaryItem, Decl, DeclId, DisplayExpr, Expr, ExprId, IndexKey,
    Pat, PatId, PushTarget, StringPart, StructField,
};

use super::call_loc_hash::{HashTask, expr_is_tainted, sym_str, write_sym_lit};

pub(super) fn is_diagnostic_name(interner: &Interner, sym: SymId) -> bool {
    matches!(
        sym_str(interner, sym),
        "assert"
            | "assertEq"
            | "log"
            | "logInfo"
            | "logWarn"
            | "logError"
            | "debugLog"
            | "reportDiag"
            | "failWithLocation"
            | "trace"
    )
}

pub(super) fn peel_annots(ast: &AstArena, mut decl_id: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(decl_id) {
        annots.extend(a.iter().cloned());
        decl_id = *decl;
    }
    (annots, decl_id)
}

pub(super) fn has_annot(annots: &[Annot], interner: &Interner, target: &str) -> bool {
    annots.iter().any(|a| sym_str(interner, a.name) == target)
}

fn push_pat_untaint_tasks(ast: &AstArena, root: PatId, out: &mut Vec<HashTask>) {
    let mut pstack = vec![root];
    while let Some(pid) = pstack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => out.push(HashTask::BindLocal(*sym, false, false, true)),
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                for f in fields {
                    match f.pat {
                        Some(sub) => pstack.push(sub),
                        None => out.push(HashTask::BindLocal(f.name, false, false, true)),
                    }
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                for f in fields {
                    match f.pat {
                        Some(sub) => pstack.push(sub),
                        None => out.push(HashTask::BindLocal(f.name, false, false, true)),
                    }
                }
                pstack.extend(positional.iter().copied());
            }
            Pat::Tuple(items) | Pat::Or(items) => pstack.extend(items.iter().copied()),
            Pat::List { items, rest } => {
                if let Some(sym) = rest {
                    out.push(HashTask::BindLocal(*sym, false, false, true));
                }
                pstack.extend(items.iter().copied());
            }
            _ => {}
        }
    }
}

pub(super) fn hash_expr_compound(
    h: &mut Hasher,
    ast: &AstArena,
    expr: &Expr,
    interner: &Interner,
    stack: &mut Vec<HashTask>,
) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.write_tag(22);
            h.write_tag(u8::from(else_branch.is_some()));
            if let Some(el) = else_branch {
                stack.push(HashTask::Expr(*el));
            }
            stack.push(HashTask::Expr(*then_branch));
            stack.push(HashTask::Expr(*cond));
        }
        Expr::Match { scrutinee, arms } => {
            h.write_tag(23);
            h.write_u64(arms.len() as u64);
            for a in arms.iter().rev() {
                stack.push(HashTask::PopScope);
                stack.push(HashTask::Expr(a.body));
                if let Some(g) = a.guard {
                    stack.push(HashTask::Expr(g));
                }
                push_pat_untaint_tasks(ast, a.pat, stack);
                stack.push(HashTask::EnterScope);
            }
            stack.push(HashTask::Expr(*scrutinee));
        }
        Expr::Else { expr: inner, arms } => {
            h.write_tag(24);
            h.write_u64(arms.len() as u64);
            for a in arms.iter().rev() {
                stack.push(HashTask::PopScope);
                stack.push(HashTask::Expr(a.body));
                if let Some(p) = a.pat {
                    push_pat_untaint_tasks(ast, p, stack);
                }
                stack.push(HashTask::EnterScope);
            }
            stack.push(HashTask::Expr(*inner));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            write_sym_lit(h, 25, *method, interner);
            h.write_u64(args.len() as u64);
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(HashTask::Expr(v));
                }
            }
            stack.push(HashTask::Expr(*receiver));
        }
        Expr::InfixCall { op, lhs, rhs } => {
            write_sym_lit(h, 26, *op, interner);
            stack.push(HashTask::Expr(*rhs));
            stack.push(HashTask::Expr(*lhs));
        }
        _ => hash_expr_data(h, expr, interner, stack),
    }
}

fn hash_expr_data(h: &mut Hasher, expr: &Expr, interner: &Interner, stack: &mut Vec<HashTask>) {
    match expr {
        Expr::Tuple(es) => {
            h.write_tag(27);
            h.write_u64(es.len() as u64);
            stack.extend(es.iter().rev().copied().map(HashTask::Expr));
        }
        Expr::Array(es) => {
            h.write_tag(28);
            h.write_u64(es.len() as u64);
            stack.extend(es.iter().rev().copied().map(HashTask::Expr));
        }
        Expr::Record(fs) => {
            h.write_tag(29);
            h.write_u64(fs.len() as u64);
            for f in fs.iter().rev() {
                h.write_str(sym_str(interner, f.name));
                if let Some(v) = f.value {
                    stack.push(HashTask::Expr(v));
                }
            }
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            write_sym_lit(h, 30, *field, interner);
            stack.push(HashTask::Expr(*receiver));
        }
        Expr::Index { receiver, index } => {
            h.write_tag(31);
            stack.push(HashTask::Expr(*index));
            stack.push(HashTask::Expr(*receiver));
        }
        Expr::With { base, updates } => {
            h.write_tag(35);
            for u in updates.iter().rev() {
                stack.push(HashTask::Expr(u.value));
            }
            stack.push(HashTask::Expr(*base));
        }
        Expr::WithFacet { base, facet, args } => {
            write_sym_lit(h, 36, *facet, interner);
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(HashTask::Expr(v));
                }
            }
            stack.push(HashTask::Expr(*base));
        }
        _ => hash_expr_loops(h, expr, interner, stack),
    }
}

fn hash_expr_loops(h: &mut Hasher, expr: &Expr, interner: &Interner, stack: &mut Vec<HashTask>) {
    match expr {
        Expr::Lambda { params, body } => {
            h.write_tag(32);
            h.write_u64(params.len() as u64);
            for p in params {
                h.write_str(sym_str(interner, p.name));
            }
            stack.push(HashTask::PopScope);
            stack.push(HashTask::Expr(*body));
            for p in params {
                stack.push(HashTask::BindLocal(p.name, false, false, true));
            }
            stack.push(HashTask::EnterScope);
        }
        Expr::Loop { step_var, body } => {
            h.write_tag(33);
            stack.push(HashTask::PopScope);
            stack.push(HashTask::Expr(*body));
            if let Some(sv) = step_var {
                h.write_str(sym_str(interner, *sv));
                stack.push(HashTask::BindLocal(*sv, false, false, false));
            }
            stack.push(HashTask::EnterScope);
        }
        Expr::For { gens, guard, body } => {
            h.write_tag(34);
            h.write_u64(gens.len() as u64);
            stack.push(HashTask::PopScope);
            stack.push(HashTask::Expr(*body));
            if let Some(g) = guard {
                stack.push(HashTask::Expr(*g));
            }
            for g in gens.iter().rev() {
                for b in &g.binders {
                    if let BindTarget::Name(sym) = b {
                        h.write_str(sym_str(interner, *sym));
                        stack.push(HashTask::BindLocal(*sym, false, false, true));
                    }
                }
                stack.push(HashTask::Expr(g.iter));
            }
            stack.push(HashTask::EnterScope);
        }
        Expr::Range { start, kind, end } => {
            h.write_tag(37);
            h.write_str(&format!("{kind:?}"));
            if let Some(e) = end {
                stack.push(HashTask::Expr(*e));
            }
            stack.push(HashTask::Expr(*start));
        }
        _ => hash_expr_misc(h, expr, interner, stack),
    }
}

fn hash_expr_misc(h: &mut Hasher, expr: &Expr, interner: &Interner, stack: &mut Vec<HashTask>) {
    match expr {
        Expr::ParBool { op, operands } => {
            h.write_tag(38);
            h.write_str(&format!("{op:?}"));
            h.write_u64(operands.len() as u64);
            stack.extend(operands.iter().rev().copied().map(HashTask::Expr));
        }
        Expr::StringInterp { parts, .. } => {
            h.write_tag(39);
            for p in parts.iter().rev() {
                match p {
                    StringPart::Literal(s) => h.write_str(sym_str(interner, *s)),
                    StringPart::Hole(e) => stack.push(HashTask::Expr(*e)),
                }
            }
        }
        Expr::Display(DisplayExpr::Set(es)) => {
            h.write_tag(40);
            stack.extend(es.iter().rev().copied().map(HashTask::Expr));
        }
        Expr::Display(DisplayExpr::Map(ps)) => {
            h.write_tag(41);
            for &(k, v) in ps.iter().rev() {
                stack.push(HashTask::Expr(v));
                stack.push(HashTask::Expr(k));
            }
        }
        Expr::ReadFacet { receiver, facet } => {
            write_sym_lit(h, 42, *facet, interner);
            stack.push(HashTask::Expr(*receiver));
        }
        Expr::Is {
            expr: e, negated, ..
        } => {
            h.write_tag(43);
            h.write_tag(u8::from(*negated));
            stack.push(HashTask::Expr(*e));
        }
        Expr::OpFunc(op) => {
            h.write_tag(44);
            h.write_str(&format!("{op:?}"));
        }
        _ => h.write_tag(45),
    }
}

/// Collects top-level `Decl::Struct` field headers and default expressions into
/// `h` / `exprs` for [`super::call_loc_hash::semantic_ast_digest_erasing_call_location`].
pub(super) fn hash_top_struct_header(
    h: &mut Hasher,
    name: SymId,
    fields: &[StructField],
    interner: &Interner,
    exprs: &mut Vec<ExprId>,
) {
    h.write_tag(3);
    h.write_str(sym_str(interner, name));
    h.write_u64(fields.len() as u64);
    for f in fields {
        match f {
            StructField::Typed {
                name: fname,
                default,
                ..
            } => {
                h.write_tag(1);
                h.write_str(sym_str(interner, *fname));
                h.write_tag(u8::from(default.is_some()));
                if let Some(d) = default {
                    exprs.push(*d);
                }
            }
            StructField::Import { path, .. } => {
                h.write_tag(2);
                h.write_u64(path.len() as u64);
                for &sym in path {
                    h.write_str(sym_str(interner, sym));
                }
            }
        }
    }
}

/// Collects top-level `Decl::IndexedDef` headers and expressions.
pub(super) fn hash_top_indexed_header(
    h: &mut Hasher,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    interner: &Interner,
    exprs: &mut Vec<ExprId>,
) {
    h.write_tag(4);
    h.write_str(sym_str(interner, name));
    h.write_u64(keys.len() as u64);
    push_index_keys_for_hash(h, keys, interner, exprs);
    h.write_u64(boundaries.len() as u64);
    for b in boundaries {
        push_index_keys_for_hash(h, &b.keys, interner, exprs);
        exprs.push(b.value);
    }
    exprs.push(value);
}

/// Collects top-level `Decl::Push` target metadata and expressions.
pub(super) fn hash_top_push_header(
    h: &mut Hasher,
    target: &PushTarget,
    value: ExprId,
    interner: &Interner,
    exprs: &mut Vec<ExprId>,
) {
    h.write_tag(6);
    h.write_u64(target.path.len() as u64);
    for &p in &target.path {
        h.write_str(sym_str(interner, p));
    }
    h.write_tag(u8::from(target.port.is_some()));
    if let Some(p) = target.port {
        h.write_str(sym_str(interner, p));
    }
    h.write_u64(target.keys.len() as u64);
    exprs.extend(target.keys.iter().copied());
    exprs.push(value);
}

fn push_index_keys_for_hash(
    h: &mut Hasher,
    keys: &[IndexKey],
    interner: &Interner,
    exprs: &mut Vec<ExprId>,
) {
    for k in keys {
        match k {
            IndexKey::Bound { name, iter, .. } => {
                h.write_tag(1);
                h.write_str(sym_str(interner, *name));
                exprs.push(*iter);
            }
            IndexKey::Expr { expr, .. } => {
                h.write_tag(2);
                exprs.push(*expr);
            }
        }
    }
}

/// Hashes a nested non-erasable function or method declaration into `h`,
/// stripping `callLocation`-defaulted parameters cleanly.
pub(super) fn step_hash_nested_fn(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &Interner,
    tainted: &FastHashSet<SymId>,
    inner_id: DeclId,
    stack: &mut Vec<HashTask>,
) {
    let Some(
        Decl::Function {
            name, params, body, ..
        }
        | Decl::Method {
            name, params, body, ..
        },
    ) = ast.decl(inner_id)
    else {
        return;
    };
    h.write_tag(46);
    h.write_str(sym_str(interner, *name));
    let mut kept_params: Vec<(SymId, Option<ExprId>)> = Vec::new();
    let mut tainted_params: Vec<SymId> = Vec::new();
    for p in params {
        if p.default
            .is_some_and(|d| expr_is_tainted(ast, d, interner, tainted))
        {
            tainted_params.push(p.name);
        } else {
            kept_params.push((p.name, p.default));
        }
    }
    h.write_u64(kept_params.len() as u64);
    for &(pname, def) in &kept_params {
        h.write_str(sym_str(interner, pname));
        h.write_tag(u8::from(def.is_some()));
    }
    stack.push(HashTask::PopScope);
    stack.push(HashTask::Expr(*body));
    for &(pname, _) in &kept_params {
        stack.push(HashTask::BindLocal(pname, false, false, true));
    }
    for tname in tainted_params {
        stack.push(HashTask::BindLocal(tname, true, false, true));
    }
    stack.push(HashTask::EnterScope);
    for &(_, def) in kept_params.iter().rev() {
        if let Some(d) = def {
            stack.push(HashTask::Expr(d));
        }
    }
}
