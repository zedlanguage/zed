//! Canonical semantic AST hashing with diagnostic-only `callLocation` metadata
//! completely erased (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, Decl, DeclId, DisplayExpr, Expr, ExprId, Stmt, StringPart,
};

pub(super) const CALL_LOCATION_IDENT: &str = "callLocation";

pub(super) fn expr_is_tainted(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    tainted: &FastHashSet<SymId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match ast.expr(id) {
            Some(Expr::Name(s))
                if sym_str(interner, *s) == CALL_LOCATION_IDENT || tainted.contains(s) =>
            {
                return true;
            }
            Some(
                Expr::Field { receiver, .. }
                | Expr::SafeField { receiver, .. }
                | Expr::Annotated { expr: receiver, .. },
            ) => stack.push(*receiver),
            Some(Expr::Tuple(es) | Expr::Array(es)) => stack.extend(es.iter().copied()),
            Some(Expr::Record(fs)) => {
                for f in fs {
                    if let Some(v) = f.value {
                        stack.push(v);
                    } else if sym_str(interner, f.name) == CALL_LOCATION_IDENT
                        || tainted.contains(&f.name)
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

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

pub(super) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}

/// Computes a canonical `Domain::Zir` BLAKE3 semantic digest over `top_decls`
/// after erasing diagnostic-only `callLocation` parameters and diagnostic
/// `@log`/assertion provenance arguments (`design/04-06 §1.1(6)`).
#[must_use]
pub fn semantic_ast_digest_erasing_call_location(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str("zed.check.obligations.call_loc_erased.v1");
    let empty = FastHashSet::default();
    for &did in top_decls {
        let (annots, inner) = peel_annots(ast, did);
        if has_annot(&annots, interner, "diagnostic") {
            continue;
        }
        match ast.decl(inner) {
            Some(
                Decl::Function {
                    name, params, body, ..
                }
                | Decl::Method {
                    name, params, body, ..
                },
            ) => {
                h.write_tag(1);
                h.write_str(sym_str(interner, *name));
                let mut fn_tainted = FastHashSet::default();
                for p in params {
                    if p.default
                        .is_some_and(|d| expr_is_tainted(ast, d, interner, &empty))
                    {
                        fn_tainted.insert(p.name);
                        continue;
                    }
                    h.write_str(sym_str(interner, p.name));
                }
                hash_expr_erasing_call_loc(&mut h, ast, *body, interner, &fn_tainted);
            }
            Some(Decl::Bind { value, .. }) => {
                h.write_tag(2);
                hash_expr_erasing_call_loc(&mut h, ast, *value, interner, &empty);
            }
            _ => {}
        }
    }
    h.finish()
}

fn write_sym_lit(h: &mut Hasher, tag: u8, s: SymId, interner: &Interner) {
    h.write_tag(tag);
    h.write_str(sym_str(interner, s));
}

fn hash_expr_erasing_call_loc(
    h: &mut Hasher,
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    tainted: &FastHashSet<SymId>,
) {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        let Some(expr) = ast.expr(id) else {
            continue;
        };
        match expr {
            Expr::Int(s) => write_sym_lit(h, 10, *s, interner),
            Expr::Rat(s) => write_sym_lit(h, 11, *s, interner),
            Expr::Float(s) => write_sym_lit(h, 12, *s, interner),
            Expr::String(s) => write_sym_lit(h, 13, *s, interner),
            Expr::Atom(s) => write_sym_lit(h, 14, *s, interner),
            Expr::Bool(b) => {
                h.write_tag(15);
                h.write_tag(u8::from(*b));
            }
            Expr::This => h.write_tag(16),
            Expr::Name(s) => {
                if sym_str(interner, *s) != CALL_LOCATION_IDENT && !tainted.contains(s) {
                    write_sym_lit(h, 17, *s, interner);
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                h.write_tag(18);
                h.write_str(&format!("{op:?}"));
                stack.push(*rhs);
                stack.push(*lhs);
            }
            Expr::Unary { op, operand } => {
                h.write_tag(19);
                h.write_str(&format!("{op:?}"));
                stack.push(*operand);
            }
            Expr::Call { callee, args } => {
                if let Some(Expr::Name(s)) = ast.expr(*callee)
                    && is_diagnostic_name(interner, *s)
                {
                    continue;
                }
                h.write_tag(20);
                let kept: Vec<ExprId> = args
                    .iter()
                    .filter_map(|a| a.value)
                    .filter(|&v| !expr_is_tainted(ast, v, interner, tainted))
                    .collect();
                h.write_u64(kept.len() as u64);
                for v in kept.into_iter().rev() {
                    stack.push(v);
                }
                stack.push(*callee);
            }
            Expr::Block { stmts, tail } => {
                hash_block_erased(h, ast, stmts, *tail, interner, tainted, &mut stack);
            }
            Expr::Annotated { expr: inner, .. } => stack.push(*inner),
            _ => hash_expr_compound(h, expr, interner, &mut stack),
        }
    }
}

fn hash_block_erased(
    h: &mut Hasher,
    ast: &AstArena,
    stmts: &[zed_syntax::ast::StmtId],
    tail: Option<ExprId>,
    interner: &Interner,
    tainted: &FastHashSet<SymId>,
    stack: &mut Vec<ExprId>,
) {
    let mut kept = Vec::new();
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Expr(e) | Stmt::Bind { value: e, .. })
                if !is_erased_stmt(ast, *e, interner, tainted) =>
            {
                kept.push(*e);
            }
            Some(Stmt::While(e) | Stmt::Until(e) | Stmt::Initial { value: e, .. }) => {
                kept.push(*e);
            }
            Some(Stmt::Return(es)) => kept.extend(es.iter().copied()),
            Some(Stmt::Push { value, .. }) => kept.push(*value),
            _ => {}
        }
    }
    if kept.is_empty()
        && let Some(t) = tail
    {
        stack.push(t);
    } else {
        h.write_tag(21);
        h.write_u64(kept.len() as u64);
        h.write_tag(u8::from(tail.is_some()));
        if let Some(t) = tail {
            stack.push(t);
        }
        for e in kept.into_iter().rev() {
            stack.push(e);
        }
    }
}

fn hash_expr_compound(h: &mut Hasher, expr: &Expr, interner: &Interner, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.write_tag(22);
            h.write_tag(u8::from(else_branch.is_some()));
            if let Some(el) = else_branch {
                stack.push(*el);
            }
            stack.push(*then_branch);
            stack.push(*cond);
        }
        Expr::Match { scrutinee, arms } => {
            h.write_tag(23);
            h.write_u64(arms.len() as u64);
            for a in arms.iter().rev() {
                stack.push(a.body);
                if let Some(g) = a.guard {
                    stack.push(g);
                }
            }
            stack.push(*scrutinee);
        }
        Expr::Else { expr: inner, arms } => {
            h.write_tag(24);
            h.write_u64(arms.len() as u64);
            for a in arms.iter().rev() {
                stack.push(a.body);
            }
            stack.push(*inner);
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
                    stack.push(v);
                }
            }
            stack.push(*receiver);
        }
        Expr::InfixCall { op, lhs, rhs } => {
            write_sym_lit(h, 26, *op, interner);
            stack.push(*rhs);
            stack.push(*lhs);
        }
        _ => hash_expr_data(h, expr, interner, stack),
    }
}

fn hash_expr_data(h: &mut Hasher, expr: &Expr, interner: &Interner, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Tuple(es) => {
            h.write_tag(27);
            h.write_u64(es.len() as u64);
            stack.extend(es.iter().rev().copied());
        }
        Expr::Array(es) => {
            h.write_tag(28);
            h.write_u64(es.len() as u64);
            stack.extend(es.iter().rev().copied());
        }
        Expr::Record(fs) => {
            h.write_tag(29);
            h.write_u64(fs.len() as u64);
            for f in fs.iter().rev() {
                h.write_str(sym_str(interner, f.name));
                if let Some(v) = f.value {
                    stack.push(v);
                }
            }
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            write_sym_lit(h, 30, *field, interner);
            stack.push(*receiver);
        }
        Expr::Index { receiver, index } => {
            h.write_tag(31);
            stack.push(*index);
            stack.push(*receiver);
        }
        Expr::With { base, updates } => {
            h.write_tag(35);
            for u in updates.iter().rev() {
                stack.push(u.value);
            }
            stack.push(*base);
        }
        Expr::WithFacet { base, facet, args } => {
            write_sym_lit(h, 36, *facet, interner);
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(v);
                }
            }
            stack.push(*base);
        }
        _ => hash_expr_loops(h, expr, interner, stack),
    }
}

fn hash_expr_loops(h: &mut Hasher, expr: &Expr, interner: &Interner, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Lambda { params, body } => {
            h.write_tag(32);
            h.write_u64(params.len() as u64);
            for p in params {
                h.write_str(sym_str(interner, p.name));
            }
            stack.push(*body);
        }
        Expr::Loop { step_var, body } => {
            h.write_tag(33);
            if let Some(sv) = step_var {
                h.write_str(sym_str(interner, *sv));
            }
            stack.push(*body);
        }
        Expr::For { gens, guard, body } => {
            h.write_tag(34);
            h.write_u64(gens.len() as u64);
            stack.push(*body);
            if let Some(g) = guard {
                stack.push(*g);
            }
            for g in gens.iter().rev() {
                for b in &g.binders {
                    if let BindTarget::Name(sym) = b {
                        h.write_str(sym_str(interner, *sym));
                    }
                }
                stack.push(g.iter);
            }
        }
        Expr::Range { start, kind, end } => {
            h.write_tag(37);
            h.write_str(&format!("{kind:?}"));
            if let Some(e) = end {
                stack.push(*e);
            }
            stack.push(*start);
        }
        _ => hash_expr_misc(h, expr, interner, stack),
    }
}

fn hash_expr_misc(h: &mut Hasher, expr: &Expr, interner: &Interner, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::ParBool { op, operands } => {
            h.write_tag(38);
            h.write_str(&format!("{op:?}"));
            h.write_u64(operands.len() as u64);
            stack.extend(operands.iter().rev().copied());
        }
        Expr::StringInterp { parts, .. } => {
            h.write_tag(39);
            for p in parts.iter().rev() {
                match p {
                    StringPart::Literal(s) => h.write_str(sym_str(interner, *s)),
                    StringPart::Hole(e) => stack.push(*e),
                }
            }
        }
        Expr::Display(DisplayExpr::Set(es)) => {
            h.write_tag(40);
            stack.extend(es.iter().rev().copied());
        }
        Expr::Display(DisplayExpr::Map(ps)) => {
            h.write_tag(41);
            for &(k, v) in ps.iter().rev() {
                stack.push(v);
                stack.push(k);
            }
        }
        Expr::ReadFacet { receiver, facet } => {
            write_sym_lit(h, 42, *facet, interner);
            stack.push(*receiver);
        }
        Expr::Is {
            expr: e, negated, ..
        } => {
            h.write_tag(43);
            h.write_tag(u8::from(*negated));
            stack.push(*e);
        }
        Expr::OpFunc(op) => {
            h.write_tag(44);
            h.write_str(&format!("{op:?}"));
        }
        _ => h.write_tag(45),
    }
}

fn is_erased_stmt(
    ast: &AstArena,
    expr_id: ExprId,
    interner: &Interner,
    tainted: &FastHashSet<SymId>,
) -> bool {
    if expr_is_tainted(ast, expr_id, interner, tainted) {
        return true;
    }
    matches!(
        ast.expr(expr_id),
        Some(Expr::Call { callee, .. })
            if matches!(ast.expr(*callee), Some(Expr::Name(s)) if is_diagnostic_name(interner, *s))
    )
}
