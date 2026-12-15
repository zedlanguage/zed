//! Iterative alpha-normalized expression and statement hashing helpers
//! backing [`crate::export_hash`].

mod data;

use zed_hash::Hasher;
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, CallArg, Decl, Expr, ExprId, Stmt, StmtId, TypeId};

use self::data::{hash_dot_bind_meta, hash_step_expr_data};
use crate::export_hash::{HashWork, LocalHashEnv};
use crate::export_hash_gen::{hash_indexed_def, hash_push, hash_stmt_initial};
use crate::export_hash_ty::{AlphaScope, hash_call_args, hash_lit, hash_sym_slice};

pub(crate) fn hash_ident_ref(
    sym: SymId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    alpha: &AlphaScope,
    h: &mut Hasher,
) {
    if let Some(slot) = alpha.lookup(sym) {
        h.write_tag(0x46);
        h.write_u32(slot);
    } else {
        hash_local_ref(sym, interner, local_env, h);
    }
}

pub(crate) fn hash_local_ref(
    sym: SymId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    h: &mut Hasher,
) {
    if local_env.self_sym == Some(sym) {
        h.write_tag(0x49);
    } else if let Some(&scc_slot) = local_env.scc_slots.get(&sym) {
        h.write_tag(0x62);
        h.write_u32(scc_slot);
    } else if let Some(&local_digest) = local_env.resolved.get(&sym) {
        h.write_tag(0x47);
        h.write_digest(local_digest);
    } else {
        h.write_tag(0x48);
        h.write_str(interner.resolve_or_empty(sym));
    }
}

pub(crate) fn has_local_binding(sym: SymId, local_env: &LocalHashEnv<'_>) -> bool {
    local_env.self_sym == Some(sym)
        || local_env.scc_slots.contains_key(&sym)
        || local_env.resolved.contains_key(&sym)
}

fn receiver_unit_path<'a>(
    arena: &AstArena,
    receiver: ExprId,
    alpha: &AlphaScope,
    local_env: &'a LocalHashEnv<'a>,
) -> Option<&'a [SymId]> {
    let Expr::Name(sym) = arena.expr(receiver)? else {
        return None;
    };
    if alpha.lookup(*sym).is_some()
        || has_local_binding(*sym, local_env)
        || local_env.top_non_local.contains(sym)
    {
        return None;
    }
    local_env.unit_aliases.get(sym).map(Vec::as_slice)
}

pub(crate) fn hash_step_stmt(
    arena: &AstArena,
    id: StmtId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    h: &mut Hasher,
    alpha: &AlphaScope,
    work: &mut Vec<HashWork>,
) {
    let Some(stmt) = arena.stmt(id) else {
        return;
    };
    if arena.syntax_mode() == zed_syntax::SyntaxMode::DotAssign
        && let Some(meta) = arena.stmt_dot_meta(id)
    {
        hash_dot_bind_meta(meta, stmt, interner, h);
    }
    match stmt {
        Stmt::Bind {
            local,
            targets,
            ty,
            value,
        } => hash_stmt_bind(*local, targets, *ty, *value, h, work),
        Stmt::Initial {
            target,
            value,
            carry_forward,
        } => hash_stmt_initial(
            target,
            *value,
            *carry_forward,
            interner,
            local_env,
            alpha,
            h,
            work,
        ),
        Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        } => hash_indexed_def(
            0x3C, false, *name, keys, *value, boundaries, false, true, interner, h, work,
        ),
        Stmt::Push { target, value } => {
            hash_push(0x32, target, *value, interner, local_env, alpha, h, work);
        }
        Stmt::Emit { target, value } => {
            crate::walk_spec::hash_emit_stmt(
                target.as_ref(),
                *value,
                interner,
                local_env,
                alpha,
                h,
                work,
            );
        }
        other => hash_step_stmt_simple(other, h, work),
    }
}

fn hash_stmt_bind(
    local: bool,
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x30);
    if local {
        h.write_tag(0x37);
    }
    h.write_u64(u64::try_from(targets.len()).unwrap_or(u64::MAX));
    h.write_bool(ty.is_some());
    for t in targets.iter().rev() {
        match t {
            BindTarget::Name(sym) => {
                h.write_tag(0x35);
                work.push(HashWork::BindLocal(*sym));
            }
            BindTarget::Wild => h.write_tag(0x36),
        }
    }
    work.push(HashWork::Expr(value));
    if let Some(t) = ty {
        work.push(HashWork::Type(t));
    }
}

fn hash_step_stmt_simple(stmt: &Stmt, h: &mut Hasher, work: &mut Vec<HashWork>) {
    match stmt {
        Stmt::While(e) => {
            h.write_tag(0x39);
            work.push(HashWork::Expr(*e));
        }
        Stmt::Until(e) => {
            h.write_tag(0x3A);
            work.push(HashWork::Expr(*e));
        }
        Stmt::Break => h.write_tag(0x3B),
        Stmt::Return(exprs) => {
            h.write_tag(0x31);
            h.write_u64(u64::try_from(exprs.len()).unwrap_or(u64::MAX));
            for &e in exprs.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        Stmt::Expr(e) => {
            h.write_tag(0x33);
            work.push(HashWork::Expr(*e));
        }
        Stmt::Decl(d) => {
            h.write_tag(0x34);
            work.push(HashWork::Decl(*d));
        }
        Stmt::Error
        | Stmt::Bind { .. }
        | Stmt::Initial { .. }
        | Stmt::IndexedDef { .. }
        | Stmt::Push { .. }
        | Stmt::Emit { .. } => h.write_tag(0x3F),
    }
}

pub(crate) fn hash_step_expr(
    arena: &AstArena,
    id: ExprId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    h: &mut Hasher,
    alpha: &AlphaScope,
    work: &mut Vec<HashWork>,
) {
    let Some(expr) = arena.expr(id) else {
        return;
    };
    match expr {
        Expr::Int(s) => hash_lit(0x40, *s, interner, h),
        Expr::Rat(s) => hash_lit(0x41, *s, interner, h),
        Expr::Float(s) => hash_lit(0x42, *s, interner, h),
        Expr::String(s) => hash_lit(0x43, *s, interner, h),
        Expr::StringInterp { parts, .. } => {
            // Distinct unused tag 0x67 (disjoint from Expr::Unary = 0x4B).
            h.write_tag(0x67);
            h.write_u64(u64::try_from(parts.len()).unwrap_or(u64::MAX));
            if let Some(utf8_sym) = interner.get("Utf8String") {
                hash_ident_ref(utf8_sym, interner, local_env, alpha, h);
            } else {
                h.write_tag(0x48);
                h.write_str("Utf8String");
            }
            for part in parts.iter().rev() {
                if let zed_syntax::ast::StringPart::Hole(e) = part {
                    work.push(HashWork::Expr(*e));
                }
            }
            for part in parts {
                match part {
                    zed_syntax::ast::StringPart::Literal(s) => {
                        h.write_tag(0x01);
                        h.write_str(interner.resolve_or_empty(*s));
                    }
                    zed_syntax::ast::StringPart::Hole(_) => h.write_tag(0x02),
                }
            }
        }
        Expr::Bool(b) => {
            h.write_tag(0x44);
            h.write_bool(*b);
        }
        Expr::Atom(s) => hash_lit(0x45, *s, interner, h),
        Expr::Name(sym) => hash_ident_ref(*sym, interner, local_env, alpha, h),
        Expr::This => h.write_tag(0x4A),
        other => hash_step_expr_ops(arena, other, interner, local_env, alpha, h, work),
    }
}

fn hash_member_with_optional_local(
    tag: u8,
    member: SymId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    h: &mut Hasher,
) {
    h.write_tag(tag);
    h.write_str(interner.resolve_or_empty(member));
    let has_local = has_local_binding(member, local_env);
    h.write_bool(has_local);
    if has_local {
        hash_local_ref(member, interner, local_env, h);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "member access alpha-hasher disambiguates unit qualifiers and optional local UFCS"
)]
fn hash_member_access(
    arena: &AstArena,
    unit_tag: u8,
    member_tag: u8,
    receiver: ExprId,
    member: SymId,
    args: Option<&[CallArg]>,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    if let Some(unit_path) = receiver_unit_path(arena, receiver, alpha, local_env) {
        h.write_tag(unit_tag);
        hash_sym_slice(unit_path, interner, h);
        h.write_str(interner.resolve_or_empty(member));
        if let Some(call_args) = args {
            hash_call_args(call_args, interner, h, work);
        }
    } else {
        hash_member_with_optional_local(member_tag, member, interner, local_env, h);
        if let Some(call_args) = args {
            hash_call_args(call_args, interner, h, work);
        }
        work.push(HashWork::Expr(receiver));
    }
}

fn hash_step_expr_ops(
    arena: &AstArena,
    expr: &Expr,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match expr {
        Expr::Unary { op, operand } => {
            h.write_tag(0x4B);
            h.write_u8(*op as u8);
            work.push(HashWork::Expr(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            h.write_tag(0x4C);
            h.write_u8(*op as u8);
            work.push(HashWork::Expr(*rhs));
            work.push(HashWork::Expr(*lhs));
        }
        Expr::Call { callee, args } => {
            h.write_tag(0x4D);
            hash_call_args(args, interner, h, work);
            work.push(HashWork::Expr(*callee));
        }
        Expr::MethodCall { .. }
        | Expr::MutMethodCall { .. }
        | Expr::Field { .. }
        | Expr::SafeField { .. } => {
            hash_step_expr_member_ops(arena, expr, interner, local_env, alpha, h, work);
        }
        Expr::Index { receiver, index } => {
            h.write_tag(0x51);
            work.push(HashWork::Expr(*index));
            work.push(HashWork::Expr(*receiver));
        }
        Expr::InfixCall { op, lhs, rhs } => {
            h.write_tag(0x52);
            hash_ident_ref(*op, interner, local_env, alpha, h);
            work.push(HashWork::Expr(*rhs));
            work.push(HashWork::Expr(*lhs));
        }
        Expr::ReadFacet { receiver, facet } => {
            h.write_tag(0x53);
            h.write_str(interner.resolve_or_empty(*facet));
            work.push(HashWork::Expr(*receiver));
        }
        Expr::OpFunc(op) => {
            h.write_tag(0x54);
            h.write_u8(*op as u8);
        }
        other => hash_step_expr_data(arena, other, interner, h, work),
    }
}

fn hash_step_expr_member_ops(
    arena: &AstArena,
    expr: &Expr,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match expr {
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
            let (u_tag, m_tag) = if matches!(expr, Expr::MutMethodCall { .. }) {
                (0x6F, 0x64)
            } else {
                (0x6C, 0x4E)
            };
            hash_member_access(
                arena,
                u_tag,
                m_tag,
                *receiver,
                *method,
                Some(args),
                interner,
                local_env,
                alpha,
                h,
                work,
            );
        }
        Expr::Field { receiver, field } => hash_member_access(
            arena, 0x6D, 0x4F, *receiver, *field, None, interner, local_env, alpha, h, work,
        ),
        Expr::SafeField { receiver, field } => hash_member_access(
            arena, 0x6E, 0x50, *receiver, *field, None, interner, local_env, alpha, h, work,
        ),
        _ => {}
    }
}

pub(crate) use self::data::{
    hash_decl_bind, hash_decl_dot_meta, hash_type_refines, push_hash_law_body,
    push_ref_type_refines,
};

pub(crate) fn hash_decl_indexed(
    decl: &Decl,
    include_name: bool,
    bind_in_alpha: bool,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    if let Decl::IndexedDef {
        local,
        name,
        keys,
        value,
        boundaries,
    } = decl
    {
        hash_indexed_def(
            0x08,
            *local,
            *name,
            keys,
            *value,
            boundaries,
            include_name,
            bind_in_alpha,
            interner,
            h,
            work,
        );
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use zed_intern::StringInterner;
    use zed_span::FileId;
    use zed_syntax::ast::{Decl, DisplayExpr, Expr};
    use zed_syntax::parse_module;

    use crate::compute_unit_export_address;

    #[test]
    fn expr_and_display_tags_are_collision_free_across_0x4b_0x5b_0x5c() {
        let snippets = [
            "f(x: int) = -x;",
            "f(x: int) = \"v=${x}\";",
            "f(x: int) = { x };",
            "f(x: int) = { x; };",
            "f(x: int) = { x -> x };",
            "f(x: bool) = if x { 1 } else { 2 };",
            "f() = {};",
            "f(x: { a: int }) = x with { a = 1 };",
        ];
        let mut seen = BTreeSet::new();
        let (mut saw_unary, mut saw_interp, mut saw_set, mut saw_block, mut saw_map, mut saw_if) =
            (false, false, false, false, false, false);
        for src in snippets {
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(
                parsed.errors.is_empty(),
                "parse failed for `{src}`: {:?}",
                parsed.errors
            );
            if let Some(Decl::Function { body, .. }) = parsed.arena.decl(parsed.top_decls[0]) {
                match parsed.arena.expr(*body) {
                    Some(Expr::Unary { .. }) => saw_unary = true,
                    Some(Expr::StringInterp { .. }) => saw_interp = true,
                    Some(Expr::Display(DisplayExpr::Set(_))) => saw_set = true,
                    Some(Expr::Block { .. }) => saw_block = true,
                    Some(Expr::Display(DisplayExpr::Map(_))) => saw_map = true,
                    Some(Expr::If { .. }) => saw_if = true,
                    _ => {}
                }
            }
            let digest = compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner);
            assert!(
                seen.insert(digest),
                "unexpected export-hash collision on `{src}`"
            );
        }
        assert!(saw_unary && saw_interp && saw_set && saw_block && saw_map && saw_if);
        assert_eq!(seen.len(), snippets.len());
    }
}
