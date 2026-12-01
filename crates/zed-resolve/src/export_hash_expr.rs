//! Iterative alpha-normalized expression and statement hashing helpers
//! backing [`crate::export_hash`].

use zed_hash::Hasher;
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, CallArg, Expr, ExprId, Stmt, StmtId};

use crate::export_hash::{HashWork, LocalHashEnv};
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
    match stmt {
        Stmt::Bind { targets, ty, value } => {
            h.write_tag(0x30);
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
            work.push(HashWork::Expr(*value));
            if let Some(t) = ty {
                work.push(HashWork::Type(*t));
            }
        }
        Stmt::Return(exprs) => {
            h.write_tag(0x31);
            h.write_u64(u64::try_from(exprs.len()).unwrap_or(u64::MAX));
            for &e in exprs.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        Stmt::Push { target, value } => {
            h.write_tag(0x32);
            if let Some((&first, rest)) = target.path.split_first() {
                hash_ident_ref(first, interner, local_env, alpha, h);
                hash_sym_slice(rest, interner, h);
            }
            h.write_bool(target.port.is_some());
            if let Some(p) = target.port {
                h.write_str(interner.resolve_or_empty(p));
            }
            work.push(HashWork::Expr(*value));
        }
        Stmt::Expr(e) => {
            h.write_tag(0x33);
            work.push(HashWork::Expr(*e));
        }
        Stmt::Decl(d) => {
            h.write_tag(0x34);
            work.push(HashWork::Decl(*d));
        }
        Stmt::Error => h.write_tag(0x3F),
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
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => hash_member_access(
            arena,
            0x6C,
            0x4E,
            *receiver,
            *method,
            Some(args),
            interner,
            local_env,
            alpha,
            h,
            work,
        ),
        Expr::Field { receiver, field } => hash_member_access(
            arena, 0x6D, 0x4F, *receiver, *field, None, interner, local_env, alpha, h, work,
        ),
        Expr::SafeField { receiver, field } => hash_member_access(
            arena, 0x6E, 0x50, *receiver, *field, None, interner, local_env, alpha, h, work,
        ),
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
        other => hash_step_expr_data(other, interner, h, work),
    }
}

fn hash_step_expr_data(
    expr: &Expr,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match expr {
        Expr::Tuple(items) => {
            h.write_tag(0x55);
            h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
            for &e in items.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        Expr::Array(items) => {
            h.write_tag(0x56);
            h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
            for &e in items.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        Expr::Record(fields) => {
            h.write_tag(0x57);
            h.write_u64(u64::try_from(fields.len()).unwrap_or(u64::MAX));
            for f in fields.iter().rev() {
                h.write_str(interner.resolve_or_empty(f.name));
                if let Some(v) = f.value {
                    work.push(HashWork::Expr(v));
                } else {
                    work.push(HashWork::NameRef(f.name));
                }
            }
        }
        Expr::Display(display) => match display {
            zed_syntax::ast::DisplayExpr::Empty => h.write_tag(0x5A),
            zed_syntax::ast::DisplayExpr::Set(items) => {
                h.write_tag(0x5B);
                h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
                for &e in items.iter().rev() {
                    work.push(HashWork::Expr(e));
                }
            }
            zed_syntax::ast::DisplayExpr::Map(entries) => {
                h.write_tag(0x5C);
                h.write_u64(u64::try_from(entries.len()).unwrap_or(u64::MAX));
                for &(k, v) in entries.iter().rev() {
                    work.push(HashWork::Expr(v));
                    work.push(HashWork::Expr(k));
                }
            }
        },
        Expr::Is { expr, negated, ty } => {
            h.write_tag(0x58);
            h.write_bool(*negated);
            work.push(HashWork::Type(*ty));
            work.push(HashWork::Expr(*expr));
        }
        Expr::Range { start, kind, end } => {
            h.write_tag(0x59);
            h.write_u8(*kind as u8);
            h.write_bool(end.is_some());
            if let Some(e) = end {
                work.push(HashWork::Expr(*e));
            }
            work.push(HashWork::Expr(*start));
        }
        Expr::With { base, updates } => {
            h.write_tag(0x5A);
            h.write_u64(u64::try_from(updates.len()).unwrap_or(u64::MAX));
            for u in updates.iter().rev() {
                hash_sym_slice(&u.path, interner, h);
                work.push(HashWork::Expr(u.value));
            }
            work.push(HashWork::Expr(*base));
        }
        other => hash_step_expr_ctrl(other, h, work),
    }
}

fn hash_step_expr_ctrl(expr: &Expr, h: &mut Hasher, work: &mut Vec<HashWork>) {
    match expr {
        Expr::Block { stmts, tail } => {
            h.write_tag(0x5B);
            h.write_u64(u64::try_from(stmts.len()).unwrap_or(u64::MAX));
            h.write_bool(tail.is_some());
            work.push(HashWork::PopScope);
            if let Some(t) = tail {
                work.push(HashWork::Expr(*t));
            }
            for &s in stmts.iter().rev() {
                work.push(HashWork::Stmt(s));
            }
            work.push(HashWork::PushScope);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.write_tag(0x5C);
            h.write_bool(else_branch.is_some());
            if let Some(e) = else_branch {
                work.push(HashWork::Expr(*e));
            }
            work.push(HashWork::Expr(*then_branch));
            work.push(HashWork::Expr(*cond));
        }
        Expr::Lambda { params, body } => {
            h.write_tag(0x5D);
            h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
            work.push(HashWork::PopScope);
            work.push(HashWork::Expr(*body));
            for p in params.iter().rev() {
                h.write_bool(p.positional);
                h.write_bool(p.ty.is_some());
                h.write_bool(p.default.is_some());
                work.push(HashWork::BindLocal(p.name));
                if let Some(d) = p.default {
                    work.push(HashWork::Expr(d));
                }
                if let Some(t) = p.ty {
                    work.push(HashWork::Type(t));
                }
            }
            work.push(HashWork::PushScope);
        }
        other => hash_step_expr_match_for(other, h, work),
    }
}

fn hash_step_expr_match_for(expr: &Expr, h: &mut Hasher, work: &mut Vec<HashWork>) {
    match expr {
        Expr::Else { expr, arms } => {
            h.write_tag(0x5E);
            h.write_u64(u64::try_from(arms.len()).unwrap_or(u64::MAX));
            for arm in arms.iter().rev() {
                h.write_bool(arm.pat.is_some());
                work.push(HashWork::PopScope);
                work.push(HashWork::Expr(arm.body));
                if let Some(p) = arm.pat {
                    work.push(HashWork::Pat(p));
                }
                work.push(HashWork::PushScope);
            }
            work.push(HashWork::Expr(*expr));
        }
        Expr::Match { scrutinee, arms } => {
            h.write_tag(0x5F);
            h.write_u64(u64::try_from(arms.len()).unwrap_or(u64::MAX));
            for arm in arms.iter().rev() {
                h.write_bool(arm.guard.is_some());
                work.push(HashWork::PopScope);
                work.push(HashWork::Expr(arm.body));
                if let Some(g) = arm.guard {
                    work.push(HashWork::Expr(g));
                }
                work.push(HashWork::Pat(arm.pat));
                work.push(HashWork::PushScope);
            }
            work.push(HashWork::Expr(*scrutinee));
        }
        Expr::For { gens, guard, body } => {
            h.write_tag(0x60);
            h.write_u64(u64::try_from(gens.len()).unwrap_or(u64::MAX));
            h.write_bool(guard.is_some());
            work.push(HashWork::PopScope);
            work.push(HashWork::Expr(*body));
            if let Some(g) = guard {
                work.push(HashWork::Expr(*g));
            }
            for g in gens.iter().rev() {
                h.write_u64(u64::try_from(g.binders.len()).unwrap_or(u64::MAX));
                for b in g.binders.iter().rev() {
                    match b {
                        BindTarget::Name(sym) => {
                            h.write_tag(0x35);
                            work.push(HashWork::BindLocal(*sym));
                        }
                        BindTarget::Wild => h.write_tag(0x36),
                    }
                }
                work.push(HashWork::Expr(g.iter));
            }
            work.push(HashWork::PushScope);
        }
        Expr::Error => h.write_tag(0x61),
        _ => {}
    }
}
