//! Auto-total map literal `guarantee` synthesis, static `guarantee`
//! preservation for `.set`/`.remove`, flow-sensitive `in`/`.contains`
//! narrowing, and compile-time constant-map per-key value tracking.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{AstArena, BinOp, DisplayExpr, Expr, ExprId};
use zed_types::{
    LookupOutcome, TypeArena, TypeId, TypeNode, extract_atoms, is_disjoint, is_subtype,
    without_atoms,
};

pub(crate) use super::const_map::{
    ConstMapInfo, ConstMapTable, extract_const_map_key, try_lookup_const_map,
};
use super::with_atoms;
use crate::env::TypeEnv;
use crate::narrow::{apply_narrowed_type, resolve_single_var};

/// Returns `true` iff `ty` denotes an exact single-value (cardinality-1) type.
#[must_use]
pub(crate) fn is_exact_singleton_type(arena: &TypeArena, ty: TypeId) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::Unit | TypeNode::BoolLit(_) | TypeNode::Atom(_)) => {}
            Some(TypeNode::Int(dom)) => {
                let single = dom.interval().as_singleton().is_some()
                    || dom.finite_set().is_some_and(|s| s.len() == 1);
                if !single {
                    return false;
                }
            }
            Some(TypeNode::Float(dom)) => {
                let single =
                    !dom.may_nan() && matches!(dom.key_range(), Some((lo, hi)) if lo == hi);
                if !single {
                    return false;
                }
            }
            Some(TypeNode::AtomPayload { payload, .. }) => stack.push(*payload),
            Some(TypeNode::Tuple(elems)) => stack.extend(elems.iter().copied()),
            Some(TypeNode::Record(rec)) => {
                if rec.open {
                    return false;
                }
                stack.extend(rec.fields.iter().map(|f| f.ty));
            }
            _ => return false,
        }
    }
    true
}

/// Synthesizes an auto-total `bounded_morphism` for a map display literal
/// `{ k1 -> v1, ... }` and records its [`ConstMapInfo`] when all keys are exact.
pub(crate) fn synthesize_map_literal(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    id: ExprId,
    keys: &[TypeId],
    vals: &[TypeId],
) -> TypeId {
    let guar_keys: Vec<TypeId> = keys
        .iter()
        .copied()
        .filter(|&k| is_exact_singleton_type(&env.arena, k))
        .collect();
    let all_singleton = guar_keys.len() == keys.len();
    let guarantee = env.arena.union(guar_keys);
    let k_ty = if all_singleton {
        guarantee
    } else {
        env.arena.union(keys.iter().copied())
    };
    let v_ty = env.arena.union(vals.iter().copied());
    let key_exprs = match ast.expr(id) {
        Some(Expr::Display(DisplayExpr::Map(entries))) if entries.len() == keys.len() => {
            Some(entries.as_slice())
        }
        _ => None,
    };
    let mut const_entries = FastHashMap::default();
    let mut all_const = true;
    for (i, (&kt, &vt)) in keys.iter().zip(vals.iter()).enumerate() {
        let k_expr = key_exprs.and_then(|es| es.get(i).map(|&(k, _)| k));
        if let Some(ck) = extract_const_map_key(&env.arena, ast, interner, k_expr, kt) {
            const_entries.insert(ck, vt);
        } else {
            all_const = false;
            break;
        }
    }
    if all_const {
        env.const_maps.exprs.insert(
            id,
            ConstMapInfo {
                entries: const_entries,
                exact_domain: true,
            },
        );
    }
    env.arena.bounded_morphism(guarantee, k_ty, v_ty, true)
}

/// Synthesizes an auto-total `bounded_morphism` for `Map((k1, v1), ...)` and
/// records its [`ConstMapInfo`] when all entry keys are exact and pure.
pub(crate) fn synthesize_map_ctor(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    call_id: ExprId,
    keys: &[TypeId],
    vals: &[TypeId],
    had_atoms: bool,
) -> TypeId {
    let (guarantee, all_singleton) = if had_atoms {
        (env.arena.never, false)
    } else {
        let guar_keys: Vec<TypeId> = keys
            .iter()
            .copied()
            .filter(|&k| is_exact_singleton_type(&env.arena, k))
            .collect();
        let all = guar_keys.len() == keys.len();
        (env.arena.union(guar_keys), all)
    };
    if !had_atoms {
        let arg_exprs = match ast.expr(call_id) {
            Some(Expr::Call { args, .. }) if args.len() == keys.len() => Some(args.as_slice()),
            _ => None,
        };
        let mut const_entries = FastHashMap::default();
        let mut all_const = true;
        for (i, (&kt, &vt)) in keys.iter().zip(vals.iter()).enumerate() {
            let k_expr = arg_exprs
                .and_then(|es| es.get(i))
                .and_then(|arg| arg.value)
                .and_then(|eid| match ast.expr(eid) {
                    Some(Expr::Tuple(pair)) if pair.len() == 2 => Some(pair[0]),
                    _ => None,
                });
            if let Some(ck) = extract_const_map_key(&env.arena, ast, interner, k_expr, kt) {
                const_entries.insert(ck, vt);
            } else {
                all_const = false;
                break;
            }
        }
        if all_const {
            env.const_maps.exprs.insert(
                call_id,
                ConstMapInfo {
                    entries: const_entries,
                    exact_domain: true,
                },
            );
        }
    }
    let k_ty = if all_singleton {
        guarantee
    } else {
        env.arena.union(keys.iter().copied())
    };
    let v_ty = env.arena.union(vals.iter().copied());
    env.arena.bounded_morphism(guarantee, k_ty, v_ty, true)
}

/// Updates static `guarantee` and constant-map tracking for `m.set(k, v)`.
pub(crate) fn apply_map_set_guarantee(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: ExprId,
    parts: (TypeId, TypeId, TypeId, bool),
    k_ty: TypeId,
    v_ty: TypeId,
) -> TypeId {
    let (ast, resolved) = (inputs.ast, inputs.resolved);
    let (guarantee, perm, val, finite) = parts;
    let next_g = if is_exact_singleton_type(&env.arena, k_ty) {
        env.arena.union([guarantee, k_ty])
    } else {
        guarantee
    };
    let next_k = env.arena.union([perm, k_ty]);
    let next_v = env.arena.union([val, v_ty]);
    let interner = inputs.interner;
    if let Some((re, ke)) = method_call_recv_and_arg0(ast, call_id)
        && let Some(mut info) = env.const_maps.lookup_expr(re, ast, resolved).cloned()
        && let Some(ck) = extract_const_map_key(&env.arena, ast, interner, Some(ke), k_ty)
    {
        info.entries.insert(ck, v_ty);
        env.const_maps.exprs.insert(call_id, info);
    }
    env.arena.bounded_morphism(next_g, next_k, next_v, finite)
}

/// Updates static `guarantee` and constant-map tracking for `m.remove(k)`.
pub(crate) fn apply_map_remove_guarantee(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: ExprId,
    parts: (TypeId, TypeId, TypeId, bool),
    k_ty: TypeId,
) -> TypeId {
    let (ast, resolved) = (inputs.ast, inputs.resolved);
    let (guarantee, perm, val, finite) = parts;
    let next_g = env.arena.diff(guarantee, k_ty);
    let next_p = if is_exact_singleton_type(&env.arena, k_ty) {
        env.arena.diff(perm, k_ty)
    } else {
        perm
    };
    let interner = inputs.interner;
    if let Some((re, ke)) = method_call_recv_and_arg0(ast, call_id)
        && let Some(mut info) = env.const_maps.lookup_expr(re, ast, resolved).cloned()
        && let Some(ck) = extract_const_map_key(&env.arena, ast, interner, Some(ke), k_ty)
    {
        info.entries.remove(&ck);
        env.const_maps.exprs.insert(call_id, info);
    }
    env.arena.bounded_morphism(next_g, next_p, val, finite)
}

/// Applies flow-sensitive `guarantee`/`permission` narrowing for `k in m`,
/// `k not in m`, and `m.contains(k)` when `k` is an exact singleton type.
pub(crate) fn narrow_map_membership(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    key_expr: ExprId,
    map_expr: ExprId,
    positive: bool,
) {
    let Some(map_def) = resolve_single_var(ast, resolved, map_expr) else {
        return;
    };
    let Some(cur_ty) = env.effective_type(map_def) else {
        return;
    };
    let Some(&key_ty) = env.expr_types.get(key_expr.0) else {
        return;
    };
    if !is_exact_singleton_type(&env.arena, key_ty) {
        return;
    }
    let atoms = extract_atoms(&mut env.arena, cur_ty);
    let raw_pure = without_atoms(&mut env.arena, cur_ty);
    let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure).unwrap_or(raw_pure);
    let Some(TypeNode::Morphism {
        guarantee,
        permission,
        val,
        finite,
    }) = env.arena.get(pure).cloned()
    else {
        return;
    };
    if positive {
        if is_disjoint(&env.arena, key_ty, permission).unwrap_or(false) {
            if atoms == env.arena.never {
                env.mark_unreachable();
            }
            return;
        }
        let next_g = env.arena.union([guarantee, key_ty]);
        let next_p = env.arena.union([permission, key_ty]);
        let narrowed_pure = env.arena.bounded_morphism(next_g, next_p, val, finite);
        let narrowed = with_atoms(&mut env.arena, narrowed_pure, atoms);
        apply_narrowed_type(env, map_def, narrowed);
    } else {
        if is_subtype(&env.arena, key_ty, guarantee).unwrap_or(false) {
            if atoms == env.arena.never {
                env.mark_unreachable();
            }
            return;
        }
        let next_g = env.arena.diff(guarantee, key_ty);
        let next_p = env.arena.diff(permission, key_ty);
        let narrowed_pure = env.arena.bounded_morphism(next_g, next_p, val, finite);
        let narrowed = with_atoms(&mut env.arena, narrowed_pure, atoms);
        apply_narrowed_type(env, map_def, narrowed);
    }
}

/// Extracts `(receiver_expr, arg0_expr)` for a `MethodCall` or UFCS `Call` site.
pub(crate) fn method_call_recv_and_arg0(
    ast: &AstArena,
    call_id: ExprId,
) -> Option<(ExprId, ExprId)> {
    match ast.expr(call_id) {
        Some(Expr::MethodCall { receiver, args, .. }) if !args.is_empty() => {
            Some((*receiver, args[0].value?))
        }
        Some(Expr::Call { args, .. }) if args.len() >= 2 => Some((args[0].value?, args[1].value?)),
        _ => None,
    }
}

/// Dispatches `k in m`, `k not in m`, and `m.contains(k)` from [`crate::narrow`].
pub(crate) fn narrow_map_cond(
    env: &mut TypeEnv,
    ctx: crate::narrow_arith::NarrowCtx<'_>,
    expr: &Expr,
    pol: bool,
) {
    match expr {
        Expr::Binary {
            op: op @ (BinOp::In | BinOp::NotIn),
            lhs,
            rhs,
        } => {
            narrow_map_membership(
                env,
                ctx.ast,
                ctx.resolved,
                *lhs,
                *rhs,
                pol ^ (*op == BinOp::NotIn),
            );
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } if ctx.interner.resolve(*method) == Some("contains")
            && args.len() == 1
            && args[0].label.is_none() =>
        {
            if let Some(k) = args[0].value {
                narrow_map_membership(env, ctx.ast, ctx.resolved, k, *receiver, pol);
            }
        }
        _ => {}
    }
}

/// Classifies `m.get(k)`, preferring an exact constant-map entry when available.
pub(crate) fn lookup_map_get(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: ExprId,
    recv_ty: TypeId,
    key_ty: TypeId,
) -> LookupOutcome {
    if let Some((re, ke)) = method_call_recv_and_arg0(inputs.ast, call_id)
        && let Some(out) = try_lookup_const_map(env, inputs, re, Some(ke), key_ty)
    {
        return out;
    }
    zed_types::classify_lookup(&mut env.arena, recv_ty, key_ty)
}
