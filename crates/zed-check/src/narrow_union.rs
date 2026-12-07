//! Bounded-depth disjunction union narrowing for `(BinOp::Or, true)`,
//! `(BinOp::And, false)`, and `Expr::ParBool` disjunctions.

use zed_domains::CmpOp;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::narrow::{apply_narrowed_type, narrow_condition_depth};
use crate::narrow_arith::NarrowCtx;
use crate::ty_lower::eval_const_int;

const MAX_DISJ_DEPTH: usize = 8;

/// Narrows a short-circuit disjunction (`(lhs || rhs) == true` or
/// `(lhs && rhs) == false`): branch 0 takes `(lhs, pol)` and branch 1 takes
/// `(lhs, !pol)` followed by `(rhs, pol)`.
pub(crate) fn narrow_short_circuit_disj(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    pair: (ExprId, ExprId),
    pol: bool,
    depth: usize,
) {
    let (lhs, rhs) = pair;
    let b0 = [(lhs, pol)];
    let b1 = [(lhs, !pol), (rhs, pol)];
    narrow_disj_branches(env, ctx, &[&b0, &b1], depth);
}

/// Narrows a parallel boolean disjunction (`(|||, true)` or `(&&&, false)`),
/// unioning variables narrowed across every reachable operand.
pub(crate) fn narrow_par_disj(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    operands: &[ExprId],
    pol: bool,
    depth: usize,
) {
    let owned: Vec<[(ExprId, bool); 1]> = operands.iter().map(|&e| [(e, pol)]).collect();
    let slices: Vec<&[(ExprId, bool)]> = owned.iter().map(|b| b.as_slice()).collect();
    narrow_disj_branches(env, ctx, &slices, depth);
}

fn narrow_disj_branches(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    branches: &[&[(ExprId, bool)]],
    depth: usize,
) {
    if depth >= MAX_DISJ_DEPTH || env.unreachable || branches.is_empty() {
        return;
    }
    let base_narrowed: Vec<(DefId, TypeId)> = env
        .narrowed_stack
        .iter()
        .filter_map(|&def| env.narrowed.get(def).map(|&ty| (def, ty)))
        .collect();
    let mut reachable: Vec<FastHashMap<DefId, TypeId>> = Vec::with_capacity(branches.len());

    for &conj in branches {
        let mark = env.begin_tx();
        let mark_len = mark.narrowed_stack_len();
        for &(expr_id, pol) in conj {
            if env.unreachable {
                break;
            }
            narrow_condition_depth(
                env,
                ctx.ast,
                ctx.resolved,
                ctx.interner,
                expr_id,
                pol,
                depth + 1,
            );
        }
        if !env.unreachable {
            let mut delta: FastHashMap<DefId, TypeId> = FastHashMap::default();
            for &def in &env.narrowed_stack[mark_len..] {
                if let Some(&ty) = env.narrowed.get(def) {
                    delta.insert(def, ty);
                }
            }
            for &(def, base_ty) in &base_narrowed {
                if let Some(&cur_ty) = env.narrowed.get(def)
                    && cur_ty != base_ty
                {
                    delta.insert(def, cur_ty);
                }
            }
            reachable.push(delta);
        }
        env.rollback_tx(mark);
    }

    merge_reachable_deltas(env, &reachable);
}

fn merge_reachable_deltas(env: &mut TypeEnv, reachable: &[FastHashMap<DefId, TypeId>]) {
    let Some(first) = reachable.first() else {
        env.mark_unreachable();
        return;
    };
    let mut keys: Vec<DefId> = first.keys().copied().collect();
    keys.sort_unstable();
    if reachable.len() == 1 {
        for def in keys {
            if let Some(&ty) = first.get(&def) {
                apply_narrowed_type(env, def, ty);
            }
        }
        return;
    }
    for def in keys {
        let mut tys = Vec::with_capacity(reachable.len());
        let mut all_present = true;
        for delta in reachable {
            if let Some(&ty) = delta.get(&def) {
                tys.push(ty);
            } else {
                all_present = false;
                break;
            }
        }
        if all_present {
            let joined = env.arena.union(tys);
            apply_narrowed_type(env, def, joined);
        }
    }
}

pub(crate) const fn binop_to_raw_cmp(op: BinOp) -> Option<CmpOp> {
    match op {
        BinOp::Eq => Some(CmpOp::Eq),
        BinOp::Ne => Some(CmpOp::Ne),
        BinOp::Lt => Some(CmpOp::Lt),
        BinOp::Le => Some(CmpOp::Le),
        BinOp::Gt => Some(CmpOp::Gt),
        BinOp::Ge => Some(CmpOp::Ge),
        _ => None,
    }
}

pub(crate) fn try_narrow_const_cmp(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    cmp: CmpOp,
    lhs: ExprId,
    rhs: ExprId,
) -> bool {
    if let (Some(lc), Some(rc)) = (
        eval_const_int(ast, interner, lhs),
        eval_const_int(ast, interner, rhs),
    ) {
        let holds = match cmp {
            CmpOp::Eq => lc == rc,
            CmpOp::Ne => lc != rc,
            CmpOp::Lt => lc < rc,
            CmpOp::Le => lc <= rc,
            CmpOp::Gt => lc > rc,
            CmpOp::Ge => lc >= rc,
        };
        if !holds {
            env.mark_unreachable();
        }
        return true;
    }
    if matches!(cmp, CmpOp::Eq | CmpOp::Ne)
        && let (Some(Expr::Bool(lb)), Some(Expr::Bool(rb))) = (ast.expr(lhs), ast.expr(rhs))
    {
        if (cmp == CmpOp::Eq) != (lb == rb) {
            env.mark_unreachable();
        }
        return true;
    }
    false
}
