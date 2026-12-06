//! Occurrence narrowing and backward domain preimage refinement for `if`/`else`
//! and short-circuit `&&`/`||` conditions (`!`, `x is [not] T`, comparisons,
//! `x mod m == r`, and linear arithmetic guards via
//! [`zed_domains::preimage::narrow_guard`]).

use zed_domains::preimage::{Guard, PreimageOutcome, narrow_guard};
use zed_domains::{CmpOp, ScalarDomain, VarId};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, ParBoolOp, UnaryOp};
use zed_types::{FloatDomain, TypeId, is_empty, is_subtype};

use crate::effects::expr_type_contradicts_pol;
use crate::env::TypeEnv;
use crate::narrow_arith::{
    ModGuardOutcome, NarrowCtx, extract_mod_guard, try_narrow_arith_cmp_const,
};
use crate::ty_lower::{eval_const_int, lower_type};

/// Applies all sound occurrence and domain narrowings implied by `cond == truthy`
/// into `env` (assumed to be inside an active [`crate::tx::TrialTx`] branch scope).
pub fn narrow_condition(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    cond: ExprId,
    truthy: bool,
) {
    let mut stack: Vec<(ExprId, bool)> = vec![(cond, truthy)];
    while let Some((expr_id, pol)) = stack.pop() {
        if expr_type_contradicts_pol(env, expr_id, pol) {
            env.mark_unreachable();
            return;
        }
        let Some(expr) = ast.expr(expr_id) else {
            continue;
        };
        match expr {
            Expr::Bool(b) => {
                if *b != pol {
                    env.mark_unreachable();
                }
            }
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => stack.push((*operand, !pol)),
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } if pol => {
                stack.push((*rhs, true));
                stack.push((*lhs, true));
            }
            Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } if !pol => {
                stack.push((*rhs, false));
                stack.push((*lhs, false));
            }
            Expr::ParBool { op, operands }
                if (*op == ParBoolOp::And && pol) || (*op == ParBoolOp::Or && !pol) =>
            {
                stack.extend(operands.iter().rev().map(|&e| (e, pol)));
            }
            Expr::Annotated { expr, .. } => stack.push((*expr, pol)),
            Expr::Is {
                expr: target,
                negated,
                ty,
            } => {
                let effective_pos = pol ^ *negated;
                narrow_is_test(env, ast, resolved, interner, *target, *ty, effective_pos);
            }
            Expr::Name(_) => narrow_bool_var(env, ast, resolved, expr_id, pol),
            Expr::Binary { op, lhs, rhs } => {
                if let Some(raw_op) = binop_to_raw_cmp(*op) {
                    let ctx = NarrowCtx {
                        ast,
                        resolved,
                        interner,
                    };
                    narrow_comparison(env, ctx, raw_op, pol, *lhs, *rhs);
                }
            }
            _ => {}
        }
    }
}

/// Lowers the target type of an `is` test (`x is T` or `Pat::Is`), matching the
/// runtime tag predicate (`AtomIs`/`IsAtom`) which accepts both bare `#tag` and
/// payload-carrying `#tag(..)` when testing an atom tag directly.
pub(crate) fn lower_is_test_type(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    ast_ty: zed_syntax::ast::TypeId,
) -> TypeId {
    let lowered = lower_type(env, ast, resolved, interner, ast_ty);
    if let Some(zed_syntax::ast::Type::Atom(tag)) = ast.ty(ast_ty) {
        let pay = env.arena.atom_payload(*tag, env.arena.any);
        return env.arena.union([lowered, pay]);
    }
    lowered
}

fn narrow_is_test(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    target_expr: ExprId,
    ast_ty: zed_syntax::ast::TypeId,
    positive: bool,
) {
    let Some(def_id) = resolve_single_var(ast, resolved, target_expr) else {
        return;
    };
    let Some(cur_ty) = env.effective_type(def_id) else {
        return;
    };
    let test_ty = lower_is_test_type(env, ast, resolved, interner, ast_ty);
    let narrowed = if positive {
        env.arena.inter([cur_ty, test_ty])
    } else {
        env.arena.diff(cur_ty, test_ty)
    };
    apply_narrowed_type(env, def_id, narrowed);
}

fn narrow_bool_var(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    expr_id: ExprId,
    val: bool,
) {
    let Some(def_id) = resolve_single_var(ast, resolved, expr_id) else {
        return;
    };
    narrow_bool_def(env, def_id, val, true);
}

fn narrow_bool_def(env: &mut TypeEnv, def_id: DefId, val: bool, positive: bool) {
    let Some(cur_ty) = env.effective_type(def_id) else {
        return;
    };
    let lit = env.arena.bool_lit(val);
    let narrowed = if positive {
        env.arena.inter([cur_ty, lit])
    } else {
        env.arena.diff(cur_ty, lit)
    };
    apply_narrowed_type(env, def_id, narrowed);
}

fn try_narrow_bool_cmp(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    cmp: CmpOp,
    lhs: ExprId,
    rhs: ExprId,
) -> bool {
    if !matches!(cmp, CmpOp::Eq | CmpOp::Ne) {
        return false;
    }
    let target = match (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        ctx.ast.expr(rhs),
    ) {
        (Some(def_id), Some(Expr::Bool(b))) => Some((def_id, *b)),
        _ => match (
            ctx.ast.expr(lhs),
            resolve_single_var(ctx.ast, ctx.resolved, rhs),
        ) {
            (Some(Expr::Bool(b)), Some(def_id)) => Some((def_id, *b)),
            _ => None,
        },
    };
    if let Some((def_id, b)) = target {
        // `x == b` intersects with `b`; `x != b` subtracts `b` so non-bool
        // union members (e.g. `int` in `bool | int`) survive soundly.
        narrow_bool_def(env, def_id, b, cmp == CmpOp::Eq);
        return true;
    }
    false
}

fn narrow_comparison(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    raw_op: CmpOp,
    truthy: bool,
    lhs: ExprId,
    rhs: ExprId,
) {
    // 0a. IEEE 754 float comparisons (NaN-safe polarity handling).
    if crate::narrow_float::try_narrow_float_cmp(env, ctx, raw_op, truthy, lhs, rhs) {
        return;
    }
    let cmp = if truthy { raw_op } else { negate_cmp(raw_op) };

    // 0. Boolean literal equality/inequality (`x == true`, `false != x`, etc.).
    if try_narrow_bool_cmp(env, ctx, cmp, lhs, rhs) {
        return;
    }

    // 0b. Constant-vs-constant comparisons (`1 == 2`, `true == false`, etc.).
    if try_narrow_const_cmp(env, ctx.ast, ctx.interner, cmp, lhs, rhs) {
        return;
    }

    // 1. Direct `x cmp const` or `const cmp x`.
    if let (Some(def_id), Some(c)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        eval_const_int(ctx.ast, ctx.interner, rhs),
    ) {
        apply_var_cmp_const(env, def_id, cmp, c);
        return;
    }
    if let (Some(c), Some(def_id)) = (
        eval_const_int(ctx.ast, ctx.interner, lhs),
        resolve_single_var(ctx.ast, ctx.resolved, rhs),
    ) {
        apply_var_cmp_const(env, def_id, flip_cmp(cmp), c);
        return;
    }

    // 2. Modulo check `x mod m == r` / `x mod m != r` with exact range check.
    if let Some(outcome) = extract_mod_guard(ctx, cmp, lhs, rhs) {
        apply_mod_guard_outcome(env, outcome);
        return;
    }

    // 3. Linear arithmetic guards `x + y cmp c`, `x - y cmp c`, `k * x cmp c`.
    if let Some(c) = eval_const_int(ctx.ast, ctx.interner, rhs)
        && try_narrow_arith_cmp_const(env, ctx, lhs, cmp, c)
    {
        return;
    }
    if let Some(c) = eval_const_int(ctx.ast, ctx.interner, lhs)
        && try_narrow_arith_cmp_const(env, ctx, rhs, flip_cmp(cmp), c)
    {
        return;
    }

    // 4. Two-variable comparison `x cmp y`.
    if let (Some(x_def), Some(y_def)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        resolve_single_var(ctx.ast, ctx.resolved, rhs),
    ) {
        let g = Guard::VarCmpVar {
            x: VarId(0),
            op: cmp,
            y: VarId(1),
        };
        apply_two_var_guard(env, x_def, y_def, g);
    }
}

fn apply_mod_guard_outcome(env: &mut TypeEnv, outcome: ModGuardOutcome) {
    match outcome {
        ModGuardOutcome::Congruence(def_id, modulus, rem) => {
            apply_guard_1(
                env,
                def_id,
                &Guard::ModEq {
                    x: VarId(0),
                    modulus,
                    rem,
                },
            );
        }
        ModGuardOutcome::Unreachable(def_id) => {
            env.set_narrowed(def_id, env.arena.never);
            env.mark_unreachable();
        }
        ModGuardOutcome::Tautology => {}
    }
}

pub(crate) fn apply_var_cmp_const(env: &mut TypeEnv, def_id: DefId, op: CmpOp, rhs: Int) {
    let Some(cur_ty) = env.effective_type(def_id) else {
        return;
    };
    let is_pure_int = is_subtype(&env.arena, cur_ty, env.arena.int_ty).unwrap_or(false);
    if !is_pure_int {
        // Sound union-preserving narrowing: `x == c` intersects with `{c}`,
        // `x != c` subtracts `{c}` so non-`int` members (e.g. `Utf8String`) survive!
        match op {
            CmpOp::Eq => {
                let lit = env.arena.int_singleton(rhs);
                let narrowed = env.arena.inter([cur_ty, lit]);
                apply_narrowed_type(env, def_id, narrowed);
            }
            CmpOp::Ne => {
                let lit = env.arena.int_singleton(rhs);
                let diff_ty = env.arena.diff(cur_ty, lit);
                apply_narrowed_type(env, def_id, diff_ty);
            }
            _ => {}
        }
        return;
    }

    let guard = Guard::VarCmpConst {
        var: VarId(0),
        op,
        rhs: rhs.clone(),
    };
    apply_guard_1(env, def_id, &guard);
    // Exact set-theoretic hole removal for `x != c` so `int \ 0` statically proves
    // non-zero even when `x` has unbounded interval `(-inf, +inf)`.
    if op == CmpOp::Ne
        && let Some(after_ty) = env.effective_type(def_id)
    {
        let lit = env.arena.int_singleton(rhs);
        let diff_ty = env.arena.diff(after_ty, lit);
        apply_narrowed_type(env, def_id, diff_ty);
    }
}

pub(crate) fn apply_guard_1(env: &mut TypeEnv, def_id: DefId, guard: &Guard) {
    let dom = env.scalar_domain(def_id);
    let Ok(outcome) = narrow_guard(&[dom], guard) else {
        return;
    };
    match outcome {
        PreimageOutcome::Empty => {
            env.set_narrowed(def_id, env.arena.never);
            env.mark_unreachable();
        }
        PreimageOutcome::Narrowed(doms) => {
            if let Some(new_dom) = doms.into_iter().next() {
                merge_narrowed_domain(env, def_id, new_dom);
            }
        }
    }
}

pub(crate) fn apply_two_var_guard(env: &mut TypeEnv, x_def: DefId, y_def: DefId, guard: Guard) {
    if x_def == y_def {
        if let Guard::VarCmpVar { op, .. } = guard {
            apply_guard_1(
                env,
                x_def,
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op,
                    y: VarId(0),
                },
            );
        }
        return;
    }
    let dx = env.scalar_domain(x_def);
    let dy = env.scalar_domain(y_def);
    let Ok(outcome) = narrow_guard(&[dx, dy], &guard) else {
        return;
    };
    match outcome {
        PreimageOutcome::Empty => {
            env.set_narrowed(x_def, env.arena.never);
            env.set_narrowed(y_def, env.arena.never);
            env.mark_unreachable();
        }
        PreimageOutcome::Narrowed(doms) => {
            if let [nx, ny] = doms.as_slice() {
                merge_narrowed_domain(env, x_def, nx.clone());
                merge_narrowed_domain(env, y_def, ny.clone());
            }
        }
    }
}

pub(crate) fn merge_narrowed_domain(env: &mut TypeEnv, def_id: DefId, dom: ScalarDomain) {
    let Some(cur_ty) = env.effective_type(def_id) else {
        return;
    };
    let dom_ty = match dom {
        ScalarDomain::Int(int_dom) => {
            if !is_subtype(&env.arena, cur_ty, env.arena.int_ty).unwrap_or(false) {
                return;
            }
            env.arena.int_domain(int_dom)
        }
        ScalarDomain::Float64(iv) => env.arena.float(FloatDomain::F64(iv)),
        ScalarDomain::Float32(iv) => env.arena.float(FloatDomain::F32(iv)),
        ScalarDomain::Float16(iv) => env.arena.float(FloatDomain::F16(iv)),
        ScalarDomain::Bf16(iv) => env.arena.float(FloatDomain::Bf16(iv)),
        _ => return,
    };
    let narrowed = env.arena.inter([cur_ty, dom_ty]);
    apply_narrowed_type(env, def_id, narrowed);
}

fn apply_narrowed_type(env: &mut TypeEnv, def_id: DefId, narrowed: TypeId) {
    let is_uninhabited = is_empty(&env.arena, narrowed).unwrap_or(false);
    if is_uninhabited {
        env.set_narrowed(def_id, env.arena.never);
        env.mark_unreachable();
    } else {
        env.set_narrowed(def_id, narrowed);
    }
}

pub(crate) fn resolve_single_var(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    expr_id: ExprId,
) -> Option<DefId> {
    if !matches!(ast.expr(expr_id), Some(Expr::Name(_))) {
        return None;
    }
    match resolved.expr_resolution(expr_id) {
        Some(Resolution::Single(def_id)) => Some(*def_id),
        _ => None,
    }
}

const fn binop_to_raw_cmp(op: BinOp) -> Option<CmpOp> {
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

pub(crate) const fn negate_cmp(op: CmpOp) -> CmpOp {
    use CmpOp::{Eq, Ge, Gt, Le, Lt, Ne};
    match op {
        Eq => Ne,
        Ne => Eq,
        Lt => Ge,
        Le => Gt,
        Gt => Le,
        Ge => Lt,
    }
}

pub(crate) const fn flip_cmp(op: CmpOp) -> CmpOp {
    use CmpOp::{Eq, Ge, Gt, Le, Lt, Ne};
    match op {
        Eq => Eq,
        Ne => Ne,
        Lt => Gt,
        Le => Ge,
        Gt => Lt,
        Ge => Le,
    }
}

fn try_narrow_const_cmp(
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
