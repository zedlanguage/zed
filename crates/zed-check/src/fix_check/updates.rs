//! Per-variable update classification (`Fix(Lattice)` vs `Fix(Definedness)` vs
//! `Gen`) with fail-closed whitelist polarity, keyed-push collision checks, and
//! loose failure-atom exclusion (`design/03-04 §4.6`, `R5-03/ddg-static-gen-b`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{
    AstArena, BinOp, Expr, ExprId, GenVarUpdate, GenVarUpdateKind, LoopSyntaxSummary, Stmt,
};

use super::GenForceReason;
use super::acc::verify_finite_height_acc;
use super::guards::{
    PushKeyForm, base_looks_like_map, check_definedness_args, classify_keyed_push,
    expr_yields_loose_failure_atoms, is_map_type, try_classify_absence_guarded_insert,
    unwrap_single_expr_block,
};
use super::monotone::{MonotoneInfo, is_prelude_builtin_call, is_user_selected_method};
use super::orders::{LatticeKind, VarDomainClass, VarOrder, preclassify_var_orders};
use super::polarity::{Polarity, PolarityCtx, eval_expr_polarity};
use crate::env::TypeEnv;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UpdateReject {
    NonMonotone,
    MapOverwrite,
}

pub(super) struct VarUpdateState {
    pub(super) domain: Option<VarDomainClass>,
    push_keys: Vec<PushKeyForm>,
    non_keyed_def_updates: u32,
    pub(super) join_operands: Vec<ExprId>,
    pub(super) all_operands_invariant: bool,
}

impl VarUpdateState {
    const fn new() -> Self {
        Self {
            domain: None,
            push_keys: Vec::new(),
            non_keyed_def_updates: 0,
            join_operands: Vec::new(),
            all_operands_invariant: true,
        }
    }
}

struct UpdateCtx<'a> {
    env: &'a TypeEnv,
    pctx: PolarityCtx<'a>,
}

/// Classifies every generation-variable update in `summary` and enforces
/// carrier finite-height / ACC witnesses across all updated variables.
#[expect(
    clippy::too_many_arguments,
    reason = "loop update classifier threads env, ast, resolved unit, interner, loop expr, summary, verified monotone defs, and reasons"
)]
pub(super) fn classify_all_updates(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    loop_expr: ExprId,
    summary: &LoopSyntaxSummary,
    monotone: &MonotoneInfo,
    reasons: &mut Vec<GenForceReason>,
) -> Option<VarDomainClass> {
    let gen_vars: FastHashSet<SymId> = summary.gen_vars.iter().copied().collect();
    let var_orders = preclassify_var_orders(env, ast, resolved, interner, summary);
    let step_locals: FastHashSet<SymId> = summary.step_locals.iter().map(|l| l.name).collect();
    let uctx = UpdateCtx {
        env,
        pctx: PolarityCtx {
            ast,
            resolved,
            selected_calls: &env.selected_calls,
            interner,
            gen_vars: &gen_vars,
            var_orders: &var_orders,
            step_locals: &step_locals,
            monotone_defs: &monotone.monotone_defs,
            this_polarity: Polarity::Invariant,
            disallow_arith_shift: false,
        },
    };

    let mut per_var: FastHashMap<SymId, VarUpdateState> = FastHashMap::default();
    let mut rejected: FastHashSet<SymId> = FastHashSet::default();

    for upd in &summary.gen_updates {
        let Some(base) = upd.base_sym else {
            continue;
        };
        if rejected.contains(&base) {
            continue;
        }
        let state = per_var.entry(base).or_insert_with(VarUpdateState::new);
        match classify_single_update(&uctx, upd, base, state) {
            Ok(cls) => match combine_var_classes(state.domain, cls) {
                Some(merged) => state.domain = Some(merged),
                None => {
                    rejected.insert(base);
                    reasons.push(GenForceReason::NonMonotoneUpdate { var: base });
                }
            },
            Err(UpdateReject::NonMonotone) => {
                rejected.insert(base);
                reasons.push(GenForceReason::NonMonotoneUpdate { var: base });
            }
            Err(UpdateReject::MapOverwrite) => {
                rejected.insert(base);
                reasons.push(GenForceReason::PartialMapOverwriteOrDelete { var: base });
            }
        }
    }
    verify_finite_height_acc(
        env,
        &uctx.pctx,
        loop_expr,
        summary,
        &per_var,
        &mut rejected,
        reasons,
    );
    merge_loop_domains(&per_var)
}

fn merge_loop_domains(per_var: &FastHashMap<SymId, VarUpdateState>) -> Option<VarDomainClass> {
    let mut saw_lattice = false;
    let mut saw_definedness = false;
    for state in per_var.values() {
        match state.domain {
            Some(VarDomainClass::Lattice(_)) => saw_lattice = true,
            Some(VarDomainClass::Definedness) => saw_definedness = true,
            Some(VarDomainClass::Identity) | None => {}
        }
    }
    match (saw_lattice, saw_definedness) {
        (_, true) => Some(VarDomainClass::Definedness),
        (true, false) => Some(VarDomainClass::Lattice(LatticeKind::BoolOr)),
        (false, false) => Some(VarDomainClass::Identity),
    }
}

fn combine_var_classes(
    prev: Option<VarDomainClass>,
    next: VarDomainClass,
) -> Option<VarDomainClass> {
    match (prev, next) {
        (None, c) | (Some(VarDomainClass::Identity), c) => Some(c),
        (Some(c), VarDomainClass::Identity) => Some(c),
        (Some(a), b) if a == b => Some(a),
        _ => None,
    }
}

fn map_def_err(is_ow: bool) -> UpdateReject {
    if is_ow {
        UpdateReject::MapOverwrite
    } else {
        UpdateReject::NonMonotone
    }
}

fn classify_single_update(
    uctx: &UpdateCtx<'_>,
    upd: &GenVarUpdate,
    base: SymId,
    state: &mut VarUpdateState,
) -> Result<VarDomainClass, UpdateReject> {
    match upd.kind {
        GenVarUpdateKind::PrimedKeyedPush => {
            if state.non_keyed_def_updates > 0 {
                return Err(UpdateReject::NonMonotone);
            }
            classify_keyed_push(uctx.env, &uctx.pctx, upd, &mut state.push_keys)
                .map(|()| VarDomainClass::Definedness)
                .map_err(map_def_err)
        }
        GenVarUpdateKind::PrimedPush => Err(UpdateReject::NonMonotone),
        GenVarUpdateKind::MutMethodCall => {
            let eid = upd.expr.ok_or(UpdateReject::NonMonotone)?;
            let Some(Expr::MutMethodCall {
                receiver,
                method,
                args,
            }) = uctx.pctx.ast.expr(eid)
            else {
                return Err(UpdateReject::NonMonotone);
            };
            if is_user_selected_method(&uctx.pctx, eid) {
                return Err(UpdateReject::NonMonotone);
            }
            classify_method_update(uctx, base, *receiver, *method, args, false, true, state)
        }
        GenVarUpdateKind::PrimedBind => {
            let stmt_id = upd.stmt.ok_or(UpdateReject::NonMonotone)?;
            let Some(Stmt::Bind { value, .. }) = uctx.pctx.ast.stmt(stmt_id) else {
                return Err(UpdateReject::NonMonotone);
            };
            let cls = classify_bind_rhs(uctx, base, *value, state)?;
            if cls == VarDomainClass::Definedness {
                if state.non_keyed_def_updates > 0 || !state.push_keys.is_empty() {
                    return Err(UpdateReject::NonMonotone);
                }
                state.non_keyed_def_updates += 1;
            }
            Ok(cls)
        }
    }
}

fn classify_bind_rhs(
    uctx: &UpdateCtx<'_>,
    base: SymId,
    rhs: ExprId,
    state: &mut VarUpdateState,
) -> Result<VarDomainClass, UpdateReject> {
    let mut stack = vec![(rhs, false)];
    let mut acc: Option<VarDomainClass> = None;
    while let Some((cur, require_lattice)) = stack.pop() {
        let inner =
            unwrap_single_expr_block(uctx.pctx.ast, cur).ok_or(UpdateReject::NonMonotone)?;
        if expr_yields_loose_failure_atoms(uctx.env, uctx.pctx.ast, inner) {
            return Err(UpdateReject::NonMonotone);
        }
        let expr = uctx.pctx.ast.expr(inner).ok_or(UpdateReject::NonMonotone)?;
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if classify_if_rhs(
                    uctx,
                    base,
                    *cond,
                    *then_branch,
                    *else_branch,
                    require_lattice,
                    state,
                    &mut stack,
                )? {
                    acc = Some(
                        combine_var_classes(acc, VarDomainClass::Definedness)
                            .ok_or(UpdateReject::NonMonotone)?,
                    );
                }
            }
            Expr::Match { scrutinee, arms } => {
                if arms.is_empty()
                    || eval_expr_polarity(&uctx.pctx, *scrutinee) != Polarity::Invariant
                {
                    return Err(UpdateReject::NonMonotone);
                }
                for arm in arms {
                    if let Some(g) = arm.guard
                        && eval_expr_polarity(&uctx.pctx, g) != Polarity::Invariant
                    {
                        return Err(UpdateReject::NonMonotone);
                    }
                    stack.push((arm.body, require_lattice));
                }
            }
            _ => {
                let leaf = classify_leaf_rhs(uctx, base, inner, state)?;
                if require_lattice
                    && !matches!(leaf, VarDomainClass::Lattice(_) | VarDomainClass::Identity)
                {
                    return Err(UpdateReject::NonMonotone);
                }
                acc = Some(combine_var_classes(acc, leaf).ok_or(UpdateReject::NonMonotone)?);
            }
        }
    }
    acc.ok_or(UpdateReject::NonMonotone)
}

#[expect(
    clippy::too_many_arguments,
    reason = "if-branch classifier handles absence guards, invariant/monotone conds, and branch stack pushes"
)]
fn classify_if_rhs(
    uctx: &UpdateCtx<'_>,
    base: SymId,
    cond: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
    require_lattice: bool,
    state: &mut VarUpdateState,
    stack: &mut Vec<(ExprId, bool)>,
) -> Result<bool, UpdateReject> {
    let eb = else_branch.ok_or(UpdateReject::NonMonotone)?;
    if !require_lattice
        && try_classify_absence_guarded_insert(uctx.env, &uctx.pctx, base, cond, then_branch, eb)
    {
        return Ok(true);
    }
    match eval_expr_polarity(&uctx.pctx, cond) {
        Polarity::Invariant => {
            stack.push((eb, require_lattice));
            stack.push((then_branch, require_lattice));
            Ok(false)
        }
        Polarity::Monotone => {
            let else_in =
                unwrap_single_expr_block(uctx.pctx.ast, eb).ok_or(UpdateReject::NonMonotone)?;
            if !matches!(uctx.pctx.ast.expr(else_in), Some(Expr::Name(s)) if *s == base) {
                let is_ow = matches!(
                    classify_leaf_rhs(uctx, base, else_in, state),
                    Err(UpdateReject::MapOverwrite)
                );
                return Err(map_def_err(is_ow));
            }
            stack.push((then_branch, true));
            Ok(false)
        }
        _ => Err(UpdateReject::NonMonotone),
    }
}

fn classify_leaf_rhs(
    uctx: &UpdateCtx<'_>,
    base: SymId,
    rhs: ExprId,
    state: &mut VarUpdateState,
) -> Result<VarDomainClass, UpdateReject> {
    let expr = uctx.pctx.ast.expr(rhs).ok_or(UpdateReject::NonMonotone)?;
    match expr {
        Expr::Name(s) if *s == base => Ok(VarDomainClass::Identity),
        Expr::Binary {
            op: op @ (BinOp::Or | BinOp::And),
            lhs,
            rhs: r,
        } => {
            let kind = if *op == BinOp::Or {
                LatticeKind::BoolOr
            } else {
                LatticeKind::BoolAnd
            };
            classify_binary_join(uctx, base, *lhs, *r, kind, state)
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            if !matches!(uctx.pctx.ast.expr(*receiver), Some(Expr::Name(s)) if *s == base)
                || is_user_selected_method(&uctx.pctx, rhs)
            {
                return Err(UpdateReject::NonMonotone);
            }
            classify_method_update(uctx, base, *receiver, *method, args, true, false, state)
        }
        Expr::Call { callee, args } => classify_call_rhs(uctx, base, rhs, *callee, args, state),
        _ => Err(UpdateReject::NonMonotone),
    }
}

fn classify_binary_join(
    uctx: &UpdateCtx<'_>,
    base: SymId,
    lhs: ExprId,
    rhs: ExprId,
    kind: LatticeKind,
    state: &mut VarUpdateState,
) -> Result<VarDomainClass, UpdateReject> {
    let other = if matches!(uctx.pctx.ast.expr(lhs), Some(Expr::Name(s)) if *s == base) {
        rhs
    } else if matches!(uctx.pctx.ast.expr(rhs), Some(Expr::Name(s)) if *s == base) {
        lhs
    } else {
        return Err(UpdateReject::NonMonotone);
    };
    let shifted_ctx = PolarityCtx {
        disallow_arith_shift: kind.disallows_arith_shift(),
        ..uctx.pctx
    };
    if !eval_expr_polarity(&shifted_ctx, other).matches_order(kind.var_order()) {
        return Err(UpdateReject::NonMonotone);
    }
    record_join_operand(uctx, other, state);
    Ok(VarDomainClass::Lattice(kind))
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared method update classifier handles both `x*.m(...)` and `x' = x.m(...)`"
)]
fn classify_method_update(
    uctx: &UpdateCtx<'_>,
    base: SymId,
    receiver: ExprId,
    method: SymId,
    args: &[zed_syntax::ast::CallArg],
    allow_minmax: bool,
    check_loose: bool,
    state: &mut VarUpdateState,
) -> Result<VarDomainClass, UpdateReject> {
    let mname = uctx.pctx.interner.resolve(method).unwrap_or("");
    let recv_is_map = is_map_type(uctx.env, receiver);
    match mname {
        "union" | "insert" if args.len() == 1 => {
            if recv_is_map {
                return Err(UpdateReject::MapOverwrite);
            }
            let arg = args[0].value.ok_or(UpdateReject::NonMonotone)?;
            let pol = eval_expr_polarity(&uctx.pctx, arg);
            let pol_ok = if mname == "insert" {
                pol == Polarity::Invariant
            } else {
                pol.matches_order(VarOrder::Asc)
            };
            if !pol_ok
                || (check_loose && expr_yields_loose_failure_atoms(uctx.env, uctx.pctx.ast, arg))
            {
                return Err(UpdateReject::NonMonotone);
            }
            record_join_operand(uctx, arg, state);
            Ok(VarDomainClass::Lattice(LatticeKind::SetUnion))
        }
        "insert" if args.len() == 2 => Err(UpdateReject::MapOverwrite),
        "max" | "min" if allow_minmax && args.len() == 1 => {
            let kind = if mname == "max" {
                LatticeKind::IntMax
            } else {
                LatticeKind::IntMin
            };
            let arg = args[0].value.ok_or(UpdateReject::NonMonotone)?;
            let shifted = PolarityCtx {
                disallow_arith_shift: true,
                ..uctx.pctx
            };
            if !eval_expr_polarity(&shifted, arg).matches_order(kind.var_order()) {
                return Err(UpdateReject::NonMonotone);
            }
            record_join_operand(uctx, arg, state);
            Ok(VarDomainClass::Lattice(kind))
        }
        "insertIfAbsent" | "mergeNew" => {
            if state.non_keyed_def_updates > 0 || !state.push_keys.is_empty() {
                return Err(UpdateReject::NonMonotone);
            }
            let delta_opt =
                check_definedness_args(uctx.env, &uctx.pctx, args, mname == "insertIfAbsent")
                    .map_err(map_def_err)?;
            if let Some(delta) = delta_opt {
                record_join_operand(uctx, delta, state);
            }
            if check_loose {
                state.non_keyed_def_updates += 1;
            }
            Ok(VarDomainClass::Definedness)
        }
        "set" | "delete" | "patch" | "splice" => Err(UpdateReject::MapOverwrite),
        "remove" if recv_is_map || base_looks_like_map(uctx.pctx.interner, base) => {
            Err(UpdateReject::MapOverwrite)
        }
        _ => Err(UpdateReject::NonMonotone),
    }
}

fn classify_call_rhs(
    uctx: &UpdateCtx<'_>,
    base: SymId,
    call_id: ExprId,
    callee: ExprId,
    args: &[zed_syntax::ast::CallArg],
    state: &mut VarUpdateState,
) -> Result<VarDomainClass, UpdateReject> {
    let (Some(Expr::Name(fn_sym)), [a0, a1]) = (uctx.pctx.ast.expr(callee), args) else {
        return Err(UpdateReject::NonMonotone);
    };
    let (Some(e0), Some(e1)) = (a0.value, a1.value) else {
        return Err(UpdateReject::NonMonotone);
    };
    let kind = match uctx.pctx.interner.resolve(*fn_sym).unwrap_or("") {
        "max" => LatticeKind::IntMax,
        "min" => LatticeKind::IntMin,
        "bitOr" => LatticeKind::BitOr,
        "bitAnd" => LatticeKind::BitAnd,
        _ => return Err(UpdateReject::NonMonotone),
    };
    if !is_prelude_builtin_call(&uctx.pctx, call_id, callee) {
        return Err(UpdateReject::NonMonotone);
    }
    classify_binary_join(uctx, base, e0, e1, kind, state)
}

fn record_join_operand(uctx: &UpdateCtx<'_>, operand: ExprId, state: &mut VarUpdateState) {
    state.join_operands.push(operand);
    if eval_expr_polarity(&uctx.pctx, operand) != Polarity::Invariant {
        state.all_operands_invariant = false;
    }
}
