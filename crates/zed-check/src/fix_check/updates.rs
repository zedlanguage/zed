//! Per-variable update monotonicity classifier (`Lattice` vs `Definedness` vs
//! `Gen`) backing [`super::classify_loop_iteration_order`].
//!
//! All expression inspections are strictly iterative (`Vec` worklists, zero
//! native recursion).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BinOp, CallArg, DisplayExpr, Expr, ExprId, GenVarUpdate, GenVarUpdateKind,
    InitTarget, LoopSyntaxSummary, Stmt,
};
use zed_types::{Carrier, TypeId};

use crate::env::TypeEnv;

use super::GenForceReason;
use super::guards::{expr_is_monotone_for_vars, is_var_name, try_classify_absence_guarded_insert};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LatticeDir {
    BoolOr,
    BoolAnd,
    SetUnion,
    IntMax,
    IntMin,
    BitOr,
    BitAnd,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VarDomainClass {
    Identity,
    Lattice(LatticeDir),
    Definedness,
    OverwriteOrDelete,
    NonMonotone,
}

struct UpdateCtx<'a> {
    env: &'a TypeEnv,
    ast: &'a AstArena,
    interner: &'a Interner,
    map_vars: FastHashSet<SymId>,
    gen_vars: FastHashSet<SymId>,
}

impl UpdateCtx<'_> {
    fn receiver_is_map(&self, receiver: ExprId, var: SymId) -> bool {
        self.env.expr_types.get(receiver.0).map_or_else(
            || self.map_vars.contains(&var),
            |&ty| is_map_type(self.env, ty),
        )
    }

    fn args_monotone(&self, args: &[CallArg], disallow_arith_shift: bool) -> bool {
        args.iter()
            .filter_map(|a| a.value)
            .all(|e| expr_is_monotone_for_vars(self.ast, e, &self.gen_vars, disallow_arith_shift))
    }
}

/// Classifies every generation-variable update in `summary`, pushing
/// [`GenForceReason`] entries for any non-monotone or map-overwriting variable.
pub(super) fn classify_all_updates(
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    reasons: &mut Vec<GenForceReason>,
) -> Option<VarDomainClass> {
    let ctx = UpdateCtx {
        env,
        ast,
        interner,
        map_vars: collect_map_init_vars(ast, interner, summary),
        gen_vars: summary.gen_vars.iter().copied().collect(),
    };
    let mut per_var: FastHashMap<SymId, VarDomainClass> = FastHashMap::default();
    for upd in &summary.gen_updates {
        let var = upd.base_sym.unwrap_or(upd.sym);
        let cls = classify_single_update(&ctx, var, upd);
        per_var
            .entry(var)
            .and_modify(|prev| *prev = merge_var_class(*prev, cls))
            .or_insert(cls);
    }

    let mut combined: Option<VarDomainClass> = None;
    for &var in &summary.gen_vars {
        let cls = per_var
            .get(&var)
            .copied()
            .unwrap_or(VarDomainClass::NonMonotone);
        match cls {
            VarDomainClass::OverwriteOrDelete => {
                reasons.push(GenForceReason::PartialMapOverwriteOrDelete { var });
            }
            VarDomainClass::NonMonotone => reasons.push(GenForceReason::NonMonotoneUpdate { var }),
            VarDomainClass::Definedness => combined = Some(VarDomainClass::Definedness),
            VarDomainClass::Lattice(dir) => {
                combined.get_or_insert(VarDomainClass::Lattice(dir));
            }
            VarDomainClass::Identity => {}
        }
    }
    combined
}

fn collect_map_init_vars(
    ast: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
) -> FastHashSet<SymId> {
    let mut map_vars = FastHashSet::default();
    for init in &summary.initials {
        if let Some(Stmt::Initial { target, value, .. }) = ast.stmt(init.stmt) {
            let is_map_val = matches!(ast.expr(*value), Some(Expr::Display(DisplayExpr::Map(_))))
                || matches!(
                    ast.expr(*value),
                    Some(Expr::Call { callee, .. })
                        if matches!(ast.expr(*callee), Some(Expr::Name(s)) if interner.resolve(*s) == Some("Map"))
                );
            let sym = match target {
                InitTarget::Typed { name, .. } => Some(*name),
                InitTarget::Names(names) if names.len() == 1 => Some(names[0]),
                _ => None,
            };
            if is_map_val && let Some(sym) = sym {
                map_vars.insert(sym);
            }
        }
    }
    map_vars
}

fn merge_var_class(a: VarDomainClass, b: VarDomainClass) -> VarDomainClass {
    use VarDomainClass as V;
    match (a, b) {
        (V::OverwriteOrDelete, _) | (_, V::OverwriteOrDelete) => V::OverwriteOrDelete,
        (V::NonMonotone, _) | (_, V::NonMonotone) => V::NonMonotone,
        (V::Identity, other) | (other, V::Identity) => other,
        (V::Lattice(d1), V::Lattice(d2)) if d1 == d2 => V::Lattice(d1),
        (V::Definedness, V::Definedness) => V::Definedness,
        _ => V::NonMonotone,
    }
}

fn classify_single_update(ctx: &UpdateCtx<'_>, var: SymId, upd: &GenVarUpdate) -> VarDomainClass {
    match upd.kind {
        GenVarUpdateKind::PrimedKeyedPush => VarDomainClass::Definedness,
        GenVarUpdateKind::PrimedPush => VarDomainClass::NonMonotone,
        GenVarUpdateKind::MutMethodCall => classify_mut_method_update(ctx, var, upd.expr),
        GenVarUpdateKind::PrimedBind => match upd.stmt.and_then(|s| ctx.ast.stmt(s)) {
            Some(Stmt::Bind { value, .. }) => classify_bind_rhs(ctx, var, *value),
            _ => VarDomainClass::NonMonotone,
        },
    }
}

fn classify_mut_method_update(
    ctx: &UpdateCtx<'_>,
    var: SymId,
    expr_id: Option<ExprId>,
) -> VarDomainClass {
    let Some(Expr::MutMethodCall {
        receiver,
        method,
        args,
    }) = expr_id.and_then(|e| ctx.ast.expr(e))
    else {
        return VarDomainClass::NonMonotone;
    };
    let is_map_recv = ctx.receiver_is_map(*receiver, var);
    match ctx.interner.resolve(*method) {
        Some("insert") if is_map_recv => VarDomainClass::OverwriteOrDelete,
        Some("insert" | "union") if ctx.args_monotone(args, false) => {
            VarDomainClass::Lattice(LatticeDir::SetUnion)
        }
        Some("insertIfAbsent" | "mergeNew") => VarDomainClass::Definedness,
        Some("delete" | "set" | "patch") => VarDomainClass::OverwriteOrDelete,
        Some("remove") if is_map_recv => VarDomainClass::OverwriteOrDelete,
        _ => VarDomainClass::NonMonotone,
    }
}

/// Iteratively classifies a binding RHS `var' = rhs` across conditional branches
/// (`if` / `match` / statement-free block tail) without native recursion.
fn classify_bind_rhs(ctx: &UpdateCtx<'_>, var: SymId, root: ExprId) -> VarDomainClass {
    let mut acc = VarDomainClass::Identity;
    let mut work = vec![root];

    while let Some(eid) = work.pop() {
        match ctx.ast.expr(eid) {
            Some(Expr::Block {
                stmts,
                tail: Some(tail),
            }) if stmts.is_empty() => work.push(*tail),
            Some(Expr::If {
                cond,
                then_branch,
                else_branch: Some(else_br),
            }) => {
                if let Some(def_cls) = try_classify_absence_guarded_insert(
                    ctx.ast,
                    ctx.interner,
                    var,
                    *cond,
                    *then_branch,
                    *else_br,
                ) {
                    acc = merge_var_class(acc, def_cls);
                } else {
                    work.push(*then_branch);
                    work.push(*else_br);
                }
            }
            Some(Expr::Match { arms, .. }) if !arms.is_empty() => {
                for arm in arms {
                    work.push(arm.body);
                }
            }
            Some(_) => {
                let leaf = classify_leaf_rhs(ctx, var, eid);
                acc = merge_var_class(acc, leaf);
                if matches!(
                    acc,
                    VarDomainClass::NonMonotone | VarDomainClass::OverwriteOrDelete
                ) {
                    return acc;
                }
            }
            None => return VarDomainClass::NonMonotone,
        }
    }
    acc
}

fn classify_leaf_rhs(ctx: &UpdateCtx<'_>, var: SymId, eid: ExprId) -> VarDomainClass {
    match ctx.ast.expr(eid) {
        Some(Expr::Name(s)) if *s == var => VarDomainClass::Identity,
        Some(Expr::Binary { op, lhs, rhs }) => classify_binary_rhs(ctx, var, *op, *lhs, *rhs),
        Some(Expr::Call { callee, args }) => classify_call_rhs(ctx, var, *callee, args),
        Some(Expr::MethodCall {
            receiver,
            method,
            args,
        }) => classify_method_rhs(ctx, var, *receiver, *method, args),
        _ => VarDomainClass::NonMonotone,
    }
}

fn classify_binary_rhs(
    ctx: &UpdateCtx<'_>,
    var: SymId,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
) -> VarDomainClass {
    let other = if is_var_name(ctx.ast, lhs, var) {
        rhs
    } else if is_var_name(ctx.ast, rhs, var) {
        lhs
    } else {
        return VarDomainClass::NonMonotone;
    };
    match op {
        BinOp::Or if expr_is_monotone_for_vars(ctx.ast, other, &ctx.gen_vars, false) => {
            VarDomainClass::Lattice(LatticeDir::BoolOr)
        }
        BinOp::And if expr_is_monotone_for_vars(ctx.ast, other, &ctx.gen_vars, false) => {
            VarDomainClass::Lattice(LatticeDir::BoolAnd)
        }
        _ => VarDomainClass::NonMonotone,
    }
}

fn classify_call_rhs(
    ctx: &UpdateCtx<'_>,
    var: SymId,
    callee: ExprId,
    args: &[CallArg],
) -> VarDomainClass {
    let (Some(Expr::Name(fn_sym)), [a0, a1]) = (ctx.ast.expr(callee), args) else {
        return VarDomainClass::NonMonotone;
    };
    let (Some(name), Some(e0), Some(e1)) = (ctx.interner.resolve(*fn_sym), a0.value, a1.value)
    else {
        return VarDomainClass::NonMonotone;
    };
    let other = if is_var_name(ctx.ast, e0, var) {
        e1
    } else if is_var_name(ctx.ast, e1, var) {
        e0
    } else {
        return VarDomainClass::NonMonotone;
    };
    match name {
        "max" if expr_is_monotone_for_vars(ctx.ast, other, &ctx.gen_vars, true) => {
            VarDomainClass::Lattice(LatticeDir::IntMax)
        }
        "min" if expr_is_monotone_for_vars(ctx.ast, other, &ctx.gen_vars, true) => {
            VarDomainClass::Lattice(LatticeDir::IntMin)
        }
        "bitOr" if expr_is_monotone_for_vars(ctx.ast, other, &ctx.gen_vars, false) => {
            VarDomainClass::Lattice(LatticeDir::BitOr)
        }
        "bitAnd" if expr_is_monotone_for_vars(ctx.ast, other, &ctx.gen_vars, false) => {
            VarDomainClass::Lattice(LatticeDir::BitAnd)
        }
        _ => VarDomainClass::NonMonotone,
    }
}

fn classify_method_rhs(
    ctx: &UpdateCtx<'_>,
    var: SymId,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
) -> VarDomainClass {
    let Some(mname) = is_var_name(ctx.ast, receiver, var)
        .then(|| ctx.interner.resolve(method))
        .flatten()
    else {
        return VarDomainClass::NonMonotone;
    };
    let is_map_recv = ctx.receiver_is_map(receiver, var);
    match mname {
        "insert" if is_map_recv => VarDomainClass::OverwriteOrDelete,
        "union" | "insert" if ctx.args_monotone(args, false) => {
            VarDomainClass::Lattice(LatticeDir::SetUnion)
        }
        "insertIfAbsent" | "mergeNew" => VarDomainClass::Definedness,
        "set" | "delete" | "patch" => VarDomainClass::OverwriteOrDelete,
        "remove" if is_map_recv => VarDomainClass::OverwriteOrDelete,
        "max" | "min" => {
            let dir = if mname == "max" {
                LatticeDir::IntMax
            } else {
                LatticeDir::IntMin
            };
            match args.first().and_then(|a| a.value) {
                Some(e) if expr_is_monotone_for_vars(ctx.ast, e, &ctx.gen_vars, true) => {
                    VarDomainClass::Lattice(dir)
                }
                _ => VarDomainClass::NonMonotone,
            }
        }
        _ => VarDomainClass::NonMonotone,
    }
}

fn is_map_type(env: &TypeEnv, ty: TypeId) -> bool {
    env.arena.carriers(ty).contains(Carrier::Map)
}
