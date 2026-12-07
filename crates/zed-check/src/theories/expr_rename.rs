//! Strictly iterative operation-call renaming, alpha-equivalent law comparison,
//! and arrow-compatibility checks shared by theory diamond-import expansion
//! (`registry`) and theory morphisms (`ops_morph`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;

use super::expr::{TheoryBinOp, TheoryExpr, TheoryUnOp, pop_expr, pop_many};
use super::model::{ArrowRequirement, TheoryLaw, TheoryLawKind, TheoryOpSpec};

enum RenameTask<'a> {
    Visit(&'a TheoryExpr),
    Unary(TheoryUnOp),
    Binary(TheoryBinOp),
    If,
    Tuple(usize),
    Call(SymId, usize),
    Let(SymId),
}

/// Rewrites every [`TheoryExpr::Call`] head symbol in `expr` according to
/// `op_map`, strictly iteratively (`O(|expr|)`).
#[must_use]
pub(super) fn rename_ops_in_expr(
    expr: &TheoryExpr,
    op_map: &FastHashMap<SymId, SymId>,
) -> TheoryExpr {
    if op_map.is_empty() {
        return expr.clone();
    }
    let mut tasks = vec![RenameTask::Visit(expr)];
    let mut out: Vec<TheoryExpr> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            RenameTask::Visit(node) => push_rename_visit(node, op_map, &mut tasks, &mut out),
            RenameTask::Unary(op) => {
                let arg = pop_expr(&mut out);
                out.push(TheoryExpr::unary(op, arg));
            }
            RenameTask::Binary(op) => {
                let rhs = pop_expr(&mut out);
                let lhs = pop_expr(&mut out);
                out.push(TheoryExpr::binary(op, lhs, rhs));
            }
            RenameTask::If => {
                let else_branch = pop_expr(&mut out);
                let then_branch = pop_expr(&mut out);
                let cond = pop_expr(&mut out);
                out.push(TheoryExpr::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                });
            }
            RenameTask::Tuple(len) => {
                let elems = pop_many(&mut out, len);
                out.push(TheoryExpr::Tuple(elems));
            }
            RenameTask::Call(func, len) => {
                let args = pop_many(&mut out, len);
                out.push(TheoryExpr::Call { func, args });
            }
            RenameTask::Let(name) => {
                let body = pop_expr(&mut out);
                let value = pop_expr(&mut out);
                out.push(TheoryExpr::Let {
                    name,
                    value: Box::new(value),
                    body: Box::new(body),
                });
            }
        }
    }
    pop_expr(&mut out)
}

fn push_rename_visit<'a>(
    node: &'a TheoryExpr,
    op_map: &FastHashMap<SymId, SymId>,
    tasks: &mut Vec<RenameTask<'a>>,
    out: &mut Vec<TheoryExpr>,
) {
    match node {
        TheoryExpr::Val(v) => out.push(TheoryExpr::Val(v.clone())),
        TheoryExpr::Var(s) => out.push(TheoryExpr::Var(*s)),
        TheoryExpr::Unary { op, arg } => {
            tasks.push(RenameTask::Unary(*op));
            tasks.push(RenameTask::Visit(arg));
        }
        TheoryExpr::Binary { op, lhs, rhs } => {
            tasks.push(RenameTask::Binary(*op));
            tasks.push(RenameTask::Visit(rhs));
            tasks.push(RenameTask::Visit(lhs));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.push(RenameTask::If);
            tasks.push(RenameTask::Visit(else_branch));
            tasks.push(RenameTask::Visit(then_branch));
            tasks.push(RenameTask::Visit(cond));
        }
        TheoryExpr::Tuple(xs) => {
            tasks.push(RenameTask::Tuple(xs.len()));
            for x in xs.iter().rev() {
                tasks.push(RenameTask::Visit(x));
            }
        }
        TheoryExpr::Call { func, args } => {
            let mapped = op_map.get(func).copied().unwrap_or(*func);
            tasks.push(RenameTask::Call(mapped, args.len()));
            for a in args.iter().rev() {
                tasks.push(RenameTask::Visit(a));
            }
        }
        TheoryExpr::Let { name, value, body } => {
            tasks.push(RenameTask::Let(*name));
            tasks.push(RenameTask::Visit(body));
            tasks.push(RenameTask::Visit(value));
        }
    }
}

/// Renames operation symbols embedded inside [`TheoryLawKind`].
#[must_use]
pub(super) fn rename_law_kind(
    kind: &TheoryLawKind,
    op_map: &FastHashMap<SymId, SymId>,
) -> TheoryLawKind {
    let map = |s: SymId| op_map.get(&s).copied().unwrap_or(s);
    match *kind {
        TheoryLawKind::Associative(s) => TheoryLawKind::Associative(map(s)),
        TheoryLawKind::Commutative(s) => TheoryLawKind::Commutative(map(s)),
        TheoryLawKind::Identity { op, identity } => TheoryLawKind::Identity {
            op: map(op),
            identity: map(identity),
        },
        TheoryLawKind::Inverse { op, inv, identity } => TheoryLawKind::Inverse {
            op: map(op),
            inv: map(inv),
            identity: map(identity),
        },
        TheoryLawKind::Idempotent(s) => TheoryLawKind::Idempotent(map(s)),
        TheoryLawKind::Distributive { outer, inner } => TheoryLawKind::Distributive {
            outer: map(outer),
            inner: map(inner),
        },
        TheoryLawKind::Reflexive(s) => TheoryLawKind::Reflexive(map(s)),
        TheoryLawKind::Antisymmetric(s) => TheoryLawKind::Antisymmetric(map(s)),
        TheoryLawKind::Transitive(s) => TheoryLawKind::Transitive(map(s)),
        TheoryLawKind::Total(s) => TheoryLawKind::Total(map(s)),
        TheoryLawKind::Custom => TheoryLawKind::Custom,
    }
}

/// Clones `op` while applying `op_map` to its name, referenced ops, and arrow guards.
#[must_use]
pub(super) fn rename_op_spec(
    op: &TheoryOpSpec,
    op_map: &FastHashMap<SymId, SymId>,
) -> TheoryOpSpec {
    if op_map.is_empty() {
        return op.clone();
    }
    let name = op_map.get(&op.name).copied().unwrap_or(op.name);
    let referenced_ops = op
        .referenced_ops
        .iter()
        .map(|s| op_map.get(s).copied().unwrap_or(*s))
        .collect();
    let arrows = op
        .arrows
        .iter()
        .map(|a| ArrowRequirement {
            param_types: a.param_types.clone(),
            guard: a.guard.as_ref().map(|g| rename_ops_in_expr(g, op_map)),
            ret_type: a.ret_type,
            is_failure_arrow: a.is_failure_arrow,
        })
        .collect();
    TheoryOpSpec {
        name,
        arity: op.arity,
        arrows,
        referenced_ops,
        span: op.span,
    }
}

/// Clones `law` while renaming its name (via `law_renames`), kind, premises,
/// and conclusion calls (via `op_map`).
#[must_use]
pub(super) fn rename_law(
    law: &TheoryLaw,
    op_map: &FastHashMap<SymId, SymId>,
    law_renames: Option<&FastHashMap<SymId, SymId>>,
) -> TheoryLaw {
    let name = law_renames
        .and_then(|m| m.get(&law.name).copied())
        .unwrap_or(law.name);
    if op_map.is_empty() {
        let mut cloned = law.clone();
        cloned.name = name;
        return cloned;
    }
    TheoryLaw {
        name,
        kind: rename_law_kind(&law.kind, op_map),
        binders: law.binders.clone(),
        premises: law
            .premises
            .iter()
            .map(|p| rename_ops_in_expr(p, op_map))
            .collect(),
        conclusion: rename_ops_in_expr(&law.conclusion, op_map),
        span: law.span,
    }
}

enum AlphaStep<'a> {
    Cmp(&'a TheoryExpr, &'a TheoryExpr),
    EnterLet(SymId, SymId),
    ExitLet,
}

/// Checks exact alpha-equivalence between `a` (under `a_binders`) and `b`
/// (under `b_binders`) strictly iteratively, tracking nested `Let` scopes.
#[must_use]
pub(super) fn alpha_equiv_expr(
    a: &TheoryExpr,
    a_binders: &[SymId],
    b: &TheoryExpr,
    b_binders: &[SymId],
) -> bool {
    let mut a_env: Vec<SymId> = a_binders.to_vec();
    let mut b_env: Vec<SymId> = b_binders.to_vec();
    let mut stack = vec![AlphaStep::Cmp(a, b)];
    while let Some(step) = stack.pop() {
        match step {
            AlphaStep::EnterLet(na, nb) => {
                a_env.push(na);
                b_env.push(nb);
            }
            AlphaStep::ExitLet => {
                a_env.pop();
                b_env.pop();
            }
            AlphaStep::Cmp(x, y) => {
                if !alpha_cmp_step(x, y, &a_env, &b_env, &mut stack) {
                    return false;
                }
            }
        }
    }
    true
}

fn alpha_cmp_step<'a>(
    x: &'a TheoryExpr,
    y: &'a TheoryExpr,
    a_env: &[SymId],
    b_env: &[SymId],
    stack: &mut Vec<AlphaStep<'a>>,
) -> bool {
    match (x, y) {
        (TheoryExpr::Val(vx), TheoryExpr::Val(vy)) => vx == vy,
        (TheoryExpr::Var(vx), TheoryExpr::Var(vy)) => {
            let ia = a_env.iter().rposition(|&s| s == *vx);
            let ib = b_env.iter().rposition(|&s| s == *vy);
            match (ia, ib) {
                (Some(pa), Some(pb)) => pa == pb,
                (None, None) => vx == vy,
                _ => false,
            }
        }
        (TheoryExpr::Unary { op: ox, arg: ax }, TheoryExpr::Unary { op: oy, arg: ay })
            if ox == oy =>
        {
            stack.push(AlphaStep::Cmp(ax, ay));
            true
        }
        (
            TheoryExpr::Binary {
                op: ox,
                lhs: lx,
                rhs: rx,
            },
            TheoryExpr::Binary {
                op: oy,
                lhs: ly,
                rhs: ry,
            },
        ) if ox == oy => {
            stack.push(AlphaStep::Cmp(rx, ry));
            stack.push(AlphaStep::Cmp(lx, ly));
            true
        }
        _ => alpha_cmp_compound(x, y, stack),
    }
}

fn alpha_cmp_compound<'a>(
    x: &'a TheoryExpr,
    y: &'a TheoryExpr,
    stack: &mut Vec<AlphaStep<'a>>,
) -> bool {
    match (x, y) {
        (
            TheoryExpr::If {
                cond: cx,
                then_branch: tx,
                else_branch: ex,
            },
            TheoryExpr::If {
                cond: cy,
                then_branch: ty,
                else_branch: ey,
            },
        ) => {
            stack.push(AlphaStep::Cmp(ex, ey));
            stack.push(AlphaStep::Cmp(tx, ty));
            stack.push(AlphaStep::Cmp(cx, cy));
            true
        }
        (TheoryExpr::Tuple(xs), TheoryExpr::Tuple(ys)) if xs.len() == ys.len() => {
            for (xi, yi) in xs.iter().zip(ys.iter()).rev() {
                stack.push(AlphaStep::Cmp(xi, yi));
            }
            true
        }
        (TheoryExpr::Call { func: fx, args: ax }, TheoryExpr::Call { func: fy, args: ay })
            if fx == fy && ax.len() == ay.len() =>
        {
            for (xi, yi) in ax.iter().zip(ay.iter()).rev() {
                stack.push(AlphaStep::Cmp(xi, yi));
            }
            true
        }
        (
            TheoryExpr::Let {
                name: nx,
                value: vx,
                body: bx,
            },
            TheoryExpr::Let {
                name: ny,
                value: vy,
                body: by,
            },
        ) => {
            stack.push(AlphaStep::ExitLet);
            stack.push(AlphaStep::Cmp(bx, by));
            stack.push(AlphaStep::EnterLet(*nx, *ny));
            stack.push(AlphaStep::Cmp(vx, vy));
            true
        }
        _ => false,
    }
}

/// Checks whether `src_law` matches `dst_law` (already op-renamed into the
/// source theory's operation namespace) up to alpha-renaming of universally
/// quantified binders.
#[must_use]
pub(super) fn alpha_equiv_law(src_law: &TheoryLaw, dst_renamed: &TheoryLaw) -> bool {
    if src_law.binders.len() != dst_renamed.binders.len()
        || src_law.premises.len() != dst_renamed.premises.len()
    {
        return false;
    }
    for (sp, dp) in src_law.premises.iter().zip(dst_renamed.premises.iter()) {
        if !alpha_equiv_expr(sp, &src_law.binders, dp, &dst_renamed.binders) {
            return false;
        }
    }
    alpha_equiv_expr(
        &src_law.conclusion,
        &src_law.binders,
        &dst_renamed.conclusion,
        &dst_renamed.binders,
    )
}

/// Checks arrow compatibility for a theory morphism (`src_op` satisfying op-renamed `dst_op`).
#[must_use]
pub(super) fn morphism_arrows_compatible(
    src_arrows: &[ArrowRequirement],
    dst_arrows: &[ArrowRequirement],
    op_map: &FastHashMap<SymId, SymId>,
) -> bool {
    if src_arrows.len() != dst_arrows.len() {
        return false;
    }
    for (sa, da) in src_arrows.iter().zip(dst_arrows.iter()) {
        if sa.param_types != da.param_types
            || sa.ret_type != da.ret_type
            || sa.is_failure_arrow != da.is_failure_arrow
        {
            return false;
        }
        let guard_ok = match (&sa.guard, &da.guard) {
            (None, None) => true,
            (Some(sg), Some(dg)) => {
                let renamed_dg = rename_ops_in_expr(dg, op_map);
                alpha_equiv_expr(sg, &[], &renamed_dg, &[])
            }
            _ => false,
        };
        if !guard_ok {
            return false;
        }
    }
    true
}
