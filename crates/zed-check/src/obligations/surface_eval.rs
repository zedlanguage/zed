//! Ground, finite-boolean, polynomial, interval, and algebraic-claim surface
//! obligation evaluator (`design/04-06 §1–§3`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, Param, Pat, TypeId, UnaryOp};

use super::model::{AlgebraicClaimKind, SurfaceGrade};
use super::surface_poly::{
    ast_to_poly, build_param_intervals, check_interval_cmp, is_exact_int_type_name,
    is_exact_numeric_carrier, is_float_type_name, param_type_name, parse_int_sym, poly_sub,
    poly_vars_bound, reflexive_safe, sample_poly_ne_zero, type_name,
};

/// Outcome of lightweight surface discharge on an AST proposition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SurfaceEvalOutcome {
    Proved(SurfaceGrade),
    Refuted { witness: String },
    Open,
}

/// Evaluates surface obligations over ground constants, finite `bool` params,
/// multivariate integer polynomial identities, and `zed-domains` intervals.
pub(crate) fn eval_surface_obligation(
    ast: &AstArena,
    expr_id: ExprId,
    params: &[Param],
    interner: &Interner,
) -> SurfaceEvalOutcome {
    if params.is_empty() || matches!(ast.expr(expr_id), Some(Expr::Bool(_))) {
        return match eval_ast_bool(ast, expr_id, &FastHashMap::default(), interner) {
            Some(true) => SurfaceEvalOutcome::Proved(SurfaceGrade::CheckedExhaustive),
            Some(false) => SurfaceEvalOutcome::Refuted {
                witness: "ground proposition evaluated to false".to_owned(),
            },
            None => SurfaceEvalOutcome::Open,
        };
    }

    if params.len() <= 6
        && params
            .iter()
            .all(|p| param_type_name(ast, p, interner) == Some("bool"))
    {
        return eval_finite_bool_params(ast, expr_id, params, interner);
    }

    // Unwrap implication chains `P.implies(Q)`: if the consequent `Q` holds unconditionally
    // (for instance syntactic reflexivity `e == e` or polynomial identity), `P.implies(Q)` holds.
    let mut target = expr_id;
    while let Some(Expr::MethodCall { method, args, .. }) = ast.expr(target)
        && interner.resolve(*method) == Some("implies")
        && args.len() == 1
        && let Some(rhs) = args[0].value
    {
        target = rhs;
    }

    let all_exact_int = params
        .iter()
        .all(|p| param_type_name(ast, p, interner).is_some_and(is_exact_int_type_name));
    let bound_raws: FastHashSet<u32> = params.iter().map(|p| p.name.raw()).collect();

    if let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(target) {
        if *op == BinOp::Eq
            && reflexive_safe(ast, *lhs, params, interner)
            && ast_expr_eq(ast, *lhs, *rhs)
        {
            return SurfaceEvalOutcome::Proved(SurfaceGrade::Proved);
        }
        if all_exact_int
            && let (Some(pl), Some(pr)) = (
                ast_to_poly(ast, *lhs, interner),
                ast_to_poly(ast, *rhs, interner),
            )
            && poly_vars_bound(&pl, &bound_raws)
            && poly_vars_bound(&pr, &bound_raws)
        {
            let diff = poly_sub(&pl, &pr);
            match op {
                BinOp::Eq => {
                    if diff.is_empty() {
                        return SurfaceEvalOutcome::Proved(SurfaceGrade::Proved);
                    }
                    if target == expr_id
                        && let Some(witness) = sample_poly_ne_zero(ast, &diff, params, interner)
                    {
                        return SurfaceEvalOutcome::Refuted { witness };
                    }
                }
                BinOp::Ge | BinOp::Gt | BinOp::Le | BinOp::Lt => {
                    let intervals = build_param_intervals(ast, params, interner);
                    if check_interval_cmp(*op, &pl, &pr, &intervals) {
                        return SurfaceEvalOutcome::Proved(SurfaceGrade::Proved);
                    }
                    let neg = match op {
                        BinOp::Ge => BinOp::Lt,
                        BinOp::Gt => BinOp::Le,
                        BinOp::Le => BinOp::Gt,
                        _ => BinOp::Ge,
                    };
                    if target == expr_id && check_interval_cmp(neg, &pl, &pr, &intervals) {
                        return SurfaceEvalOutcome::Refuted {
                            witness: "interval bounds refute comparison".to_owned(),
                        };
                    }
                }
                _ => {}
            }
        }
    }

    SurfaceEvalOutcome::Open
}

fn eval_finite_bool_params(
    ast: &AstArena,
    expr_id: ExprId,
    params: &[Param],
    interner: &Interner,
) -> SurfaceEvalOutcome {
    let count = 1usize << params.len();
    for mask in 0..count {
        let mut bmap = FastHashMap::default();
        for (i, p) in params.iter().enumerate() {
            bmap.insert(p.name, ((mask >> i) & 1) == 1);
        }
        match eval_ast_bool(ast, expr_id, &bmap, interner) {
            Some(true) => {}
            Some(false) => {
                let parts: Vec<String> = params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        format!(
                            "{}={}",
                            interner.resolve(p.name).unwrap_or("_"),
                            ((mask >> i) & 1) == 1
                        )
                    })
                    .collect();
                return SurfaceEvalOutcome::Refuted {
                    witness: parts.join(", "),
                };
            }
            None => return SurfaceEvalOutcome::Open,
        }
    }
    SurfaceEvalOutcome::Proved(SurfaceGrade::CheckedExhaustive)
}

fn unwrap_body_expr(ast: &AstArena, mut cur: ExprId) -> ExprId {
    loop {
        match ast.expr(cur) {
            Some(Expr::Annotated { expr: t, .. }) => cur = *t,
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => cur = *t,
            _ => return cur,
        }
    }
}

/// Verifies `@associative`, `@commutative`, or `@idempotent` attached to a binary function.
pub(super) fn check_algebraic_claim(
    claim: AlgebraicClaimKind,
    ast: &AstArena,
    params: &[Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
    interner: &Interner,
) -> SurfaceEvalOutcome {
    if params.len() != 2 || params[0].name == params[1].name {
        return SurfaceEvalOutcome::Open;
    }
    let p_tys: Vec<Option<&str>> = params
        .iter()
        .map(|p| param_type_name(ast, p, interner))
        .collect();
    let r_ty = ret_ty.and_then(|t| type_name(ast, t, interner));
    let is_float = p_tys.iter().any(|t| t.is_some_and(is_float_type_name))
        || r_ty.is_some_and(is_float_type_name);
    let all_exact_num = p_tys
        .iter()
        .all(|t| t.is_some_and(is_exact_numeric_carrier))
        && r_ty.is_none_or(is_exact_numeric_carrier);
    let all_bool = p_tys.iter().all(|t| *t == Some("bool")) && r_ty.is_none_or(|t| t == "bool");

    let (a_sym, b_sym) = (params[0].name, params[1].name);
    let cur = unwrap_body_expr(ast, body);
    let is_param_pair = |lhs: ExprId, rhs: ExprId| {
        matches!(
            (ast.expr(lhs), ast.expr(rhs)),
            (Some(Expr::Name(x)), Some(Expr::Name(y)))
                if (*x == a_sym && *y == b_sym) || (*x == b_sym && *y == a_sym)
        )
    };
    match ast.expr(cur) {
        Some(Expr::Name(s)) if *s == a_sym || *s == b_sym => match claim {
            AlgebraicClaimKind::Associative => SurfaceEvalOutcome::Proved(SurfaceGrade::Proved),
            AlgebraicClaimKind::Idempotent if !is_float => {
                SurfaceEvalOutcome::Proved(SurfaceGrade::Proved)
            }
            AlgebraicClaimKind::Idempotent
            | AlgebraicClaimKind::Commutative
            | AlgebraicClaimKind::Injective
            | AlgebraicClaimKind::Bijective => SurfaceEvalOutcome::Open,
        },
        Some(Expr::Binary { op, lhs, rhs }) if is_param_pair(*lhs, *rhs) => {
            if is_float
                && claim == AlgebraicClaimKind::Associative
                && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div)
            {
                return SurfaceEvalOutcome::Refuted {
                    witness: "IEEE floating-point arithmetic violates associativity: (1e20 + -1e20) + 1.0 != 1e20 + (-1e20 + 1.0)".to_owned(),
                };
            }
            if all_exact_num && matches!(op, BinOp::Add | BinOp::Mul | BinOp::Sub) {
                return classify_binary_op_claim(*op, claim);
            }
            if all_bool && matches!(op, BinOp::And | BinOp::Or) {
                return SurfaceEvalOutcome::Proved(SurfaceGrade::Proved);
            }
            SurfaceEvalOutcome::Open
        }
        Some(Expr::Call { callee, args }) if args.len() == 2 => {
            if all_exact_num
                && let Some(Expr::Name(fn_sym)) = ast.expr(*callee)
                && matches!(interner.resolve(*fn_sym), Some("min" | "max"))
                && let (Some(a0), Some(a1)) = (args[0].value, args[1].value)
                && is_param_pair(a0, a1)
            {
                return SurfaceEvalOutcome::Proved(SurfaceGrade::Proved);
            }
            SurfaceEvalOutcome::Open
        }
        _ => SurfaceEvalOutcome::Open,
    }
}

fn classify_binary_op_claim(op: BinOp, claim: AlgebraicClaimKind) -> SurfaceEvalOutcome {
    match (op, claim) {
        (
            BinOp::Add | BinOp::Mul,
            AlgebraicClaimKind::Associative | AlgebraicClaimKind::Commutative,
        )
        | (BinOp::And | BinOp::Or, _) => SurfaceEvalOutcome::Proved(SurfaceGrade::Proved),
        (BinOp::Add, AlgebraicClaimKind::Idempotent) => SurfaceEvalOutcome::Refuted {
            witness: "a=1: 1 + 1 == 2 != 1".to_owned(),
        },
        (BinOp::Mul, AlgebraicClaimKind::Idempotent) => SurfaceEvalOutcome::Refuted {
            witness: "a=2: 2 * 2 == 4 != 2".to_owned(),
        },
        (BinOp::Sub, AlgebraicClaimKind::Associative) => SurfaceEvalOutcome::Refuted {
            witness: "a=1, b=1, c=1: (1 - 1) - 1 == -1 != 1 - (1 - 1) == 1".to_owned(),
        },
        (BinOp::Sub, AlgebraicClaimKind::Commutative) => SurfaceEvalOutcome::Refuted {
            witness: "a=1, b=0: 1 - 0 == 1 != 0 - 1 == -1".to_owned(),
        },
        (BinOp::Sub, AlgebraicClaimKind::Idempotent) => SurfaceEvalOutcome::Refuted {
            witness: "a=1: 1 - 1 == 0 != 1".to_owned(),
        },
        _ => SurfaceEvalOutcome::Open,
    }
}

#[derive(Clone, PartialEq, Eq)]
enum AstVal {
    Bool(bool),
    Int(Int),
    Atom(SymId),
}

enum EvalStep {
    Visit(ExprId),
    Unary(UnaryOp),
    AfterBinLhs(BinOp, ExprId),
    ApplyBin(BinOp),
    AfterImpliesLhs(ExprId),
    AfterElseBase(ExprId),
}

fn eval_ast_bool(
    ast: &AstArena,
    root: ExprId,
    bmap: &FastHashMap<SymId, bool>,
    interner: &Interner,
) -> Option<bool> {
    let mut stack = vec![EvalStep::Visit(root)];
    let mut vals: Vec<AstVal> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            EvalStep::Visit(id) => push_eval_visit(ast, id, bmap, interner, &mut stack, &mut vals)?,
            EvalStep::Unary(op) => match (op, vals.pop()?) {
                (UnaryOp::Not, AstVal::Bool(b)) => vals.push(AstVal::Bool(!b)),
                (UnaryOp::Neg, AstVal::Int(n)) => vals.push(AstVal::Int(n.neg())),
                _ => return None,
            },
            EvalStep::AfterImpliesLhs(rhs) => match vals.pop()? {
                AstVal::Bool(false) => vals.push(AstVal::Bool(true)),
                AstVal::Bool(true) => stack.push(EvalStep::Visit(rhs)),
                AstVal::Int(_) | AstVal::Atom(_) => return None,
            },
            EvalStep::AfterElseBase(else_id) => {
                step_eval_else(ast, else_id, &mut stack, &mut vals)?;
            }
            EvalStep::AfterBinLhs(op, rhs) => step_eval_bin_lhs(op, rhs, &mut stack, &mut vals)?,
            EvalStep::ApplyBin(op) => {
                let (Some(r), Some(l)) = (vals.pop(), vals.pop()) else {
                    return None;
                };
                vals.push(eval_bin(op, l, r)?);
            }
        }
    }
    match vals.pop()? {
        AstVal::Bool(b) => Some(b),
        AstVal::Int(_) | AstVal::Atom(_) => None,
    }
}

fn step_eval_else(
    ast: &AstArena,
    else_id: ExprId,
    stack: &mut Vec<EvalStep>,
    vals: &mut Vec<AstVal>,
) -> Option<()> {
    let base_val = vals.pop()?;
    let AstVal::Atom(atom_sym) = base_val else {
        vals.push(base_val);
        return Some(());
    };
    let Some(Expr::Else { arms, .. }) = ast.expr(else_id) else {
        return None;
    };
    for arm in arms {
        let matched = match arm.pat.and_then(|pid| ast.pat(pid)) {
            None | Some(Pat::Wild) => true,
            Some(Pat::Is { binder: None, ty })
                if matches!(ast.ty(*ty), Some(zed_syntax::ast::Type::AnyAtom)) =>
            {
                true
            }
            Some(Pat::Atom { name, .. }) => *name == atom_sym,
            _ => false,
        };
        if matched {
            stack.push(EvalStep::Visit(arm.body));
            return Some(());
        }
    }
    vals.push(AstVal::Atom(atom_sym));
    Some(())
}

fn push_eval_visit(
    ast: &AstArena,
    id: ExprId,
    bmap: &FastHashMap<SymId, bool>,
    interner: &Interner,
    stack: &mut Vec<EvalStep>,
    vals: &mut Vec<AstVal>,
) -> Option<()> {
    match ast.expr(id)? {
        Expr::Bool(b) => vals.push(AstVal::Bool(*b)),
        Expr::Int(sym) => vals.push(AstVal::Int(parse_int_sym(*sym, interner)?)),
        Expr::Atom(sym) => vals.push(AstVal::Atom(*sym)),
        Expr::Name(sym) => vals.push(AstVal::Bool(*bmap.get(sym)?)),
        Expr::Unary { op, operand } => {
            stack.push(EvalStep::Unary(*op));
            stack.push(EvalStep::Visit(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            stack.push(EvalStep::AfterBinLhs(*op, *rhs));
            stack.push(EvalStep::Visit(*lhs));
        }
        Expr::Else { expr, .. } => {
            stack.push(EvalStep::AfterElseBase(id));
            stack.push(EvalStep::Visit(*expr));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } if interner.resolve(*method) == Some("implies") && args.len() == 1 => {
            stack.push(EvalStep::AfterImpliesLhs(args[0].value?));
            stack.push(EvalStep::Visit(*receiver));
        }
        Expr::Annotated { expr, .. } => stack.push(EvalStep::Visit(*expr)),
        Expr::Block {
            stmts,
            tail: Some(expr),
        } if stmts.is_empty() => {
            stack.push(EvalStep::Visit(*expr));
        }
        _ => return None,
    }
    Some(())
}

fn step_eval_bin_lhs(
    op: BinOp,
    rhs: ExprId,
    stack: &mut Vec<EvalStep>,
    vals: &mut Vec<AstVal>,
) -> Option<()> {
    match op {
        BinOp::And => match vals.pop()? {
            AstVal::Bool(false) => vals.push(AstVal::Bool(false)),
            AstVal::Bool(true) => stack.push(EvalStep::Visit(rhs)),
            AstVal::Int(_) | AstVal::Atom(_) => return None,
        },
        BinOp::Or => match vals.pop()? {
            AstVal::Bool(true) => vals.push(AstVal::Bool(true)),
            AstVal::Bool(false) => stack.push(EvalStep::Visit(rhs)),
            AstVal::Int(_) | AstVal::Atom(_) => return None,
        },
        other => {
            stack.push(EvalStep::ApplyBin(other));
            stack.push(EvalStep::Visit(rhs));
        }
    }
    Some(())
}

fn ast_expr_eq(ast: &AstArena, lhs: ExprId, rhs: ExprId) -> bool {
    let mut stack = vec![(lhs, rhs)];
    while let Some((a, b)) = stack.pop() {
        match (ast.expr(a), ast.expr(b)) {
            (Some(Expr::Bool(x)), Some(Expr::Bool(y))) if x == y => {}
            (Some(Expr::Int(x)), Some(Expr::Int(y)))
            | (Some(Expr::Name(x)), Some(Expr::Name(y)))
            | (Some(Expr::Atom(x)), Some(Expr::Atom(y)))
                if x == y => {}
            (
                Some(Expr::Unary {
                    op: oa,
                    operand: xa,
                }),
                Some(Expr::Unary {
                    op: ob,
                    operand: xb,
                }),
            ) if oa == ob => stack.push((*xa, *xb)),
            (
                Some(Expr::Binary {
                    op: oa,
                    lhs: la,
                    rhs: ra,
                }),
                Some(Expr::Binary {
                    op: ob,
                    lhs: lb,
                    rhs: rb,
                }),
            ) if oa == ob => {
                stack.push((*ra, *rb));
                stack.push((*la, *lb));
            }
            (Some(Expr::Annotated { expr: xa, .. }), _) => stack.push((*xa, b)),
            (_, Some(Expr::Annotated { expr: xb, .. })) => stack.push((a, *xb)),
            _ => return false,
        }
    }
    true
}

fn eval_bin(op: BinOp, l: AstVal, r: AstVal) -> Option<AstVal> {
    match op {
        BinOp::Eq => Some(AstVal::Bool(l == r)),
        BinOp::Ne => Some(AstVal::Bool(l != r)),
        _ => {
            let (AstVal::Int(a), AstVal::Int(b)) = (l, r) else {
                return None;
            };
            match op {
                BinOp::Add => Some(AstVal::Int(a.add(&b))),
                BinOp::Sub => Some(AstVal::Int(a.sub(&b))),
                BinOp::Mul => Some(AstVal::Int(a.mul(&b))),
                BinOp::IntDiv => a.div_euclid(&b).ok().map(AstVal::Int),
                BinOp::Mod => a.rem_euclid(&b).ok().map(AstVal::Int),
                BinOp::Lt => Some(AstVal::Bool(a < b)),
                BinOp::Le => Some(AstVal::Bool(a <= b)),
                BinOp::Gt => Some(AstVal::Bool(a > b)),
                BinOp::Ge => Some(AstVal::Bool(a >= b)),
                _ => None,
            }
        }
    }
}
