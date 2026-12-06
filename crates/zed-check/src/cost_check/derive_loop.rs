//! Sound loop trip-count prover matching guard variables explicitly to both
//! `Stmt::Initial` and unique primed updates `v'` (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Expr, ExprId, InitTarget, Stmt, StmtId};

use crate::lit::eval_const_int;

use super::annot::SizeScope;
use super::derive_size::{is_proven_nonneg, size_expr_of};
use super::expr::CostExpr;
use super::scc::push_expr_children;

#[derive(Clone, Copy, PartialEq, Eq)]
enum GuardDir {
    Upward,
    Downward,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StepKind {
    Add,
    Sub,
    MulOrShl,
    DivOrShr,
}

/// Estimates a sound upper bound on `loop { ... }` trip count by explicitly matching
/// each guard variable `v` to BOTH its `Stmt::Initial` and its unique primed update `v'`.
pub(super) fn derive_loop_trip_count(
    ast: &AstArena,
    interner: &Interner,
    body: ExprId,
    scope: &mut SizeScope,
) -> CostExpr {
    let Some(Expr::Block { stmts, .. }) = ast.expr(body) else {
        return CostExpr::Unbounded;
    };
    let (inits, updates) = collect_loop_state(ast, interner, stmts);
    for &sid in stmts {
        let (is_until, cond_id) = match ast.stmt(sid) {
            Some(Stmt::While(c)) => (false, *c),
            Some(Stmt::Until(c)) => (true, *c),
            _ => continue,
        };
        let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(cond_id) else {
            continue;
        };
        if !matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            continue;
        }
        if let Some(t) = try_guard_side(
            ast, interner, *lhs, *op, *rhs, is_until, &inits, &updates, scope,
        ) {
            return t;
        }
        if let Some(t) = try_guard_side(
            ast,
            interner,
            *rhs,
            flip_cmp_op(*op),
            *lhs,
            is_until,
            &inits,
            &updates,
            scope,
        ) {
            return t;
        }
    }
    CostExpr::Unbounded
}

type InitMap = FastHashMap<SymId, Option<ExprId>>;
type UpdateMap<'a> = FastHashMap<&'a str, Option<ExprId>>;

fn record_unique<K: Eq + std::hash::Hash>(
    map: &mut FastHashMap<K, Option<ExprId>>,
    key: K,
    val: ExprId,
) {
    if let Some(slot) = map.get_mut(&key) {
        *slot = None;
    } else {
        map.insert(key, Some(val));
    }
}

fn collect_loop_state<'a>(
    ast: &AstArena,
    interner: &'a Interner,
    stmts: &[StmtId],
) -> (InitMap, UpdateMap<'a>) {
    let mut inits: InitMap = FastHashMap::default();
    let mut updates: UpdateMap<'a> = FastHashMap::default();
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Initial { target, value, .. }) => match target {
                InitTarget::Typed { name, .. } => record_unique(&mut inits, *name, *value),
                InitTarget::Names(names) if names.len() == 1 => {
                    record_unique(&mut inits, names[0], *value);
                }
                InitTarget::Names(names) => {
                    for &n in names {
                        inits.insert(n, None);
                    }
                }
                _ => {}
            },
            Some(Stmt::Bind { targets, value, .. }) => {
                if let [BindTarget::Name(sym)] = targets.as_slice()
                    && let Some(base) = interner.resolve(*sym).and_then(|r| r.strip_suffix('\''))
                {
                    record_unique(&mut updates, base, *value);
                } else {
                    for t in targets {
                        if let BindTarget::Name(sym) = t
                            && let Some(base) =
                                interner.resolve(*sym).and_then(|s| s.strip_suffix('\''))
                        {
                            updates.insert(base, None);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    (inits, updates)
}

const fn flip_cmp_op(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        _ => BinOp::Le,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches one oriented guard variable against its initial binding and unique primed update"
)]
fn try_guard_side(
    ast: &AstArena,
    interner: &Interner,
    var_eid: ExprId,
    op: BinOp,
    bound_eid: ExprId,
    is_until: bool,
    inits: &FastHashMap<SymId, Option<ExprId>>,
    updates: &FastHashMap<&str, Option<ExprId>>,
    scope: &mut SizeScope,
) -> Option<CostExpr> {
    let Some(Expr::Name(v_sym)) = ast.expr(var_eid) else {
        return None;
    };
    let init_eid = (*inits.get(v_sym)?)?;
    let v_name = interner.resolve(*v_sym)?;
    let upd_eid = (*updates.get(v_name)?)?;
    if expr_uses_any_mutated_var(ast, interner, bound_eid, updates) {
        return None;
    }
    let (dir, strict_stop) = match (is_until, op) {
        (false, BinOp::Lt) | (true, BinOp::Ge) => (GuardDir::Upward, true),
        (false, BinOp::Le) | (true, BinOp::Gt) => (GuardDir::Upward, false),
        (false, BinOp::Gt) | (true, BinOp::Le) => (GuardDir::Downward, true),
        (false, BinOp::Ge) | (true, BinOp::Lt) => (GuardDir::Downward, false),
        _ => return None,
    };
    let step = classify_primed_update(ast, interner, *v_sym, upd_eid)?;
    let one = CostExpr::constant(1);
    match (dir, step) {
        (GuardDir::Upward, StepKind::Add) if is_proven_nonneg(ast, interner, init_eid) => {
            let hi = size_expr_of(ast, interner, bound_eid, scope);
            (!hi.is_unbounded()).then(|| hi.add(&one))
        }
        (GuardDir::Upward, StepKind::MulOrShl)
            if eval_const_int(ast, interner, init_eid).is_some_and(|c| c >= Int::one()) =>
        {
            let hi = size_expr_of(ast, interner, bound_eid, scope);
            (!hi.is_unbounded()).then(|| hi.log_upper().add(&one))
        }
        (GuardDir::Downward, StepKind::Sub) if is_proven_nonneg(ast, interner, bound_eid) => {
            let init_sz = size_expr_of(ast, interner, init_eid, scope);
            (!init_sz.is_unbounded()).then(|| init_sz.add(&one))
        }
        (GuardDir::Downward, StepKind::DivOrShr) => {
            let lo_ok = if strict_stop {
                is_proven_nonneg(ast, interner, bound_eid)
            } else {
                eval_const_int(ast, interner, bound_eid).is_some_and(|c| c >= Int::one())
            };
            if !lo_ok {
                return None;
            }
            let init_sz = size_expr_of(ast, interner, init_eid, scope);
            (!init_sz.is_unbounded()).then(|| init_sz.log_upper().add(&one))
        }
        _ => None,
    }
}

fn expr_uses_any_mutated_var(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    updates: &FastHashMap<&str, Option<ExprId>>,
) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Name(sym) = expr
            && interner
                .resolve(*sym)
                .is_some_and(|name| updates.contains_key(name))
        {
            return true;
        }
        push_expr_children(ast, expr, &mut stack);
    }
    false
}

fn classify_primed_update(
    ast: &AstArena,
    interner: &Interner,
    v_sym: SymId,
    upd_eid: ExprId,
) -> Option<StepKind> {
    let is_v = |eid: ExprId| matches!(ast.expr(eid), Some(Expr::Name(s)) if *s == v_sym);
    let const_ge = |eid: ExprId, min_v: i64| {
        eval_const_int(ast, interner, eid).is_some_and(|k| k >= Int::from(min_v))
    };
    match ast.expr(upd_eid)? {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } if (is_v(*lhs) && const_ge(*rhs, 1)) || (is_v(*rhs) && const_ge(*lhs, 1)) => {
            Some(StepKind::Add)
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if is_v(*lhs) && const_ge(*rhs, 1) => Some(StepKind::Sub),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } if (is_v(*lhs) && const_ge(*rhs, 2)) || (is_v(*rhs) && const_ge(*lhs, 2)) => {
            Some(StepKind::MulOrShl)
        }
        Expr::Binary {
            op: BinOp::Div | BinOp::IntDiv,
            lhs,
            rhs,
        } if is_v(*lhs) && const_ge(*rhs, 2) => Some(StepKind::DivOrShr),
        Expr::Call { callee, args } if args.len() == 2 => {
            let (Some(a0), Some(a1)) = (args[0].value, args[1].value) else {
                return None;
            };
            if !is_v(a0) || !const_ge(a1, 1) {
                return None;
            }
            let Some(Expr::Name(cn)) = ast.expr(*callee) else {
                return None;
            };
            match interner.resolve(*cn)? {
                "shl" => Some(StepKind::MulOrShl),
                "shr" => Some(StepKind::DivOrShr),
                _ => None,
            }
        }
        _ => None,
    }
}
