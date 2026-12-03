//! Iterative AST demand/subtree predicates (`::frames` demand mode, break and
//! primed-update reachability, identifier scanning), boolean combinators, and
//! `O(1)`-type-size array/sliding-window helpers shared by `loop` and `for`
//! lowering.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, DisplayExpr, Expr, ExprId, Stmt, StmtId, StringPart,
};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_step::ZirLowerer;

/// How `::frames` is demanded within an enclosing function body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FramesDemandMode {
    /// No `::frames` read (or only `with bound(0)`).
    None,
    /// Only bounded `::frames with bound(k)` (`k > 0`) reads appear.
    BoundedOnly,
    /// At least one unbounded `::frames` read appears.
    Unbounded,
}

/// Scans `root` once (`O(1)` when `"frames"` is uninterned, `O(subtree)`
/// otherwise) to classify `::frames` demand without native recursion.
pub(crate) fn expr_frames_demand_mode(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
) -> FramesDemandMode {
    let Some(frames_sym) = interner.get("frames") else {
        return FramesDemandMode::None;
    };
    let bound_sym = interner.get("bound");
    let mut mode = FramesDemandMode::None;
    let mut stack = vec![root];
    let mut dummy_out = Vec::new();
    let mut dummy_seen = FastHashSet::default();
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::WithFacet { base, facet, args } = expr
            && Some(*facet) == bound_sym
            && let Some(Expr::ReadFacet {
                receiver,
                facet: rf,
            }) = ast.expr(*base)
            && *rf == frames_sym
        {
            let is_zero = args
                .first()
                .and_then(|a| a.value)
                .and_then(|v| ast.expr(v))
                .is_some_and(|e| matches!(e, Expr::Int(s) if interner.resolve(*s) == Some("0")));
            if !is_zero && mode == FramesDemandMode::None {
                mode = FramesDemandMode::BoundedOnly;
            }
            stack.push(*receiver);
            push_call_args(args, &mut stack, &mut dummy_out, &mut dummy_seen);
            continue;
        }
        if let Expr::ReadFacet { facet, .. } = *expr
            && facet == frames_sym
        {
            return FramesDemandMode::Unbounded;
        }
        push_expr_children(ast, expr, &mut stack, &mut dummy_out, &mut dummy_seen);
    }
    mode
}

/// Returns `true` iff `root` contains a `Stmt::Break` matching `target_level`
/// (`None` matches any `Stmt::Break`), without crossing nested `loop`/`for`.
pub(crate) fn subtree_has_break(
    ast: &AstArena,
    root: ExprId,
    target_level: Option<u32>,
    break_levels: &FastHashMap<StmtId, u32>,
) -> bool {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match ast.expr(cur) {
            Some(Expr::Block { stmts, tail }) => {
                for &sid in stmts {
                    match ast.stmt(sid) {
                        Some(Stmt::Break)
                            if target_level.is_none_or(|l| break_levels.get(&sid) == Some(&l)) =>
                        {
                            return true;
                        }
                        Some(Stmt::Expr(e)) => stack.push(*e),
                        _ => {}
                    }
                }
                stack.extend(tail.iter().copied());
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                stack.push(*then_branch);
                stack.extend(else_branch.iter().copied());
            }
            Some(Expr::Match { arms, .. }) => {
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            _ => {}
        }
    }
    false
}

/// Returns `true` iff `root` is a direct unconditional `{ break; }` block
/// matching `target_level` (with no preceding local bindings).
pub(crate) fn is_direct_break_block(
    ast: &AstArena,
    root: ExprId,
    target_level: Option<u32>,
    break_levels: &FastHashMap<StmtId, u32>,
) -> bool {
    let Some(Expr::Block { stmts, tail: None }) = ast.expr(root) else {
        return false;
    };
    let [sid] = stmts.as_slice() else {
        return false;
    };
    matches!(ast.stmt(*sid), Some(Stmt::Break))
        && target_level.is_none_or(|l| break_levels.get(sid) == Some(&l))
}

/// Returns `true` iff `root` contains any primed assignment to `primed_sym`
/// without crossing nested `loop`/`for`.
pub(crate) fn subtree_updates_gv(ast: &AstArena, root: ExprId, primed_sym: SymId) -> bool {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match ast.expr(cur) {
            Some(Expr::Block { stmts, tail }) => {
                for &sid in stmts {
                    match ast.stmt(sid) {
                        Some(Stmt::Bind { targets, .. })
                            if matches!(
                                targets.as_slice(),
                                [BindTarget::Name(s)] if *s == primed_sym
                            ) =>
                        {
                            return true;
                        }
                        Some(Stmt::Expr(e)) => stack.push(*e),
                        _ => {}
                    }
                }
                stack.extend(tail.iter().copied());
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                stack.push(*then_branch);
                stack.extend(else_branch.iter().copied());
            }
            Some(Expr::Match { arms, .. }) => {
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            _ => {}
        }
    }
    false
}

/// Iteratively collects all `Expr::Name(sym)` identifier references reachable
/// from `roots` without native recursion (`O(subtree_nodes)`).
pub(crate) fn collect_expr_ident_syms(
    ast: &AstArena,
    roots: &[ExprId],
    out: &mut Vec<SymId>,
    seen: &mut FastHashSet<SymId>,
) {
    let mut stack: Vec<ExprId> = roots.to_vec();
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Name(sym) = *expr {
            if seen.insert(sym) {
                out.push(sym);
            }
            continue;
        }
        push_expr_children(ast, expr, &mut stack, out, seen);
    }
}

fn push_call_args(
    args: &[CallArg],
    stack: &mut Vec<ExprId>,
    out: &mut Vec<SymId>,
    seen: &mut FastHashSet<SymId>,
) {
    for a in args {
        if let Some(v) = a.value {
            stack.push(v);
        } else if let Some(lbl) = a.label
            && seen.insert(lbl)
        {
            out.push(lbl);
        }
    }
}

fn push_expr_children(
    ast: &AstArena,
    expr: &Expr,
    stack: &mut Vec<ExprId>,
    out: &mut Vec<SymId>,
    seen: &mut FastHashSet<SymId>,
) {
    match expr {
        Expr::Unary { operand: e, .. }
        | Expr::Is { expr: e, .. }
        | Expr::Field { receiver: e, .. }
        | Expr::SafeField { receiver: e, .. }
        | Expr::ReadFacet { receiver: e, .. }
        | Expr::Lambda { body: e, .. }
        | Expr::Loop { body: e, .. } => stack.push(*e),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            stack.push(*lhs);
            stack.push(*rhs);
        }
        Expr::Range { start, end, .. } => {
            stack.push(*start);
            stack.extend(end.iter().copied());
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(*cond);
            stack.push(*then_branch);
            stack.extend(else_branch.iter().copied());
        }
        Expr::Call { callee, args } => {
            stack.push(*callee);
            push_call_args(args, stack, out, seen);
        }
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            stack.push(*receiver);
            push_call_args(args, stack, out, seen);
        }
        Expr::WithFacet { base, args, .. } => {
            stack.push(*base);
            push_call_args(args, stack, out, seen);
        }
        _ => push_compound_expr_children(ast, expr, stack, out, seen),
    }
}

fn push_compound_expr_children(
    ast: &AstArena,
    expr: &Expr,
    stack: &mut Vec<ExprId>,
    out: &mut Vec<SymId>,
    seen: &mut FastHashSet<SymId>,
) {
    match expr {
        Expr::With { base, updates } => {
            stack.push(*base);
            for u in updates {
                stack.push(u.value);
            }
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::Display(DisplayExpr::Set(xs)) => {
            stack.extend(xs.iter().copied());
        }
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    stack.push(v);
                } else if seen.insert(f.name) {
                    out.push(f.name);
                }
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs {
                stack.push(k);
                stack.push(v);
            }
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(e) = *p {
                    stack.push(e);
                }
            }
        }
        Expr::Else { expr: e, arms } => {
            stack.push(*e);
            for arm in arms {
                stack.push(arm.body);
            }
        }
        Expr::Match { scrutinee, arms } => {
            stack.push(*scrutinee);
            for arm in arms {
                stack.extend(arm.guard.iter().copied());
                stack.push(arm.body);
            }
        }
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                if let Some(
                    Stmt::Bind { value, .. }
                    | Stmt::Initial { value, .. }
                    | Stmt::Expr(value)
                    | Stmt::While(value)
                    | Stmt::Until(value),
                ) = ast.stmt(sid)
                {
                    stack.push(*value);
                }
            }
            stack.extend(tail.iter().copied());
        }
        Expr::For { gens, guard, body } => {
            for g in gens {
                stack.push(g.iter);
            }
            stack.extend(guard.iter().copied());
            stack.push(*body);
        }
        _ => {}
    }
}

pub(crate) fn conjoin_bools(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    conds: &[ValueId],
    span: Span,
) -> ValueId {
    let bf = EdgeFact::typed(ZirType::Bool);
    let Some((&first, rest)) = conds.split_first() else {
        return ctx.emit_const(reg, ConstVal::Bool(true), bf, span);
    };
    let mut acc = first;
    for &c in rest {
        acc = ctx.emit_prim(reg, PrimOp::And, &[acc, c], bf.clone(), span);
    }
    acc
}

pub(crate) fn disjoin_bools(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    conds: &[ValueId],
    span: Span,
) -> ValueId {
    let bf = EdgeFact::typed(ZirType::Bool);
    let Some((&first, rest)) = conds.split_first() else {
        return ctx.emit_const(reg, ConstVal::Bool(false), bf, span);
    };
    let mut acc = first;
    for &c in rest {
        acc = ctx.emit_prim(reg, PrimOp::Or, &[acc, c], bf.clone(), span);
    }
    acc
}

/// Retains only the last `min(len, k)` elements of `arr` (returning `[]` when `k <= 0`).
pub(crate) fn emit_slice_last_k(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arr: ValueId,
    k_val: ValueId,
    arr_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let zero = ctx.emit_const(reg, ConstVal::Int(Int::from(0)), int_f.clone(), span);
    let k_pos = ctx.emit_prim(reg, PrimOp::Gt, &[k_val, zero], bool_f.clone(), span);
    let specs = [
        ParamSpec::new(arr_fact.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (br_empty, _) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let empty_arr = ctx.emit_prim(br_empty, PrimOp::ArrayMake, &[], arr_fact.clone(), span);
    ctx.set_region_results(br_empty, &[empty_arr]);

    let (br_pos, pp) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let len = ctx.emit_prim(br_pos, PrimOp::ArrayLen, &[pp[0]], int_f.clone(), span);
    let over = ctx.emit_prim(br_pos, PrimOp::Gt, &[len, pp[1]], bool_f, span);
    let inner_specs = [
        ParamSpec::new(arr_fact.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (br_keep, pk) = ctx.create_region(RegionKind::GammaBranch, &inner_specs);
    ctx.set_region_results(br_keep, &[pk[0]]);
    let (br_trim, pt) = ctx.create_region(RegionKind::GammaBranch, &inner_specs);
    let start = ctx.emit_prim(br_trim, PrimOp::Sub, &[pt[1], pt[2]], int_f, span);
    let sliced = ctx.emit_prim(
        br_trim,
        PrimOp::ArraySlice,
        &[pt[0], start, pt[1]],
        arr_fact.clone(),
        span,
    );
    ctx.set_region_results(br_trim, &[sliced]);
    let pos_out = ctx.emit_gamma(
        br_pos,
        over,
        &[pp[0], len, pp[1]],
        &[br_keep, br_trim],
        arr_fact,
        span,
    );
    ctx.set_region_results(br_pos, &[pos_out]);
    ctx.emit_gamma(
        reg,
        k_pos,
        &[arr, k_val],
        &[br_empty, br_pos],
        arr_fact,
        span,
    )
}
