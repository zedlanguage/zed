//! Break reachability predicates, AST identifier scans, boolean combinators,
//! and exact-key `PMap` `with bound(k)` trimming helpers shared by `loop` and
//! `for` lowering.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, DisplayExpr, Expr, ExprId, Stmt, StmtId, StringPart};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_step::ZirLowerer;
pub(crate) use crate::elab::lower_gen::frames_demand::{
    ExternalFramesDemand, FramesDemandMode, UnitFramesDemand, analyze_unit_frames_demand,
    expr_frames_demand_mode, unwrap_tail_loop_expr,
};

/// Returns `true` iff `root` contains any `Stmt::Break` without crossing
/// nested `loop`/`for`.
pub(crate) fn subtree_has_break(ast: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match ast.expr(cur) {
            Some(Expr::Block { stmts, tail }) => {
                for &sid in stmts {
                    match ast.stmt(sid) {
                        Some(Stmt::Break) => return true,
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
        push_expr_children_for_scan(ast, expr, &mut stack, out, seen);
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

pub(crate) fn push_expr_children_for_scan(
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

/// Retains only the last `min(len, k)` entries of `frames_map` while preserving
/// their **exact absolute step keys** (`[max(0, len - k) ..< len)`), returning
/// an empty `PMap` when `k <= 0` and passing `frames_map` through in `O(1)`
/// when `len <= k`.
pub(crate) fn emit_bound_frames_map(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    frames_map: ValueId,
    k_val: ValueId,
    map_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let keys_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let zero = ctx.emit_const(reg, ConstVal::Int(Int::from(0)), int_f.clone(), span);
    let k_pos = ctx.emit_prim(reg, PrimOp::Gt, &[k_val, zero], bool_f.clone(), span);
    let specs = [
        ParamSpec::new(map_fact.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (br_empty, _) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let empty_map = ctx.emit_prim(br_empty, PrimOp::MapMake, &[], map_fact.clone(), span);
    ctx.set_region_results(br_empty, &[empty_map]);

    let (br_pos, pp) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let keys = ctx.emit_prim(br_pos, PrimOp::MapKeys, &[pp[0]], keys_f.clone(), span);
    let len = ctx.emit_prim(br_pos, PrimOp::ArrayLen, &[keys], int_f.clone(), span);
    let over = ctx.emit_prim(br_pos, PrimOp::Gt, &[len, pp[1]], bool_f, span);
    let inner_specs = [
        ParamSpec::new(map_fact.clone()),
        ParamSpec::new(keys_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f),
    ];
    let (br_keep, pk) = ctx.create_region(RegionKind::GammaBranch, &inner_specs);
    ctx.set_region_results(br_keep, &[pk[0]]);
    let (br_trim, pt) = ctx.create_region(RegionKind::GammaBranch, &inner_specs);
    let trimmed =
        emit_trim_oldest_keys_theta(ctx, br_trim, pt[0], pt[1], pt[2], pt[3], map_fact, span);
    ctx.set_region_results(br_trim, &[trimmed]);
    let pos_out = ctx.emit_gamma(
        br_pos,
        over,
        &[pp[0], keys, len, pp[1]],
        &[br_keep, br_trim],
        map_fact,
        span,
    );
    ctx.set_region_results(br_pos, &[pos_out]);
    ctx.emit_gamma(
        reg,
        k_pos,
        &[frames_map, k_val],
        &[br_empty, br_pos],
        map_fact,
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta helper removes keys[0 .. len - k] from frames_map while preserving absolute keys"
)]
fn emit_trim_oldest_keys_theta(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    map_val: ValueId,
    keys_arr: ValueId,
    len_val: ValueId,
    k_val: ValueId,
    map_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let keys_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let drop_cnt = ctx.emit_prim(reg, PrimOp::Sub, &[len_val, k_val], int_f.clone(), span);
    let idx0 = ctx.emit_const(reg, ConstVal::Int(Int::from(0)), int_f.clone(), span);
    let carried_facts = [int_f.clone(), int_f.clone(), keys_f, map_fact.clone()];
    let specs: Vec<ParamSpec> = carried_facts.iter().cloned().map(ParamSpec::new).collect();
    let (tbody, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    let key = ctx.emit_prim(
        tbody,
        PrimOp::ArrayGet,
        &[tp[2], tp[0]],
        int_f.clone(),
        span,
    );
    let next_map = ctx.emit_prim(
        tbody,
        PrimOp::MapRemove,
        &[tp[3], key],
        map_fact.clone(),
        span,
    );
    let one = ctx.emit_const(tbody, ConstVal::Int(Int::from(1)), int_f.clone(), span);
    let next_idx = ctx.emit_prim(tbody, PrimOp::Add, &[tp[0], one], int_f, span);
    let cont = ctx.emit_prim(tbody, PrimOp::Lt, &[next_idx, tp[1]], bool_f, span);
    ctx.set_region_results(tbody, &[cont, next_idx, tp[1], tp[2], next_map]);
    let res = ctx.builder.emit_theta(
        reg,
        tbody,
        &[idx0, drop_cnt, keys_arr, map_val],
        &carried_facts,
        span,
    );
    let outs = ctx.try_zir(res, (zed_zir::NodeId(0), Vec::new())).1;
    outs.get(3).copied().unwrap_or(map_val)
}

pub(crate) fn dispatch_loop_break_tree_step(
    st: &mut crate::elab::lower_gen_body::LoopLowerState,
    level: u32,
    tree: crate::elab::lower_gen_branch::GenTreeState,
    step: crate::elab::lower_gen_branch::TreeStep,
) -> Option<crate::elab::lower_gen_body::LoopAdvance> {
    use crate::elab::lower_gen_body::{LoopAdvance, LoopStage};
    use crate::elab::lower_gen_branch::TreeStep;
    match step {
        TreeStep::EvalExpr(e) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalBreakVal(level);
            Some(LoopAdvance::PushExprs(vec![e]))
        }
        TreeStep::ExecStmt(sid) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalBreakStmt(level);
            Some(LoopAdvance::ExecStmt(sid))
        }
        TreeStep::EvalMutUpdate { .. } => None,
        TreeStep::Done(vals) => {
            st.level_break_vals.push(vals[0]);
            None
        }
    }
}

pub(crate) fn handle_tree_match_guard_val(
    ctx: &mut ZirLowerer<'_>,
    st: &mut crate::elab::lower_gen_branch::GenTreeState,
    guard_val: ValueId,
    break_levels: &zed_hash::FastHashMap<zed_syntax::ast::StmtId, u32>,
) -> Option<crate::elab::lower_gen_branch::TreeStep> {
    use crate::elab::lower_gen_branch::{TreeFrame, enter_tree_node};
    use crate::elab::lower_gen_tree::{MatchStepOut, step_match_guard};
    let Some(TreeFrame::Match(mf)) = st.frames.pop() else {
        return None;
    };
    match step_match_guard(ctx, st, mf, guard_val, break_levels) {
        MatchStepOut::Popped => None,
        MatchStepOut::Yield(step) => Some(step),
        MatchStepOut::EnterChild(child) => enter_tree_node(ctx, st, child, break_levels),
    }
}

pub(crate) fn for_carried_specs(st: &crate::elab::lower_gen_for::ForLowerState) -> Vec<ParamSpec> {
    let mut specs: Vec<ParamSpec> = crate::elab::lower_gen::for_theta::for_carried_facts(st)
        .into_iter()
        .take(6)
        .map(ParamSpec::new)
        .collect();
    crate::elab::block_elab::stdio_push::extend_port_specs(&mut specs, &st.port_syms);
    specs
}

pub(crate) fn for_theta_res_facts(st: &crate::elab::lower_gen_for::ForLowerState) -> Vec<EdgeFact> {
    let mut out = vec![EdgeFact::typed(ZirType::Bool)];
    out.extend(crate::elab::lower_gen::for_theta::for_carried_facts(st));
    out
}

pub(crate) fn dispatch_for_break_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut crate::elab::lower_gen_for::ForLowerState,
    tree: crate::elab::lower_gen_branch::GenTreeState,
    step: crate::elab::lower_gen_branch::TreeStep,
) -> crate::elab::lower_gen_for::ForAdvance {
    use crate::elab::lower_gen_branch::TreeStep;
    use crate::elab::lower_gen_for::{ForAdvance, ForStage};
    match step {
        TreeStep::EvalExpr(e) => {
            st.active_tree = Some(tree);
            st.stage = ForStage::EvalBreakVal;
            ForAdvance::PushExprs(vec![e])
        }
        TreeStep::ExecStmt(sid) => {
            st.active_tree = Some(tree);
            st.stage = ForStage::EvalBreakStmt;
            ForAdvance::ExecStmt(sid)
        }
        TreeStep::EvalMutUpdate { .. } => {
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
        TreeStep::Done(vals) => {
            crate::elab::lower_gen_for_ops::open_for_gamma(ctx, st, vals[0], false, true, None);
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
    }
}
