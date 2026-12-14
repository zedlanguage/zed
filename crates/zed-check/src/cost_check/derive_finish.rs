//! Post-order reduction combinators for the iterative `derive_fn_cost` machine
//! (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Decl, ExprId, Stmt, StmtId};

use super::annot::SizeScope;
use super::derive::{Frame, WalkState};
use super::derive_call::{finish_call, finish_field_call, finish_infix, finish_method};
use super::derive_size::{DerivedCost, size_expr_of};
use super::expr::CostExpr;

pub(super) fn pop_val(vals: &mut Vec<DerivedCost>) -> DerivedCost {
    vals.pop().unwrap_or_else(DerivedCost::unit)
}

pub(super) fn combine_binop(op: BinOp, l: DerivedCost, r: DerivedCost) -> DerivedCost {
    if matches!(op, BinOp::And | BinOp::Or) {
        let one = CostExpr::constant(1);
        DerivedCost {
            work_lb: l.work_lb.add(&one),
            work_ub: l.work_ub.add(&r.work_ub).add(&one),
            depth_ub: l.depth_ub.add(&r.depth_ub).add(&one),
            alloc_bytes_ub: l.alloc_bytes_ub.add(&r.alloc_bytes_ub),
            stack_bytes_ub: l.stack_bytes_ub.max(r.stack_bytes_ub).max(8),
            fused: l.fused && r.fused,
            is_lazy_stream: false,
            materialized: false,
            stream_size: None,
        }
    } else {
        l.par_op(&r)
    }
}

pub(super) fn finish_arms(vals: &mut Vec<DerivedCost>, arm_count: usize, guard_count: usize) {
    let mut joined: Option<DerivedCost> = None;
    for _ in 0..arm_count {
        let arm = pop_val(vals);
        joined = Some(match joined {
            None => arm,
            Some(prev) => prev.branch_join(&arm),
        });
    }
    let mut guards_acc = DerivedCost::zero_cost();
    let g_start = vals.len().saturating_sub(guard_count);
    for g in vals.drain(g_start..) {
        guards_acc.work_ub = guards_acc.work_ub.add(&g.work_ub);
        guards_acc.depth_ub = guards_acc.depth_ub.add(&g.depth_ub);
        guards_acc.alloc_bytes_ub = guards_acc.alloc_bytes_ub.add(&g.alloc_bytes_ub);
        guards_acc.stack_bytes_ub = guards_acc.stack_bytes_ub.max(g.stack_bytes_ub);
        guards_acc.fused = guards_acc.fused && g.fused;
    }
    let scrut = pop_val(vals);
    let arms_cost = joined.unwrap_or_else(DerivedCost::zero_cost);
    vals.push(
        scrut
            .seq(&guards_acc)
            .seq(&arms_cost)
            .seq(&DerivedCost::unit()),
    );
}

pub(super) fn finish_seq(
    vals: &mut Vec<DerivedCost>,
    count: usize,
    alloc_array: bool,
    elem_count: u64,
) {
    let start = vals.len().saturating_sub(count);
    let mut acc = DerivedCost::zero_cost();
    for c in vals.drain(start..) {
        acc = acc.seq(&c);
    }
    acc.work_lb = acc.work_lb.add(&CostExpr::constant(1));
    acc.work_ub = acc.work_ub.add(&CostExpr::constant(1));
    acc.depth_ub = acc.depth_ub.add(&CostExpr::constant(1));
    if alloc_array {
        let bytes = DerivedCost::array_alloc_bytes(&CostExpr::constant(elem_count));
        acc.alloc_bytes_ub = acc.alloc_bytes_ub.add(&bytes);
        acc.materialized = true;
    } else {
        acc.stack_bytes_ub = acc.stack_bytes_ub.saturating_add(8 * elem_count);
    }
    vals.push(acc);
}

#[expect(
    clippy::too_many_arguments,
    reason = "restores lexical size-alias and materialized-local undo logs on block exit"
)]
pub(super) fn finish_block(
    vals: &mut Vec<DerivedCost>,
    count: usize,
    bind_slots: u64,
    scope: &mut SizeScope,
    alias_undo: &mut Vec<(SymId, Option<CostExpr>)>,
    saved_aliases: usize,
    mat_locals: &mut FastHashMap<SymId, bool>,
    mat_undo: &mut Vec<(SymId, Option<bool>)>,
    saved_mat: usize,
) {
    restore_aliases_to(scope, alias_undo, saved_aliases);
    while mat_undo.len() > saved_mat {
        if let Some((sym, prev)) = mat_undo.pop() {
            match prev {
                Some(old) => {
                    mat_locals.insert(sym, old);
                }
                None => {
                    mat_locals.remove(&sym);
                }
            }
        }
    }
    let start = vals.len().saturating_sub(count);
    let mut acc = DerivedCost::zero_cost();
    for c in vals.drain(start..) {
        acc = acc.seq(&c);
    }
    if count == 0 {
        acc = DerivedCost::unit();
    }
    acc.stack_bytes_ub = acc.stack_bytes_ub.saturating_add(bind_slots);
    vals.push(acc);
}

fn restore_aliases_to(
    scope: &mut SizeScope,
    alias_undo: &mut Vec<(SymId, Option<CostExpr>)>,
    saved_aliases: usize,
) {
    while alias_undo.len() > saved_aliases {
        if let Some((sym, prev)) = alias_undo.pop() {
            match prev {
                Some(old) => {
                    scope.local_aliases.insert(sym, old);
                }
                None => {
                    scope.local_aliases.remove(&sym);
                }
            }
        }
    }
}

pub(super) fn finish_for(
    vals: &mut Vec<DerivedCost>,
    gen_count: usize,
    has_guard: bool,
    trip: CostExpr,
    exact_const_trip: Option<u64>,
) {
    let body = pop_val(vals);
    let guard = if has_guard {
        pop_val(vals)
    } else {
        DerivedCost::zero_cost()
    };
    let start = vals.len().saturating_sub(gen_count);
    let mut gens = DerivedCost::zero_cost();
    for c in vals.drain(start..) {
        gens = gens.seq(&c);
    }
    let one = CostExpr::constant(1);
    let w_lb = match exact_const_trip {
        Some(k) => gens
            .work_lb
            .add(&CostExpr::constant(k).mul(&body.work_lb))
            .add(&one),
        None => gens.work_lb.add(&one),
    };
    let (w_add, d_add) = if trip.is_zero() {
        (CostExpr::zero(), CostExpr::zero())
    } else {
        let ov = CostExpr::constant(trip.log_upper_coeff_sum());
        let iter_w = body.work_ub.add(&guard.work_ub).add(&ov);
        let iter_d = body.depth_ub.add(&guard.depth_ub).add(&trip.log_upper());
        (trip.mul(&iter_w), iter_d)
    };
    let alloc = gens
        .alloc_bytes_ub
        .add(&trip.mul(&body.alloc_bytes_ub.add(&guard.alloc_bytes_ub)))
        .add(&DerivedCost::array_alloc_bytes(&trip));
    vals.push(DerivedCost {
        work_lb: w_lb,
        work_ub: gens.work_ub.add(&w_add).add(&one),
        depth_ub: gens.depth_ub.add(&d_add).add(&one),
        alloc_bytes_ub: alloc,
        stack_bytes_ub: gens
            .stack_bytes_ub
            .max(body.stack_bytes_ub)
            .max(guard.stack_bytes_ub)
            .saturating_add(16),
        fused: gens.fused && body.fused && guard.fused,
        is_lazy_stream: false,
        materialized: true,
        stream_size: Some(trip),
    });
}

pub(super) fn finish_loop(vals: &mut Vec<DerivedCost>, trip: CostExpr) {
    let b = pop_val(vals);
    let one = CostExpr::constant(1);
    let step_w = b.work_ub.add(&one);
    let step_d = b.depth_ub.add(&one);
    vals.push(DerivedCost {
        work_lb: one.clone(),
        work_ub: trip.mul(&step_w).add(&one),
        depth_ub: trip.mul(&step_d).add(&one),
        alloc_bytes_ub: trip.mul(&b.alloc_bytes_ub),
        stack_bytes_ub: b.stack_bytes_ub.saturating_add(16),
        fused: b.fused,
        is_lazy_stream: false,
        materialized: b.materialized,
        stream_size: None,
    });
}

pub(super) fn collect_block_items(
    ast: &AstArena,
    stmts: &[StmtId],
    tail: Option<ExprId>,
) -> (Vec<(Option<SymId>, ExprId)>, u64) {
    let mut items: Vec<(Option<SymId>, ExprId)> = Vec::new();
    let mut bind_slots = 0u64;
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Bind { targets, value, .. }) => {
                bind_slots = bind_slots.saturating_add(8 * (targets.len().max(1) as u64));
                let sym = match targets.as_slice() {
                    [BindTarget::Name(s)] => Some(*s),
                    _ => None,
                };
                items.push((sym, *value));
            }
            Some(
                Stmt::Initial { value, .. }
                | Stmt::While(value)
                | Stmt::Until(value)
                | Stmt::Expr(value)
                | Stmt::Push { value, .. }
                | Stmt::Emit { value, .. }
                | Stmt::IndexedDef { value, .. },
            ) => items.push((None, *value)),
            Some(Stmt::Return(vs)) => {
                for &v in vs {
                    items.push((None, v));
                }
            }
            Some(Stmt::Decl(did)) => {
                let mut cur = *did;
                while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
                    cur = *decl;
                }
                if let Some(Decl::Expr(e) | Decl::Bind { value: e, .. }) = ast.decl(cur) {
                    items.push((None, *e));
                }
            }
            Some(Stmt::Break | Stmt::Error) | None => {}
        }
    }
    if let Some(t) = tail {
        items.push((None, t));
    }
    (items, bind_slots)
}

pub(super) fn push_seq(es: &[ExprId], alloc_array: bool, stack: &mut Vec<Frame>) {
    stack.push(Frame::FinishSeq {
        count: es.len(),
        alloc_array,
        elem_count: es.len() as u64,
    });
    for &e in es.iter().rev() {
        stack.push(Frame::Eval(e));
    }
}

pub(super) fn expand_block(
    ast: &AstArena,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    stack: &mut Vec<Frame>,
    saved_aliases: usize,
    saved_mat: usize,
) {
    let (items, bind_slots) = collect_block_items(ast, stmts, tail);
    stack.push(Frame::FinishBlock {
        count: items.len(),
        bind_slots,
        saved_aliases,
        saved_mat,
    });
    for (sym, eid) in items.into_iter().rev() {
        if let Some(s) = sym {
            stack.push(Frame::RecordBind {
                sym: s,
                val_expr: eid,
            });
        }
        stack.push(Frame::Eval(eid));
    }
}

pub(super) fn record_bind_step(ws: &mut WalkState<'_>, sym: SymId, val_expr: ExprId) {
    let sz = size_expr_of(ws.ast, ws.interner, val_expr, ws.scope);
    if !sz.is_unbounded()
        || ws.scope.param_idx.contains_key(&sym)
        || ws.scope.local_aliases.contains_key(&sym)
    {
        let prev = ws.scope.local_aliases.insert(sym, sz);
        ws.alias_undo.push((sym, prev));
    }
    if let Some(top) = ws.vals.last()
        && top.materialized
    {
        let prev = ws.mat_locals.insert(sym, true);
        ws.mat_undo.push((sym, prev));
    }
}

pub(super) fn step_compound_finish(ws: &mut WalkState<'_>, frame: Frame) {
    match frame {
        Frame::FinishBlock {
            count,
            bind_slots,
            saved_aliases,
            saved_mat,
        } => finish_block(
            &mut ws.vals,
            count,
            bind_slots,
            ws.scope,
            &mut ws.alias_undo,
            saved_aliases,
            &mut ws.mat_locals,
            &mut ws.mat_undo,
            saved_mat,
        ),
        Frame::FinishFor {
            gen_count,
            has_guard,
            trip,
            exact_const_trip,
        } => finish_for(&mut ws.vals, gen_count, has_guard, trip, exact_const_trip),
        Frame::FinishCall { call_eid } => finish_call(ws, call_eid),
        Frame::FinishInfix { call_eid, lhs, rhs } => finish_infix(ws, call_eid, lhs, rhs),
        Frame::FinishFieldCall { call_eid, receiver } => finish_field_call(ws, call_eid, receiver),
        Frame::FinishMethod {
            call_eid,
            recv_size,
            recv_mat_local,
            arg_count,
            dispatch,
        } => finish_method(ws, call_eid, recv_size, recv_mat_local, arg_count, dispatch),
        Frame::ShadowLambdaParams { params } => {
            for p in params {
                let prev = ws.scope.local_aliases.insert(p, CostExpr::Unbounded);
                ws.alias_undo.push((p, prev));
            }
        }
        Frame::RestoreAliases { saved_aliases } => {
            restore_aliases_to(ws.scope, &mut ws.alias_undo, saved_aliases);
        }
        _ => {}
    }
}
