//! Strictly iterative `O(V_ast)` bottom-up cost, critical-path depth, heap
//! allocation, stack frame, and pipeline fusion derivation (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, DisplayExpr, Expr, ExprId, StringPart};

use super::annot::SizeScope;
use super::derive_call::{MethodDispatch, expand_method, has_user_method_candidate};
use super::derive_finish::{
    combine_binop, expand_block, finish_arms, finish_loop, finish_seq, pop_val, push_seq,
    record_bind_step, step_compound_finish,
};
use super::derive_loop::derive_loop_trip_count;
use super::derive_rec::lift_self_recursion;
use super::derive_size::{DerivedCost, exact_const_iter_len, size_expr_of};
use super::expr::CostExpr;

/// Read-only summary of an already-derived callee function for call-site substitution.
#[derive(Clone, Debug)]
pub(super) struct CalleeSummary {
    pub(super) param_names: Vec<SymId>,
    pub(super) work_lb: CostExpr,
    pub(super) work_ub: CostExpr,
    pub(super) depth_ub: CostExpr,
    pub(super) alloc_bytes_ub: CostExpr,
    pub(super) stack_bytes_ub: u64,
    pub(super) fused: bool,
}

pub(super) enum Frame {
    Eval(ExprId),
    FinishUnary,
    FinishBin(BinOp),
    FinishIf {
        has_else: bool,
    },
    FinishArms {
        arm_count: usize,
        guard_count: usize,
    },
    FinishSeq {
        count: usize,
        alloc_array: bool,
        elem_count: u64,
    },
    FinishBlock {
        count: usize,
        bind_slots: u64,
        saved_aliases: usize,
        saved_mat: usize,
    },
    FinishFor {
        gen_count: usize,
        has_guard: bool,
        trip: CostExpr,
        exact_const_trip: Option<u64>,
    },
    FinishLoop {
        trip: CostExpr,
    },
    FinishCall {
        call_eid: ExprId,
    },
    FinishInfix {
        call_eid: ExprId,
        lhs: ExprId,
        rhs: ExprId,
    },
    FinishFieldCall {
        call_eid: ExprId,
        receiver: ExprId,
    },
    FinishMethod {
        call_eid: ExprId,
        recv_size: CostExpr,
        recv_mat_local: bool,
        arg_count: usize,
        dispatch: MethodDispatch,
    },
    ShadowLambdaParams {
        params: Vec<SymId>,
    },
    RestoreAliases {
        saved_aliases: usize,
    },
    RecordBind {
        sym: SymId,
        val_expr: ExprId,
    },
}

pub(super) struct WalkState<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) self_def: Option<DefId>,
    pub(super) callees: &'a FastHashMap<DefId, CalleeSummary>,
    pub(super) scope: &'a mut SizeScope,
    pub(super) stack: Vec<Frame>,
    pub(super) vals: Vec<DerivedCost>,
    pub(super) alias_undo: Vec<(SymId, Option<CostExpr>)>,
    pub(super) mat_locals: FastHashMap<SymId, bool>,
    pub(super) mat_undo: Vec<(SymId, Option<bool>)>,
}

/// Strictly iterative bottom-up cost derivation for one function body (`O(V_ast)`).
#[expect(
    clippy::too_many_arguments,
    reason = "explicit immutable analysis inputs with zero global state"
)]
pub(super) fn derive_fn_cost(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    self_def: Option<DefId>,
    in_mutual_scc: bool,
    body: ExprId,
    scope: &mut SizeScope,
    callees: &FastHashMap<DefId, CalleeSummary>,
) -> DerivedCost {
    if in_mutual_scc {
        return DerivedCost::unbounded();
    }
    let mut ws = WalkState {
        ast,
        interner,
        resolved,
        self_def,
        callees,
        scope,
        stack: vec![Frame::Eval(body)],
        vals: Vec::new(),
        alias_undo: Vec::new(),
        mat_locals: FastHashMap::default(),
        mat_undo: Vec::new(),
    };
    while let Some(frame) = ws.stack.pop() {
        step_frame(&mut ws, frame);
    }
    let step = ws.vals.pop().unwrap_or_else(DerivedCost::unit);
    match self_def {
        Some(sd) => lift_self_recursion(ast, interner, body, sd, resolved, ws.scope, step),
        None => step,
    }
}

fn step_frame(ws: &mut WalkState<'_>, frame: Frame) {
    match frame {
        Frame::Eval(eid) => expand_expr(ws, eid),
        Frame::FinishUnary => {
            let c = pop_val(&mut ws.vals);
            ws.vals.push(c.seq(&DerivedCost::unit()));
        }
        Frame::FinishBin(op) => {
            let r = pop_val(&mut ws.vals);
            let l = pop_val(&mut ws.vals);
            ws.vals.push(combine_binop(op, l, r));
        }
        Frame::FinishIf { has_else } => {
            let e = if has_else {
                pop_val(&mut ws.vals)
            } else {
                DerivedCost::zero_cost()
            };
            let t = pop_val(&mut ws.vals);
            let c = pop_val(&mut ws.vals);
            ws.vals
                .push(c.seq(&t.branch_join(&e)).seq(&DerivedCost::unit()));
        }
        Frame::FinishArms {
            arm_count,
            guard_count,
        } => finish_arms(&mut ws.vals, arm_count, guard_count),
        Frame::FinishSeq {
            count,
            alloc_array,
            elem_count,
        } => finish_seq(&mut ws.vals, count, alloc_array, elem_count),
        Frame::FinishLoop { trip } => finish_loop(&mut ws.vals, trip),
        Frame::RecordBind { sym, val_expr } => record_bind_step(ws, sym, val_expr),
        other => step_compound_finish(ws, other),
    }
}

fn expand_expr(ws: &mut WalkState<'_>, eid: ExprId) {
    let Some(expr) = ws.ast.expr(eid) else {
        ws.vals.push(DerivedCost::unit());
        return;
    };
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Float(_)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::Name(_)
        | Expr::This
        | Expr::Atom(_)
        | Expr::OpFunc(_)
        | Expr::Lambda { .. }
        | Expr::Error => ws.vals.push(DerivedCost::unit()),
        Expr::ReadFacet { receiver, facet } => {
            if matches!(
                ws.interner.resolve(*facet),
                Some("cost" | "depth" | "costWithMultipliers" | "depthWithMultipliers")
            ) {
                ws.vals.push(DerivedCost::unit());
            } else {
                ws.stack.push(Frame::FinishUnary);
                ws.stack.push(Frame::Eval(*receiver));
            }
        }
        Expr::WithFacet { base, .. } => ws.stack.push(Frame::Eval(*base)),
        Expr::Unary { operand, .. } | Expr::Is { expr: operand, .. } => {
            ws.stack.push(Frame::FinishUnary);
            ws.stack.push(Frame::Eval(*operand));
        }
        Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => {
            expand_field_expr(ws, eid, *receiver);
        }
        Expr::Binary { op, lhs, rhs } => {
            ws.stack.push(Frame::FinishBin(*op));
            ws.stack.push(Frame::Eval(*rhs));
            ws.stack.push(Frame::Eval(*lhs));
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            ws.stack.push(Frame::FinishInfix {
                call_eid: eid,
                lhs: *lhs,
                rhs: *rhs,
            });
            ws.stack.push(Frame::Eval(*rhs));
            ws.stack.push(Frame::Eval(*lhs));
        }
        Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            ws.stack.push(Frame::FinishBin(BinOp::Add));
            ws.stack.push(Frame::Eval(*rhs));
            ws.stack.push(Frame::Eval(*lhs));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                ws.stack.push(Frame::FinishBin(BinOp::Add));
                ws.stack.push(Frame::Eval(*e));
                ws.stack.push(Frame::Eval(*start));
            } else {
                ws.stack.push(Frame::FinishUnary);
                ws.stack.push(Frame::Eval(*start));
            }
        }
        other => expand_compound(ws, eid, other),
    }
}

fn expand_field_expr(ws: &mut WalkState<'_>, eid: ExprId, receiver: ExprId) {
    let is_uq = matches!(
        ws.resolved.expr_resolution(receiver),
        Some(zed_resolve::Resolution::UnitQual(_))
    );
    let frame = if !is_uq && has_user_method_candidate(ws, eid) {
        Frame::FinishFieldCall {
            call_eid: eid,
            receiver,
        }
    } else {
        Frame::FinishUnary
    };
    ws.stack.push(frame);
    ws.stack.push(Frame::Eval(receiver));
}

fn expand_compound(ws: &mut WalkState<'_>, eid: ExprId, expr: &Expr) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            ws.stack.push(Frame::FinishIf {
                has_else: else_branch.is_some(),
            });
            if let Some(e) = else_branch {
                ws.stack.push(Frame::Eval(*e));
            }
            ws.stack.push(Frame::Eval(*then_branch));
            ws.stack.push(Frame::Eval(*cond));
        }
        Expr::Match { scrutinee, arms } => {
            let guards: Vec<ExprId> = arms.iter().filter_map(|a| a.guard).collect();
            ws.stack.push(Frame::FinishArms {
                arm_count: arms.len(),
                guard_count: guards.len(),
            });
            for a in arms.iter().rev() {
                ws.stack.push(Frame::Eval(a.body));
            }
            for &g in guards.iter().rev() {
                ws.stack.push(Frame::Eval(g));
            }
            ws.stack.push(Frame::Eval(*scrutinee));
        }
        Expr::Else { expr: base, arms } => {
            ws.stack.push(Frame::FinishArms {
                arm_count: arms.len(),
                guard_count: 0,
            });
            for a in arms.iter().rev() {
                ws.stack.push(Frame::Eval(a.body));
            }
            ws.stack.push(Frame::Eval(*base));
        }
        Expr::Tuple(xs) => push_seq(xs, false, &mut ws.stack),
        Expr::Array(xs) => push_seq(xs, true, &mut ws.stack),
        Expr::Record(fs) => {
            let es: Vec<ExprId> = fs.iter().filter_map(|f| f.value).collect();
            push_seq(&es, false, &mut ws.stack);
        }
        other => expand_collections_and_calls(ws, eid, other),
    }
}

fn expand_collections_and_calls(ws: &mut WalkState<'_>, eid: ExprId, expr: &Expr) {
    match expr {
        Expr::Display(d) => match d {
            DisplayExpr::Empty => ws.vals.push(DerivedCost::unit()),
            DisplayExpr::Set(xs) => push_seq(xs, true, &mut ws.stack),
            DisplayExpr::Map(ps) | DisplayExpr::BiMap(ps) => {
                let mut es = Vec::with_capacity(ps.len() * 2);
                for &(k, v) in ps {
                    es.push(k);
                    es.push(v);
                }
                push_seq(&es, true, &mut ws.stack);
            }
        },
        Expr::StringInterp { parts, .. } => {
            let holes: Vec<ExprId> = parts
                .iter()
                .filter_map(|p| match p {
                    StringPart::Hole(h) => Some(*h),
                    StringPart::Literal(_) => None,
                })
                .collect();
            push_seq(&holes, true, &mut ws.stack);
        }
        Expr::With { base, updates } => {
            let mut es = Vec::with_capacity(updates.len() + 1);
            es.push(*base);
            for u in updates {
                es.push(u.value);
            }
            push_seq(&es, false, &mut ws.stack);
        }
        Expr::Block { stmts, tail } => {
            expand_block(
                ws.ast,
                stmts,
                *tail,
                &mut ws.stack,
                ws.alias_undo.len(),
                ws.mat_undo.len(),
            );
        }
        other => expand_loops_and_calls(ws, eid, other),
    }
}

fn expand_loops_and_calls(ws: &mut WalkState<'_>, eid: ExprId, expr: &Expr) {
    match expr {
        Expr::For { gens, guard, body } => {
            let mut trip = CostExpr::constant(1);
            let mut exact: Option<u64> = guard.is_none().then_some(1);
            for g in gens {
                trip = trip.mul(&size_expr_of(ws.ast, ws.interner, g.iter, ws.scope));
                exact = exact.and_then(|acc| {
                    exact_const_iter_len(ws.ast, ws.interner, g.iter)
                        .and_then(|len| acc.checked_mul(len))
                });
            }
            ws.stack.push(Frame::FinishFor {
                gen_count: gens.len(),
                has_guard: guard.is_some(),
                trip,
                exact_const_trip: exact,
            });
            ws.stack.push(Frame::Eval(*body));
            if let Some(g) = guard {
                ws.stack.push(Frame::Eval(*g));
            }
            for g in gens.iter().rev() {
                ws.stack.push(Frame::Eval(g.iter));
            }
        }
        Expr::Loop { body, .. } => {
            let trip = derive_loop_trip_count(ws.ast, ws.interner, *body, ws.scope);
            ws.stack.push(Frame::FinishLoop { trip });
            ws.stack.push(Frame::Eval(*body));
        }
        Expr::Call { callee, args } => {
            ws.stack.push(Frame::FinishCall { call_eid: eid });
            for a in args.iter().rev() {
                if let Some(ae) = a.value {
                    ws.stack.push(Frame::Eval(ae));
                }
            }
            ws.stack.push(Frame::Eval(*callee));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            expand_method(ws, eid, *receiver, *method, args);
        }
        Expr::Annotated { expr, .. }
        | Expr::WithFacet { base: expr, .. }
        | Expr::Without { base: expr, .. } => ws.stack.push(Frame::Eval(*expr)),
        Expr::ParBool { operands, .. } => push_seq(operands, false, &mut ws.stack),
        Expr::Remap(_) => ws.vals.push(DerivedCost::unbounded()),
        _ => ws.vals.push(DerivedCost::unit()),
    }
}
