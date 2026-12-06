//! Strictly iterative worklist reducer enforcing static `storageOnly`, CDNA3 `fnuz`
//! non-aliasing, typed local/return checks, and `#stochastic(seed:)` guards.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId, Param, TypeId as AstTyId, UnaryOp};

use crate::inexact::DeadBranchOracle;
use crate::infer_step::PunSite;

use super::QuantCheckReport;
use super::ast_call::{
    QArgEval, QuantWalkCtx, check_q_binary, check_q_call, check_q_infix, check_q_method,
    quant_spec_of,
};
use super::ast_walk_sched::sched_q_expr;
use super::fixed_check::check_fixed_overflow;
use super::fixed_lower::lower_fixed_body_dag;
use super::guard::{QuantArithOp, check_quant_assign_or_call_compat, check_quant_scalar_op};
use super::parse_ty::{QuantCarrierType, parse_ast_quant_or_fixed_type};

pub(super) enum QStep {
    Eval(ExprId),
    EvalPun {
        sym: Option<SymId>,
        site: PunSite,
    },
    PushNone,
    Discard,
    FinishDiscard(usize),
    BindLocal {
        sym: SymId,
        decl_ty: Option<AstTyId>,
        value_eid: ExprId,
        span: Span,
    },
    BindIter(Vec<SymId>),
    ShadowNames(Vec<SymId>),
    ExitScope(usize),
    EnterLambda(Vec<Param>),
    FinishLambda(usize),
    FinishReturn(usize, Span),
    FinishUnary(ExprId, UnaryOp),
    FinishBinary(ExprId, BinOp),
    FinishIndex,
    FinishArray(usize),
    FinishWith(usize),
    FinishCall {
        eid: ExprId,
        callee: ExprId,
        labels: Vec<Option<SymId>>,
    },
    FinishMethod {
        eid: ExprId,
        method: SymId,
        labels: Vec<Option<SymId>>,
    },
    FinishInfix(ExprId, SymId),
    FinishJoin(usize),
}

pub(super) struct QWalkState {
    pub(super) env: FastHashMap<SymId, QuantCarrierType>,
    pub(super) undo: Vec<(SymId, Option<QuantCarrierType>)>,
    pub(super) ret_stack: Vec<Option<QuantCarrierType>>,
    pub(super) stack: Vec<QStep>,
    pub(super) vals: Vec<Option<QuantCarrierType>>,
}

pub(super) fn check_quant_expr_tree<D: DeadBranchOracle>(
    ctx: &QuantWalkCtx<'_>,
    dead: &D,
    init_env: &FastHashMap<SymId, QuantCarrierType>,
    ret_carrier: Option<QuantCarrierType>,
    root: ExprId,
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    let mut st = QWalkState {
        env: init_env.clone(),
        undo: Vec::new(),
        ret_stack: vec![ret_carrier],
        stack: vec![QStep::Eval(root)],
        vals: Vec::new(),
    };
    while let Some(step) = st.stack.pop() {
        run_q_step(ctx, dead, &mut st, step, report);
    }
    st.vals.pop().flatten()
}

fn run_q_step<D: DeadBranchOracle>(
    ctx: &QuantWalkCtx<'_>,
    dead: &D,
    st: &mut QWalkState,
    step: QStep,
    report: &mut QuantCheckReport,
) {
    match step {
        QStep::Eval(eid) => sched_q_expr(ctx, dead, st, eid),
        QStep::EvalPun { sym, site } => eval_q_pun(ctx, st, sym, site),
        QStep::PushNone => st.vals.push(None),
        QStep::Discard => {
            let _ = st.vals.pop();
        }
        QStep::FinishDiscard(n) => {
            let start = st.vals.len().saturating_sub(n);
            st.vals.truncate(start);
            st.vals.push(None);
        }
        QStep::BindLocal {
            sym,
            decl_ty,
            value_eid,
            span,
        } => finish_q_bind(ctx, dead, st, sym, decl_ty, value_eid, span, report),
        QStep::BindIter(syms) => finish_q_bind_iter(st, syms),
        QStep::ShadowNames(syms) => {
            let _ = st.vals.pop();
            for sym in syms {
                let prev = st.env.remove(&sym);
                st.undo.push((sym, prev));
            }
        }
        QStep::ExitScope(mark) => restore_scope(&mut st.env, &mut st.undo, mark),
        QStep::EnterLambda(params) => enter_q_lambda(ctx, st, &params, report),
        QStep::FinishLambda(mark) => {
            restore_scope(&mut st.env, &mut st.undo, mark);
            let _ = st.ret_stack.pop();
            let _ = st.vals.pop();
            st.vals.push(None);
        }
        other => run_q_expr_finish(ctx, st, other, report),
    }
}

fn run_q_expr_finish(
    ctx: &QuantWalkCtx<'_>,
    st: &mut QWalkState,
    step: QStep,
    report: &mut QuantCheckReport,
) {
    match step {
        QStep::FinishReturn(n, span) => finish_q_return(st, n, span, report),
        QStep::FinishUnary(eid, op) => finish_q_unary(ctx, eid, op, &mut st.vals, report),
        QStep::FinishBinary(eid, op) => {
            let rhs = st.vals.pop().flatten();
            let lhs = st.vals.pop().flatten();
            let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            st.vals.push(check_q_binary(op, lhs, rhs, span, report));
        }
        QStep::FinishIndex => {
            let _idx = st.vals.pop();
            let recv = st.vals.pop().flatten();
            st.vals
                .push(quant_spec_of(recv).map(QuantCarrierType::Quant));
        }
        QStep::FinishArray(n) => {
            let start = st.vals.len().saturating_sub(n);
            let parts: Vec<Option<QuantCarrierType>> = st.vals.drain(start..).collect();
            let elem = parts
                .into_iter()
                .flatten()
                .find_map(|c| quant_spec_of(Some(c)))
                .map(QuantCarrierType::QuantTensor);
            st.vals.push(elem);
        }
        QStep::FinishWith(n) => {
            let start = st.vals.len().saturating_sub(n);
            st.vals.truncate(start);
        }
        QStep::FinishCall {
            eid,
            callee,
            labels,
        } => finish_q_call(ctx, st, eid, callee, &labels, report),
        QStep::FinishMethod {
            eid,
            method,
            labels,
        } => finish_q_method(ctx, st, eid, method, &labels, report),
        QStep::FinishInfix(eid, op) => {
            let rhs = st.vals.pop().flatten();
            let lhs = st.vals.pop().flatten();
            let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            st.vals
                .push(check_q_infix(ctx, eid, op, lhs, rhs, span, report));
        }
        QStep::FinishJoin(n) => {
            let start = st.vals.len().saturating_sub(n);
            let parts: Vec<Option<QuantCarrierType>> = st.vals.drain(start..).collect();
            st.vals.push(parts.into_iter().flatten().next());
        }
        _ => {}
    }
}

fn eval_q_pun(ctx: &QuantWalkCtx<'_>, st: &mut QWalkState, sym: Option<SymId>, site: PunSite) {
    if let Some(s) = sym
        && let Some(&ct) = st.env.get(&s)
    {
        st.vals.push(Some(ct));
        return;
    }
    let def_id = ctx.typed.selected_pun_entry(site).flatten().or_else(|| {
        let res = match site {
            PunSite::CallArg(eid, idx) => ctx.resolved.call_arg_pun_resolution(eid, idx as usize),
            PunSite::RecordField(eid, idx) => {
                ctx.resolved.record_field_pun_resolution(eid, idx as usize)
            }
        };
        match res {
            Some(zed_resolve::Resolution::Single(did)) => Some(*did),
            _ => None,
        }
    });
    let ct = def_id.and_then(|did| ctx.global_by_def.get(&did).copied());
    st.vals.push(ct);
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks both Quant format compat and Fixed static overflow on typed local bindings"
)]
fn finish_q_bind<D: DeadBranchOracle>(
    ctx: &QuantWalkCtx<'_>,
    dead: &D,
    st: &mut QWalkState,
    sym: SymId,
    decl_ty: Option<AstTyId>,
    value_eid: ExprId,
    span: Span,
    report: &mut QuantCheckReport,
) {
    let val_ct = st.vals.pop().flatten();
    let decl_ct = decl_ty.and_then(|tid| {
        match parse_ast_quant_or_fixed_type(
            ctx.ast,
            tid,
            ctx.interner,
            &report.fixed_aliases,
            &report.quant_aliases,
        ) {
            Ok(v) => v,
            Err(doc) => {
                report.diagnostics.push(*doc);
                None
            }
        }
    });
    if let (Some(exp), Some(act)) = (quant_spec_of(decl_ct), quant_spec_of(val_ct)) {
        report.checked_quant_sites += 1;
        if let Err(doc) = check_quant_assign_or_call_compat(act, exp, span) {
            report.diagnostics.push(*doc);
        }
    }
    if let Some(QuantCarrierType::Fixed(target)) = decl_ct {
        report.checked_fixed_sites += 1;
        if let Some(nodes) = lower_fixed_body_dag(
            ctx.ast,
            ctx.typed,
            ctx.interner,
            dead,
            ctx.fn_params,
            ctx.fn_param_tys,
            ctx.this_fixed(),
            &st.env,
            value_eid,
        ) && let Err(doc) = check_fixed_overflow(&nodes, target, span)
        {
            report.diagnostics.push(*doc);
        }
    }
    let bound = decl_ct.or(val_ct);
    let prev = match bound {
        Some(ct) => st.env.insert(sym, ct),
        None => st.env.remove(&sym),
    };
    st.undo.push((sym, prev));
}

fn finish_q_bind_iter(st: &mut QWalkState, syms: Vec<SymId>) {
    let iter_ct = st.vals.pop().flatten();
    let elem_ct = quant_spec_of(iter_ct).map(QuantCarrierType::Quant);
    for sym in syms {
        let prev = match elem_ct {
            Some(ct) => st.env.insert(sym, ct),
            None => st.env.remove(&sym),
        };
        st.undo.push((sym, prev));
    }
}

fn enter_q_lambda(
    ctx: &QuantWalkCtx<'_>,
    st: &mut QWalkState,
    params: &[Param],
    report: &mut QuantCheckReport,
) {
    st.ret_stack.push(None);
    for p in params {
        let ct = p.ty.and_then(|tid| {
            match parse_ast_quant_or_fixed_type(
                ctx.ast,
                tid,
                ctx.interner,
                &report.fixed_aliases,
                &report.quant_aliases,
            ) {
                Ok(v) => v,
                Err(doc) => {
                    report.diagnostics.push(*doc);
                    None
                }
            }
        });
        let prev = match ct {
            Some(c) => st.env.insert(p.name, c),
            None => st.env.remove(&p.name),
        };
        st.undo.push((p.name, prev));
    }
}

fn finish_q_return(st: &mut QWalkState, n: usize, span: Span, report: &mut QuantCheckReport) {
    let start = st.vals.len().saturating_sub(n);
    let ret_vals: Vec<Option<QuantCarrierType>> = st.vals.drain(start..).collect();
    let expected = st.ret_stack.last().copied().flatten();
    if let Some(exp) = quant_spec_of(expected) {
        for v in ret_vals {
            if let Some(act) = quant_spec_of(v) {
                report.checked_quant_sites += 1;
                if let Err(doc) = check_quant_assign_or_call_compat(act, exp, span) {
                    report.diagnostics.push(*doc);
                }
            }
        }
    }
}

fn finish_q_call(
    ctx: &QuantWalkCtx<'_>,
    st: &mut QWalkState,
    eid: ExprId,
    callee: ExprId,
    labels: &[Option<SymId>],
    report: &mut QuantCheckReport,
) {
    let start = st.vals.len().saturating_sub(labels.len());
    let evals: Vec<QArgEval> = labels
        .iter()
        .zip(st.vals.drain(start..))
        .map(|(&label, carrier)| QArgEval { label, carrier })
        .collect();
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    st.vals
        .push(check_q_call(ctx, eid, callee, &evals, span, report));
}

fn finish_q_method(
    ctx: &QuantWalkCtx<'_>,
    st: &mut QWalkState,
    eid: ExprId,
    method: SymId,
    labels: &[Option<SymId>],
    report: &mut QuantCheckReport,
) {
    let start = st.vals.len().saturating_sub(labels.len());
    let evals: Vec<QArgEval> = labels
        .iter()
        .zip(st.vals.drain(start..))
        .map(|(&label, carrier)| QArgEval { label, carrier })
        .collect();
    let recv = st.vals.pop().flatten();
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    st.vals
        .push(check_q_method(ctx, eid, method, recv, &evals, span, report));
}

fn restore_scope(
    env: &mut FastHashMap<SymId, QuantCarrierType>,
    undo: &mut Vec<(SymId, Option<QuantCarrierType>)>,
    mark: usize,
) {
    while undo.len() > mark {
        if let Some((sym, prev)) = undo.pop() {
            match prev {
                Some(ct) => {
                    env.insert(sym, ct);
                }
                None => {
                    env.remove(&sym);
                }
            }
        }
    }
}

fn finish_q_unary(
    ctx: &QuantWalkCtx<'_>,
    eid: ExprId,
    op: UnaryOp,
    vals: &mut Vec<Option<QuantCarrierType>>,
    report: &mut QuantCheckReport,
) {
    let v = vals.pop().flatten();
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    if op == UnaryOp::Neg
        && let Some(qs) = quant_spec_of(v)
    {
        report.checked_quant_sites += 1;
        if let Err(doc) = check_quant_scalar_op(QuantArithOp::Neg, qs, None, span) {
            report.diagnostics.push(*doc);
        }
    }
    vals.push(v);
}
