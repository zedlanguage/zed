//! Iterative declaration-body evaluator and worklist dispatcher for precision-contamination
//! flow analysis (`R6-01b/inexact-lat`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Annot, BinOp, ExprId, Param, TypeId as AstTypeId, UnaryOp};
use zed_types::TypeNode;

use crate::infer_step::PunSite;

use super::ast_parse::{
    ParsedPrecisionAnnot, ast_type_is_float, ast_type_is_quant, extract_type_precision,
    precision_from_annots, type_float_kind,
};
use super::diag::diag_precision_leak;
use super::eval_expr::eval_expr_step;
use super::eval_finish::{
    emit_invalid_bounds, enter_lambda, eval_pun_step, finish_annotated, finish_apply_local_annots,
    finish_bind_local, finish_bind_multi, finish_block, finish_call, finish_display_keys,
    finish_index, finish_join, finish_lambda, finish_method_call, finish_record_return,
    finish_with_facet, record_expr_val,
};
use super::flow::DeclItem;
use super::transfer::{TransferCtx, ValInfo, transfer_binary, transfer_infix_call, transfer_unary};
use super::{ApproxBounds, DeadBranchOracle, PrecisionLevel, PrecisionOriginKind, PrecisionTable};

#[derive(Clone, Copy)]
pub(super) struct ArgSpec {
    pub(super) label: Option<SymId>,
    pub(super) expr_id: Option<ExprId>,
}

pub(super) enum FlowStep {
    Eval(ExprId),
    EvalPun {
        sym: Option<SymId>,
        site: PunSite,
        span: Span,
    },
    PushExact,
    Discard,
    BindLocal {
        sym: SymId,
        ty_id: Option<AstTypeId>,
        def_id: Option<DefId>,
        span: Span,
    },
    ApplyLocalAnnots {
        span: Span,
        parsed: ParsedPrecisionAnnot,
    },
    BindMulti(Vec<SymId>),
    BindConst(SymId, ValInfo),
    RecordReturn(usize),
    FinishBlock(ExprId, usize),
    EnterLambda(Vec<Param>),
    FinishLambda {
        expr_id: ExprId,
        undo_mark: usize,
    },
    FinishUnary(ExprId, UnaryOp),
    FinishBinary {
        expr_id: ExprId,
        op: BinOp,
        lhs_id: ExprId,
        rhs_id: ExprId,
    },
    FinishShortCircuit(ExprId),
    FinishParBool(ExprId, usize),
    FinishPassThrough(ExprId),
    FinishCall {
        expr_id: ExprId,
        callee_id: ExprId,
        arg_specs: Vec<ArgSpec>,
    },
    FinishMethodCall {
        expr_id: ExprId,
        method: SymId,
        recv_id: ExprId,
        arg_specs: Vec<ArgSpec>,
    },
    FinishInfixCall {
        expr_id: ExprId,
        op: SymId,
        lhs_id: ExprId,
        rhs_id: ExprId,
    },
    FinishJoin(ExprId, usize),
    FinishWithFacet {
        expr_id: ExprId,
        facet: SymId,
        level: Option<PrecisionLevel>,
    },
    FinishAnnotated {
        expr_id: ExprId,
        level: Option<PrecisionLevel>,
    },
    FinishIndex(ExprId),
    FinishDisplayKeys {
        expr_id: ExprId,
        count: usize,
        is_map: bool,
    },
    FinishIs(ExprId),
}

pub(super) struct EvalState {
    pub(super) locals: FastHashMap<SymId, ValInfo>,
    pub(super) undo: Vec<(SymId, Option<ValInfo>)>,
    pub(super) this_val: Option<ValInfo>,
    pub(super) return_stack: Vec<Option<ValInfo>>,
    pub(super) stack: Vec<FlowStep>,
    pub(super) vals: Vec<ValInfo>,
}

const EXACT_VAL: ValInfo = ValInfo::exact(false);

pub(super) fn pop_val(vals: &mut Vec<ValInfo>) -> ValInfo {
    match vals.pop() {
        Some(v) => v,
        None => EXACT_VAL,
    }
}

/// Evaluates one declaration body iteratively, updating `table` and returning
/// `true` iff `def_precision`, `propagates_param`, or `returns_float` changed.
pub(super) fn eval_decl_body<D: DeadBranchOracle>(
    ctx: &TransferCtx<'_>,
    dead: &D,
    item: &DeclItem<'_>,
    table: &mut PrecisionTable,
    approx_updates: &mut u8,
    widen_approx: bool,
) -> bool {
    let mut st = EvalState {
        locals: FastHashMap::default(),
        undo: Vec::new(),
        this_val: None,
        return_stack: vec![None],
        stack: vec![FlowStep::Eval(item.body)],
        vals: Vec::new(),
    };
    seed_params_into_locals(ctx, item, table, &mut st);
    while let Some(step) = st.stack.pop() {
        run_flow_step(ctx, dead, table, &mut st, step);
    }
    let tail_val = pop_val(&mut st.vals);
    let mut res = match st.return_stack.pop().flatten() {
        Some(ret_v) => tail_val.join_with(&ret_v, table),
        None => tail_val,
    };
    apply_decl_annots_and_ret_facets(ctx, item, table, &mut res);
    commit_decl_result(item, table, res, approx_updates, widen_approx)
}

fn commit_decl_result(
    item: &DeclItem<'_>,
    table: &mut PrecisionTable,
    res: ValInfo,
    approx_updates: &mut u8,
    widen_approx: bool,
) -> bool {
    let prev = table.def_precision.get(item.def_id).cloned();
    let mut new_level = match &prev {
        Some(p) => p.join(&res.level),
        None => res.level.clone(),
    };
    if widen_approx
        && matches!(new_level, PrecisionLevel::Approx(_))
        && prev.as_ref() != Some(&new_level)
    {
        *approx_updates = approx_updates.saturating_add(1);
        if *approx_updates > 2 {
            new_level = PrecisionLevel::Approx(ApproxBounds::unbounded());
        }
    }
    let mut changed = prev.as_ref() != Some(&new_level);
    table.def_precision.insert(item.def_id, new_level.clone());
    if item.is_fn
        && let Some(sum) = table.def_summaries.get_mut(item.def_id)
    {
        let slot_count = sum.propagates_param.len();
        for (i, flag) in sum.propagates_param.iter_mut().enumerate().take(slot_count) {
            if (res.param_mask & (1u64 << i.min(63))) != 0 && !*flag {
                *flag = true;
                changed = true;
            }
        }
        if res.is_float && !sum.returns_float {
            sum.returns_float = true;
            changed = true;
        }
        sum.return_level = new_level;
        sum.return_origin = res.origin.or(sum.return_origin);
    }
    changed
}

fn apply_decl_annots_and_ret_facets(
    ctx: &TransferCtx<'_>,
    item: &DeclItem<'_>,
    table: &mut PrecisionTable,
    res: &mut ValInfo,
) {
    if !item.annots.is_empty() {
        let annot_refs: Vec<Annot> = item.annots.iter().map(|a| (*a).clone()).collect();
        let parsed = precision_from_annots(ctx.ast, ctx.interner, &annot_refs);
        emit_invalid_bounds(ctx, table, &parsed.invalid_bounds);
        if let Some(lvl) = parsed.level {
            let orig = table.origins.push_site(
                PrecisionOriginKind::ApproxAnnot,
                item.span,
                lvl.clone(),
                item.name,
                res.origin,
            );
            res.level = res.level.join(&lvl);
            res.origin = Some(orig);
        }
    }
    let Some(tid) = item.ret_ty else {
        return;
    };
    let parsed = extract_type_precision(ctx.ast, tid, ctx.interner);
    emit_invalid_bounds(ctx, table, &parsed.invalid_bounds);
    if ctx.emit_diags
        && let Some(req) = &parsed.upper_bound
        && !res.level.satisfies(req)
    {
        let doc = diag_precision_leak(
            item.span,
            &format!("return value of `{}`", item.name),
            &res.level,
            req,
            &table.origins,
            res.origin,
        );
        table.error_count += 1;
        table.diagnostics.push(doc);
    }
    if parsed.seed_level.is_inexact() && !res.level.is_inexact() {
        let orig = table.origins.push_site(
            PrecisionOriginKind::ParamAnnotation,
            item.span,
            parsed.seed_level.clone(),
            item.name,
            res.origin,
        );
        res.level = res.level.join(&parsed.seed_level);
        res.origin = Some(orig);
    }
    if ast_type_is_float(ctx.ast, tid, ctx.interner) {
        res.is_float = true;
    }
}

fn seed_params_into_locals(
    ctx: &TransferCtx<'_>,
    item: &DeclItem<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
) {
    let param_tys = ctx
        .typed
        .def_type(item.def_id)
        .and_then(|tid| match ctx.typed.arena.get(tid) {
            Some(TypeNode::Fn { params, .. }) => Some(params.as_ref()),
            _ => None,
        })
        .unwrap_or(&[]);
    let slot_offset = usize::from(item.receiver_sym.is_some());
    if let Some(recv_sym) = item.receiver_sym {
        let is_q = ctx.quant_aliases.contains(&recv_sym);
        let is_f = matches!(
            ctx.interner.resolve(recv_sym),
            Some("f64" | "f32" | "f16" | "bf16")
        ) || param_tys
            .first()
            .and_then(|t| type_float_kind(ctx.typed, *t))
            .is_some();
        let (level, origin) = if is_q {
            let orig = table.origins.push_site(
                PrecisionOriginKind::QuantizedOp,
                item.span,
                PrecisionLevel::Quantized,
                "this",
                None,
            );
            (PrecisionLevel::Quantized, Some(orig))
        } else {
            (PrecisionLevel::Exact, None)
        };
        st.this_val = Some(ValInfo {
            level,
            origin,
            rounded_from_inexact: false,
            is_float: is_f,
            param_mask: 1u64,
        });
    }
    for (i, p) in item.params.iter().enumerate() {
        let slot = i + slot_offset;
        let val = build_param_val(ctx, table, p, param_tys.get(slot).copied(), Some(slot));
        st.locals.insert(p.name, val);
    }
}

pub(super) fn build_param_val(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    p: &Param,
    typed_ty: Option<zed_types::TypeId>,
    slot: Option<usize>,
) -> ValInfo {
    let is_quant =
        p.ty.is_some_and(|tid| ast_type_is_quant(ctx.ast, tid, ctx.interner, ctx.quant_aliases));
    let is_float =
        p.ty.is_some_and(|tid| ast_type_is_float(ctx.ast, tid, ctx.interner))
            || typed_ty
                .and_then(|t| type_float_kind(ctx.typed, t))
                .is_some();
    let parsed =
        p.ty.map(|tid| extract_type_precision(ctx.ast, tid, ctx.interner))
            .unwrap_or_default();
    emit_invalid_bounds(ctx, table, &parsed.invalid_bounds);
    let pname = ctx.interner.resolve(p.name).unwrap_or("param");
    let (level, origin) = if is_quant {
        let orig = table.origins.push_site(
            PrecisionOriginKind::QuantizedOp,
            p.span,
            PrecisionLevel::Quantized,
            pname,
            None,
        );
        (PrecisionLevel::Quantized, Some(orig))
    } else if parsed.seed_level.is_inexact() {
        let orig = table.origins.push_site(
            PrecisionOriginKind::ParamAnnotation,
            p.span,
            parsed.seed_level.clone(),
            pname,
            None,
        );
        (parsed.seed_level, Some(orig))
    } else {
        (PrecisionLevel::Exact, None)
    };
    ValInfo {
        level,
        origin,
        rounded_from_inexact: false,
        is_float,
        param_mask: slot.map_or(0, |s| 1u64 << s.min(63)),
    }
}

fn run_flow_step<D: DeadBranchOracle>(
    ctx: &TransferCtx<'_>,
    dead: &D,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    step: FlowStep,
) {
    match step {
        FlowStep::Eval(eid) => eval_expr_step(ctx, dead, table, st, eid),
        FlowStep::EvalPun { sym, site, span } => eval_pun_step(ctx, table, st, sym, site, span),
        FlowStep::PushExact => st.vals.push(ValInfo::exact(false)),
        FlowStep::Discard => {
            let _ = st.vals.pop();
        }
        FlowStep::BindLocal {
            sym,
            ty_id,
            def_id,
            span,
        } => {
            finish_bind_local(ctx, table, st, sym, ty_id, def_id, span);
        }
        FlowStep::ApplyLocalAnnots { span, parsed } => {
            finish_apply_local_annots(ctx, table, st, span, parsed);
        }
        FlowStep::BindMulti(syms) => finish_bind_multi(st, syms),
        FlowStep::BindConst(sym, val) => {
            let prev = st.locals.insert(sym, val);
            st.undo.push((sym, prev));
        }
        FlowStep::RecordReturn(n) => finish_record_return(table, st, n),
        FlowStep::FinishBlock(eid, mark) => finish_block(table, st, eid, mark),
        FlowStep::EnterLambda(params) => enter_lambda(ctx, table, st, &params),
        FlowStep::FinishLambda { expr_id, undo_mark } => {
            finish_lambda(table, st, expr_id, undo_mark);
        }
        other => run_expr_finish_step(ctx, table, st, other),
    }
}

fn run_expr_finish_step(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    step: FlowStep,
) {
    match step {
        FlowStep::FinishUnary(eid, op) => {
            let v = pop_val(&mut st.vals);
            record_expr_val(table, eid, transfer_unary(op, v), &mut st.vals);
        }
        FlowStep::FinishBinary {
            expr_id,
            op,
            lhs_id,
            rhs_id,
        } => {
            let rhs = pop_val(&mut st.vals);
            let lhs = pop_val(&mut st.vals);
            let res = transfer_binary(ctx, table, expr_id, op, lhs_id, rhs_id, lhs, rhs);
            record_expr_val(table, expr_id, res, &mut st.vals);
        }
        FlowStep::FinishShortCircuit(eid) | FlowStep::FinishIs(eid) => {
            let _ = st.vals.pop();
            record_expr_val(table, eid, ValInfo::exact(false), &mut st.vals);
        }
        FlowStep::FinishParBool(eid, count) => {
            let start = st.vals.len().saturating_sub(count);
            st.vals.truncate(start);
            record_expr_val(table, eid, ValInfo::exact(false), &mut st.vals);
        }
        FlowStep::FinishPassThrough(eid) => {
            let v = pop_val(&mut st.vals);
            record_expr_val(table, eid, v, &mut st.vals);
        }
        FlowStep::FinishCall {
            expr_id,
            callee_id,
            arg_specs,
        } => finish_call(ctx, table, st, expr_id, callee_id, &arg_specs),
        FlowStep::FinishMethodCall {
            expr_id,
            method,
            recv_id,
            arg_specs,
        } => finish_method_call(ctx, table, st, expr_id, method, recv_id, &arg_specs),
        FlowStep::FinishInfixCall {
            expr_id,
            op,
            lhs_id,
            rhs_id,
        } => {
            let rhs = pop_val(&mut st.vals);
            let lhs = pop_val(&mut st.vals);
            let res = transfer_infix_call(ctx, table, expr_id, op, lhs_id, rhs_id, lhs, rhs);
            record_expr_val(table, expr_id, res, &mut st.vals);
        }
        FlowStep::FinishJoin(eid, count) => finish_join(table, st, eid, count),
        FlowStep::FinishWithFacet {
            expr_id,
            facet,
            level,
        } => finish_with_facet(ctx, table, st, expr_id, facet, level),
        FlowStep::FinishAnnotated { expr_id, level } => {
            finish_annotated(ctx, table, st, expr_id, level);
        }
        FlowStep::FinishIndex(eid) => finish_index(ctx, table, st, eid),
        FlowStep::FinishDisplayKeys {
            expr_id,
            count,
            is_map,
        } => finish_display_keys(ctx, table, st, expr_id, count, is_map),
        _ => {}
    }
}
