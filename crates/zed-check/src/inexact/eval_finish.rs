//! Step-reduction and scope/return/call finishing helpers for `zed-check::inexact`.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, Param, TypeId as AstTypeId};

use crate::infer_step::PunSite;

use super::ast_parse::{
    ParsedPrecisionAnnot, ast_type_is_float, ast_type_is_quant, extract_type_precision,
    type_float_kind,
};
use super::diag::{diag_precision_invalid_approx, diag_precision_leak};
use super::eval::{ArgSpec, EvalState, build_param_val, pop_val};
use super::transfer::{
    CallArgEval, TransferCtx, ValInfo, check_map_key_warning, transfer_call, transfer_method_call,
};
use super::{PrecisionLevel, PrecisionOriginKind, PrecisionTable};

pub(super) fn emit_invalid_bounds(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    invalid: &[(Span, String)],
) {
    if !ctx.emit_diags {
        return;
    }
    for (sp, detail) in invalid {
        table.error_count += 1;
        table
            .diagnostics
            .push(diag_precision_invalid_approx(*sp, detail));
    }
}

pub(super) fn finish_apply_local_annots(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    span: Span,
    parsed: ParsedPrecisionAnnot,
) {
    emit_invalid_bounds(ctx, table, &parsed.invalid_bounds);
    let mut v = pop_val(&mut st.vals);
    if let Some(lvl) = parsed.level {
        let orig = table.origins.push_site(
            PrecisionOriginKind::ApproxAnnot,
            span,
            lvl.clone(),
            "@approx",
            v.origin,
        );
        v.level = v.level.join(&lvl);
        v.origin = Some(orig);
    }
    st.vals.push(v);
}

pub(super) fn record_expr_val(
    table: &mut PrecisionTable,
    eid: ExprId,
    val: ValInfo,
    vals: &mut Vec<ValInfo>,
) {
    table.expr_precision.insert(eid.0, val.level.clone());
    vals.push(val);
}

pub(super) fn eval_pun_step(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    sym: Option<SymId>,
    site: PunSite,
    span: Span,
) {
    if let Some(s) = sym
        && let Some(local) = st.locals.get(&s)
    {
        st.vals.push(local.clone());
        return;
    }
    let def_id = ctx
        .typed
        .selected_pun_entry(site)
        .flatten()
        .or_else(|| {
            let res = match site {
                PunSite::CallArg(eid, idx) => {
                    ctx.resolved.call_arg_pun_resolution(eid, idx as usize)
                }
                PunSite::RecordField(eid, idx) => {
                    ctx.resolved.record_field_pun_resolution(eid, idx as usize)
                }
            };
            match res {
                Some(zed_resolve::Resolution::Single(did)) => Some(*did),
                _ => None,
            }
        })
        .or_else(|| sym.and_then(|s| ctx.def_by_name.get(&s).copied()));
    if let Some(did) = def_id {
        let is_f = ctx
            .typed
            .def_type(did)
            .and_then(|t| type_float_kind(ctx.typed, t))
            .is_some();
        let lvl = match table.def_level_opt(did) {
            Some(l) => l.clone(),
            None if is_f => PrecisionLevel::Ieee,
            None => PrecisionLevel::Exact,
        };
        let origin = if lvl.is_inexact() {
            let detail = sym.and_then(|s| ctx.interner.resolve(s)).unwrap_or("pun");
            Some(table.origins.push_site(
                PrecisionOriginKind::CallReturn,
                span,
                lvl.clone(),
                detail,
                None,
            ))
        } else {
            None
        };
        st.vals.push(ValInfo {
            level: lvl,
            origin,
            rounded_from_inexact: false,
            is_float: is_f,
            param_mask: 0,
        });
    } else {
        st.vals.push(ValInfo::exact(false));
    }
}

pub(super) fn finish_bind_local(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    sym: SymId,
    ty_id: Option<AstTypeId>,
    def_id: Option<DefId>,
    span: Span,
) {
    let mut val = pop_val(&mut st.vals);
    if let Some(tid) = ty_id {
        let parsed = extract_type_precision(ctx.ast, tid, ctx.interner);
        emit_invalid_bounds(ctx, table, &parsed.invalid_bounds);
        if ctx.emit_diags
            && let Some(req) = &parsed.upper_bound
            && !val.level.satisfies(req)
        {
            let bname = ctx.interner.resolve(sym).unwrap_or("local");
            let doc = diag_precision_leak(
                span,
                &format!("local binding `{bname}`"),
                &val.level,
                req,
                &table.origins,
                val.origin,
            );
            table.error_count += 1;
            table.diagnostics.push(doc);
        }
        if ast_type_is_quant(ctx.ast, tid, ctx.interner, ctx.quant_aliases) {
            val.level = PrecisionLevel::Quantized;
        } else if parsed.seed_level.is_inexact() && !val.level.is_inexact() {
            let bname = ctx.interner.resolve(sym).unwrap_or("local");
            let orig = table.origins.push_site(
                PrecisionOriginKind::ParamAnnotation,
                span,
                parsed.seed_level.clone(),
                bname,
                val.origin,
            );
            val.level = val.level.join(&parsed.seed_level);
            val.origin = Some(orig);
        }
        if ast_type_is_float(ctx.ast, tid, ctx.interner) {
            val.is_float = true;
        }
    }
    if let Some(did) = def_id {
        let merged = match table.def_level_opt(did) {
            Some(prev) => prev.join(&val.level),
            None => val.level.clone(),
        };
        table.def_precision.insert(did, merged);
    }
    let prev = st.locals.insert(sym, val);
    st.undo.push((sym, prev));
}

pub(super) fn finish_bind_multi(st: &mut EvalState, syms: Vec<SymId>) {
    let val = pop_val(&mut st.vals);
    for sym in syms {
        let prev = st.locals.insert(sym, val.clone());
        st.undo.push((sym, prev));
    }
}

pub(super) fn finish_record_return(table: &mut PrecisionTable, st: &mut EvalState, count: usize) {
    let start = st.vals.len().saturating_sub(count);
    let parts: Vec<ValInfo> = st.vals.drain(start..).collect();
    let mut acc = ValInfo::exact(false);
    for p in parts {
        acc = acc.join_with(&p, table);
    }
    if let Some(slot) = st.return_stack.last_mut() {
        *slot = Some(match slot.take() {
            Some(prev) => prev.join_with(&acc, table),
            None => acc,
        });
    }
}

pub(super) fn finish_block(
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    mark: usize,
) {
    exit_scope(st, mark);
    let v = pop_val(&mut st.vals);
    record_expr_val(table, eid, v, &mut st.vals);
}

pub(super) fn enter_lambda(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    params: &[Param],
) {
    st.return_stack.push(None);
    for p in params {
        let val = build_param_val(ctx, table, p, None, None);
        let prev = st.locals.insert(p.name, val);
        st.undo.push((p.name, prev));
    }
}

pub(super) fn finish_lambda(
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    mark: usize,
) {
    exit_scope(st, mark);
    let body_v = pop_val(&mut st.vals);
    let out = match st.return_stack.pop().flatten() {
        Some(ret_v) => body_v.join_with(&ret_v, table),
        None => body_v,
    };
    record_expr_val(table, eid, out, &mut st.vals);
}

fn exit_scope(st: &mut EvalState, mark: usize) {
    while st.undo.len() > mark {
        let Some((sym, prev)) = st.undo.pop() else {
            break;
        };
        match prev {
            Some(v) => {
                st.locals.insert(sym, v);
            }
            None => {
                st.locals.remove(&sym);
            }
        }
    }
}

pub(super) fn finish_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    expr_id: ExprId,
    callee_id: ExprId,
    arg_specs: &[ArgSpec],
) {
    let start = st.vals.len().saturating_sub(arg_specs.len());
    let arg_evals: Vec<CallArgEval> = arg_specs
        .iter()
        .zip(st.vals.drain(start..))
        .map(|(spec, val)| CallArgEval {
            label: spec.label,
            expr_id: spec.expr_id,
            val,
        })
        .collect();
    let res = transfer_call(ctx, table, expr_id, callee_id, &arg_evals);
    record_expr_val(table, expr_id, res, &mut st.vals);
}

pub(super) fn finish_method_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    expr_id: ExprId,
    method: SymId,
    recv_id: ExprId,
    arg_specs: &[ArgSpec],
) {
    let start = st.vals.len().saturating_sub(arg_specs.len());
    let arg_evals: Vec<CallArgEval> = arg_specs
        .iter()
        .zip(st.vals.drain(start..))
        .map(|(spec, val)| CallArgEval {
            label: spec.label,
            expr_id: spec.expr_id,
            val,
        })
        .collect();
    let recv = pop_val(&mut st.vals);
    let res = transfer_method_call(ctx, table, expr_id, method, recv_id, recv, &arg_evals);
    record_expr_val(table, expr_id, res, &mut st.vals);
}

pub(super) fn finish_join(
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    count: usize,
) {
    let start = st.vals.len().saturating_sub(count);
    let parts: Vec<ValInfo> = st.vals.drain(start..).collect();
    let mut acc = ValInfo::exact(false);
    for p in parts {
        acc = acc.join_with(&p, table);
    }
    record_expr_val(table, eid, acc, &mut st.vals);
}

pub(super) fn finish_with_facet(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    expr_id: ExprId,
    facet: SymId,
    level: Option<PrecisionLevel>,
) {
    let mut v = pop_val(&mut st.vals);
    if let Some(lvl) = level {
        let span = ctx.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
        let fname = ctx.interner.resolve(facet).unwrap_or("precision");
        if lvl.is_inexact() {
            let orig = table.origins.push_site(
                PrecisionOriginKind::ExprAnnotation,
                span,
                lvl.clone(),
                fname,
                v.origin,
            );
            v.origin = Some(orig);
        }
        v.level = v.level.join(&lvl);
    }
    record_expr_val(table, expr_id, v, &mut st.vals);
}

pub(super) fn finish_annotated(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    expr_id: ExprId,
    level: Option<PrecisionLevel>,
) {
    let mut v = pop_val(&mut st.vals);
    if let Some(lvl) = level {
        let span = ctx.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
        let orig = table.origins.push_site(
            PrecisionOriginKind::ApproxAnnot,
            span,
            lvl.clone(),
            "@approx",
            v.origin,
        );
        v.level = v.level.join(&lvl);
        v.origin = Some(orig);
    }
    record_expr_val(table, expr_id, v, &mut st.vals);
}

pub(super) fn finish_index(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
) {
    let idx = pop_val(&mut st.vals);
    let recv = pop_val(&mut st.vals);
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    check_map_key_warning(ctx, table, &idx, span);
    record_expr_val(table, eid, recv, &mut st.vals);
}

pub(super) fn finish_display_keys(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    expr_id: ExprId,
    count: usize,
    is_map: bool,
) {
    let span = ctx.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
    let items_n = if is_map { count * 2 } else { count };
    let start = st.vals.len().saturating_sub(items_n);
    let items: Vec<ValInfo> = st.vals.drain(start..).collect();
    let mut acc = ValInfo::exact(false);
    if is_map {
        for pair in items.chunks(2) {
            if let Some(k) = pair.first() {
                check_map_key_warning(ctx, table, k, span);
            }
            if let Some(v) = pair.get(1) {
                acc = acc.join_with(v, table);
            }
        }
    } else {
        for k in &items {
            check_map_key_warning(ctx, table, k, span);
        }
    }
    record_expr_val(table, expr_id, acc, &mut st.vals);
}
