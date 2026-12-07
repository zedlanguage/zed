//! Built-in cast, rounding, math, quantization, UFCS method, infix, and user-callee
//! transfer rules for `zed-check::inexact` (`design/04-05 §3.1–§3.2`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::FloatKind;

use super::ast_parse::{expr_exact_const_rat, expr_float_kind, expr_int_interval};
use super::diag::{diag_precision_leak, diag_precision_non_removable};
use super::lattice::{
    is_int_cast_proved_exact, is_rat_cast_proved_exact, is_rounding_fn_name,
    is_unary_or_minmax_exact, is_widening_float_cast, parse_decimal_rat_exact,
};
use super::transfer::{
    CallArgEval, TransferCtx, ValInfo, check_map_key_warning, join_all_call_args,
    map_args_to_param_slots, raise_to_ieee, resolve_call_def, resolve_named_call_def,
};
use super::{PrecisionLevel, PrecisionOriginKind, PrecisionTable};

/// Evaluates function calls (user callees including overloads, plus built-in casts/math).
pub(super) fn transfer_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    expr_id: ExprId,
    callee_id: ExprId,
    args: &[CallArgEval],
) -> ValInfo {
    let span = ctx.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
    if let Some(def_id) = resolve_call_def(ctx, expr_id, callee_id)
        && table.def_summaries.contains_key(def_id)
    {
        return transfer_user_call(ctx, table, expr_id, def_id, span, args);
    }
    let callee_name = match ctx.ast.expr(callee_id) {
        Some(Expr::Name(s)) => ctx.interner.resolve(*s),
        _ => None,
    };
    if let Some(name) = callee_name
        && let Some(builtin) = transfer_builtin_call(ctx, table, name, span, args)
    {
        return builtin;
    }
    finalize_unsummarized_call(
        ctx,
        table,
        expr_id,
        span,
        callee_name.unwrap_or("call"),
        args,
    )
}

/// Evaluates UFCS / `Decl::Method` / mutating method calls (`x.need_exact()`,
/// `(0.5).approx_val()`, `x.quantize(...)`, `m.insert(k, v)`, etc.).
pub(super) fn transfer_method_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    expr_id: ExprId,
    method: SymId,
    recv_id: ExprId,
    recv: ValInfo,
    args: &[CallArgEval],
) -> ValInfo {
    let span = ctx.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
    let mname = ctx.interner.resolve(method).unwrap_or("");
    if matches!(mname, "insert" | "get" | "contains" | "remove")
        && let Some(k) = args.first()
    {
        check_map_key_warning(ctx, table, &k.val, span);
    }
    let mut all_args = Vec::with_capacity(args.len() + 1);
    all_args.push(CallArgEval {
        label: None,
        expr_id: Some(recv_id),
        val: recv,
    });
    all_args.extend_from_slice(args);
    if let Some(def_id) = resolve_named_call_def(ctx, expr_id, method)
        && table.def_summaries.contains_key(def_id)
    {
        return transfer_user_call(ctx, table, expr_id, def_id, span, &all_args);
    }
    match mname {
        "quantize" | "qmatmul" => {
            let mut out = join_all_call_args(&all_args, table);
            mark_quantized(
                &mut out,
                table,
                PrecisionOriginKind::QuantizedOp,
                span,
                mname,
            );
            out
        }
        "dequant" | "dequantize" => {
            let mut out = match all_args.first() {
                Some(a) => a.val.clone(),
                None => ValInfo::exact(true),
            };
            mark_quantized(
                &mut out,
                table,
                PrecisionOriginKind::Dequantize,
                span,
                mname,
            );
            out.is_float = true;
            out
        }
        "insert" | "get" | "contains" | "remove" => join_all_call_args(&all_args, table),
        _ => transfer_builtin_call(ctx, table, mname, span, &all_args).unwrap_or_else(|| {
            finalize_unsummarized_call(ctx, table, expr_id, span, mname, &all_args)
        }),
    }
}

/// Evaluates `lhs ~op~ rhs` infix calls via `typed.selected_call` or unique function name.
#[expect(
    clippy::too_many_arguments,
    reason = "infix precision transfer inspects operator symbol and both evaluated operands"
)]
pub(super) fn transfer_infix_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    expr_id: ExprId,
    op: SymId,
    lhs_id: ExprId,
    rhs_id: ExprId,
    lhs: ValInfo,
    rhs: ValInfo,
) -> ValInfo {
    let span = ctx.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
    let all_args = [
        CallArgEval {
            label: None,
            expr_id: Some(lhs_id),
            val: lhs,
        },
        CallArgEval {
            label: None,
            expr_id: Some(rhs_id),
            val: rhs,
        },
    ];
    if let Some(def_id) = resolve_named_call_def(ctx, expr_id, op)
        && table.def_summaries.contains_key(def_id)
    {
        return transfer_user_call(ctx, table, expr_id, def_id, span, &all_args);
    }
    let name = ctx.interner.resolve(op).unwrap_or("");
    transfer_builtin_call(ctx, table, name, span, &all_args)
        .unwrap_or_else(|| finalize_unsummarized_call(ctx, table, expr_id, span, name, &all_args))
}

fn finalize_unsummarized_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    expr_id: ExprId,
    span: Span,
    detail: &str,
    args: &[CallArgEval],
) -> ValInfo {
    let mut out = join_all_call_args(args, table);
    if expr_float_kind(ctx.ast, ctx.typed, expr_id, ctx.interner).is_some() {
        out.is_float = true;
        out.rounded_from_inexact = false;
        raise_to_ieee(
            &mut out,
            table,
            PrecisionOriginKind::CallReturn,
            span,
            detail,
        );
    }
    out
}

fn transfer_builtin_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    name: &str,
    span: Span,
    args: &[CallArgEval],
) -> Option<ValInfo> {
    match name {
        "Utf8String" | "show" => Some(ValInfo::exact(false)),
        "without_inexact" | "without_precision" => {
            Some(transfer_without_builtin(ctx, table, name, span, args))
        }
        "rat" | "int" => {
            let mut joined = join_all_call_args(args, table);
            joined.is_float = false;
            joined.rounded_from_inexact = false;
            Some(joined)
        }
        "f64" | "f32" | "f16" | "bf16" => {
            let dst = parse_float_cast_target(name);
            Some(transfer_float_cast(ctx, table, dst, name, span, args))
        }
        "dequant" | "dequantize" | "quantize" => {
            Some(transfer_quant_builtin(table, name, span, args))
        }
        "Map" | "Set" => {
            for a in args {
                check_map_key_warning(ctx, table, &a.val, span);
            }
            Some(ValInfo::exact(false))
        }
        _ if is_unary_or_minmax_exact(name) => Some(join_all_call_args(args, table)),
        _ if is_rounding_fn_name(name) => {
            let mut out = join_all_call_args(args, table);
            out.rounded_from_inexact = out.level.is_inexact();
            out.is_float = false;
            Some(out)
        }
        _ if is_rounding_math_fn(name) => {
            let mut out = join_all_call_args(args, table);
            out.is_float = true;
            out.rounded_from_inexact = false;
            raise_to_ieee(&mut out, table, PrecisionOriginKind::RoundingOp, span, name);
            Some(out)
        }
        _ => None,
    }
}

fn transfer_without_builtin(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    name: &str,
    span: Span,
    args: &[CallArgEval],
) -> ValInfo {
    if ctx.emit_diags {
        let facet = if name == "without_inexact" {
            "inexact"
        } else {
            "precision"
        };
        table.error_count += 1;
        table
            .diagnostics
            .push(diag_precision_non_removable(span, facet));
    }
    join_all_call_args(args, table)
}

fn parse_float_cast_target(name: &str) -> FloatKind {
    match name {
        "f64" => FloatKind::F64,
        "f32" => FloatKind::F32,
        "f16" => FloatKind::F16,
        _ => FloatKind::Bf16,
    }
}

fn transfer_quant_builtin(
    table: &mut PrecisionTable,
    name: &str,
    span: Span,
    args: &[CallArgEval],
) -> ValInfo {
    let mut out = join_all_call_args(args, table);
    let is_deq = name != "quantize";
    let kind = if is_deq {
        PrecisionOriginKind::Dequantize
    } else {
        PrecisionOriginKind::QuantizedOp
    };
    mark_quantized(&mut out, table, kind, span, name);
    if is_deq {
        out.is_float = true;
    }
    out
}

fn transfer_float_cast(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    dst: FloatKind,
    cast_name: &str,
    span: Span,
    args: &[CallArgEval],
) -> ValInfo {
    let mut out = match args.first() {
        Some(a) => a.val.clone(),
        None => ValInfo::exact(true),
    };
    out.is_float = true;
    out.rounded_from_inexact = false;
    if out.level == PrecisionLevel::Quantized {
        let orig = table.origins.push_site(
            PrecisionOriginKind::Dequantize,
            span,
            PrecisionLevel::Quantized,
            cast_name,
            out.origin,
        );
        out.origin = Some(orig);
        return out;
    }
    let Some(src_eid) = args.first().and_then(|a| a.expr_id) else {
        return out;
    };
    if is_float_cast_proved_exact(ctx, dst, src_eid) {
        return out;
    }
    let kind = if matches!(ctx.ast.expr(src_eid), Some(Expr::String(_))) {
        PrecisionOriginKind::FloatStringParse
    } else {
        PrecisionOriginKind::NarrowingCast
    };
    raise_to_ieee(&mut out, table, kind, span, cast_name);
    out
}

fn is_float_cast_proved_exact(ctx: &TransferCtx<'_>, dst: FloatKind, src_eid: ExprId) -> bool {
    if let Some(src_k) = expr_float_kind(ctx.ast, ctx.typed, src_eid, ctx.interner) {
        return is_widening_float_cast(src_k, dst);
    }
    if let Some(iv) = expr_int_interval(ctx.ast, ctx.typed, src_eid, ctx.interner) {
        return is_int_cast_proved_exact(&iv, dst);
    }
    if let Some(r) = expr_exact_const_rat(ctx.ast, src_eid, ctx.interner) {
        return is_rat_cast_proved_exact(&r, dst);
    }
    if let Some(Expr::String(sym)) = ctx.ast.expr(src_eid) {
        let stripped = ctx.interner.resolve(*sym).unwrap_or("").trim_matches('"');
        return parse_decimal_rat_exact(stripped)
            .is_some_and(|r| is_rat_cast_proved_exact(&r, dst));
    }
    false
}

fn transfer_user_call(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    expr_id: ExprId,
    def_id: DefId,
    span: Span,
    args: &[CallArgEval],
) -> ValInfo {
    let Some(sum) = table.def_summaries.get(def_id).cloned() else {
        return join_all_call_args(args, table);
    };
    let arg_labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
    let slots = map_args_to_param_slots(&sum.param_names, &arg_labels);
    if ctx.emit_diags {
        check_user_call_constraints(ctx, table, def_id, span, &sum, args, &slots);
    }
    let mut out = ValInfo {
        level: sum.return_level,
        origin: sum.return_origin,
        rounded_from_inexact: false,
        is_float: sum.returns_float
            || expr_float_kind(ctx.ast, ctx.typed, expr_id, ctx.interner).is_some(),
        param_mask: 0,
    };
    for (arg, slot_opt) in args.iter().zip(slots.iter()) {
        if let Some(slot) = *slot_opt
            && sum.propagates_param.get(slot).copied().unwrap_or(false)
        {
            out = out.join_with(&arg.val, table);
        }
    }
    out
}

fn check_user_call_constraints(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    def_id: DefId,
    span: Span,
    sum: &super::PrecisionSummary,
    args: &[CallArgEval],
    slots: &[Option<usize>],
) {
    let callee = ctx
        .resolved
        .def(def_id)
        .and_then(|d| ctx.interner.resolve(d.name))
        .unwrap_or("callee");
    for (arg, slot_opt) in args.iter().zip(slots.iter()) {
        let Some(slot) = *slot_opt else {
            continue;
        };
        if let Some(Some(req)) = sum.param_constraints.get(slot)
            && !arg.val.level.satisfies(req)
        {
            let pdesc = sum
                .param_names
                .get(slot)
                .copied()
                .flatten()
                .and_then(|s| ctx.interner.resolve(s))
                .map_or_else(
                    || format!("parameter {slot} of `{callee}`"),
                    |pn| format!("parameter `{pn}` of `{callee}`"),
                );
            let doc = diag_precision_leak(
                span,
                &pdesc,
                &arg.val.level,
                req,
                &table.origins,
                arg.val.origin,
            );
            table.error_count += 1;
            table.diagnostics.push(doc);
        }
    }
}

fn mark_quantized(
    out: &mut ValInfo,
    table: &mut PrecisionTable,
    kind: PrecisionOriginKind,
    span: Span,
    detail: &str,
) {
    let orig = table
        .origins
        .push_site(kind, span, PrecisionLevel::Quantized, detail, out.origin);
    out.level = PrecisionLevel::Quantized;
    out.origin = Some(orig);
    out.rounded_from_inexact = false;
}

fn is_rounding_math_fn(name: &str) -> bool {
    matches!(
        name,
        "sqrt"
            | "fma"
            | "exp"
            | "exp2"
            | "log"
            | "log2"
            | "log10"
            | "sin"
            | "cos"
            | "tan"
            | "asin"
            | "acos"
            | "atan"
            | "atan2"
            | "sinh"
            | "cosh"
            | "tanh"
            | "log1p"
            | "expm1"
            | "hypot"
            | "rsqrt"
            | "pow"
    )
}
