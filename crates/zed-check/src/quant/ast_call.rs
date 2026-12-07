//! Operator, call, UFCS method, infix, and `quantize(rounding: #stochastic(seed:))`
//! checking helpers for `zed-check::quant`.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, CallArg, Expr, ExprId, Param};
use zed_types::TypeId;
use zed_types::quant::{FixedSpec, QuantElem, QuantSpec};

use crate::env::TypedUnit;
use crate::inexact::map_args_to_param_slots;

use super::QuantCheckReport;
use super::guard::{
    QuantArithOp, check_quant_assign_or_call_compat, check_quant_dequant, check_quant_fused_matmul,
    check_quant_scalar_op, check_stochastic_rounding_seed, diag_quant_storage_only_call,
};
use super::parse_expr_spec::parse_quant_spec_expr;
use super::parse_ty::QuantCarrierType;

/// Quant/Fixed signature metadata for one callable declaration.
pub(super) struct FnQuantSig {
    pub(super) param_names: Vec<Option<SymId>>,
    pub(super) params: Vec<Option<QuantCarrierType>>,
    pub(super) ret: Option<QuantCarrierType>,
}

/// Evaluated call argument preserving its optional label for slot mapping.
#[derive(Clone, Copy)]
pub(super) struct QArgEval {
    pub(super) label: Option<SymId>,
    pub(super) carrier: Option<QuantCarrierType>,
}

/// Shared read-only context passed throughout the iterative `quant` AST walk.
pub(super) struct QuantWalkCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) typed: &'a TypedUnit,
    pub(super) interner: &'a Interner,
    pub(super) fn_sigs: &'a FastHashMap<DefId, FnQuantSig>,
    pub(super) fn_by_name: &'a FastHashMap<SymId, Vec<DefId>>,
    pub(super) global_by_def: &'a FastHashMap<DefId, QuantCarrierType>,
    pub(super) fn_params: &'a [Param],
    pub(super) fn_param_tys: &'a [TypeId],
    pub(super) this_carrier: Option<QuantCarrierType>,
}

impl QuantWalkCtx<'_> {
    pub(super) fn this_fixed(&self) -> Option<FixedSpec> {
        match self.this_carrier {
            Some(QuantCarrierType::Fixed(fs)) => Some(fs),
            _ => None,
        }
    }
}

pub(super) const fn quant_spec_of(ct: Option<QuantCarrierType>) -> Option<QuantSpec> {
    match ct {
        Some(QuantCarrierType::Quant(q) | QuantCarrierType::QuantTensor(q)) => Some(q),
        _ => None,
    }
}

pub(super) fn check_q_binary(
    op: BinOp,
    lhs: Option<QuantCarrierType>,
    rhs: Option<QuantCarrierType>,
    span: Span,
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    let qop = match op {
        BinOp::Add => QuantArithOp::Add,
        BinOp::Sub => QuantArithOp::Sub,
        BinOp::Mul => QuantArithOp::Mul,
        BinOp::Div => QuantArithOp::Div,
        BinOp::IntDiv => QuantArithOp::IntDiv,
        BinOp::Mod => QuantArithOp::Mod,
        BinOp::Pow => QuantArithOp::Pow,
        _ => return None,
    };
    let lq = quant_spec_of(lhs);
    let rq = quant_spec_of(rhs);
    if let Some(ls) = lq {
        report.checked_quant_sites += 1;
        if let Err(doc) = check_quant_scalar_op(qop, ls, rq, span) {
            report.diagnostics.push(*doc);
        }
        return lhs;
    }
    if let Some(rs) = rq {
        report.checked_quant_sites += 1;
        if let Err(doc) = check_quant_scalar_op(qop, rs, None, span) {
            report.diagnostics.push(*doc);
        }
        return rhs;
    }
    None
}

pub(super) fn check_q_call(
    ctx: &QuantWalkCtx<'_>,
    eid: ExprId,
    callee: ExprId,
    args: &[QArgEval],
    span: Span,
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    if let Some(did) = resolve_q_call_def(ctx, eid, callee)
        && let Some(sig) = ctx.fn_sigs.get(&did)
    {
        return check_q_user_call(sig, args, span, report);
    }
    if let Some(Expr::Name(s)) = ctx.ast.expr(callee) {
        let cname = ctx.interner.resolve(*s).unwrap_or("");
        if matches!(cname, "f32" | "f16" | "bf16" | "f64") {
            if let Some(qs) = args.first().and_then(|a| quant_spec_of(a.carrier)) {
                report.checked_quant_sites += 1;
                if let Err(doc) = check_quant_dequant(qs, cname, span) {
                    report.diagnostics.push(*doc);
                }
            }
            return None;
        }
        if matches!(cname, "matmul" | "dot") {
            check_fused_matmul_args(
                cname,
                args.first().and_then(|a| quant_spec_of(a.carrier)),
                args.get(1).and_then(|a| quant_spec_of(a.carrier)),
                span,
                report,
            );
            return None;
        }
        if cname == "quantize" {
            report.checked_quant_sites += 1;
            if let Some(Expr::Call {
                args: call_args, ..
            }) = ctx.ast.expr(eid)
            {
                return check_quantize_call_args(ctx.ast, ctx.interner, call_args, report);
            }
            return None;
        }
        check_storage_only_builtin_args(cname, None, args, span, report);
    }
    None
}

pub(super) fn check_q_method(
    ctx: &QuantWalkCtx<'_>,
    eid: ExprId,
    method: SymId,
    recv: Option<QuantCarrierType>,
    args: &[QArgEval],
    span: Span,
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    if let Some(did) = resolve_q_named_def(ctx, eid, method)
        && let Some(sig) = ctx.fn_sigs.get(&did)
    {
        let mut all_args = Vec::with_capacity(args.len() + 1);
        all_args.push(QArgEval {
            label: None,
            carrier: recv,
        });
        all_args.extend_from_slice(args);
        return check_q_user_call(sig, &all_args, span, report);
    }
    let mname = ctx.interner.resolve(method).unwrap_or("");
    match mname {
        "matmul" | "dot" => {
            check_fused_matmul_args(
                mname,
                quant_spec_of(recv),
                args.first().and_then(|a| quant_spec_of(a.carrier)),
                span,
                report,
            );
            None
        }
        "dequant" | "dequantize" => {
            if let Some(qs) = quant_spec_of(recv) {
                report.checked_quant_sites += 1;
                let _ = check_quant_dequant(qs, "f32", span);
            }
            None
        }
        "quantize" => {
            report.checked_quant_sites += 1;
            if let Some(
                Expr::MethodCall {
                    args: call_args, ..
                }
                | Expr::MutMethodCall {
                    args: call_args, ..
                },
            ) = ctx.ast.expr(eid)
            {
                return check_quantize_call_args(ctx.ast, ctx.interner, call_args, report);
            }
            None
        }
        _ => {
            check_storage_only_builtin_args(mname, recv, args, span, report);
            None
        }
    }
}

pub(super) fn check_q_infix(
    ctx: &QuantWalkCtx<'_>,
    eid: ExprId,
    op: SymId,
    lhs: Option<QuantCarrierType>,
    rhs: Option<QuantCarrierType>,
    span: Span,
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    if let Some(did) = resolve_q_named_def(ctx, eid, op)
        && let Some(sig) = ctx.fn_sigs.get(&did)
    {
        let all_args = [
            QArgEval {
                label: None,
                carrier: lhs,
            },
            QArgEval {
                label: None,
                carrier: rhs,
            },
        ];
        return check_q_user_call(sig, &all_args, span, report);
    }
    None
}

pub(super) fn resolve_q_call_def(
    ctx: &QuantWalkCtx<'_>,
    eid: ExprId,
    callee: ExprId,
) -> Option<DefId> {
    if let Some(did) = ctx.typed.selected_call(eid) {
        return Some(did);
    }
    if let Some(Resolution::Single(did)) = ctx.resolved.expr_resolution(callee) {
        return Some(*did);
    }
    if let Some(Expr::Name(sym)) = ctx.ast.expr(callee)
        && let Some(cands) = ctx.fn_by_name.get(sym)
        && cands.len() == 1
    {
        return Some(cands[0]);
    }
    None
}

pub(super) fn resolve_q_named_def(
    ctx: &QuantWalkCtx<'_>,
    eid: ExprId,
    name: SymId,
) -> Option<DefId> {
    if let Some(did) = ctx.typed.selected_call(eid) {
        return Some(did);
    }
    if let Some(cands) = ctx.fn_by_name.get(&name)
        && cands.len() == 1
    {
        return Some(cands[0]);
    }
    None
}

fn check_q_user_call(
    sig: &FnQuantSig,
    args: &[QArgEval],
    span: Span,
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
    let slots = map_args_to_param_slots(&sig.param_names, &labels);
    for (arg, slot_opt) in args.iter().zip(slots.iter()) {
        let Some(slot) = *slot_opt else {
            continue;
        };
        if let (Some(act), Some(exp)) = (
            quant_spec_of(arg.carrier),
            sig.params
                .get(slot)
                .copied()
                .flatten()
                .and_then(|c| quant_spec_of(Some(c))),
        ) {
            report.checked_quant_sites += 1;
            if let Err(doc) = check_quant_assign_or_call_compat(act, exp, span) {
                report.diagnostics.push(*doc);
            }
        }
    }
    sig.ret
}

fn is_non_arith_quant_builtin(name: &str) -> bool {
    matches!(
        name,
        "len"
            | "shape"
            | "show"
            | "Utf8String"
            | "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "typeof"
            | "sizeof"
            | "get"
            | "slice"
            | "take"
            | "drop"
    )
}

fn check_fused_matmul_args(
    name: &str,
    lhs: Option<QuantSpec>,
    rhs: Option<QuantSpec>,
    span: Span,
    report: &mut QuantCheckReport,
) {
    match (lhs, rhs) {
        (Some(a), Some(b)) => {
            report.checked_quant_sites += 1;
            if let Err(doc) = check_quant_fused_matmul(a, b, span) {
                report.diagnostics.push(*doc);
            }
        }
        (Some(q), None) | (None, Some(q)) if q.elem == QuantElem::E8M0 => {
            report.checked_quant_sites += 1;
            report
                .diagnostics
                .push(diag_quant_storage_only_call(name, q, span));
        }
        _ => {}
    }
}

fn check_storage_only_builtin_args(
    name: &str,
    recv: Option<QuantCarrierType>,
    args: &[QArgEval],
    span: Span,
    report: &mut QuantCheckReport,
) {
    if is_non_arith_quant_builtin(name) {
        return;
    }
    let carriers = recv
        .into_iter()
        .chain(args.iter().filter_map(|a| a.carrier));
    for carrier in carriers {
        if let QuantCarrierType::Quant(qs) = carrier
            && qs.is_storage_only()
        {
            report.checked_quant_sites += 1;
            report
                .diagnostics
                .push(diag_quant_storage_only_call(name, qs, span));
            return;
        }
    }
}

fn check_quantize_call_args(
    ast: &AstArena,
    interner: &Interner,
    call_args: &[CallArg],
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    let mut target_alias: Option<QuantSpec> = None;
    for arg in call_args {
        let label = arg.label.and_then(|s| interner.resolve(s)).unwrap_or("");
        let Some(val_eid) = arg.value else {
            continue;
        };
        if label == "to" {
            target_alias = parse_quantize_target_expr(ast, interner, val_eid, arg.span, report);
        }
        if label == "rounding" || label.is_empty() {
            check_quantize_rounding_arg(ast, interner, val_eid, arg.span, report);
        }
    }
    target_alias.map(QuantCarrierType::Quant)
}

fn parse_quantize_target_expr(
    ast: &AstArena,
    interner: &Interner,
    val_eid: ExprId,
    arg_span: Span,
    report: &mut QuantCheckReport,
) -> Option<QuantSpec> {
    match ast.expr(val_eid)? {
        Expr::Name(sym) => report.quant_aliases.get(sym).copied(),
        Expr::Call { callee, args } => {
            let Some(Expr::Name(csym)) = ast.expr(*callee) else {
                return None;
            };
            if interner.resolve(*csym) != Some("Quant") {
                return None;
            }
            match parse_quant_spec_expr(ast, interner, args, arg_span) {
                Ok(spec) => Some(spec),
                Err(doc) => {
                    report.diagnostics.push(*doc);
                    None
                }
            }
        }
        _ => None,
    }
}

fn check_quantize_rounding_arg(
    ast: &AstArena,
    interner: &Interner,
    val_eid: ExprId,
    arg_span: Span,
    report: &mut QuantCheckReport,
) {
    match ast.expr(val_eid) {
        Some(Expr::Atom(sym)) if interner.resolve(*sym) == Some("stochastic") => {
            if let Err(doc) = check_stochastic_rounding_seed(false, arg_span) {
                report.diagnostics.push(*doc);
            }
        }
        Some(Expr::Call { callee, args }) => {
            if let Some(Expr::Atom(sym)) = ast.expr(*callee)
                && interner.resolve(*sym) == Some("stochastic")
            {
                let has_seed = args.iter().any(|a| {
                    let lbl = a.label.and_then(|s| interner.resolve(s));
                    lbl == Some("seed") || (lbl.is_none() && a.value.is_some())
                });
                if let Err(doc) = check_stochastic_rounding_seed(has_seed, arg_span) {
                    report.diagnostics.push(*doc);
                }
            }
        }
        _ => {}
    }
}
