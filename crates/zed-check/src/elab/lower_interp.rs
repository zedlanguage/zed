//! ZIR and `zed-kernel` lowering for interpolated string literals
//! (`"a${e1}b${e2}c"` -> `"a" ++ Utf8String(e1) ++ "b" ++ Utf8String(e2) ++ "c"`).

use zed_kernel::{Prim, Term, TermId, Value};
use zed_resolve::DefKind;
use zed_span::Span;
use zed_syntax::ast::{ExprId, StringPart};
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::atom_bubble::AtomBubblePolicy;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_record::wrap_kcall_atom_bubbles;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::lower_cast::{
    classify_prelude_cast, emit_kernel_prelude_cast, emit_zir_prelude_cast,
};
use crate::elab::lower_expr_call::emit_guarded_call;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::interp::InterpHolePlan;

pub(crate) struct ZirInterpStep {
    pub(crate) eid: ExprId,
    pub(crate) parts: Vec<StringPart>,
    pub(crate) total_vals: usize,
    pub(crate) fact: EdgeFact,
    pub(crate) span: Span,
}

pub(crate) struct KInterpStep {
    pub(crate) eid: ExprId,
    pub(crate) parts: Vec<StringPart>,
    pub(crate) total_terms: usize,
    pub(crate) span: Span,
}

/// Schedules ZIR lowering of every `${expr}` hole (plus any defaulted conversion
/// parameters) inside `Expr::StringInterp`.
pub(crate) fn enter_zir_string_interp(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    parts: Vec<StringPart>,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let plans = ctx.typed.interp_holes(eid).unwrap_or(&[]);
    let mut holes = Vec::new();
    let mut hole_idx = 0usize;
    let mut total_vals = 0usize;
    for part in &parts {
        if let StringPart::Hole(h) = *part {
            let defaults = hole_zir_defaults(ctx, plans.get(hole_idx).and_then(|p| p.callee));
            total_vals += 1 + defaults.len();
            holes.push((h, defaults));
            hole_idx += 1;
        }
    }
    work.push(LowerStep::FinishStringInterp(ZirInterpStep {
        eid,
        parts,
        total_vals,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for (h, defaults) in holes.into_iter().rev() {
        for def_expr in defaults.into_iter().rev() {
            work.push(LowerStep::EnterExpr(def_expr));
        }
        work.push(LowerStep::EnterExpr(h));
    }
    Ok(())
}

fn hole_zir_defaults(ctx: &ZirLowerer<'_>, callee: Option<zed_resolve::DefId>) -> Vec<ExprId> {
    let Some(def_id) = callee else {
        return Vec::new();
    };
    let params = ctx
        .func_meta
        .get(&def_id)
        .map(|m| m.ast_params.as_slice())
        .or_else(|| ctx.local_fn_params.get(&def_id).map(Vec::as_slice));
    let Some(params) = params else {
        return Vec::new();
    };
    params.iter().skip(1).filter_map(|p| p.default).collect()
}

/// Finishes ZIR lowering of `Expr::StringInterp` by applying per-hole
/// `Utf8String(...)` conversions and concatenating segments left-to-right.
pub(crate) fn finish_zir_string_interp(
    ctx: &mut ZirLowerer<'_>,
    step: ZirInterpStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let ZirInterpStep {
        eid,
        parts,
        total_vals,
        fact,
        span,
    } = step;
    let raw_vals = drain_vals(vals, total_vals);
    let plans = ctx.typed.interp_holes(eid).unwrap_or(&[]);
    let mut cursor = 0usize;
    let mut hole_idx = 0usize;
    let mut acc: Option<ValueId> = None;

    for part in &parts {
        let piece = match *part {
            StringPart::Literal(sym) => {
                let text = ctx.interner.resolve(sym).unwrap_or("").to_owned();
                ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Str(text),
                    EdgeFact::typed(ZirType::Str),
                    span,
                )
            }
            StringPart::Hole(h) => {
                let plan = plans.get(hole_idx);
                hole_idx += 1;
                let hole_span = ctx.ast.expr_span(h).unwrap_or(span);
                let hole_ty = ctx.typed.expr_type(h);
                lower_zir_hole_conv(ctx, plan, hole_ty, &raw_vals, &mut cursor, hole_span)?
            }
        };
        acc = Some(match acc {
            None => piece,
            Some(prev) => ctx.emit_prim(
                ctx.cur_region,
                PrimOp::Add,
                &[prev, piece],
                fact.clone(),
                span,
            ),
        });
    }
    let out = match acc {
        Some(v) => v,
        None => ctx.emit_const(
            ctx.cur_region,
            ConstVal::Str(String::new()),
            EdgeFact::typed(ZirType::Str),
            span,
        ),
    };
    vals.push(out);
    Ok(())
}

fn lower_zir_hole_conv(
    ctx: &mut ZirLowerer<'_>,
    plan: Option<&InterpHolePlan>,
    hole_ty: Option<zed_types::TypeId>,
    raw_vals: &[ValueId],
    cursor: &mut usize,
    hole_span: Span,
) -> Result<ValueId, ElabError> {
    let callee = plan.and_then(|p| p.callee);
    let bubble = plan.map_or(AtomBubblePolicy::None, |p| p.bubble.clone());
    let guard_fact = match plan {
        Some(p) => lower_type_to_edge_fact(&ctx.typed.arena, p.out_ty),
        None => EdgeFact::typed(ZirType::Str),
    };
    if let Some(def_id) = callee
        && let Some(res) = try_lower_zir_hole_fn_conv(
            ctx,
            def_id,
            &bubble,
            &guard_fact,
            raw_vals,
            cursor,
            hole_span,
        )
    {
        return res;
    }
    let val = raw_vals.get(*cursor).copied().unwrap_or(ValueId(0));
    *cursor += 1;
    if let Some(def_id) = callee
        && ctx
            .resolved
            .def(def_id)
            .is_some_and(|d| matches!(d.kind, DefKind::Prelude { is_func: true }))
        && let Some(kind) = classify_prelude_cast(&ctx.typed.arena, "Utf8String", hole_ty)
    {
        let bubbles = [bubble];
        let str_fact = EdgeFact::typed(ZirType::Str);
        return emit_guarded_call(
            ctx,
            &[val],
            Some(&bubbles),
            &guard_fact,
            hole_span,
            &mut |c| {
                Ok(emit_zir_prelude_cast(
                    c,
                    kind,
                    val,
                    str_fact.clone(),
                    hole_span,
                ))
            },
        );
    }
    Ok(val)
}

fn try_lower_zir_hole_fn_conv(
    ctx: &mut ZirLowerer<'_>,
    def_id: zed_resolve::DefId,
    bubble: &AtomBubblePolicy,
    guard_fact: &EdgeFact,
    raw_vals: &[ValueId],
    cursor: &mut usize,
    hole_span: Span,
) -> Option<Result<ValueId, ElabError>> {
    if let Some(meta) = ctx.func_meta.get(&def_id) {
        let fid = meta.func_id;
        let ret_fact = meta.ret_fact.clone();
        let argc = 1 + meta
            .ast_params
            .iter()
            .skip(1)
            .filter(|p| p.default.is_some())
            .count();
        let end = (*cursor + argc).min(raw_vals.len());
        let args = &raw_vals[*cursor..end];
        *cursor = end;
        let bubbles = [bubble.clone()];
        return Some(emit_guarded_call(
            ctx,
            args,
            Some(&bubbles),
            guard_fact,
            hole_span,
            &mut |c| {
                Ok(c.emit_apply(
                    c.cur_region,
                    ApplyTarget::Direct(fid),
                    args,
                    &ret_fact,
                    hole_span,
                ))
            },
        ));
    }
    if let Some(&callee_val) = ctx.def_values.get(&def_id) {
        let argc = 1 + ctx.local_fn_params.get(&def_id).map_or(0, |ps| {
            ps.iter().skip(1).filter(|p| p.default.is_some()).count()
        });
        let end = (*cursor + argc).min(raw_vals.len());
        let args = &raw_vals[*cursor..end];
        *cursor = end;
        let bubbles = [bubble.clone()];
        return Some(emit_guarded_call(
            ctx,
            args,
            Some(&bubbles),
            guard_fact,
            hole_span,
            &mut |c| {
                let mut inputs = Vec::with_capacity(args.len() + 1);
                inputs.push(callee_val);
                inputs.extend_from_slice(args);
                Ok(c.emit_apply(
                    c.cur_region,
                    ApplyTarget::Indirect,
                    &inputs,
                    guard_fact,
                    hole_span,
                ))
            },
        ));
    }
    None
}

/// Schedules `zed-kernel` lowering of every `${expr}` hole (plus any defaulted
/// conversion parameters) inside `Expr::StringInterp`.
pub(crate) fn enter_kernel_string_interp(
    ctx: &KernelLowerer<'_>,
    eid: ExprId,
    parts: Vec<StringPart>,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let plans = ctx.typed.interp_holes(eid).unwrap_or(&[]);
    let mut holes = Vec::new();
    let mut hole_idx = 0usize;
    let mut total_terms = 0usize;
    for part in &parts {
        if let StringPart::Hole(h) = *part {
            let defaults = hole_kernel_defaults(ctx, plans.get(hole_idx).and_then(|p| p.callee));
            total_terms += 1 + defaults.len();
            holes.push((h, defaults));
            hole_idx += 1;
        }
    }
    work.push(KStep::FinishStringInterp(KInterpStep {
        eid,
        parts,
        total_terms,
        span,
    }));
    work.push(KStep::PopNonTail);
    for (h, defaults) in holes.into_iter().rev() {
        for def_expr in defaults.into_iter().rev() {
            work.push(KStep::EnterExpr(def_expr));
        }
        work.push(KStep::EnterExpr(h));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

fn hole_kernel_defaults(
    ctx: &KernelLowerer<'_>,
    callee: Option<zed_resolve::DefId>,
) -> Vec<ExprId> {
    let Some(def_id) = callee else {
        return Vec::new();
    };
    let Some(info) = ctx.func_infos.get(&def_id) else {
        return Vec::new();
    };
    info.params
        .iter()
        .skip(1)
        .filter_map(|p| p.default)
        .collect()
}

/// Finishes `zed-kernel` lowering of `Expr::StringInterp` identically to
/// `"a" ++ Utf8String(e1) ++ "b" ++ Utf8String(e2) ++ "c"`.
pub(crate) fn finish_kernel_string_interp(
    ctx: &mut KernelLowerer<'_>,
    step: KInterpStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let KInterpStep {
        eid,
        parts,
        total_terms,
        span,
    } = step;
    let raw_terms = drain_terms(vals, total_terms);
    let plans = ctx.typed.interp_holes(eid).unwrap_or(&[]);
    let mut cursor = 0usize;
    let mut hole_idx = 0usize;
    let mut acc: Option<TermId> = None;

    for part in &parts {
        let piece = match *part {
            StringPart::Literal(sym) => {
                let text = ctx.interner.resolve(sym).unwrap_or("").to_owned();
                ctx.arena.alloc_spanned(Term::Lit(Value::Str(text)), span)
            }
            StringPart::Hole(h) => {
                let plan = plans.get(hole_idx);
                hole_idx += 1;
                let hole_span = ctx.ast.expr_span(h).unwrap_or(span);
                let hole_ty = ctx.typed.expr_type(h);
                let callee = plan.and_then(|p| p.callee);
                let bubble = plan.map_or(AtomBubblePolicy::None, |p| p.bubble.clone());
                lower_kernel_hole_conv(
                    ctx,
                    callee,
                    hole_ty,
                    bubble,
                    &raw_terms,
                    &mut cursor,
                    hole_span,
                )?
            }
        };
        acc = Some(match acc {
            None => piece,
            Some(prev) => ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::Concat,
                    args: vec![prev, piece],
                },
                span,
            ),
        });
    }
    let out = match acc {
        Some(v) => v,
        None => ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Str(String::new())), span),
    };
    vals.push(out);
    Ok(())
}

fn lower_kernel_hole_conv(
    ctx: &mut KernelLowerer<'_>,
    callee: Option<zed_resolve::DefId>,
    hole_ty: Option<zed_types::TypeId>,
    bubble: AtomBubblePolicy,
    raw_terms: &[TermId],
    cursor: &mut usize,
    hole_span: Span,
) -> Result<TermId, ElabError> {
    if let Some(def_id) = callee {
        let is_prelude = ctx
            .resolved
            .def(def_id)
            .is_some_and(|d| matches!(d.kind, DefKind::Prelude { is_func: true }));
        if is_prelude {
            let term = raw_terms.get(*cursor).copied().unwrap_or(TermId(0));
            *cursor += 1;
            let kind = classify_prelude_cast(&ctx.typed.arena, "Utf8String", hole_ty)
                .unwrap_or(crate::elab::lower_cast::PreludeCastKind::Identity);
            let bubbles = [bubble];
            return wrap_kcall_atom_bubbles(
                ctx,
                vec![term],
                Some(&bubbles),
                hole_span,
                |c, args| Ok(emit_kernel_prelude_cast(c, kind, args[0], hole_span)),
            );
        }
        if !is_prelude {
            let sym = def_sym(def_id);
            let argc = ctx.func_infos.get(&def_id).map_or(1, |info| {
                1 + info
                    .params
                    .iter()
                    .skip(1)
                    .filter(|p| p.default.is_some())
                    .count()
            });
            let end = (*cursor + argc).min(raw_terms.len());
            let args = raw_terms[*cursor..end].to_vec();
            *cursor = end;
            let bubbles = [bubble];
            return wrap_kcall_atom_bubbles(
                ctx,
                args,
                Some(&bubbles),
                hole_span,
                |c, call_args| {
                    let fn_ref = c.arena.alloc_spanned(Term::Var(sym), hole_span);
                    Ok(c.arena.alloc_spanned(
                        Term::App {
                            callee: fn_ref,
                            args: call_args,
                        },
                        hole_span,
                    ))
                },
            );
        }
    }
    let term = raw_terms.get(*cursor).copied().unwrap_or(TermId(0));
    *cursor += 1;
    Ok(term)
}

#[cfg(test)]
mod d1_cov_interp {
    use super::*;
    #[test]
    fn d1_kernel_hole_conv_prelude_passthrough() {
        let mut i = zed_intern::Interner::new();
        let (p, r, t, _) =
            crate::elaborate_module_source(zed_span::FileId(0), "main() -> int = 1;", &mut i)
                .expect("elab");
        let mut kctx = KernelLowerer::new(&p.arena, &r, &t, &i);
        let pdef = (0..r.defs.len())
            .map(|i| zed_resolve::DefId(i as u32))
            .find(|&d| {
                r.def(d)
                    .is_some_and(|x| matches!(x.kind, DefKind::Prelude { is_func: true }))
            });
        let mut cur = 0usize;
        assert!(
            lower_kernel_hole_conv(
                &mut kctx,
                pdef,
                Some(t.arena.str_ty),
                AtomBubblePolicy::None,
                &[TermId(0)],
                &mut cur,
                Span::synthetic()
            )
            .is_ok()
        );
    }
}
