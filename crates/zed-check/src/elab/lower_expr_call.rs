//! Call, overload, UFCS, prelude, and pattern-binding helpers for [`ZirLowerer`].

use std::collections::BTreeSet;

use zed_intern::SymId;
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Expr, ExprId};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::atom_bubble::{AtomBubblePolicy, prelude_arg_flags};
use crate::elab::lower_expr_record::{emit_atom_bubble_pred, enter_struct_ctor};
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_intrinsic::try_enter_target_has_intrinsic_zir;
use crate::elab::{ArgSource, ElabError, match_call_args_at};
use crate::infer_step::PunSite;

pub(crate) fn enter_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if let Some(r) = try_enter_target_has_intrinsic_zir(ctx, call_id, callee, args, span, work) {
        return r;
    }
    if let Some(Expr::Atom(tag)) = ctx.ast.expr(callee) {
        let sources = raw_arg_sources(call_id, 0, args);
        work.push(LowerStep::FinishCall {
            call_id,
            kind: CallFinishKind::AtomWrap(*tag),
            arg_count: sources.len(),
            ret_fact,
            span,
        });
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for src in sources.into_iter().rev() {
            work.push(LowerStep::EvalArg(src));
        }
        return Ok(());
    }
    if ctx.typed.selected_call(call_id).is_some() {
        return enter_selected_call(ctx, call_id, None, args, ret_fact, span, work);
    }
    let sources = raw_arg_sources(call_id, 0, args);
    work.push(LowerStep::FinishCall {
        call_id,
        kind: CallFinishKind::Indirect,
        arg_count: sources.len(),
        ret_fact,
        span,
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    work.push(LowerStep::EnterExpr(callee));
    Ok(())
}

pub(crate) fn enter_selected_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    receiver: Option<ExprId>,
    args: &[CallArg],
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let def_id = ctx
        .typed
        .selected_call(call_id)
        .ok_or(ElabError::UnresolvedBinding {
            name: SymId(0),
            span,
        })?;
    if ctx.typed.struct_info(def_id).is_some() {
        return enter_struct_ctor(ctx, call_id, def_id, args, ret_fact, span, work);
    }
    let arg_offset =
        usize::from(receiver.is_some() && matches!(ctx.ast.expr(call_id), Some(Expr::Call { .. })));
    if let Some(meta) = ctx.func_meta.get(&def_id) {
        let ordered = match_call_args_at(
            Some(call_id),
            arg_offset,
            &meta.ast_params,
            meta.is_method,
            receiver,
            args,
        );
        let kind = CallFinishKind::Direct(meta.func_id);
        push_selected_call(ctx, call_id, kind, ordered, ret_fact, span, work);
        return Ok(());
    }
    if let Some(&callee_val) = ctx.def_values.get(&def_id) {
        let ordered = match ctx.local_fn_params.get(&def_id) {
            Some(params) => {
                match_call_args_at(Some(call_id), arg_offset, params, false, receiver, args)
            }
            None => raw_arg_sources(call_id, arg_offset, args),
        };
        let kind = CallFinishKind::LocalClosure(callee_val);
        push_selected_call(ctx, call_id, kind, ordered, ret_fact, span, work);
        return Ok(());
    }
    if let Some(info) = ctx.resolved.def(def_id)
        && matches!(info.kind, DefKind::Prelude { is_func: true })
    {
        let mut sources = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some(recv) = receiver {
            sources.push(ArgSource::Expr(recv));
        }
        sources.extend(raw_arg_sources(call_id, arg_offset, args));
        let first_ty = sources.first().and_then(|s| arg_source_type(ctx, s));
        let name_text = ctx.interner.resolve(info.name).unwrap_or("");
        let (arg_is_str, identity_ok) = prelude_arg_flags(&ctx.typed.arena, name_text, first_ty);
        let kind = CallFinishKind::Prelude {
            name: info.name,
            arg_is_str,
            identity_ok,
        };
        push_selected_call(ctx, call_id, kind, sources, ret_fact, span, work);
        return Ok(());
    }
    Err(ElabError::UnresolvedBinding {
        name: SymId(0),
        span,
    })
}

fn push_selected_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    kind: CallFinishKind,
    ordered: Vec<ArgSource>,
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) {
    work.push(LowerStep::FinishCall {
        call_id,
        kind,
        arg_count: ordered.len(),
        ret_fact,
        span,
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in ordered.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
}

fn arg_source_type(ctx: &ZirLowerer<'_>, src: &ArgSource) -> Option<zed_types::TypeId> {
    match *src {
        ArgSource::Expr(eid) | ArgSource::Default(eid) => ctx.typed.expr_type(eid),
        ArgSource::Pun { .. } => None,
    }
}

pub(crate) fn eval_arg_source(
    ctx: &mut ZirLowerer<'_>,
    src: ArgSource,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match src {
        ArgSource::Expr(e) | ArgSource::Default(e) => {
            work.push(LowerStep::EnterExpr(e));
            Ok(())
        }
        ArgSource::Pun { sym, span, site } => eval_pun_source(ctx, sym, span, site, work, vals),
    }
}

fn eval_pun_source(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    span: Span,
    site: Option<PunSite>,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let sel = site.and_then(|st| ctx.typed.selected_pun_entry(st));
    let target = match sel {
        Some(Some(d)) => Some(d),
        Some(None) => None,
        None => ctx
            .scope_syms
            .get(&sym)
            .or_else(|| ctx.top_syms.get(&sym))
            .copied(),
    };
    if sel == Some(None) || target.is_some_and(|d| ctx.overload_alias_defs.contains(&d)) {
        return Err(ElabError::UnsupportedExpr {
            kind: "multi-arm overload value",
            span,
        });
    }
    if let Some(def_id) = target {
        if let Some(&val) = ctx.def_values.get(&def_id) {
            vals.push(val);
            return Ok(());
        }
        if let Some(tb) = ctx.top_binds.get(&def_id).cloned() {
            work.push(LowerStep::FinishTopBind {
                def_id,
                tuple_slot: tb.tuple_slot,
                fact: tb.fact,
                span: tb.span,
            });
            work.push(LowerStep::EnterExpr(tb.value_expr));
            return Ok(());
        }
        if let Some(&fid) = ctx.func_ids.get(def_id) {
            let lam = eta_wrap_func(ctx, def_id, fid, span)?;
            vals.push(lam);
            return Ok(());
        }
    }
    Err(ElabError::UnresolvedBinding { name: sym, span })
}

pub(crate) fn finish_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    kind: CallFinishKind,
    arg_count: usize,
    ret_fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let args = drain_vals(vals, arg_count);
    let bubbles = ctx.typed.call_arg_bubbles(call_id);
    let out = match kind {
        CallFinishKind::Direct(fid) => {
            emit_guarded_call(ctx, &args, bubbles, &ret_fact, span, |c| {
                Ok(c.emit_apply(
                    c.cur_region,
                    ApplyTarget::Direct(fid),
                    &args,
                    &ret_fact,
                    span,
                ))
            })?
        }
        CallFinishKind::LocalClosure(callee) => {
            emit_indirect_call(ctx, callee, &args, bubbles, &ret_fact, span)?
        }
        CallFinishKind::Indirect => {
            let callee = pop_val(vals);
            emit_indirect_call(ctx, callee, &args, bubbles, &ret_fact, span)?
        }
        CallFinishKind::TargetHasIntrinsic(id) => ctx.emit_prim(
            ctx.cur_region,
            PrimOp::TargetHasIntrinsic(id),
            &[],
            ret_fact,
            span,
        ),
        CallFinishKind::AtomWrap(tag) => {
            if args.is_empty() {
                ctx.emit_const(ctx.cur_region, ConstVal::Atom(tag), ret_fact, span)
            } else {
                ctx.emit_prim(ctx.cur_region, PrimOp::AtomWrap(tag), &args, ret_fact, span)
            }
        }
        CallFinishKind::Prelude {
            name,
            arg_is_str,
            identity_ok,
        } => emit_guarded_call(ctx, &args, bubbles, &ret_fact, span, |c| {
            emit_prelude_call(
                c,
                name,
                arg_is_str,
                identity_ok,
                &args,
                ret_fact.clone(),
                span,
            )
        })?,
    };
    vals.push(out);
    Ok(())
}

fn emit_indirect_call(
    ctx: &mut ZirLowerer<'_>,
    callee: ValueId,
    args: &[ValueId],
    bubbles: Option<&[AtomBubblePolicy]>,
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    emit_guarded_call(ctx, args, bubbles, ret_fact, span, |c| {
        let mut inputs = Vec::with_capacity(args.len() + 1);
        inputs.push(callee);
        inputs.extend_from_slice(args);
        Ok(c.emit_apply(c.cur_region, ApplyTarget::Indirect, &inputs, ret_fact, span))
    })
}

pub(crate) fn emit_guarded_call<F>(
    ctx: &mut ZirLowerer<'_>,
    args: &[ValueId],
    bubbles: Option<&[AtomBubblePolicy]>,
    ret_fact: &EdgeFact,
    span: Span,
    emit_inner: F,
) -> Result<ValueId, ElabError>
where
    F: FnOnce(&mut ZirLowerer<'_>) -> Result<ValueId, ElabError>,
{
    let Some(policies) = bubbles else {
        return emit_inner(ctx);
    };
    let saved = ctx.cur_region;
    let mut frames: Vec<(RegionId, ValueId, RegionId, RegionId)> = Vec::new();
    let mut guaranteed_err: Option<ValueId> = None;
    for (&val, policy) in args.iter().zip(policies.iter()) {
        if policy.is_none() {
            continue;
        }
        if matches!(
            ctx.builder.module().edge_fact(val).map(|f| &f.ty),
            Some(ZirType::Atom(Some(tag))) if policy.should_bubble_tag(*tag)
        ) {
            guaranteed_err = Some(val);
            break;
        }
        let is_bad = emit_atom_bubble_pred(ctx, val, policy, span);
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(err_br, &[val]);
        frames.push((ctx.cur_region, is_bad, ok_br, err_br));
        ctx.cur_region = ok_br;
    }
    let mut inner = match guaranteed_err {
        Some(v) => v,
        None => emit_inner(ctx)?,
    };
    let gamma_fact = if ret_fact.value_repr() == zed_zir::ValueRepr::Mixed {
        ret_fact
    } else {
        &EdgeFact::unknown()
    };
    while let Some((parent, is_bad, ok_br, err_br)) = frames.pop() {
        ctx.set_region_results(ok_br, &[inner]);
        ctx.cur_region = parent;
        inner = ctx.emit_gamma(parent, is_bad, &[], &[ok_br, err_br], gamma_fact, span);
    }
    ctx.cur_region = saved;
    Ok(inner)
}

fn emit_prelude_call(
    ctx: &mut ZirLowerer<'_>,
    name: SymId,
    arg_is_str: bool,
    identity_ok: bool,
    args: &[ValueId],
    ret_fact: EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let text = ctx.interner.resolve(name).unwrap_or("");
    match (text, args) {
        ("abs", [x]) => Ok(ctx.emit_prim(ctx.cur_region, PrimOp::Abs, &[*x], ret_fact, span)),
        ("from_codepoint" | "str_from_bytes", [x]) => {
            let op = if text == "from_codepoint" {
                PrimOp::StrFromCodepoint
            } else {
                PrimOp::StrFromBytes
            };
            Ok(ctx.emit_prim(ctx.cur_region, op, &[*x], ret_fact, span))
        }
        ("bitXor" | "bitAnd" | "bitOr" | "shl" | "shr", [a, b]) => {
            let op = match text {
                "bitXor" => PrimOp::BitXor,
                "bitAnd" => PrimOp::BitAnd,
                "bitOr" => PrimOp::BitOr,
                "shl" => PrimOp::Shl,
                _ => PrimOp::Shr,
            };
            Ok(ctx.emit_prim(ctx.cur_region, op, &[*a, *b], ret_fact, span))
        }
        ("len", [x]) if arg_is_str => {
            Ok(ctx.emit_prim(ctx.cur_region, PrimOp::StrLen, &[*x], ret_fact, span))
        }
        ("int" | "f64" | "f32" | "Utf8String", [x]) if identity_ok => Ok(*x),
        ("print" | "println" | "eprint" | "eprintln", [_])
            if !ctx.typed.blocks.block_forms.is_empty() =>
        {
            let uf = EdgeFact::typed(ZirType::Unit);
            Ok(ctx.emit_const(ctx.cur_region, ConstVal::Unit, uf, span))
        }
        ("min" | "max", [a, b]) => {
            let op = if text == "min" {
                PrimOp::Lt
            } else {
                PrimOp::Gt
            };
            let r = ctx.cur_region;
            let pred = ctx.emit_prim(r, op, &[*a, *b], EdgeFact::typed(ZirType::Bool), span);
            let (br_f, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(br_f, &[*b]);
            let (br_t, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(br_t, &[*a]);
            Ok(ctx.emit_gamma(r, pred, &[], &[br_f, br_t], &ret_fact, span))
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported prelude function",
            span,
        }),
    }
}

pub(crate) fn eta_wrap_func(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    fid: FuncId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let (param_facts, ret_fact) = {
        let Some(meta) = ctx.func_meta.get(&def_id) else {
            return Err(ElabError::UnresolvedBinding {
                name: SymId(0),
                span,
            });
        };
        (meta.param_facts.clone(), meta.ret_fact.clone())
    };
    let specs: Vec<ParamSpec> = param_facts.iter().cloned().map(ParamSpec::new).collect();
    let (lam_rid, p_vids) = ctx.create_region(RegionKind::Lambda, &specs);
    let out = ctx.emit_apply(lam_rid, ApplyTarget::Direct(fid), &p_vids, &ret_fact, span);
    ctx.set_region_results(lam_rid, &[out]);
    let fn_fact = EdgeFact::typed(ZirType::Function {
        params: param_facts.into_iter().map(|f| f.ty).collect(),
        results: vec![ret_fact.ty],
    });
    let p_cnt = u32::try_from(p_vids.len()).unwrap_or(u32::MAX);
    Ok(ctx.emit_lambda(ctx.cur_region, lam_rid, p_cnt, 1, &[], fn_fact, span))
}

pub(crate) fn bind_targets(
    ctx: &mut ZirLowerer<'_>,
    targets: &[BindTarget],
    val: ValueId,
    span: Span,
) {
    if targets.len() == 1 {
        if let BindTarget::Name(sym) = targets[0]
            && let Some(&def_id) = ctx.binder_defs.get(&(sym, span))
        {
            ctx.bind_local(def_id, Some(sym), val);
        }
        return;
    }
    for (i, target) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *target
            && let Some(&def_id) = ctx.binder_defs.get(&(sym, span))
        {
            let ef = ctx.def_fact(def_id);
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let elem = ctx.emit_prim(ctx.cur_region, PrimOp::TupleGet(idx), &[val], ef, span);
            ctx.bind_local(def_id, Some(sym), elem);
        }
    }
}

pub(crate) fn collect_pat_atoms(seen: &mut BTreeSet<SymId>, tags: &[SymId]) -> Vec<SymId> {
    tags.iter().copied().filter(|t| seen.insert(*t)).collect()
}

fn raw_arg_sources(call_id: ExprId, arg_offset: usize, args: &[CallArg]) -> Vec<ArgSource> {
    args.iter()
        .enumerate()
        .filter_map(|(i, a)| {
            a.value.map(ArgSource::Expr).or_else(|| {
                let idx = u32::try_from(i + arg_offset).unwrap_or(u32::MAX);
                a.label.map(|sym| ArgSource::Pun {
                    sym,
                    span: a.span,
                    site: Some(PunSite::CallArg(call_id, idx)),
                })
            })
        })
        .collect()
}
