//! Call, overload, UFCS, prelude, and pattern-binding helpers for [`ZirLowerer`].

use zed_intern::SymId;
use zed_resolve::DefKind;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Expr, ExprId};
use zed_zir::{ApplyTarget, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::atom_bubble::{AtomBubblePolicy, prelude_arg_flags};
use crate::elab::block_elab::stdio_push::{emit_if_gamma_with_ports, inherit_parent_port_states};
use crate::elab::corpus_helpers::emit_zir_atom_wrap;
use crate::elab::lower_call_args::{enter_zir_two_phase_call, raw_arg_sources};
use crate::elab::lower_cast::{PreludeCallMeta, classify_prelude_cast, resolve_arg_source_type};
use crate::elab::lower_expr_record::{emit_atom_bubble_pred, enter_struct_ctor};
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_intrinsic::try_enter_target_has_intrinsic_zir;
use crate::elab::lower_overload_val::eval_pun_source;
use crate::elab::lower_ports::emit_prelude_call;
use crate::elab::{ArgSource, ElabError};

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
    if let Some(r) = crate::lemma_refines::try_enter_lemma_zir(ctx, call_id, callee, span, work) {
        return r;
    }
    if let Some(r) =
        crate::elab::lower_ad::try_enter_ad_call(ctx, call_id, ret_fact.clone(), span, work)
    {
        return r;
    }
    let is_atom = match ctx.ast.expr(callee) {
        Some(Expr::Atom(tag)) => Some(*tag),
        _ => None,
    };
    if is_atom.is_none() && ctx.typed.selected_call(call_id).is_some() {
        return enter_selected_call(ctx, call_id, None, args, ret_fact, span, work);
    }
    let kind = is_atom.map_or(CallFinishKind::Indirect, CallFinishKind::AtomWrap);
    let sources = raw_arg_sources(call_id, 0, args);
    push_selected_call(ctx, call_id, kind, sources, ret_fact, span, work);
    if is_atom.is_none() {
        work.push(LowerStep::EnterExpr(callee));
    }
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
    enter_selected_call_with_recv(
        ctx,
        call_id,
        receiver.map(ArgSource::Expr),
        args,
        ret_fact,
        span,
        work,
    )
}

pub(crate) fn enter_selected_call_with_recv(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    receiver: Option<ArgSource>,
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
        let (params, is_method, kind) = (
            meta.ast_params.clone(),
            meta.is_method,
            CallFinishKind::Direct(meta.func_id),
        );
        enter_zir_two_phase_call(
            ctx, call_id, kind, params, is_method, arg_offset, receiver, args, ret_fact, span, work,
        );
        return Ok(());
    }
    if let Some(&callee_val) = ctx.def_values.get(&def_id) {
        if let Some(params) = ctx.local_fn_params.get(&def_id).cloned() {
            let k = CallFinishKind::LocalClosure(callee_val, false);
            let is_method = ctx.local_method_defs.contains(&def_id);
            enter_zir_two_phase_call(
                ctx, call_id, k, params, is_method, arg_offset, receiver, args, ret_fact, span,
                work,
            );
        } else {
            let k = CallFinishKind::LocalClosure(callee_val, true);
            let ordered = raw_arg_sources(call_id, arg_offset, args);
            push_selected_call(ctx, call_id, k, ordered, ret_fact, span, work);
        }
        return Ok(());
    }
    if let Some(info) = ctx.resolved.def(def_id)
        && matches!(info.kind, DefKind::Prelude { is_func: true })
    {
        let mut sources = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some(recv) = receiver {
            sources.push(recv);
        }
        sources.extend(raw_arg_sources(call_id, arg_offset, args));
        let first_ty = sources
            .first()
            .and_then(|s| resolve_arg_source_type(ctx.typed, ctx.resolved, s));
        let name_text = ctx.interner.resolve(info.name).unwrap_or("");
        let (arg_is_str, _) = prelude_arg_flags(&ctx.typed.arena, name_text, first_ty);
        let cast_kind = classify_prelude_cast(&ctx.typed.arena, name_text, first_ty);
        let kind = CallFinishKind::Prelude {
            name: info.name,
            meta: PreludeCallMeta {
                arg_is_str,
                cast_kind,
                arg_ty: first_ty,
            },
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
        ArgSource::PreEvalZir(v, _) => {
            vals.push(v);
            Ok(())
        }
        ArgSource::PreEvalKernel(_, _) => Ok(()),
        ArgSource::Pun { sym, span, site } => eval_pun_source(ctx, sym, span, site, work, vals),
    }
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
    finish_call_with_args(ctx, call_id, kind, args, None, ret_fact, span, vals)
}

#[expect(
    clippy::too_many_arguments,
    reason = "call finalizer threads lowerer, call site, kind, args, optional bubble override, return fact, span, and value stack"
)]
pub(crate) fn finish_call_with_args(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    kind: CallFinishKind,
    args: Vec<ValueId>,
    bubbles_override: Option<&[AtomBubblePolicy]>,
    ret_fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let bubbles = bubbles_override.or_else(|| ctx.typed.call_arg_bubbles(call_id));
    let out_res: Result<ValueId, ElabError> = match kind {
        CallFinishKind::Direct(fid) => {
            let eff = crate::elab::lower_linalg::maybe_specialize_linalg_call(
                ctx, call_id, fid, &ret_fact, span,
            );
            emit_guarded_call(ctx, &args, bubbles, &ret_fact, span, &mut |c| {
                Ok(c.emit_apply(
                    c.cur_region,
                    ApplyTarget::Direct(eff),
                    &args,
                    &ret_fact,
                    span,
                ))
            })
        }
        CallFinishKind::LocalClosure(callee, use_perm) => {
            let perm = use_perm
                .then_some(ctx.typed.indirect_call_arg_order(call_id))
                .flatten();
            emit_indirect_call(ctx, callee, &args, perm, bubbles, &ret_fact, span)
        }
        CallFinishKind::Indirect => {
            let callee = pop_val(vals);
            let perm = ctx.typed.indirect_call_arg_order(call_id);
            emit_indirect_call(ctx, callee, &args, perm, bubbles, &ret_fact, span)
        }
        CallFinishKind::TargetHasIntrinsic(id) => Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::TargetHasIntrinsic(id),
            &[],
            ret_fact,
            span,
        )),
        CallFinishKind::ErasedLemma => Ok(ctx.emit_const(
            ctx.cur_region,
            zed_zir::ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            span,
        )),
        CallFinishKind::AdCall(ad) => {
            crate::elab::lower_ad::finish_ad_call(ctx, *ad, &args, &ret_fact, span)
        }
        CallFinishKind::AtomWrap(tag) => {
            Ok(emit_zir_atom_wrap(ctx, call_id, tag, &args, ret_fact, span))
        }
        CallFinishKind::Prelude { name, meta } => {
            emit_guarded_call(ctx, &args, bubbles, &ret_fact, span, &mut |c| {
                emit_prelude_call(
                    c,
                    name,
                    meta.arg_is_str,
                    meta.cast_kind,
                    meta.arg_ty,
                    &args,
                    ret_fact.clone(),
                    span,
                )
            })
        }
    };
    vals.push(out_res?);
    Ok(())
}

fn emit_indirect_call(
    ctx: &mut ZirLowerer<'_>,
    callee: ValueId,
    args: &[ValueId],
    perm: Option<&[usize]>,
    bubbles: Option<&[AtomBubblePolicy]>,
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let written_b = crate::elab::call_reorder::reorder_bubbles_to_written(perm, bubbles);
    let b_slice = written_b.as_deref().or(bubbles);
    let slot_args = crate::elab::call_reorder::reorder_zir_vals(perm, args.to_vec());
    emit_guarded_call(ctx, args, b_slice, ret_fact, span, &mut |c| {
        let mut inputs = Vec::with_capacity(slot_args.len() + 1);
        inputs.push(callee);
        inputs.extend_from_slice(&slot_args);
        Ok(c.emit_apply(c.cur_region, ApplyTarget::Indirect, &inputs, ret_fact, span))
    })
}

pub(crate) fn emit_guarded_call(
    ctx: &mut ZirLowerer<'_>,
    args: &[ValueId],
    bubbles: Option<&[AtomBubblePolicy]>,
    ret_fact: &EdgeFact,
    span: Span,
    emit_inner: &mut dyn FnMut(&mut ZirLowerer<'_>) -> Result<ValueId, ElabError>,
) -> Result<ValueId, ElabError> {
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
        let parent = ctx.cur_region;
        let is_bad = emit_atom_bubble_pred(ctx, val, policy, span);
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        inherit_parent_port_states(ctx, parent, ok_br);
        inherit_parent_port_states(ctx, parent, err_br);
        ctx.set_region_results(err_br, &[val]);
        frames.push((parent, is_bad, ok_br, err_br));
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
        inner = emit_if_gamma_with_ports(ctx, parent, is_bad, ok_br, err_br, gamma_fact, span);
    }
    ctx.cur_region = saved;
    Ok(inner)
}

pub(crate) fn bind_targets(
    ctx: &mut ZirLowerer<'_>,
    targets: &[BindTarget],
    val: ValueId,
    span: Span,
) {
    for (i, target) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *target
            && let Some(&def_id) = ctx.binder_defs.get(&(sym, span))
        {
            let v = if targets.len() == 1 {
                val
            } else {
                let idx = u32::try_from(i).unwrap_or(u32::MAX);
                let ef = ctx.def_fact(def_id);
                ctx.emit_prim(ctx.cur_region, PrimOp::TupleGet(idx), &[val], ef, span)
            };
            ctx.bind_local(def_id, Some(sym), v);
        }
    }
}
