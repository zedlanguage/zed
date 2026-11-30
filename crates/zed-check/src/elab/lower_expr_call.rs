//! Call, overload, UFCS, prelude, and pattern-binding helpers for [`ZirLowerer`].

use std::collections::BTreeSet;

use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Expr, ExprId, Pat, PatId};
use zed_types::is_subtype;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ParamSpec, PrimOp, RegionKind, ValueId, ZirType,
};

use crate::elab::lower_expr_record::enter_struct_ctor;
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::{ArgSource, ElabError, match_call_args};

pub(crate) fn enter_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if let Some(Expr::Atom(tag)) = ctx.ast.expr(callee) {
        let sources = raw_arg_sources(args);
        work.push(LowerStep::FinishCall {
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
    let sources = raw_arg_sources(args);
    work.push(LowerStep::FinishCall {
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
    if let Some(meta) = ctx.func_meta.get(&def_id) {
        let fid = meta.func_id;
        let ordered = match_call_args(&meta.ast_params, meta.is_method, receiver, args);
        work.push(LowerStep::FinishCall {
            kind: CallFinishKind::Direct(fid),
            arg_count: ordered.len(),
            ret_fact,
            span,
        });
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for src in ordered.into_iter().rev() {
            work.push(LowerStep::EvalArg(src));
        }
        return Ok(());
    }
    if let Some(info) = ctx.resolved.def(def_id)
        && matches!(info.kind, DefKind::Prelude { is_func: true })
    {
        let mut sources = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some(recv) = receiver {
            sources.push(ArgSource::Expr(recv));
        }
        sources.extend(raw_arg_sources(args));
        let first_ty = sources.first().and_then(|s| arg_source_type(ctx, s));
        let arg_is_str = first_ty.is_some_and(|t| {
            is_subtype(&ctx.typed.arena, t, ctx.typed.arena.str_ty).unwrap_or(false)
                || is_subtype(&ctx.typed.arena, t, ctx.typed.arena.bytes_ty).unwrap_or(false)
        });
        let name_text = ctx.interner.resolve(info.name).unwrap_or("");
        let identity_ok = first_ty.is_some_and(|t| match name_text {
            "int" => is_subtype(&ctx.typed.arena, t, ctx.typed.arena.int_ty).unwrap_or(false),
            "f64" => is_subtype(&ctx.typed.arena, t, ctx.typed.arena.f64_ty).unwrap_or(false),
            "f32" => is_subtype(&ctx.typed.arena, t, ctx.typed.arena.f32_ty).unwrap_or(false),
            _ => false,
        });
        work.push(LowerStep::FinishCall {
            kind: CallFinishKind::Prelude {
                name: info.name,
                arg_is_str,
                identity_ok,
            },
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
    Err(ElabError::UnresolvedBinding {
        name: SymId(0),
        span,
    })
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
        ArgSource::Pun { sym, span } => {
            if let Some(&def_id) = ctx.scope_syms.get(&sym)
                && let Some(&val) = ctx.def_values.get(&def_id)
            {
                vals.push(val);
                return Ok(());
            }
            if let Some(&def_id) = ctx.top_syms.get(&sym) {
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
    }
}

pub(crate) fn finish_call(
    ctx: &mut ZirLowerer<'_>,
    kind: CallFinishKind,
    arg_count: usize,
    ret_fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let args = drain_vals(vals, arg_count);
    let out = match kind {
        CallFinishKind::Direct(fid) => ctx.emit_apply(
            ctx.cur_region,
            ApplyTarget::Direct(fid),
            &args,
            &ret_fact,
            span,
        ),
        CallFinishKind::Indirect => {
            let callee = pop_val(vals);
            let mut inputs = Vec::with_capacity(args.len() + 1);
            inputs.push(callee);
            inputs.extend_from_slice(&args);
            ctx.emit_apply(
                ctx.cur_region,
                ApplyTarget::Indirect,
                &inputs,
                &ret_fact,
                span,
            )
        }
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
        } => emit_prelude_call(ctx, name, arg_is_str, identity_ok, &args, ret_fact, span)?,
    };
    vals.push(out);
    Ok(())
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
        ("len", [x]) if arg_is_str => {
            Ok(ctx.emit_prim(ctx.cur_region, PrimOp::ArrayLen, &[*x], ret_fact, span))
        }
        ("int" | "f64" | "f32", [x]) if identity_ok => Ok(*x),
        ("min" | "max", [a, b]) => {
            let op = if text == "min" {
                PrimOp::Lt
            } else {
                PrimOp::Gt
            };
            let pred = ctx.emit_prim(
                ctx.cur_region,
                op,
                &[*a, *b],
                EdgeFact::typed(ZirType::Bool),
                span,
            );
            let (br_false, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(br_false, &[*b]);
            let (br_true, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(br_true, &[*a]);
            Ok(ctx.emit_gamma(
                ctx.cur_region,
                pred,
                &[],
                &[br_false, br_true],
                &ret_fact,
                span,
            ))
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
    let mut out = Vec::new();
    for &t in tags {
        if seen.insert(t) {
            out.push(t);
        }
    }
    out
}

pub(crate) fn bind_pat_value(ctx: &mut ZirLowerer<'_>, pid: PatId, val: ValueId, span: Span) {
    let mut stack = vec![(pid, val)];
    while let Some((cur_pid, cur_val)) = stack.pop() {
        let Some(pat) = ctx.ast.pat(cur_pid).cloned() else {
            continue;
        };
        match pat {
            Pat::Name(sym) => {
                if let Some(Resolution::Single(def_id)) = ctx.resolved.pat_resolution(cur_pid) {
                    ctx.bind_local(*def_id, Some(sym), cur_val);
                }
            }
            Pat::Tuple(items) => {
                for (i, &sub) in items.iter().enumerate() {
                    let idx = u32::try_from(i).unwrap_or(u32::MAX);
                    let elem = ctx.emit_prim(
                        ctx.cur_region,
                        PrimOp::TupleGet(idx),
                        &[cur_val],
                        EdgeFact::unknown(),
                        span,
                    );
                    stack.push((sub, elem));
                }
            }
            Pat::Atom { positional, .. } if !positional.is_empty() => {
                let pay = ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::AtomPayload,
                    &[cur_val],
                    EdgeFact::unknown(),
                    span,
                );
                if positional.len() == 1 {
                    stack.push((positional[0], pay));
                } else {
                    for (i, &sub) in positional.iter().enumerate() {
                        let idx = u32::try_from(i).unwrap_or(u32::MAX);
                        let elem = ctx.emit_prim(
                            ctx.cur_region,
                            PrimOp::TupleGet(idx),
                            &[pay],
                            EdgeFact::unknown(),
                            span,
                        );
                        stack.push((sub, elem));
                    }
                }
            }
            _ => {}
        }
    }
}

fn raw_arg_sources(args: &[CallArg]) -> Vec<ArgSource> {
    args.iter()
        .filter_map(|a| {
            if let Some(e) = a.value {
                Some(ArgSource::Expr(e))
            } else {
                a.label.map(|sym| ArgSource::Pun { sym, span: a.span })
            }
        })
        .collect()
}
