//! ZIR lowering for `R3-02a/keypaths` runtime keypath provenance queries
//! (`::keypath`, `::origin`, `origin.show`, `origin.keypath`, `::keypaths`,
//! `::names`, `keypaths(...)`, `keypath_shard(...)`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_zir::{
    ConstVal, EdgeFact, KeyPath, LineageTransform, OriginDescriptor, PrimOp, ValueId, ValueKeyPath,
    ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_remap::RemapStep;
use crate::keypath_check::{KeypathQuery, KeypathStepAst};

/// Completion frame for keypath provenance ZIR lowering.
pub(crate) struct KeypathZirStep {
    pub(crate) query: KeypathQuery,
    pub(crate) eval_count: usize,
    pub(crate) fact: EdgeFact,
    pub(crate) span: Span,
}

/// Schedules ZIR lowering for a checked [`KeypathQuery`] expression.
pub(crate) fn enter_zir_keypath(
    ctx: &mut ZirLowerer<'_>,
    query: KeypathQuery,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if let KeypathQuery::LevelNames(names) = query {
        let out = emit_level_names_tuple(ctx, &names, fact, span);
        vals.push(out);
        return Ok(());
    }
    let exprs = collect_query_exprs(&query);
    let eval_count = exprs.len();
    work.push(LowerStep::Remap(Box::new(RemapStep::Keypath(
        KeypathZirStep {
            query,
            eval_count,
            fact,
            span,
        },
    ))));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for eid in exprs.into_iter().rev() {
        work.push(LowerStep::EnterExpr(eid));
    }
    Ok(())
}

/// Completes a [`KeypathZirStep`] frame and emits the corresponding `PrimOp::Keypath*`
/// (plus attaching `ValueKeyPath` metadata to `ZirModule::keypaths`).
pub(crate) fn run_zir_keypath_step(
    ctx: &mut ZirLowerer<'_>,
    step: KeypathZirStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let span = step.span;
    let out = match step.query {
        KeypathQuery::Show { steps, .. } => {
            let mut evals = drain_vals(vals, step.eval_count).into_iter();
            let target = evals.next().unwrap_or(ValueId(0));
            let mut args = Vec::with_capacity(1 + steps.len() * 2);
            args.push(target);
            push_step_args_zir(ctx, &steps, &mut evals, &mut args, span);
            ctx.emit_prim(ctx.cur_region, PrimOp::KeypathShow, &args, step.fact, span)
        }
        KeypathQuery::Origin {
            anchor,
            kind,
            steps,
            ..
        } => emit_zir_origin(ctx, vals, step.eval_count, anchor, kind, &steps, span),
        KeypathQuery::OriginShow(_) => {
            let recv = pop_val(vals);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::KeypathOriginShow,
                &[recv],
                step.fact,
                span,
            )
        }
        KeypathQuery::OriginKeypath(_) => {
            let recv = pop_val(vals);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(1),
                &[recv],
                step.fact,
                span,
            )
        }
        KeypathQuery::Entries(_) => {
            let recv = pop_val(vals);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::KeypathEntries,
                &[recv],
                step.fact,
                span,
            )
        }
        KeypathQuery::LevelNames(names) => emit_level_names_tuple(ctx, &names, step.fact, span),
    };
    vals.push(out);
    Ok(())
}

fn emit_zir_origin(
    ctx: &mut ZirLowerer<'_>,
    vals: &mut Vec<ValueId>,
    eval_count: usize,
    anchor: String,
    kind: String,
    steps: &[KeypathStepAst],
    span: Span,
) -> ValueId {
    let mut evals = drain_vals(vals, eval_count).into_iter();
    let target = evals.next().unwrap_or(ValueId(0));
    let str_fact = EdgeFact::typed(ZirType::Str);
    let anchor_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Str(anchor),
        str_fact.clone(),
        span,
    );
    let kind_v = ctx.emit_const(ctx.cur_region, ConstVal::Str(kind), str_fact, span);
    let mut args = Vec::with_capacity(3 + steps.len() * 2);
    args.push(target);
    args.push(anchor_v);
    args.push(kind_v);
    push_step_args_zir(ctx, steps, &mut evals, &mut args, span);
    let origin_fact = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let out_v = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::KeypathOrigin,
        &args,
        origin_fact,
        span,
    );
    let vkp = ValueKeyPath::derived(
        out_v,
        target,
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::with_span(span),
    );
    let _ = ctx.builder.attach_keypath(vkp);
    out_v
}

fn collect_query_exprs(query: &KeypathQuery) -> Vec<ExprId> {
    match query {
        KeypathQuery::Show { target, steps } | KeypathQuery::Origin { target, steps, .. } => {
            let mut out = Vec::with_capacity(1 + steps.len());
            out.push(*target);
            for s in steps {
                if let KeypathStepAst::Index(idx) = *s {
                    out.push(idx);
                }
            }
            out
        }
        KeypathQuery::OriginShow(e) | KeypathQuery::OriginKeypath(e) | KeypathQuery::Entries(e) => {
            vec![*e]
        }
        KeypathQuery::LevelNames(_) => Vec::new(),
    }
}

fn push_step_args_zir(
    ctx: &mut ZirLowerer<'_>,
    steps: &[KeypathStepAst],
    evals: &mut std::vec::IntoIter<ValueId>,
    args: &mut Vec<ValueId>,
    span: Span,
) {
    let int_fact = EdgeFact::typed(ZirType::Int);
    let str_fact = EdgeFact::typed(ZirType::Str);
    for step in steps {
        match step {
            KeypathStepAst::Index(_) => {
                let k = ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Int(Int::zero()),
                    int_fact.clone(),
                    span,
                );
                let v = evals.next().unwrap_or(ValueId(0));
                args.push(k);
                args.push(v);
            }
            KeypathStepAst::Field(name) => {
                let k = ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Int(Int::from(2)),
                    int_fact.clone(),
                    span,
                );
                let v = ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Str(name.clone()),
                    str_fact.clone(),
                    span,
                );
                args.push(k);
                args.push(v);
            }
        }
    }
}

fn emit_level_names_tuple(
    ctx: &mut ZirLowerer<'_>,
    names: &[String],
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    if names.is_empty() {
        return ctx.emit_const(
            ctx.cur_region,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            span,
        );
    }
    let str_fact = EdgeFact::typed(ZirType::Str);
    let items: Vec<ValueId> = names
        .iter()
        .map(|s| {
            ctx.emit_const(
                ctx.cur_region,
                ConstVal::Str(s.clone()),
                str_fact.clone(),
                span,
            )
        })
        .collect();
    ctx.emit_prim(ctx.cur_region, PrimOp::TupleMake, &items, fact, span)
}

/// Lowers `keypath_shard(kp, prefix_len, shard_count)` and `keypaths(coll)` prelude calls.
pub(crate) fn try_emit_keypath_prelude_call(
    ctx: &mut ZirLowerer<'_>,
    text: &str,
    args: &[ValueId],
    ret_fact: &EdgeFact,
    span: Span,
) -> Option<ValueId> {
    match (text, args) {
        ("keypath_shard", [_, _, _]) => Some(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::KeypathShard,
            args,
            ret_fact.clone(),
            span,
        )),
        ("keypaths", [x]) => Some(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::KeypathEntries,
            &[*x],
            ret_fact.clone(),
            span,
        )),
        _ => None,
    }
}
