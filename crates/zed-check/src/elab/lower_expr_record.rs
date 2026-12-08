//! Iterative ZIR lowering for structural record literals, struct constructor
//! calls (including defaults & sibling defaults), field/safe-field projection
//! (including zero-arg UFCS), and functional `with` updates (`R2-01`).

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId, FieldUpdate, RecordField as AstRecordField};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::atom_bubble::AtomBubblePolicy;
use crate::elab::lower_expr_call::enter_selected_call;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_expr_with::finish_with;
use crate::elab::{ArgSource, ElabError};
use crate::infer_step::PunSite;
use crate::record::StructFieldInfo;

/// Record/struct lowering worklist frames owned by this module.
pub(crate) enum RecordStep {
    FinishRecord {
        names: Vec<SymId>,
        fact: EdgeFact,
        span: Span,
    },
    FinishField {
        field: SymId,
        fact: EdgeFact,
        span: Span,
    },
    FinishWith {
        base_expr: ExprId,
        updates: Vec<FieldUpdate>,
        fact: EdgeFact,
        span: Span,
    },
    StartStructCtor {
        call_id: ExprId,
        struct_def: DefId,
        arg_names: Vec<SymId>,
        fact: EdgeFact,
        span: Span,
    },
    StepStructCtor(Box<StructCtorState>),
}

pub(crate) struct StructCtorState {
    call_id: ExprId,
    fields: Vec<StructFieldInfo>,
    supplied: FastHashMap<SymId, ValueId>,
    built: Vec<(SymId, ValueId)>,
    bubble_guards: Vec<(ValueId, AtomBubblePolicy)>,
    next_idx: usize,
    awaiting_default: bool,
    mark: ScopeMark,
    fact: EdgeFact,
    span: Span,
}

/// Dispatches all [`RecordStep`] frames inside [`crate::elab::lower_expr`].
pub(crate) fn run_record_step(
    ctx: &mut ZirLowerer<'_>,
    step: RecordStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        RecordStep::FinishRecord { names, fact, span } => {
            let field_vals = drain_vals(vals, names.len());
            let rec = emit_record_make(ctx, &names, &field_vals, fact, span);
            vals.push(rec);
            Ok(())
        }
        RecordStep::FinishField { field, fact, span } => {
            let recv = pop_val(vals);
            let out = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordGet(field),
                &[recv],
                fact,
                span,
            );
            vals.push(out);
            Ok(())
        }
        RecordStep::FinishWith {
            base_expr,
            updates,
            fact,
            span,
        } => finish_with(ctx, base_expr, &updates, fact, span, vals),
        RecordStep::StartStructCtor {
            call_id,
            struct_def,
            arg_names,
            fact,
            span,
        } => start_struct_ctor(
            ctx,
            (call_id, struct_def),
            &arg_names,
            fact,
            span,
            work,
            vals,
        ),
        RecordStep::StepStructCtor(st) => step_struct_ctor(ctx, *st, work, vals),
    }
}

/// Enqueues ZIR lowering for a record literal `{ f: e, p: }`.
pub(crate) fn enter_record_lit(
    ctx: &mut ZirLowerer<'_>,
    expr_id: ExprId,
    fields: &[AstRecordField],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let names: Vec<SymId> = fields.iter().map(|f| f.name).collect();
    work.push(LowerStep::Record(RecordStep::FinishRecord {
        names,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for (idx, f) in fields.iter().enumerate().rev() {
        let src = match f.value {
            Some(eid) => ArgSource::Expr(eid),
            None => ArgSource::Pun {
                sym: f.name,
                span: f.span,
                site: Some(PunSite::RecordField(
                    expr_id,
                    u32::try_from(idx).unwrap_or(u32::MAX),
                )),
            },
        };
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

/// Enqueues ZIR lowering for `receiver.field` or `receiver?.field`, routing
/// zero-arg UFCS calls directly through [`enter_selected_call`].
pub(crate) fn enter_field_access(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    receiver: ExprId,
    field: SymId,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if ctx.typed.selected_call(eid).is_some() {
        return enter_selected_call(ctx, eid, Some(receiver), &[], fact, span, work);
    }
    work.push(LowerStep::Record(RecordStep::FinishField {
        field,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(receiver));
    Ok(())
}

/// Enqueues ZIR lowering for `base with { path = expr, ... }`.
pub(crate) fn enter_with_expr(
    ctx: &mut ZirLowerer<'_>,
    base: ExprId,
    updates: Vec<FieldUpdate>,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let rhs_exprs: Vec<ExprId> = updates.iter().map(|u| u.value).collect();
    work.push(LowerStep::Record(RecordStep::FinishWith {
        base_expr: base,
        updates,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for rhs in rhs_exprs.into_iter().rev() {
        work.push(LowerStep::EnterExpr(rhs));
    }
    work.push(LowerStep::EnterExpr(base));
    Ok(())
}

/// Enqueues ZIR lowering for a structural `struct` constructor call `Point(x: 1, y:)`.
pub(crate) fn enter_struct_ctor(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    struct_def: DefId,
    args: &[CallArg],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let mut arg_names = Vec::with_capacity(args.len());
    let mut sources = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        if let Some(lbl) = a.label {
            arg_names.push(lbl);
            sources.push(match a.value {
                Some(eid) => ArgSource::Expr(eid),
                None => ArgSource::Pun {
                    sym: lbl,
                    span: a.span,
                    site: Some(PunSite::CallArg(
                        call_id,
                        u32::try_from(idx).unwrap_or(u32::MAX),
                    )),
                },
            });
        }
    }
    work.push(LowerStep::Record(RecordStep::StartStructCtor {
        call_id,
        struct_def,
        arg_names,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

fn start_struct_ctor(
    ctx: &mut ZirLowerer<'_>,
    (call_id, struct_def): (ExprId, DefId),
    arg_names: &[SymId],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let arg_vals = drain_vals(vals, arg_names.len());
    let Some(info) = ctx.typed.struct_info(struct_def) else {
        return Err(ElabError::UnresolvedBinding {
            name: SymId(0),
            span,
        });
    };
    let mut supplied: FastHashMap<SymId, ValueId> = FastHashMap::default();
    for (&lbl, val) in arg_names.iter().zip(arg_vals) {
        supplied.insert(lbl, val);
    }
    let mark = ctx.mark_scope();
    let st = StructCtorState {
        call_id,
        fields: info.fields.clone(),
        supplied,
        built: Vec::with_capacity(info.fields.len()),
        bubble_guards: Vec::new(),
        next_idx: 0,
        awaiting_default: false,
        mark,
        fact,
        span,
    };
    step_struct_ctor(ctx, st, work, vals)
}

fn step_struct_ctor(
    ctx: &mut ZirLowerer<'_>,
    mut st: StructCtorState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if st.awaiting_default {
        st.awaiting_default = false;
        let val = pop_val(vals);
        let field = &st.fields[st.next_idx];
        bind_struct_field_local(ctx, field, val);
        st.built.push((field.name, val));
        st.next_idx += 1;
    }

    while st.next_idx < st.fields.len() {
        let field = &st.fields[st.next_idx];
        if let Some(&val) = st.supplied.get(&field.name) {
            bind_struct_field_local(ctx, field, val);
            let bubble = ctx.typed.ctor_arg_bubble(st.call_id, field.name);
            if !bubble.is_none() {
                st.bubble_guards.push((val, bubble));
            }
            st.built.push((field.name, val));
            st.next_idx += 1;
        } else if let Some(def_expr) = field.default {
            st.awaiting_default = true;
            work.push(LowerStep::Record(RecordStep::StepStructCtor(Box::new(st))));
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(def_expr));
            return Ok(());
        } else {
            return Err(ElabError::UnresolvedBinding {
                name: field.name,
                span: st.span,
            });
        }
    }

    ctx.rollback_scope(st.mark);
    let names: Vec<SymId> = st.built.iter().map(|(n, _)| *n).collect();
    let fvals: Vec<ValueId> = st.built.iter().map(|(_, v)| *v).collect();
    let rec = if st.bubble_guards.is_empty() {
        emit_record_make(ctx, &names, &fvals, st.fact, st.span)
    } else {
        emit_guarded_record_make(ctx, &names, &fvals, &st.bubble_guards, st.fact, st.span)
    };
    vals.push(rec);
    Ok(())
}

fn emit_guarded_record_make(
    ctx: &mut ZirLowerer<'_>,
    names: &[SymId],
    field_vals: &[ValueId],
    guards: &[(ValueId, AtomBubblePolicy)],
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let saved = ctx.cur_region;
    let mut frames: Vec<(RegionId, ValueId, RegionId, RegionId)> = Vec::with_capacity(guards.len());
    for (val, bubble) in guards {
        let is_bad = emit_atom_bubble_pred(ctx, *val, bubble, span);
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(err_br, &[*val]);
        frames.push((ctx.cur_region, is_bad, ok_br, err_br));
        ctx.cur_region = ok_br;
    }
    let mut inner = emit_record_make(ctx, names, field_vals, fact.clone(), span);
    while let Some((parent, is_bad, ok_br, err_br)) = frames.pop() {
        ctx.set_region_results(ok_br, &[inner]);
        ctx.cur_region = parent;
        inner = ctx.emit_gamma(parent, is_bad, &[], &[ok_br, err_br], &fact, span);
    }
    ctx.cur_region = saved;
    inner
}

pub(crate) fn emit_atom_bubble_pred(
    ctx: &mut ZirLowerer<'_>,
    val: ValueId,
    bubble: &AtomBubblePolicy,
    span: Span,
) -> ValueId {
    let bf = EdgeFact::typed(ZirType::Bool);
    match bubble {
        AtomBubblePolicy::OnlyTags(tags) if !tags.is_empty() => {
            emit_atom_tag_disjunction(ctx, val, tags, span)
        }
        AtomBubblePolicy::AllExcept(allowed) => {
            let is_atom =
                ctx.emit_prim(ctx.cur_region, PrimOp::IsAnyAtom, &[val], bf.clone(), span);
            if allowed.is_empty() {
                return is_atom;
            }
            let is_ok = emit_atom_tag_disjunction(ctx, val, allowed, span);
            let not_ok = ctx.emit_prim(ctx.cur_region, PrimOp::Not, &[is_ok], bf.clone(), span);
            ctx.emit_prim(ctx.cur_region, PrimOp::And, &[is_atom, not_ok], bf, span)
        }
        _ => ctx.emit_const(ctx.cur_region, ConstVal::Bool(false), bf, span),
    }
}

fn emit_atom_tag_disjunction(
    ctx: &mut ZirLowerer<'_>,
    val: ValueId,
    tags: &[SymId],
    span: Span,
) -> ValueId {
    let bf = EdgeFact::typed(ZirType::Bool);
    let mut acc = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::AtomIs(tags[0]),
        &[val],
        bf.clone(),
        span,
    );
    for &tag in &tags[1..] {
        let p = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::AtomIs(tag),
            &[val],
            bf.clone(),
            span,
        );
        acc = ctx.emit_prim(ctx.cur_region, PrimOp::Or, &[acc, p], bf.clone(), span);
    }
    acc
}

fn bind_struct_field_local(ctx: &mut ZirLowerer<'_>, field: &StructFieldInfo, val: ValueId) {
    for sp in field
        .alias_spans
        .iter()
        .copied()
        .chain(std::iter::once(field.span))
    {
        if let Some(&def_id) = ctx.binder_defs.get(&(field.name, sp)) {
            ctx.bind_local(def_id, Some(field.name), val);
        }
    }
}

fn emit_record_make(
    ctx: &mut ZirLowerer<'_>,
    names: &[SymId],
    field_vals: &[ValueId],
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let mut ops = Vec::with_capacity(names.len() * 2);
    for (&name, &val) in names.iter().zip(field_vals.iter()) {
        let tag = ctx.emit_const(
            ctx.cur_region,
            ConstVal::Atom(name),
            EdgeFact::typed(ZirType::Atom(Some(name))),
            span,
        );
        ops.push(tag);
        ops.push(val);
    }
    ctx.emit_prim(ctx.cur_region, PrimOp::RecordMake, &ops, fact, span)
}
