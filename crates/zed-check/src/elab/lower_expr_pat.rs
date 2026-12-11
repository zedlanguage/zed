//! Iterative match-pattern predicate emission for [`ZirLowerer`] covering
//! R1 and R2 patterns (literals, ranges, records, structs, atoms, tuples,
//! or-patterns, and statically decidable or atom-tag `is` patterns).

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Pat, PatField, PatId};
use zed_types::TypeId;
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_pat_pred::{
    emit_atom_tag_pred, emit_is_pat_pred, emit_range_pred, scalar_pat_const,
};
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::elab::pat_ty::PatType;

enum GuardedProj {
    Field(SymId, PatId, PatType, Span),
    Elem(u32, PatId, PatType, Span),
}

enum PatWork {
    Eval(PatId, ValueId, PatType, bool),
    Combine(PrimOp),
    CloseGuard {
        owner: RegionId,
        pred: ValueId,
        sub_rid: RegionId,
        span: Span,
    },
    StepGuardedSeq {
        scrut: ValueId,
        items: Vec<GuardedProj>,
        next_idx: usize,
        span: Span,
    },
}

/// Emits a boolean ZIR predicate testing whether `root_scrut` (with semantic
/// type `root_ty`) matches `root_pid`.
pub(crate) fn emit_pat_predicate(
    ctx: &mut ZirLowerer<'_>,
    root_pid: PatId,
    root_scrut: ValueId,
    root_ty: TypeId,
    span: Span,
) -> Result<ValueId, ElabError> {
    emit_pat_predicate_ty(ctx, root_pid, root_scrut, PatType::single(root_ty), span)
}

pub(crate) fn emit_pat_predicate_ty(
    ctx: &mut ZirLowerer<'_>,
    root_pid: PatId,
    root_scrut: ValueId,
    root_ty: PatType,
    span: Span,
) -> Result<ValueId, ElabError> {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut work = vec![PatWork::Eval(root_pid, root_scrut, root_ty, false)];
    let mut preds: Vec<ValueId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            PatWork::Combine(op) => {
                let rhs = pop_val(&mut preds);
                let lhs = pop_val(&mut preds);
                let v = ctx.emit_prim(ctx.cur_region, op, &[lhs, rhs], bool_f.clone(), span);
                preds.push(v);
            }
            PatWork::CloseGuard {
                owner,
                pred,
                sub_rid,
                span: gspan,
            } => {
                let sub_p = pop_val(&mut preds);
                ctx.set_region_results(sub_rid, &[sub_p]);
                let (false_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
                let fv = ctx.emit_const(false_rid, ConstVal::Bool(false), bool_f.clone(), gspan);
                ctx.set_region_results(false_rid, &[fv]);
                ctx.cur_region = owner;
                let v = ctx.emit_gamma(owner, pred, &[], &[false_rid, sub_rid], &bool_f, gspan);
                preds.push(v);
            }
            PatWork::StepGuardedSeq {
                scrut,
                items,
                next_idx,
                span: gspan,
            } => {
                let prev_pred = pop_val(&mut preds);
                let owner = ctx.cur_region;
                let (sub_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
                ctx.cur_region = sub_rid;
                work.push(PatWork::CloseGuard {
                    owner,
                    pred: prev_pred,
                    sub_rid,
                    span: gspan,
                });
                schedule_guarded_item(ctx, scrut, items, next_idx, gspan, &mut work);
            }
            PatWork::Eval(pid, scrut, ty, guarded) => {
                eval_pat_node(
                    ctx, pid, scrut, ty, guarded, &bool_f, span, &mut work, &mut preds,
                )?;
            }
        }
    }
    Ok(pop_val(&mut preds))
}

fn schedule_guarded_item(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    items: Vec<GuardedProj>,
    idx: usize,
    span: Span,
    work: &mut Vec<PatWork>,
) {
    let (op, sub, sub_ty, sp) = match &items[idx] {
        GuardedProj::Field(name, sub, sub_ty, sp) => (PrimOp::RecordGet(*name), *sub, sub_ty, *sp),
        GuardedProj::Elem(pos, sub, sub_ty, sp) => (PrimOp::TupleGet(*pos), *sub, sub_ty, *sp),
    };
    let sub_ty = sub_ty.clone();
    let proj_val = ctx.emit_prim(ctx.cur_region, op, &[scrut], EdgeFact::unknown(), sp);
    if idx + 1 < items.len() {
        work.push(PatWork::StepGuardedSeq {
            scrut,
            items,
            next_idx: idx + 1,
            span,
        });
    }
    work.push(PatWork::Eval(sub, proj_val, sub_ty, false));
}

pub(crate) fn emit_lit_eq(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    lit: ConstVal,
    lit_ty: ZirType,
    bool_f: &EdgeFact,
    span: Span,
) -> ValueId {
    let c = ctx.emit_const(ctx.cur_region, lit, EdgeFact::typed(lit_ty), span);
    ctx.emit_prim(
        ctx.cur_region,
        PrimOp::Eq,
        &[scrut, c],
        bool_f.clone(),
        span,
    )
}

fn open_not_atom_guard(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
) {
    let owner = ctx.cur_region;
    let is_atom = ctx.emit_prim(owner, PrimOp::IsAnyAtom, &[scrut], bool_f.clone(), span);
    let not_atom = ctx.emit_prim(owner, PrimOp::Not, &[is_atom], bool_f.clone(), span);
    let (sub_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = sub_rid;
    work.push(PatWork::CloseGuard {
        owner,
        pred: not_atom,
        sub_rid,
        span,
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative ZIR pattern evaluator sharing lowerer, scrutinee value/type, guard flag, worklist, and predicate stack"
)]
fn eval_pat_node(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    scrut: ValueId,
    ty: PatType,
    guarded: bool,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let pat = ctx
        .ast
        .pat(pid)
        .cloned()
        .ok_or(ElabError::UnsupportedExpr {
            kind: "missing match pattern",
            span,
        })?;
    if let Some(plan) = ctx.typed.pat_guard_plan(pid) {
        if plan.undiscriminated {
            return Err(ElabError::UnsupportedExpr {
                kind: "undiscriminated record/struct/tuple match pattern",
                span,
            });
        }
        if plan.guard_not_atom && !guarded && !matches!(pat, Pat::Atom { .. }) {
            open_not_atom_guard(ctx, scrut, bool_f, span, work);
            work.push(PatWork::Eval(pid, scrut, ty, true));
            return Ok(());
        }
    }
    match pat {
        Pat::Wild | Pat::Name(_) => {
            preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
            Ok(())
        }
        Pat::Range { low, kind, high } => {
            preds.push(emit_range_pred(ctx, scrut, low, kind, high, bool_f, span)?);
            Ok(())
        }
        Pat::Is { ty: ast_ty, .. } => {
            preds.push(emit_is_pat_pred(
                ctx, pid, scrut, &ty, ast_ty, bool_f, span,
            )?);
            Ok(())
        }
        other => {
            if let Some((val, zty)) = scalar_pat_const(ctx, &other) {
                preds.push(emit_lit_eq(ctx, scrut, val, zty, bool_f, span));
                return Ok(());
            }
            eval_compound_pat(ctx, pid, other, scrut, &ty, bool_f, span, work, preds)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "compound ZIR pattern evaluator sharing lowerer, pattern id, scrutinee, worklist, and predicate stack"
)]
fn eval_compound_pat(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    pat: Pat,
    scrut: ValueId,
    ty: &PatType,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match pat {
        Pat::Tuple(items) => {
            eval_tuple_items_pred(ctx, &items, scrut, ty, bool_f, span, work, preds);
            Ok(())
        }
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            eval_record_fields_pred(ctx, pid, &fields, scrut, ty, bool_f, span, work, preds);
            Ok(())
        }
        Pat::Or(items) if !items.is_empty() => {
            if let Some(spec) =
                crate::interval_set::extract_or_pat_spec(ctx.ast, ctx.interner, &items)
            {
                let ct = ctx
                    .typed
                    .effects
                    .dead_branches
                    .pat_requires_constant_time(pid);
                let spec = spec.with_constant_time(ct);
                preds.push(crate::interval_set::emit_zir_test_interval_set(
                    ctx, &spec, scrut, span,
                ));
                return Ok(());
            }
            for _ in 1..items.len() {
                work.push(PatWork::Combine(PrimOp::Or));
            }
            for &sub in items.iter().rev() {
                work.push(PatWork::Eval(sub, scrut, ty.clone(), false));
            }
            Ok(())
        }
        Pat::Atom {
            name,
            positional,
            fields,
        } => {
            eval_atom_pat(
                ctx,
                pid,
                name,
                &positional,
                &fields,
                scrut,
                ty,
                bool_f,
                span,
                work,
                preds,
            );
            Ok(())
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported match pattern",
            span,
        }),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "short-circuiting tuple element predicate emits guarded TupleGet checks left-to-right"
)]
fn eval_tuple_items_pred(
    ctx: &mut ZirLowerer<'_>,
    items: &[PatId],
    scrut: ValueId,
    tup_ty: &PatType,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) {
    let mut cur_ty = tup_ty.clone();
    let mut active = Vec::new();
    for (i, &sub) in items.iter().enumerate() {
        if !matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))) {
            let sub_ty = cur_ty.project_tuple_elem(&ctx.typed.arena, items.len(), i);
            let pos = u32::try_from(i).unwrap_or(u32::MAX);
            active.push(GuardedProj::Elem(pos, sub, sub_ty, span));
            cur_ty = cur_ty.filter_tuple_elem(
                &ctx.typed.arena,
                ctx.ast,
                ctx.interner,
                items.len(),
                i,
                sub,
            );
        }
    }
    if active.is_empty() {
        preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
        return;
    }
    schedule_guarded_item(ctx, scrut, active, 0, span, work);
}

#[expect(
    clippy::too_many_arguments,
    reason = "record field pattern predicate emits dependency-ordered short-circuiting RecordGet checks"
)]
fn eval_record_fields_pred(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    fields: &[PatField],
    scrut: ValueId,
    rec_ty: &PatType,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) {
    let order: Vec<usize> = match ctx
        .typed
        .pat_guard_plan(pid)
        .filter(|p| !p.active_field_order.is_empty())
    {
        Some(plan) => plan.active_field_order.clone(),
        None => (0..fields.len()).collect(),
    };
    let mut cur_ty = rec_ty.clone();
    let mut active = Vec::new();
    for idx in order {
        let Some(f) = fields.get(idx) else {
            continue;
        };
        let Some(sub) = f.pat else {
            continue;
        };
        if !matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))) {
            let sub_ty = cur_ty.project_record_field(&ctx.typed.arena, f.name);
            active.push(GuardedProj::Field(f.name, sub, sub_ty, f.span));
            cur_ty =
                cur_ty.filter_record_field(&ctx.typed.arena, ctx.ast, ctx.interner, f.name, sub);
        }
    }
    if active.is_empty() {
        preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
        return;
    }
    schedule_guarded_item(ctx, scrut, active, 0, span, work);
}

#[expect(
    clippy::too_many_arguments,
    reason = "atom pattern predicate checks tag and guards payload sub-patterns in a GammaBranch"
)]
fn eval_atom_pat(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    name: SymId,
    positional: &[PatId],
    fields: &[PatField],
    scrut: ValueId,
    ty: &PatType,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) {
    let has_payload_pat = !positional.is_empty() || !fields.is_empty();
    let tag_p = emit_atom_tag_pred(ctx, name, has_payload_pat, scrut, ty, bool_f, span);
    if !has_payload_pat {
        preds.push(tag_p);
        return;
    }
    let owner = ctx.cur_region;
    let (sub_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = sub_rid;
    let pay = ctx.emit_prim(
        sub_rid,
        PrimOp::AtomPayload,
        &[scrut],
        EdgeFact::unknown(),
        span,
    );
    work.push(PatWork::CloseGuard {
        owner,
        pred: tag_p,
        sub_rid,
        span,
    });
    if ctx
        .typed
        .pat_guard_plan(pid)
        .is_some_and(|p| p.guard_not_atom)
    {
        open_not_atom_guard(ctx, pay, bool_f, span, work);
    }
    let pay_ty = ty.project_atom_payload(&ctx.typed.arena, name);
    if !fields.is_empty() {
        if let Some(plan) = ctx.typed.atom_pat_slot_plan(pid) {
            eval_atom_slot_pred(
                ctx,
                (fields, plan),
                (pay, pay_ty),
                bool_f,
                span,
                work,
                preds,
            );
        } else {
            eval_record_fields_pred(ctx, pid, fields, pay, &pay_ty, bool_f, span, work, preds);
        }
    } else if positional.len() == 1 {
        work.push(PatWork::Eval(positional[0], pay, pay_ty, false));
    } else {
        eval_tuple_items_pred(ctx, positional, pay, &pay_ty, bool_f, span, work, preds);
    }
}

fn eval_atom_slot_pred(
    ctx: &mut ZirLowerer<'_>,
    (fields, plan): (&[PatField], &crate::atom_fields::AtomFieldSlotPlan),
    (pay, pay_ty): (ValueId, PatType),
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) {
    if plan.total_arity == 1 {
        if let Some(sub) = fields.first().and_then(|f| f.pat) {
            work.push(PatWork::Eval(sub, pay, pay_ty, false));
        } else {
            preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
        }
        return;
    }
    let active: Vec<GuardedProj> =
        crate::elab::corpus_helpers::collect_atom_slot_active_checks(ctx, fields, plan, &pay_ty)
            .into_iter()
            .map(|(p, s, t, sp)| GuardedProj::Elem(p, s, t, sp))
            .collect();
    if active.is_empty() {
        preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
    } else {
        schedule_guarded_item(ctx, pay, active, 0, span, work);
    }
}
