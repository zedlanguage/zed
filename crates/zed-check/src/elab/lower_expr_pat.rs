//! Iterative match-pattern predicate emission for [`ZirLowerer`] covering
//! R1 and R2 patterns (literals, ranges, records, structs, atoms, tuples,
//! or-patterns, and statically decidable or atom-tag `is` patterns).

use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Pat, PatField, PatId};
use zed_types::{FloatKind, TypeId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_pat_bind::{emit_is_pat_pred, emit_range_pred};
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::elab::lower_ty::{parse_rat_lit, unescape_string_lit};
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

enum GuardedProj {
    Field(SymId, PatId, Span),
    Elem(u32, PatId, Span),
}

enum PatWork {
    Eval(PatId, ValueId, TypeId, bool),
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
        any_ty: TypeId,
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
                any_ty,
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
                schedule_guarded_item(ctx, scrut, items, next_idx, any_ty, gspan, &mut work);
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
    any_ty: TypeId,
    span: Span,
    work: &mut Vec<PatWork>,
) {
    let (sub, proj_val) = match items[idx] {
        GuardedProj::Field(name, sub, fspan) => {
            let fv = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordGet(name),
                &[scrut],
                EdgeFact::unknown(),
                fspan,
            );
            (sub, fv)
        }
        GuardedProj::Elem(pos, sub, espan) => {
            let ev = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(pos),
                &[scrut],
                EdgeFact::unknown(),
                espan,
            );
            (sub, ev)
        }
    };
    if idx + 1 < items.len() {
        work.push(PatWork::StepGuardedSeq {
            scrut,
            items,
            next_idx: idx + 1,
            any_ty,
            span,
        });
    }
    work.push(PatWork::Eval(sub, proj_val, any_ty, false));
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
    ty: TypeId,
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
            preds.push(emit_is_pat_pred(ctx, scrut, ty, ast_ty, bool_f, span)?);
            Ok(())
        }
        other => {
            if let Some((val, zty)) = scalar_pat_const(ctx, &other) {
                preds.push(emit_lit_eq(ctx, scrut, val, zty, bool_f, span));
                return Ok(());
            }
            eval_compound_pat(ctx, pid, other, scrut, ty, bool_f, span, work, preds)
        }
    }
}

fn scalar_pat_const(ctx: &ZirLowerer<'_>, pat: &Pat) -> Option<(ConstVal, ZirType)> {
    match pat {
        Pat::Bool(b) => Some((ConstVal::Bool(*b), ZirType::Bool)),
        Pat::Int { neg, text } => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0");
            let n = parse_int_lexeme(raw, *neg).unwrap_or_else(Int::zero);
            Some((ConstVal::Int(n), ZirType::Int))
        }
        Pat::Rat { neg, text } => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0r");
            let base = match parse_rat_lit(raw) {
                Some(r) => r,
                None => Rat::from_int(Int::zero()),
            };
            let r = if *neg { base.neg() } else { base };
            Some((ConstVal::Rat(r), ZirType::Rat))
        }
        Pat::Float { neg, text } => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0.0");
            let (v, kind) = parse_float_lexeme(raw, *neg).unwrap_or((0.0, FloatKind::F64));
            match kind {
                FloatKind::F32 | FloatKind::F16 | FloatKind::Bf16 => {
                    Some((ConstVal::F32(CanonF32::new(v as f32)), ZirType::F32))
                }
                FloatKind::F64 => Some((ConstVal::F64(CanonF64::new(v)), ZirType::F64)),
            }
        }
        Pat::String(sym) => {
            let s = ctx
                .interner
                .resolve(*sym)
                .and_then(unescape_string_lit)
                .unwrap_or_default();
            Some((ConstVal::Str(s), ZirType::Str))
        }
        _ => None,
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
    ty: TypeId,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let any = ctx.typed.arena.any;
    match pat {
        Pat::Tuple(items) => {
            eval_tuple_items_pred(ctx, &items, scrut, any, bool_f, span, work, preds);
            Ok(())
        }
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            eval_record_fields_pred(ctx, pid, &fields, scrut, any, bool_f, span, work, preds);
            Ok(())
        }
        Pat::Or(items) if !items.is_empty() => {
            for _ in 1..items.len() {
                work.push(PatWork::Combine(PrimOp::Or));
            }
            for &sub in items.iter().rev() {
                work.push(PatWork::Eval(sub, scrut, ty, false));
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
                any,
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
    any_ty: TypeId,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) {
    let active: Vec<GuardedProj> = items
        .iter()
        .enumerate()
        .filter_map(|(i, &sub)| {
            if matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))) {
                return None;
            }
            let pos = u32::try_from(i).unwrap_or(u32::MAX);
            Some(GuardedProj::Elem(pos, sub, span))
        })
        .collect();
    if active.is_empty() {
        preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
        return;
    }
    schedule_guarded_item(ctx, scrut, active, 0, any_ty, span, work);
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
    any_ty: TypeId,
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
    let active: Vec<GuardedProj> = order
        .into_iter()
        .filter_map(|idx| {
            let f = fields.get(idx)?;
            let sub = f.pat?;
            if matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))) {
                return None;
            }
            Some(GuardedProj::Field(f.name, sub, f.span))
        })
        .collect();
    if active.is_empty() {
        preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
        return;
    }
    schedule_guarded_item(ctx, scrut, active, 0, any_ty, span, work);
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
    any_ty: TypeId,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) {
    let tag_p = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::AtomIs(name),
        &[scrut],
        bool_f.clone(),
        span,
    );
    if positional.is_empty() && fields.is_empty() {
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
    if !fields.is_empty() {
        eval_record_fields_pred(ctx, pid, fields, pay, any_ty, bool_f, span, work, preds);
    } else if positional.len() == 1 {
        work.push(PatWork::Eval(positional[0], pay, any_ty, false));
    } else {
        eval_tuple_items_pred(ctx, positional, pay, any_ty, bool_f, span, work, preds);
    }
}
