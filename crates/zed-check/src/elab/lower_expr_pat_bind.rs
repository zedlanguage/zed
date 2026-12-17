//! Iterative ZIR pattern value extraction and binding (`Name`, `Is`, `Tuple`,
//! `Atom` positional & named fields, `Record`, `Ctor`, and `Or` with binders).

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{Pat, PatField, PatId};
use zed_types::TypeId;
use zed_zir::{EdgeFact, PrimOp, RegionKind, ValueId};

use crate::elab::ElabError;
use crate::elab::lower_expr_pat::emit_pat_predicate_ty;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::pat_ty::PatType;

/// Binds every variable introduced by `pid` against `val` inside `ctx.cur_region`,
/// emitting `TupleGet`, `AtomPayload`, `RecordGet`, and (for binder-carrying
/// `Pat::Or`) a short `Gamma` selector chain.
pub(crate) fn bind_pat_value(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    val: ValueId,
    scrut_ty: TypeId,
    span: Span,
) -> Result<(), ElabError> {
    let empty_or_map = FastHashMap::default();
    bind_pat_with_or_map(
        ctx,
        pid,
        val,
        PatType::single(scrut_ty),
        span,
        &empty_or_map,
    )
}

fn bind_pat_with_or_map(
    ctx: &mut ZirLowerer<'_>,
    root_pid: PatId,
    root_val: ValueId,
    root_ty: PatType,
    span: Span,
    or_sym_defs: &FastHashMap<SymId, DefId>,
) -> Result<(), ElabError> {
    let mut stack = vec![(root_pid, root_val, root_ty)];
    while let Some((cur_pid, cur_val, cur_ty)) = stack.pop() {
        let Some(pat) = ctx.ast.pat(cur_pid).cloned() else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => {
                if let Some(def_id) = resolve_pat_binder(ctx, cur_pid, sym, or_sym_defs) {
                    ctx.bind_local(def_id, Some(sym), cur_val);
                }
            }
            Pat::Tuple(items) => {
                bind_tuple_pat(ctx, &items, cur_val, cur_ty, span, &mut stack);
            }
            Pat::Atom {
                name,
                positional,
                fields,
            } if !positional.is_empty() || !fields.is_empty() => {
                bind_atom_pat(
                    ctx,
                    (cur_pid, name),
                    &positional,
                    &fields,
                    cur_val,
                    &cur_ty,
                    or_sym_defs,
                    span,
                    &mut stack,
                );
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                bind_field_pats(ctx, &fields, cur_val, &cur_ty, or_sym_defs, &mut stack);
            }
            Pat::Or(alts) if !alts.is_empty() => {
                bind_or_pat_value(ctx, &alts, cur_val, &cur_ty, or_sym_defs, span)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn bind_tuple_pat(
    ctx: &mut ZirLowerer<'_>,
    items: &[PatId],
    cur_val: ValueId,
    mut tup_ty: PatType,
    span: Span,
    stack: &mut Vec<(PatId, ValueId, PatType)>,
) {
    let mut projected = Vec::with_capacity(items.len());
    for (i, &sub) in items.iter().enumerate() {
        let sub_ty = tup_ty.project_tuple_elem(&ctx.typed.arena, items.len(), i);
        projected.push((i, sub, sub_ty));
        tup_ty =
            tup_ty.filter_tuple_elem(&ctx.typed.arena, ctx.ast, ctx.interner, items.len(), i, sub);
    }
    for (i, sub, sub_ty) in projected.into_iter().rev() {
        let idx = u32::try_from(i).unwrap_or(u32::MAX);
        let elem = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::TupleGet(idx),
            &[cur_val],
            EdgeFact::unknown(),
            span,
        );
        stack.push((sub, elem, sub_ty));
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "atom payload binder helper threads lowerer, pat/tag, sub-patterns, scrutinee value/type, or-map, span, and stack"
)]
fn bind_atom_pat(
    ctx: &mut ZirLowerer<'_>,
    (pid, name): (PatId, SymId),
    positional: &[PatId],
    fields: &[PatField],
    cur_val: ValueId,
    cur_ty: &PatType,
    or_sym_defs: &FastHashMap<SymId, DefId>,
    span: Span,
    stack: &mut Vec<(PatId, ValueId, PatType)>,
) {
    let pay = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::AtomPayload,
        &[cur_val],
        EdgeFact::unknown(),
        span,
    );
    let pay_ty = cur_ty.project_atom_payload(&ctx.typed.arena, name);
    if !fields.is_empty() {
        if let Some(plan) = ctx.typed.atom_pat_slot_plan(pid) {
            bind_atom_slot_fields(ctx, (fields, plan), (pay, &pay_ty), or_sym_defs, stack);
        } else {
            bind_field_pats(ctx, fields, pay, &pay_ty, or_sym_defs, stack);
        }
    } else if positional.len() == 1 {
        stack.push((positional[0], pay, pay_ty));
    } else {
        for (i, &sub) in positional.iter().enumerate().rev() {
            let sub_ty = pay_ty.project_tuple_elem(&ctx.typed.arena, positional.len(), i);
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let elem = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(idx),
                &[pay],
                EdgeFact::unknown(),
                span,
            );
            stack.push((sub, elem, sub_ty));
        }
    }
}

fn bind_atom_slot_fields(
    ctx: &mut ZirLowerer<'_>,
    (fields, plan): (&[PatField], &crate::atom_fields::AtomFieldSlotPlan),
    (pay, pay_ty): (ValueId, &PatType),
    or_sym_defs: &FastHashMap<SymId, DefId>,
    stack: &mut Vec<(PatId, ValueId, PatType)>,
) {
    let mut cur_ty = pay_ty.clone();
    let mut field_tys = Vec::with_capacity(fields.len());
    for (f, &slot) in fields.iter().zip(&plan.field_slots) {
        let fty = if plan.total_arity == 1 {
            cur_ty.clone()
        } else {
            cur_ty.project_tuple_elem(&ctx.typed.arena, plan.total_arity, slot)
        };
        field_tys.push(fty);
        if plan.total_arity >= 2
            && let Some(sub) = f.pat
        {
            cur_ty = cur_ty.filter_tuple_elem(
                &ctx.typed.arena,
                ctx.ast,
                ctx.interner,
                plan.total_arity,
                slot,
                sub,
            );
        }
    }
    for ((f, &slot), fty) in fields.iter().zip(&plan.field_slots).zip(field_tys).rev() {
        let fv = if plan.total_arity == 1 {
            pay
        } else {
            let idx = u32::try_from(slot).unwrap_or(u32::MAX);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(idx),
                &[pay],
                EdgeFact::unknown(),
                f.span,
            )
        };
        if let Some(sub) = f.pat {
            stack.push((sub, fv, fty));
        } else if let Some(def_id) = or_sym_defs
            .get(&f.name)
            .copied()
            .or_else(|| ctx.binder_defs.get(&(f.name, f.span)).copied())
        {
            ctx.bind_local(def_id, Some(f.name), fv);
        }
    }
}

fn bind_field_pats(
    ctx: &mut ZirLowerer<'_>,
    fields: &[PatField],
    rec_val: ValueId,
    rec_ty: &PatType,
    or_sym_defs: &FastHashMap<SymId, DefId>,
    stack: &mut Vec<(PatId, ValueId, PatType)>,
) {
    let mut cur_ty = rec_ty.clone();
    let mut field_tys = Vec::with_capacity(fields.len());
    for f in fields {
        let fty = cur_ty.project_record_field(&ctx.typed.arena, f.name);
        field_tys.push(fty);
        if let Some(sub) = f.pat {
            cur_ty =
                cur_ty.filter_record_field(&ctx.typed.arena, ctx.ast, ctx.interner, f.name, sub);
        }
    }
    for (f, fty) in fields.iter().zip(field_tys).rev() {
        let fv = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::RecordGet(f.name),
            &[rec_val],
            EdgeFact::unknown(),
            f.span,
        );
        if let Some(sub) = f.pat {
            stack.push((sub, fv, fty));
        } else if let Some(def_id) = or_sym_defs
            .get(&f.name)
            .copied()
            .or_else(|| ctx.binder_defs.get(&(f.name, f.span)).copied())
        {
            ctx.bind_local(def_id, Some(f.name), fv);
        }
    }
}

fn bind_or_pat_value(
    ctx: &mut ZirLowerer<'_>,
    alts: &[PatId],
    val: ValueId,
    scrut_ty: &PatType,
    outer_or_defs: &FastHashMap<SymId, DefId>,
    span: Span,
) -> Result<(), ElabError> {
    let ordered: Vec<(SymId, DefId)> = collect_ordered_pat_binders(ctx, alts[0])
        .into_iter()
        .map(|(sym, d)| (sym, outer_or_defs.get(&sym).copied().unwrap_or(d)))
        .collect();
    if ordered.is_empty() {
        return Ok(());
    }
    let sym_map: FastHashMap<SymId, DefId> = ordered.iter().copied().collect();
    let mut pending = Vec::with_capacity(alts.len().saturating_sub(1));
    let owner_root = ctx.cur_region;
    let mut cur_val = ValueId(0);
    for (idx, &alt_pid) in alts.iter().enumerate() {
        let is_last = idx + 1 >= alts.len();
        if is_last {
            cur_val = emit_alt_bound_pack(ctx, alt_pid, val, scrut_ty, &ordered, &sym_map, span)?;
            break;
        }
        let owner = ctx.cur_region;
        let pred = emit_pat_predicate_ty(ctx, alt_pid, val, scrut_ty.clone(), span)?;
        let (then_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (else_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = then_rid;
        let packed = emit_alt_bound_pack(ctx, alt_pid, val, scrut_ty, &ordered, &sym_map, span)?;
        ctx.set_region_results(then_rid, &[packed]);
        pending.push((owner, pred, else_rid, then_rid));
        ctx.cur_region = else_rid;
    }
    while let Some((owner, pred, else_rid, then_rid)) = pending.pop() {
        ctx.set_region_results(else_rid, &[cur_val]);
        ctx.cur_region = owner;
        cur_val = ctx.emit_gamma(
            owner,
            pred,
            &[],
            &[else_rid, then_rid],
            &EdgeFact::unknown(),
            span,
        );
    }
    ctx.cur_region = owner_root;
    if ordered.len() == 1 {
        let (sym, def_id) = ordered[0];
        ctx.bind_local(def_id, Some(sym), cur_val);
    } else {
        for (i, &(sym, def_id)) in ordered.iter().enumerate() {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let elem = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(idx),
                &[cur_val],
                ctx.def_fact(def_id),
                span,
            );
            ctx.bind_local(def_id, Some(sym), elem);
        }
    }
    Ok(())
}

fn emit_alt_bound_pack(
    ctx: &mut ZirLowerer<'_>,
    alt_pid: PatId,
    val: ValueId,
    scrut_ty: &PatType,
    ordered: &[(SymId, DefId)],
    sym_map: &FastHashMap<SymId, DefId>,
    span: Span,
) -> Result<ValueId, ElabError> {
    let mark = ctx.mark_scope();
    bind_pat_with_or_map(ctx, alt_pid, val, scrut_ty.clone(), span, sym_map)?;
    let vals: Vec<ValueId> = ordered
        .iter()
        .map(|&(_, d)| ctx.def_values.get(&d).copied().unwrap_or(val))
        .collect();
    ctx.rollback_scope(mark);
    if vals.len() == 1 {
        Ok(vals[0])
    } else {
        Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::TupleMake,
            &vals,
            EdgeFact::unknown(),
            span,
        ))
    }
}

fn collect_ordered_pat_binders(ctx: &ZirLowerer<'_>, root: PatId) -> Vec<(SymId, DefId)> {
    let mut out = Vec::new();
    let mut seen: FastHashMap<SymId, ()> = FastHashMap::default();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => {
                if let Some(Resolution::Single(def_id)) = ctx.resolved.pat_resolution(pid)
                    && seen.insert(*sym, ()).is_none()
                {
                    out.push((*sym, *def_id));
                }
            }
            Pat::Tuple(items) => stack.extend(items.iter().rev().copied()),
            Pat::Or(alts) => {
                if let Some(&first) = alts.first() {
                    stack.push(first);
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                collect_field_binders(ctx, fields, &mut seen, &mut out, &mut stack);
                stack.extend(positional.iter().rev().copied());
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                collect_field_binders(ctx, fields, &mut seen, &mut out, &mut stack);
            }
            _ => {}
        }
    }
    out
}

fn collect_field_binders(
    ctx: &ZirLowerer<'_>,
    fields: &[PatField],
    seen: &mut FastHashMap<SymId, ()>,
    out: &mut Vec<(SymId, DefId)>,
    stack: &mut Vec<PatId>,
) {
    for f in fields.iter().rev() {
        if let Some(sub) = f.pat {
            stack.push(sub);
        } else if let Some(&def_id) = ctx.binder_defs.get(&(f.name, f.span))
            && seen.insert(f.name, ()).is_none()
        {
            out.push((f.name, def_id));
        }
    }
}

fn resolve_pat_binder(
    ctx: &ZirLowerer<'_>,
    pid: PatId,
    sym: SymId,
    or_sym_defs: &FastHashMap<SymId, DefId>,
) -> Option<DefId> {
    if let Some(&def_id) = or_sym_defs.get(&sym) {
        return Some(def_id);
    }
    if let Some(Resolution::Single(def_id)) = ctx.resolved.pat_resolution(pid) {
        return Some(*def_id);
    }
    None
}

#[cfg(test)]
mod d1_cov_pat_bind {
    use super::*;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::ast::{Pat, PatField};

    #[test]
    fn d1_pat_bind_collect_ordered_edge_cases() {
        let mut interner = Interner::new();
        let (mut p, r, t, _) =
            elaborate_module_source(FileId(0), "main() -> int = 1;", &mut interner).expect("elab");
        let sp = Span::synthetic();
        let sym = interner.intern("x");
        let np = p.arena.alloc_pat(Pat::Name(sym), sp);
        let rp = p.arena.alloc_pat(
            Pat::Record(vec![PatField {
                name: sym,
                pat: None,
                span: sp,
            }]),
            sp,
        );
        let op = p.arena.alloc_pat(Pat::Or(Vec::new()), sp);
        let zctx = ZirLowerer::new(&p.arena, &r, &t, &interner);
        assert!(collect_ordered_pat_binders(&zctx, PatId(u32::MAX)).is_empty());
        assert!(collect_ordered_pat_binders(&zctx, np).is_empty());
        assert!(collect_ordered_pat_binders(&zctx, rp).is_empty());
        assert!(collect_ordered_pat_binders(&zctx, op).is_empty());
    }
}
