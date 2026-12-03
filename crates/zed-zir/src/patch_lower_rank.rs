//! Faithful `O(E)` RVSDG lowering for `RankArray` (`PVec`) `patch` and
//! atomic-wave `splice` (`design/03-04 §4.5`), eliding `#outOfBounds` guards
//! whenever domain-pruned and preserving exact derived triple-key order.

use zed_intern::Interner;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::{PatchEditKind, PatchEditSpec, PatchPlan, PatchUpdateOp};
use crate::patch_lower::{LowerAtoms, elem_val_fact, emit_update_op, fold_slot_edits_zir};
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};

#[expect(
    clippy::too_many_arguments,
    reason = "rank patch lowerer threads appender, region, target, plan, facts, atoms, and interner"
)]
pub(crate) fn lower_rank_patch(
    a: &mut ZirAppender<'_>,
    body: RegionId,
    target: ValueId,
    plan: &PatchPlan,
    coll_fact: &EdgeFact,
    out_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> ValueId {
    if !plan.domain_prune.may_emit_oob {
        return emit_rank_patch_body(a, body, target, plan, coll_fact, atoms, interner);
    }
    let span = plan.span;
    let len_v = a.emit_prim(body, PrimOp::ArrayLen, &[target], pure_int_fact(), span);
    let mut all_ok = a.emit_const(body, ConstVal::Bool(true), pure_bool_fact(), span);
    for edit in &plan.edits {
        let idx_v = a.emit_int(body, edit.key, span);
        let lt = a.emit_prim(body, PrimOp::Lt, &[idx_v, len_v], pure_bool_fact(), span);
        all_ok = a.emit_prim(body, PrimOp::And, &[all_ok, lt], pure_bool_fact(), span);
    }
    let specs = [ParamSpec::new(coll_fact.clone())];
    let (br_oob, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let oob_v = a.emit_const(
        br_oob,
        ConstVal::Atom(atoms.oob),
        atom_fact(atoms.oob),
        span,
    );
    a.set_region_results(br_oob, &[oob_v]);

    let (br_ok, pok) = a.create_region(RegionKind::GammaBranch, &specs);
    let updated = emit_rank_patch_body(a, br_ok, pok[0], plan, coll_fact, atoms, interner);
    a.set_region_results(br_ok, &[updated]);

    a.emit_gamma(
        body,
        all_ok,
        &[target],
        &[br_oob, br_ok],
        std::slice::from_ref(out_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(target)
}

fn emit_rank_patch_body(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    mut cur: ValueId,
    plan: &PatchPlan,
    coll_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> ValueId {
    let val_fact = elem_val_fact(plan, atoms);
    let span = plan.span;
    let inner_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(val_fact.clone()),
    ];
    for edit in &plan.edits {
        let idx_v = a.emit_int(reg, edit.key, span);
        cur = match edit.kind {
            PatchEditKind::Update => {
                let old_v =
                    a.emit_prim(reg, PrimOp::ArrayGet, &[cur, idx_v], val_fact.clone(), span);
                let is_atom = a.emit_prim(reg, PrimOp::IsAnyAtom, &[old_v], pure_bool_fact(), span);
                let op = edit.update_op.unwrap_or(PatchUpdateOp::Identity);
                let (br_ok, po) = a.create_region(RegionKind::GammaBranch, &inner_specs);
                let nv = emit_update_op(a, br_ok, po[2], op, &val_fact, atoms, interner, span);
                let set = a.emit_prim(
                    br_ok,
                    PrimOp::ArraySet,
                    &[po[0], po[1], nv],
                    coll_fact.clone(),
                    span,
                );
                a.set_region_results(br_ok, &[set]);
                let (br_st, ps) = a.create_region(RegionKind::GammaBranch, &inner_specs);
                a.set_region_results(br_st, &[ps[0]]);
                a.emit_gamma(
                    reg,
                    is_atom,
                    &[cur, idx_v, old_v],
                    &[br_ok, br_st],
                    std::slice::from_ref(coll_fact),
                    span,
                )
                .first()
                .copied()
                .unwrap_or(cur)
            }
            _ => {
                let val_v = a.emit_int(reg, edit.value.unwrap_or(0), span);
                a.emit_prim(
                    reg,
                    PrimOp::ArraySet,
                    &[cur, idx_v, val_v],
                    coll_fact.clone(),
                    span,
                )
            }
        };
    }
    cur
}

#[expect(
    clippy::too_many_arguments,
    reason = "rank splice lowerer threads appender, region, target, plan, facts, atoms, and interner"
)]
pub(crate) fn lower_rank_splice(
    a: &mut ZirAppender<'_>,
    body: RegionId,
    target: ValueId,
    plan: &PatchPlan,
    coll_fact: &EdgeFact,
    out_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> ValueId {
    if !plan.domain_prune.may_emit_oob {
        return emit_rank_splice_wave(a, body, target, plan, coll_fact, atoms, interner);
    }
    let span = plan.span;
    let len_v = a.emit_prim(body, PrimOp::ArrayLen, &[target], pure_int_fact(), span);
    let mut all_ok = a.emit_const(body, ConstVal::Bool(true), pure_bool_fact(), span);
    for edit in &plan.edits {
        let idx_v = a.emit_int(body, edit.key, span);
        let op = if edit.kind == PatchEditKind::Insert {
            PrimOp::Le
        } else {
            PrimOp::Lt
        };
        let ok = a.emit_prim(body, op, &[idx_v, len_v], pure_bool_fact(), span);
        all_ok = a.emit_prim(body, PrimOp::And, &[all_ok, ok], pure_bool_fact(), span);
    }
    let specs = [ParamSpec::new(coll_fact.clone())];
    let (br_oob, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let oob_v = a.emit_const(
        br_oob,
        ConstVal::Atom(atoms.oob),
        atom_fact(atoms.oob),
        span,
    );
    a.set_region_results(br_oob, &[oob_v]);

    let (br_ok, pok) = a.create_region(RegionKind::GammaBranch, &specs);
    let spliced = emit_rank_splice_wave(a, br_ok, pok[0], plan, coll_fact, atoms, interner);
    a.set_region_results(br_ok, &[spliced]);

    a.emit_gamma(
        body,
        all_ok,
        &[target],
        &[br_oob, br_ok],
        std::slice::from_ref(out_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(target)
}

fn emit_rank_splice_wave(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    target: ValueId,
    plan: &PatchPlan,
    coll_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> ValueId {
    if plan.edits.is_empty() {
        return target;
    }
    let span = plan.span;
    let val_fact = elem_val_fact(plan, atoms);
    let len_v = a.emit_prim(reg, PrimOp::ArrayLen, &[target], pure_int_fact(), span);
    let mut acc = a.emit_prim(reg, PrimOp::ArrayMake, &[], coll_fact.clone(), span);
    let mut prev_pos = 0i64;
    let mut i = 0usize;
    while i < plan.edits.len() {
        let pos = plan.edits[i].key;
        let start = i;
        while i < plan.edits.len() && plan.edits[i].key == pos {
            i += 1;
        }
        let group = &plan.edits[start..i];
        if pos > prev_pos {
            let lo_v = a.emit_int(reg, prev_pos, span);
            let hi_v = a.emit_int(reg, pos, span);
            let slice = a.emit_prim(
                reg,
                PrimOp::ArraySlice,
                &[target, lo_v, hi_v],
                coll_fact.clone(),
                span,
            );
            acc = a.emit_prim(
                reg,
                PrimOp::ArrayConcat,
                &[acc, slice],
                coll_fact.clone(),
                span,
            );
        }
        let mut has_entry_ops = false;
        for edit in group {
            if edit.kind == PatchEditKind::Insert {
                let ins_v = a.emit_int(reg, edit.value.unwrap_or(0), span);
                acc = a.emit_prim(
                    reg,
                    PrimOp::ArrayPush,
                    &[acc, ins_v],
                    coll_fact.clone(),
                    span,
                );
            } else {
                has_entry_ops = true;
            }
        }
        acc = emit_rank_splice_entry(
            a,
            reg,
            target,
            len_v,
            acc,
            pos,
            group,
            has_entry_ops,
            coll_fact,
            &val_fact,
            atoms,
            interner,
            span,
        );
        prev_pos = pos + 1;
    }
    emit_rank_splice_tail(a, reg, target, len_v, acc, prev_pos, coll_fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "rank splice entry helper threads appender, region, target, len, acc, pos, ops, facts, atoms, interner, and span"
)]
fn emit_rank_splice_entry(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    target: ValueId,
    len_v: ValueId,
    acc: ValueId,
    pos: i64,
    group: &[PatchEditSpec],
    has_entry_ops: bool,
    coll_fact: &EdgeFact,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> ValueId {
    let pos_v = a.emit_int(reg, pos, span);
    if !has_entry_ops {
        return emit_rank_keep_if_in_bounds(
            a, reg, target, len_v, acc, pos_v, coll_fact, val_fact, span,
        );
    }
    let orig = a.emit_prim(
        reg,
        PrimOp::ArrayGet,
        &[target, pos_v],
        val_fact.clone(),
        span,
    );
    let init_present = a.emit_const(reg, ConstVal::Bool(true), pure_bool_fact(), span);
    let (final_pres, final_val) = fold_slot_edits_zir(
        a,
        reg,
        init_present,
        orig,
        group,
        val_fact,
        atoms,
        interner,
        span,
    );
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(val_fact.clone()),
    ];
    let (br_del, pd) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_del, &[pd[0]]);
    let (br_emit, pe) = a.create_region(RegionKind::GammaBranch, &specs);
    let pushed = a.emit_prim(
        br_emit,
        PrimOp::ArrayPush,
        &[pe[0], pe[1]],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_emit, &[pushed]);
    a.emit_gamma(
        reg,
        final_pres,
        &[acc, final_val],
        &[br_del, br_emit],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(acc)
}

#[expect(
    clippy::too_many_arguments,
    reason = "insert-only entry keep helper threads appender, region, target, len, acc, pos, facts, and span"
)]
fn emit_rank_keep_if_in_bounds(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    target: ValueId,
    len_v: ValueId,
    acc: ValueId,
    pos_v: ValueId,
    coll_fact: &EdgeFact,
    val_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let in_bounds = a.emit_prim(reg, PrimOp::Lt, &[pos_v, len_v], pure_bool_fact(), span);
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_end, pe) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_end, &[pe[1]]);
    let (br_keep, pk) = a.create_region(RegionKind::GammaBranch, &specs);
    let orig = a.emit_prim(
        br_keep,
        PrimOp::ArrayGet,
        &[pk[0], pk[2]],
        val_fact.clone(),
        span,
    );
    let pushed = a.emit_prim(
        br_keep,
        PrimOp::ArrayPush,
        &[pk[1], orig],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_keep, &[pushed]);
    a.emit_gamma(
        reg,
        in_bounds,
        &[target, acc, pos_v],
        &[br_end, br_keep],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(acc)
}

#[expect(
    clippy::too_many_arguments,
    reason = "rank splice tail slice helper threads appender, region, target, len, acc, prev_pos, fact, and span"
)]
fn emit_rank_splice_tail(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    target: ValueId,
    len_v: ValueId,
    acc: ValueId,
    prev_pos: i64,
    coll_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let prev_v = a.emit_int(reg, prev_pos, span);
    let has_tail = a.emit_prim(reg, PrimOp::Lt, &[prev_v, len_v], pure_bool_fact(), span);
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_done, pd) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_done, &[pd[1]]);
    let (br_tail, pt) = a.create_region(RegionKind::GammaBranch, &specs);
    let slice = a.emit_prim(
        br_tail,
        PrimOp::ArraySlice,
        &[pt[0], pt[2], pt[3]],
        coll_fact.clone(),
        span,
    );
    let cat = a.emit_prim(
        br_tail,
        PrimOp::ArrayConcat,
        &[pt[1], slice],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_tail, &[cat]);
    a.emit_gamma(
        reg,
        has_tail,
        &[target, acc, prev_v, len_v],
        &[br_done, br_tail],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(acc)
}
