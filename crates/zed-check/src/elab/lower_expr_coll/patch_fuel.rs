//! `Theta`-loop ZIR lowering for `Map.patch` and `Array.patch` inside `@fuel`-annotated
//! functions so runtime back-edge fuel consumption matches `zed-kernel`'s `Term::Gen`
//! semantics bit-for-bit across all 4 execution tiers.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId};

use super::patch::{
    PatchAtoms, bool_f, emit_atom, emit_counted_theta, emit_int, emit_is_patch_failure, int_f,
};
use crate::elab::lower_expr_step::ZirLowerer;

/// Emits `Theta`-loop ZIR for dynamic `m.patch(delta)` inside a `@fuel` function.
pub(super) fn emit_map_patch_fueled(
    ctx: &mut ZirLowerer<'_>,
    map_v: ValueId,
    delta_v: ValueId,
    ranked: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let atoms = PatchAtoms::lookup(ctx);
    let keys = ctx.emit_prim(reg, PrimOp::MapKeys, &[delta_v], EdgeFact::unknown(), span);
    let n_keys = ctx.emit_prim(reg, PrimOp::ArrayLen, &[keys], int_f(), span);
    emit_counted_theta(ctx, reg, n_keys, map_v, &fact, span, |c, th, idx, acc| {
        let k = c.emit_prim(
            th,
            PrimOp::ArrayGet,
            &[keys, idx],
            EdgeFact::unknown(),
            span,
        );
        let raw_e = c.emit_prim(th, PrimOp::MapGet, &[delta_v, k], EdgeFact::unknown(), span);
        if ranked {
            let edits = c.emit_prim(th, PrimOp::MapValues, &[raw_e], EdgeFact::unknown(), span);
            let n_ed = c.emit_prim(th, PrimOp::ArrayLen, &[edits], int_f(), span);
            emit_counted_theta(c, th, n_ed, acc, &fact, span, |c2, th2, eidx, acc2| {
                let ed = c2.emit_prim(
                    th2,
                    PrimOp::ArrayGet,
                    &[edits, eidx],
                    EdgeFact::unknown(),
                    span,
                );
                emit_apply_map_edit(c2, th2, acc2, k, ed, atoms, &fact, span)
            })
        } else {
            emit_apply_map_edit(c, th, acc, k, raw_e, atoms, &fact, span)
        }
    })
}

/// Emits `Theta`-loop ZIR for dynamic rank-level array `xs.patch(delta)` inside a `@fuel` function.
pub(super) fn emit_array_patch_fueled(
    ctx: &mut ZirLowerer<'_>,
    arr_v: ValueId,
    delta_v: ValueId,
    ranked: bool,
    check_oob: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let atoms = PatchAtoms::lookup(ctx);
    let keys = ctx.emit_prim(reg, PrimOp::MapKeys, &[delta_v], EdgeFact::unknown(), span);
    let n_keys = ctx.emit_prim(reg, PrimOp::ArrayLen, &[keys], int_f(), span);
    if !check_oob {
        return emit_array_patch_loop(
            ctx, reg, arr_v, delta_v, keys, n_keys, ranked, atoms, &fact, span,
        );
    }
    let arr_len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[arr_v], int_f(), span);
    let init_ok = ctx.emit_const(reg, ConstVal::Bool(true), bool_f(), span);
    let all_ok = emit_counted_theta(
        ctx,
        reg,
        n_keys,
        init_ok,
        &bool_f(),
        span,
        |c, th, idx, ok| {
            let k = c.emit_prim(th, PrimOp::ArrayGet, &[keys, idx], int_f(), span);
            let z = emit_int(c, th, 0, span);
            let ge0 = c.emit_prim(th, PrimOp::Ge, &[k, z], bool_f(), span);
            let ltn = c.emit_prim(th, PrimOp::Lt, &[k, arr_len], bool_f(), span);
            let in_b = c.emit_prim(th, PrimOp::And, &[ge0, ltn], bool_f(), span);
            c.emit_prim(th, PrimOp::And, &[ok, in_b], bool_f(), span)
        },
    );
    let (br_oob, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let oob = emit_atom(ctx, br_oob, atoms.oob, span);
    ctx.set_region_results(br_oob, &[oob]);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let patched = emit_array_patch_loop(
        ctx, br_ok, arr_v, delta_v, keys, n_keys, ranked, atoms, &fact, span,
    );
    ctx.set_region_results(br_ok, &[patched]);
    ctx.emit_gamma(reg, all_ok, &[], &[br_oob, br_ok], &fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "single map edit emission needs lowerer, region, map, key, edit, atoms, fact, and span"
)]
fn emit_apply_map_edit(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    acc: ValueId,
    key: ValueId,
    edit: ValueId,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let is_set = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.set), &[edit], bool_f(), span);
    let (br_set, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let sv = ctx.emit_prim(
        br_set,
        PrimOp::AtomPayload,
        &[edit],
        EdgeFact::unknown(),
        span,
    );
    let after_set = ctx.emit_prim(br_set, PrimOp::MapSet, &[acc, key, sv], fact.clone(), span);
    ctx.set_region_results(br_set, &[after_set]);

    let (br_not_set, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let is_ins = ctx.emit_prim(
        br_not_set,
        PrimOp::AtomIs(atoms.insert),
        &[edit],
        bool_f(),
        span,
    );
    let (br_ins, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let after_ins = emit_map_insert_op(ctx, br_ins, acc, key, edit, atoms, fact, span);
    ctx.set_region_results(br_ins, &[after_ins]);

    let (br_del_or_upd, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let is_del = ctx.emit_prim(
        br_del_or_upd,
        PrimOp::AtomIs(atoms.delete),
        &[edit],
        bool_f(),
        span,
    );
    let (br_del, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let after_del = emit_map_delete_op(ctx, br_del, acc, key, atoms, fact, span);
    ctx.set_region_results(br_del, &[after_del]);

    let (br_upd, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let after_upd = emit_map_update_op(ctx, br_upd, acc, key, edit, atoms, fact, span);
    ctx.set_region_results(br_upd, &[after_upd]);

    let r_du = ctx.emit_gamma(br_del_or_upd, is_del, &[], &[br_upd, br_del], fact, span);
    ctx.set_region_results(br_del_or_upd, &[r_du]);
    let r_ns = ctx.emit_gamma(
        br_not_set,
        is_ins,
        &[],
        &[br_del_or_upd, br_ins],
        fact,
        span,
    );
    ctx.set_region_results(br_not_set, &[r_ns]);
    ctx.emit_gamma(reg, is_set, &[], &[br_not_set, br_set], fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky map insert helper threads lowerer, region, map, key, edit, atoms, fact, and span"
)]
fn emit_map_insert_op(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    acc: ValueId,
    key: ValueId,
    edit: ValueId,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let has_k = ctx.emit_prim(reg, PrimOp::MapContains, &[acc, key], bool_f(), span);
    let (br_abs, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let iv = ctx.emit_prim(
        br_abs,
        PrimOp::AtomPayload,
        &[edit],
        EdgeFact::unknown(),
        span,
    );
    let inserted = ctx.emit_prim(br_abs, PrimOp::MapSet, &[acc, key, iv], fact.clone(), span);
    ctx.set_region_results(br_abs, &[inserted]);

    let (br_pres, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let old = ctx.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[acc, key],
        EdgeFact::unknown(),
        span,
    );
    let sticky = emit_is_patch_failure(ctx, br_pres, old, atoms, span);
    let (br_keep, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_keep, &[acc]);
    let (br_fail, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let ex = emit_atom(ctx, br_fail, atoms.exists, span);
    let marked = ctx.emit_prim(br_fail, PrimOp::MapSet, &[acc, key, ex], fact.clone(), span);
    ctx.set_region_results(br_fail, &[marked]);
    let pres_out = ctx.emit_gamma(br_pres, sticky, &[], &[br_fail, br_keep], fact, span);
    ctx.set_region_results(br_pres, &[pres_out]);
    ctx.emit_gamma(reg, has_k, &[], &[br_abs, br_pres], fact, span)
}

fn emit_map_delete_op(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    acc: ValueId,
    key: ValueId,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let has_k = ctx.emit_prim(reg, PrimOp::MapContains, &[acc, key], bool_f(), span);
    let (br_abs, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let miss = emit_atom(ctx, br_abs, atoms.missing, span);
    let marked = ctx.emit_prim(
        br_abs,
        PrimOp::MapSet,
        &[acc, key, miss],
        fact.clone(),
        span,
    );
    ctx.set_region_results(br_abs, &[marked]);

    let (br_pres, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let old = ctx.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[acc, key],
        EdgeFact::unknown(),
        span,
    );
    let sticky = emit_is_patch_failure(ctx, br_pres, old, atoms, span);
    let (br_keep, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_keep, &[acc]);
    let (br_rm, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let removed = ctx.emit_prim(br_rm, PrimOp::MapRemove, &[acc, key], fact.clone(), span);
    ctx.set_region_results(br_rm, &[removed]);
    let pres_out = ctx.emit_gamma(br_pres, sticky, &[], &[br_rm, br_keep], fact, span);
    ctx.set_region_results(br_pres, &[pres_out]);
    ctx.emit_gamma(reg, has_k, &[], &[br_abs, br_pres], fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky map update helper threads lowerer, region, map, key, edit, atoms, fact, and span"
)]
fn emit_map_update_op(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    acc: ValueId,
    key: ValueId,
    edit: ValueId,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let has_k = ctx.emit_prim(reg, PrimOp::MapContains, &[acc, key], bool_f(), span);
    let (br_abs, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let miss = emit_atom(ctx, br_abs, atoms.missing, span);
    let marked = ctx.emit_prim(
        br_abs,
        PrimOp::MapSet,
        &[acc, key, miss],
        fact.clone(),
        span,
    );
    ctx.set_region_results(br_abs, &[marked]);

    let (br_pres, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let old = ctx.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[acc, key],
        EdgeFact::unknown(),
        span,
    );
    let sticky = emit_is_patch_failure(ctx, br_pres, old, atoms, span);
    let (br_keep, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_keep, &[acc]);
    let (br_call, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let fn_v = ctx.emit_prim(
        br_call,
        PrimOp::AtomPayload,
        &[edit],
        EdgeFact::unknown(),
        span,
    );
    let nv = ctx.emit_apply(
        br_call,
        ApplyTarget::Indirect,
        &[fn_v, old],
        &EdgeFact::unknown(),
        span,
    );
    let updated = ctx.emit_prim(br_call, PrimOp::MapSet, &[acc, key, nv], fact.clone(), span);
    ctx.set_region_results(br_call, &[updated]);
    let pres_out = ctx.emit_gamma(br_pres, sticky, &[], &[br_call, br_keep], fact, span);
    ctx.set_region_results(br_pres, &[pres_out]);
    ctx.emit_gamma(reg, has_k, &[], &[br_abs, br_pres], fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "array patch loop threads lowerer, region, array, delta, keys, count, ranked flag, atoms, fact, and span"
)]
fn emit_array_patch_loop(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arr_v: ValueId,
    delta_v: ValueId,
    keys: ValueId,
    n_keys: ValueId,
    ranked: bool,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    emit_counted_theta(ctx, reg, n_keys, arr_v, fact, span, |c, th, idx, acc| {
        let k = c.emit_prim(th, PrimOp::ArrayGet, &[keys, idx], int_f(), span);
        let raw_e = c.emit_prim(th, PrimOp::MapGet, &[delta_v, k], EdgeFact::unknown(), span);
        if ranked {
            let edits = c.emit_prim(th, PrimOp::MapValues, &[raw_e], EdgeFact::unknown(), span);
            let n_ed = c.emit_prim(th, PrimOp::ArrayLen, &[edits], int_f(), span);
            emit_counted_theta(c, th, n_ed, acc, fact, span, |c2, th2, eidx, acc2| {
                let ed = c2.emit_prim(
                    th2,
                    PrimOp::ArrayGet,
                    &[edits, eidx],
                    EdgeFact::unknown(),
                    span,
                );
                emit_apply_array_edit(c2, th2, acc2, k, ed, atoms, fact, span)
            })
        } else {
            emit_apply_array_edit(c, th, acc, k, raw_e, atoms, fact, span)
        }
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "array single-edit helper threads lowerer, region, array, key, edit, atoms, fact, and span"
)]
fn emit_apply_array_edit(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    acc: ValueId,
    key: ValueId,
    edit: ValueId,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let is_set = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.set), &[edit], bool_f(), span);
    let (br_set, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let sv = ctx.emit_prim(
        br_set,
        PrimOp::AtomPayload,
        &[edit],
        EdgeFact::unknown(),
        span,
    );
    let s_out = ctx.emit_prim(
        br_set,
        PrimOp::ArraySet,
        &[acc, key, sv],
        fact.clone(),
        span,
    );
    ctx.set_region_results(br_set, &[s_out]);

    let (br_upd, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let old = ctx.emit_prim(
        br_upd,
        PrimOp::ArrayGet,
        &[acc, key],
        EdgeFact::unknown(),
        span,
    );
    let fn_v = ctx.emit_prim(
        br_upd,
        PrimOp::AtomPayload,
        &[edit],
        EdgeFact::unknown(),
        span,
    );
    let nv = ctx.emit_apply(
        br_upd,
        ApplyTarget::Indirect,
        &[fn_v, old],
        &EdgeFact::unknown(),
        span,
    );
    let u_out = ctx.emit_prim(
        br_upd,
        PrimOp::ArraySet,
        &[acc, key, nv],
        fact.clone(),
        span,
    );
    ctx.set_region_results(br_upd, &[u_out]);
    ctx.emit_gamma(reg, is_set, &[], &[br_upd, br_set], fact, span)
}

#[cfg(test)]
#[path = "patch_fuel_tests.rs"]
mod tests;
