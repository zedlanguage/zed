//! ZIR lowering for dynamic rank-level array `xs.patch(delta)` (`ArrayPatch`)
//! and function override `f.patch(delta)` (`FnPatch`) (`F-12`).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
};

use super::patch::{
    PatchAtoms, bool_f, emit_atom, emit_counted_theta, emit_int, emit_is_patch_failure, int_f,
};
use crate::elab::lower_expr_step::ZirLowerer;

/// Emits ZIR for dynamic rank-level array `xs.patch(delta)` (`ArrayPatch`).
pub(super) fn emit_array_patch(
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

/// Emits ZIR closure for function override `f.patch(delta)` (`FnPatch`).
pub(super) fn emit_fn_patch(
    ctx: &mut ZirLowerer<'_>,
    fn_v: ValueId,
    delta_v: ValueId,
    ranked: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let atoms = PatchAtoms::lookup(ctx);
    let unk = EdgeFact::unknown();
    let (lam_rid, lparams) = ctx.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
        ],
    );
    let (x, cap_f, cap_d) = (lparams[0], lparams[1], lparams[2]);
    let has_k = ctx.emit_prim(lam_rid, PrimOp::MapContains, &[cap_d, x], bool_f(), span);
    let (br_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let base_v = ctx.emit_apply(br_miss, ApplyTarget::Indirect, &[cap_f, x], &unk, span);
    ctx.set_region_results(br_miss, &[base_v]);

    let (br_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let raw_e = ctx.emit_prim(br_hit, PrimOp::MapGet, &[cap_d, x], unk.clone(), span);
    let hit_v = if ranked {
        emit_ranked_fn_hit(ctx, br_hit, cap_f, x, raw_e, atoms, span)
    } else {
        emit_unranked_fn_hit(ctx, br_hit, cap_f, x, raw_e, atoms, span)
    };
    ctx.set_region_results(br_hit, &[hit_v]);

    let out = ctx.emit_gamma(lam_rid, has_k, &[], &[br_miss, br_hit], &unk, span);
    ctx.set_region_results(lam_rid, &[out]);
    let lam_res = ctx
        .builder
        .emit_lambda(reg, lam_rid, 1, 1, &[fn_v, delta_v], fact, span);
    ctx.try_zir(lam_res, (NodeId(0), ValueId(0))).1
}

fn emit_unranked_fn_hit(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    cap_f: ValueId,
    x: ValueId,
    raw_e: ValueId,
    atoms: PatchAtoms,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let is_set = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.set), &[raw_e], bool_f(), span);
    let (br_set, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let sv = ctx.emit_prim(br_set, PrimOp::AtomPayload, &[raw_e], unk.clone(), span);
    ctx.set_region_results(br_set, &[sv]);
    let (br_other, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let base_v = ctx.emit_apply(br_other, ApplyTarget::Indirect, &[cap_f, x], &unk, span);
    let out_v = emit_apply_fn_edit(ctx, br_other, base_v, raw_e, atoms, span);
    ctx.set_region_results(br_other, &[out_v]);
    ctx.emit_gamma(reg, is_set, &[], &[br_other, br_set], &unk, span)
}

fn emit_ranked_fn_hit(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    cap_f: ValueId,
    x: ValueId,
    raw_e: ValueId,
    atoms: PatchAtoms,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let edits = ctx.emit_prim(reg, PrimOp::MapValues, &[raw_e], unk.clone(), span);
    let n_ed = ctx.emit_prim(reg, PrimOp::ArrayLen, &[edits], int_f(), span);
    let zero = emit_int(ctx, reg, 0, span);
    let has_ed = ctx.emit_prim(reg, PrimOp::Lt, &[zero, n_ed], bool_f(), span);

    let (br_empty, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let base_e = ctx.emit_apply(br_empty, ApplyTarget::Indirect, &[cap_f, x], &unk, span);
    ctx.set_region_results(br_empty, &[base_e]);

    let (br_nonempty, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let first = ctx.emit_prim(
        br_nonempty,
        PrimOp::ArrayGet,
        &[edits, zero],
        unk.clone(),
        span,
    );
    let first_is_set = ctx.emit_prim(
        br_nonempty,
        PrimOp::AtomIs(atoms.set),
        &[first],
        bool_f(),
        span,
    );

    let (br_lazy, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let init_set = ctx.emit_prim(br_lazy, PrimOp::AtomPayload, &[first], unk.clone(), span);
    let one = emit_int(ctx, br_lazy, 1, span);
    let rem = ctx.emit_prim(br_lazy, PrimOp::Sub, &[n_ed, one], int_f(), span);
    let lazy_v = emit_counted_theta(ctx, br_lazy, rem, init_set, &unk, span, |c, th, k, cur| {
        let one_t = emit_int(c, th, 1, span);
        let eidx = c.emit_prim(th, PrimOp::Add, &[k, one_t], int_f(), span);
        let ed = c.emit_prim(th, PrimOp::ArrayGet, &[edits, eidx], unk.clone(), span);
        emit_apply_fn_edit(c, th, cur, ed, atoms, span)
    });
    ctx.set_region_results(br_lazy, &[lazy_v]);

    let (br_eager, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let init_v = ctx.emit_apply(br_eager, ApplyTarget::Indirect, &[cap_f, x], &unk, span);
    let eager_v = emit_counted_theta(
        ctx,
        br_eager,
        n_ed,
        init_v,
        &unk,
        span,
        |c, th, eidx, cur| {
            let ed = c.emit_prim(th, PrimOp::ArrayGet, &[edits, eidx], unk.clone(), span);
            emit_apply_fn_edit(c, th, cur, ed, atoms, span)
        },
    );
    ctx.set_region_results(br_eager, &[eager_v]);

    let non_v = ctx.emit_gamma(
        br_nonempty,
        first_is_set,
        &[],
        &[br_eager, br_lazy],
        &unk,
        span,
    );
    ctx.set_region_results(br_nonempty, &[non_v]);
    ctx.emit_gamma(reg, has_ed, &[], &[br_empty, br_nonempty], &unk, span)
}

fn emit_apply_fn_edit(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    cur: ValueId,
    edit: ValueId,
    atoms: PatchAtoms,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let is_set = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.set), &[edit], bool_f(), span);
    let (br_set, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let sv = ctx.emit_prim(br_set, PrimOp::AtomPayload, &[edit], unk.clone(), span);
    ctx.set_region_results(br_set, &[sv]);

    let (br_other, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let sticky = emit_is_patch_failure(ctx, br_other, cur, atoms, span);
    let (br_keep, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_keep, &[cur]);
    let (br_live, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let is_upd = ctx.emit_prim(
        br_live,
        PrimOp::AtomIs(atoms.update),
        &[edit],
        bool_f(),
        span,
    );
    let (br_upd, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let fn_v = ctx.emit_prim(br_upd, PrimOp::AtomPayload, &[edit], unk.clone(), span);
    let nv = ctx.emit_apply(br_upd, ApplyTarget::Indirect, &[fn_v, cur], &unk, span);
    ctx.set_region_results(br_upd, &[nv]);
    let (br_ins_del, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let is_ins = ctx.emit_prim(
        br_ins_del,
        PrimOp::AtomIs(atoms.insert),
        &[edit],
        bool_f(),
        span,
    );
    let (br_ex, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let ex = emit_atom(ctx, br_ex, atoms.exists, span);
    ctx.set_region_results(br_ex, &[ex]);
    let (br_ms, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let ms = emit_atom(ctx, br_ms, atoms.missing, span);
    ctx.set_region_results(br_ms, &[ms]);
    let id_v = ctx.emit_gamma(br_ins_del, is_ins, &[], &[br_ms, br_ex], &unk, span);
    ctx.set_region_results(br_ins_del, &[id_v]);
    let live_v = ctx.emit_gamma(br_live, is_upd, &[], &[br_ins_del, br_upd], &unk, span);
    ctx.set_region_results(br_live, &[live_v]);
    let oth_v = ctx.emit_gamma(br_other, sticky, &[], &[br_live, br_keep], &unk, span);
    ctx.set_region_results(br_other, &[oth_v]);
    ctx.emit_gamma(reg, is_set, &[], &[br_other, br_set], &unk, span)
}
