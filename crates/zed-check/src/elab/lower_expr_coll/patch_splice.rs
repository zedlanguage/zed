//! Canonical RVSDG ZIR lowering for dynamic positional `xs.splice(delta)`
//! (`design/03-04 §4.5`, `R5-03/ddg-static-gen-b`, `F-12`), preserving exact
//! gap-before-entry ordering (`[1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] }) == [1, 7, 5, 3]`)
//! and `#outOfBounds` checks.

use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
};

use super::patch::{PatchAtoms, bool_f, emit_atom, emit_counted_theta, emit_int, int_f};
use crate::elab::lower_expr_step::ZirLowerer;

/// Emits ZIR for dynamic `xs.splice(delta)` (`ArraySplice`).
#[expect(
    clippy::too_many_arguments,
    reason = "array splice lowering threads lowerer, array, delta, mode flags, fact, and span"
)]
pub(super) fn emit_array_splice(
    ctx: &mut ZirLowerer<'_>,
    arr_v: ValueId,
    delta_v: ValueId,
    ranked: bool,
    array_edits: bool,
    check_oob: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let atoms = PatchAtoms::lookup(ctx);
    let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[arr_v], int_f(), span);
    if !check_oob {
        return emit_splice_build(
            ctx,
            reg,
            arr_v,
            delta_v,
            len,
            ranked,
            array_edits,
            atoms,
            &fact,
            span,
        );
    }
    let all_ok = emit_splice_oob_check(ctx, reg, delta_v, len, ranked, array_edits, atoms, span);
    let (br_oob, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let oob = emit_atom(ctx, br_oob, atoms.oob, span);
    ctx.set_region_results(br_oob, &[oob]);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let built = emit_splice_build(
        ctx,
        br_ok,
        arr_v,
        delta_v,
        len,
        ranked,
        array_edits,
        atoms,
        &fact,
        span,
    );
    ctx.set_region_results(br_ok, &[built]);
    ctx.emit_gamma(reg, all_ok, &[], &[br_oob, br_ok], &fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "splice OOB precheck threads lowerer, region, delta, len, mode flags, atoms, and span"
)]
fn emit_splice_oob_check(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    delta_v: ValueId,
    len: ValueId,
    ranked: bool,
    array_edits: bool,
    atoms: PatchAtoms,
    span: Span,
) -> ValueId {
    let keys = ctx.emit_prim(reg, PrimOp::MapKeys, &[delta_v], EdgeFact::unknown(), span);
    let n_keys = ctx.emit_prim(reg, PrimOp::ArrayLen, &[keys], int_f(), span);
    let init_ok = ctx.emit_const(reg, ConstVal::Bool(true), bool_f(), span);
    emit_counted_theta(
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
            let le_n = c.emit_prim(th, PrimOp::Le, &[k, len], bool_f(), span);
            let in_b = c.emit_prim(th, PrimOp::And, &[ge0, le_n], bool_f(), span);
            let is_end = c.emit_prim(th, PrimOp::Eq, &[k, len], bool_f(), span);
            let (br_mid, _) = c.create_region(RegionKind::GammaBranch, &[]);
            c.set_region_results(br_mid, &[in_b]);
            let (br_end, _) = c.create_region(RegionKind::GammaBranch, &[]);
            let raw_e = c.emit_prim(
                br_end,
                PrimOp::MapGet,
                &[delta_v, k],
                EdgeFact::unknown(),
                span,
            );
            let edits = materialize_edits_arr(c, br_end, raw_e, ranked, array_edits, span);
            let n_ed = c.emit_prim(br_end, PrimOp::ArrayLen, &[edits], int_f(), span);
            let end_ok = emit_counted_theta(
                c,
                br_end,
                n_ed,
                in_b,
                &bool_f(),
                span,
                |c2, th2, eidx, a| {
                    let ed = c2.emit_prim(
                        th2,
                        PrimOp::ArrayGet,
                        &[edits, eidx],
                        EdgeFact::unknown(),
                        span,
                    );
                    let is_ins =
                        c2.emit_prim(th2, PrimOp::AtomIs(atoms.insert), &[ed], bool_f(), span);
                    c2.emit_prim(th2, PrimOp::And, &[a, is_ins], bool_f(), span)
                },
            );
            c.set_region_results(br_end, &[end_ok]);
            let step_ok = c.emit_gamma(th, is_end, &[], &[br_mid, br_end], &bool_f(), span);
            c.emit_prim(th, PrimOp::And, &[ok, step_ok], bool_f(), span)
        },
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "splice builder threads lowerer, region, array, delta, len, mode flags, atoms, fact, and span"
)]
fn emit_splice_build(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arr_v: ValueId,
    delta_v: ValueId,
    len: ValueId,
    ranked: bool,
    array_edits: bool,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let one = emit_int(ctx, reg, 1, span);
    let limit = ctx.emit_prim(reg, PrimOp::Add, &[len, one], int_f(), span);
    let init_out = ctx.emit_prim(reg, PrimOp::ArrayMake, &[], fact.clone(), span);
    emit_counted_theta(ctx, reg, limit, init_out, fact, span, |c, th, idx, out| {
        let has_d = c.emit_prim(th, PrimOp::MapContains, &[delta_v, idx], bool_f(), span);
        let in_len = c.emit_prim(th, PrimOp::Lt, &[idx, len], bool_f(), span);

        // No delta at `idx`: copy `arr[idx]` iff `idx < len`.
        let (br_plain, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let (br_tail, _) = c.create_region(RegionKind::GammaBranch, &[]);
        c.set_region_results(br_tail, &[out]);
        let (br_copy, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let elem = c.emit_prim(
            br_copy,
            PrimOp::ArrayGet,
            &[arr_v, idx],
            EdgeFact::unknown(),
            span,
        );
        let pushed = c.emit_prim(br_copy, PrimOp::ArrayPush, &[out, elem], fact.clone(), span);
        c.set_region_results(br_copy, &[pushed]);
        let plain_out = c.emit_gamma(br_plain, in_len, &[], &[br_tail, br_copy], fact, span);
        c.set_region_results(br_plain, &[plain_out]);

        // Delta present at `idx`: Phase A emits `#insert(v)` into gap before `idx`;
        // Phase B transforms entry `idx` (when `idx < len`) via `#set`/`#update`/`#delete`.
        let (br_edit, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let raw_e = c.emit_prim(
            br_edit,
            PrimOp::MapGet,
            &[delta_v, idx],
            EdgeFact::unknown(),
            span,
        );
        let edits = materialize_edits_arr(c, br_edit, raw_e, ranked, array_edits, span);
        let n_ed = c.emit_prim(br_edit, PrimOp::ArrayLen, &[edits], int_f(), span);
        let after_ins = emit_splice_gap_inserts(c, br_edit, out, edits, n_ed, atoms, fact, span);

        let (br_end_gap, _) = c.create_region(RegionKind::GammaBranch, &[]);
        c.set_region_results(br_end_gap, &[after_ins]);
        let (br_entry, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let after_entry = emit_splice_entry_phase(
            c, br_entry, arr_v, idx, after_ins, edits, n_ed, atoms, fact, span,
        );
        c.set_region_results(br_entry, &[after_entry]);
        let edit_out = c.emit_gamma(br_edit, in_len, &[], &[br_end_gap, br_entry], fact, span);
        c.set_region_results(br_edit, &[edit_out]);

        c.emit_gamma(th, has_d, &[], &[br_plain, br_edit], fact, span)
    })
}

fn materialize_edits_arr(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    raw_e: ValueId,
    ranked: bool,
    array_edits: bool,
    span: Span,
) -> ValueId {
    if ranked {
        ctx.emit_prim(reg, PrimOp::MapValues, &[raw_e], EdgeFact::unknown(), span)
    } else if array_edits {
        raw_e
    } else {
        ctx.emit_prim(reg, PrimOp::ArrayMake, &[raw_e], EdgeFact::unknown(), span)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "splice gap-insert phase threads lowerer, region, out array, edits, count, atoms, fact, and span"
)]
fn emit_splice_gap_inserts(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    out: ValueId,
    edits: ValueId,
    n_ed: ValueId,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    emit_counted_theta(ctx, reg, n_ed, out, fact, span, |c, th, eidx, acc| {
        let ed = c.emit_prim(
            th,
            PrimOp::ArrayGet,
            &[edits, eidx],
            EdgeFact::unknown(),
            span,
        );
        let is_ins = c.emit_prim(th, PrimOp::AtomIs(atoms.insert), &[ed], bool_f(), span);
        let (br_no, _) = c.create_region(RegionKind::GammaBranch, &[]);
        c.set_region_results(br_no, &[acc]);
        let (br_yes, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let iv = c.emit_prim(
            br_yes,
            PrimOp::AtomPayload,
            &[ed],
            EdgeFact::unknown(),
            span,
        );
        let pushed = c.emit_prim(br_yes, PrimOp::ArrayPush, &[acc, iv], fact.clone(), span);
        c.set_region_results(br_yes, &[pushed]);
        c.emit_gamma(th, is_ins, &[], &[br_no, br_yes], fact, span)
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "splice entry phase threads lowerer, region, arr, idx, out, edits, count, atoms, fact, and span"
)]
fn emit_splice_entry_phase(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arr_v: ValueId,
    idx: ValueId,
    out: ValueId,
    edits: ValueId,
    n_ed: ValueId,
    atoms: PatchAtoms,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let orig = ctx.emit_prim(reg, PrimOp::ArrayGet, &[arr_v, idx], unk.clone(), span);
    let init_alive = ctx.emit_const(reg, ConstVal::Bool(true), bool_f(), span);
    let zero = emit_int(ctx, reg, 0, span);
    let has_ed = ctx.emit_prim(reg, PrimOp::Lt, &[zero, n_ed], bool_f(), span);

    // Run a 3-state Theta `(eidx, alive, cur)` when `n_ed > 0`.
    let (br_none, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let p0 = ctx.emit_prim(br_none, PrimOp::ArrayPush, &[out, orig], fact.clone(), span);
    ctx.set_region_results(br_none, &[p0]);

    let (br_some, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (th_rid, tp) = ctx.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(bool_f()),
            ParamSpec::new(unk.clone()),
        ],
    );
    let (eidx, alive, cur) = (tp[0], tp[1], tp[2]);
    let ed = ctx.emit_prim(th_rid, PrimOp::ArrayGet, &[edits, eidx], unk.clone(), span);
    let (n_alive, n_cur) = emit_splice_entry_step(ctx, th_rid, alive, cur, ed, atoms, span);
    let one = emit_int(ctx, th_rid, 1, span);
    let n_idx = ctx.emit_prim(th_rid, PrimOp::Add, &[eidx, one], int_f(), span);
    let cont = ctx.emit_prim(th_rid, PrimOp::Lt, &[n_idx, n_ed], bool_f(), span);
    ctx.set_region_results(th_rid, &[cont, n_idx, n_alive, n_cur]);

    let th_res = ctx.builder.emit_theta(
        br_some,
        th_rid,
        &[zero, init_alive, orig],
        &[int_f(), bool_f(), unk],
        span,
    );
    let outs = ctx.try_zir(th_res, (NodeId(0), Vec::new())).1;
    let fin_alive = outs.get(1).copied().unwrap_or(init_alive);
    let fin_cur = outs.get(2).copied().unwrap_or(orig);
    let (br_dead, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_dead, &[out]);
    let (br_keep, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let pushed = ctx.emit_prim(
        br_keep,
        PrimOp::ArrayPush,
        &[out, fin_cur],
        fact.clone(),
        span,
    );
    ctx.set_region_results(br_keep, &[pushed]);
    let fin_out = ctx.emit_gamma(br_some, fin_alive, &[], &[br_dead, br_keep], fact, span);
    ctx.set_region_results(br_some, &[fin_out]);
    ctx.emit_gamma(reg, has_ed, &[], &[br_none, br_some], fact, span)
}

fn emit_splice_entry_step(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    alive: ValueId,
    cur: ValueId,
    ed: ValueId,
    atoms: PatchAtoms,
    span: Span,
) -> (ValueId, ValueId) {
    let unk = EdgeFact::unknown();
    let is_set = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.set), &[ed], bool_f(), span);
    let is_del = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.delete), &[ed], bool_f(), span);
    let is_upd = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.update), &[ed], bool_f(), span);

    // Next `alive`: `#set` -> `true`; `#delete` -> `false`; else unchanged.
    let t_const = ctx.emit_const(reg, ConstVal::Bool(true), bool_f(), span);
    let f_const = ctx.emit_const(reg, ConstVal::Bool(false), bool_f(), span);
    let (br_a_set, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_a_set, &[t_const]);
    let (br_a_other, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_a_del, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_a_del, &[f_const]);
    let (br_a_keep, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_a_keep, &[alive]);
    let a_other = ctx.emit_gamma(
        br_a_other,
        is_del,
        &[],
        &[br_a_keep, br_a_del],
        &bool_f(),
        span,
    );
    ctx.set_region_results(br_a_other, &[a_other]);
    let next_alive = ctx.emit_gamma(reg, is_set, &[], &[br_a_other, br_a_set], &bool_f(), span);

    // Next `cur`: `#set(v)` -> `v`; `#update(f)` (when alive) -> `f(cur)`; else `cur`.
    let (br_v_set, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let sv = ctx.emit_prim(br_v_set, PrimOp::AtomPayload, &[ed], unk.clone(), span);
    ctx.set_region_results(br_v_set, &[sv]);
    let (br_v_other, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let can_u = ctx.emit_prim(br_v_other, PrimOp::And, &[is_upd, alive], bool_f(), span);
    let (br_v_keep, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_v_keep, &[cur]);
    let (br_v_upd, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let fn_v = ctx.emit_prim(br_v_upd, PrimOp::AtomPayload, &[ed], unk.clone(), span);
    let nv = ctx.emit_apply(br_v_upd, ApplyTarget::Indirect, &[fn_v, cur], &unk, span);
    ctx.set_region_results(br_v_upd, &[nv]);
    let v_other = ctx.emit_gamma(br_v_other, can_u, &[], &[br_v_keep, br_v_upd], &unk, span);
    ctx.set_region_results(br_v_other, &[v_other]);
    let next_cur = ctx.emit_gamma(reg, is_set, &[], &[br_v_other, br_v_set], &unk, span);
    (next_alive, next_cur)
}
