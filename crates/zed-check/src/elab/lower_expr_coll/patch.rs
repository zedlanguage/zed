//! Canonical RVSDG ZIR lowering for dynamic `m.patch(delta)`, `xs.patch(delta)`,
//! and `f.patch(delta)` (`design/03-04 §4.5`, `R5-03/ddg-static-gen-b`, `F-12`).

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::elab::lower_expr_step::ZirLowerer;

/// Pre-interned edit & failure atom symbols looked up once per lowering site.
#[derive(Clone, Copy)]
pub(super) struct PatchAtoms {
    pub(super) set: SymId,
    pub(super) insert: SymId,
    pub(super) delete: SymId,
    pub(super) update: SymId,
    pub(super) exists: SymId,
    pub(super) missing: SymId,
    pub(super) oob: SymId,
}

impl PatchAtoms {
    pub(super) fn lookup(ctx: &ZirLowerer<'_>) -> Self {
        let g = |s| ctx.interner.get(s).unwrap_or(SymId(u32::MAX));
        Self {
            set: g("set"),
            insert: g("insert"),
            delete: g("delete"),
            update: g("update"),
            exists: g("exists"),
            missing: g("missing"),
            oob: g("outOfBounds"),
        }
    }
}

pub(super) fn emit_is_patch_failure(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    val: ValueId,
    atoms: PatchAtoms,
    span: Span,
) -> ValueId {
    let is_ex = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.exists), &[val], bool_f(), span);
    let is_ms = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.missing), &[val], bool_f(), span);
    ctx.emit_prim(reg, PrimOp::Or, &[is_ex, is_ms], bool_f(), span)
}

pub(super) fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

pub(super) fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub(super) fn emit_int(ctx: &mut ZirLowerer<'_>, reg: RegionId, n: i64, span: Span) -> ValueId {
    ctx.emit_const(reg, ConstVal::Int(Int::from(n)), int_f(), span)
}

pub(super) fn emit_atom(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    sym: SymId,
    span: Span,
) -> ValueId {
    ctx.emit_const(
        reg,
        ConstVal::Atom(sym),
        EdgeFact::typed(ZirType::Atom(Some(sym))),
        span,
    )
}

/// Emits a guarded `for idx in 0..limit` `Theta` loop updating a single state
/// value `init_acc`, returning the final `acc` (or `init_acc` when `limit <= 0`).
pub(super) fn emit_counted_theta<F>(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    limit: ValueId,
    init_acc: ValueId,
    acc_fact: &EdgeFact,
    span: Span,
    mut body_fn: F,
) -> ValueId
where
    F: FnMut(&mut ZirLowerer<'_>, RegionId, ValueId, ValueId) -> ValueId,
{
    let zero = emit_int(ctx, reg, 0, span);
    let has_any = ctx.emit_prim(reg, PrimOp::Lt, &[zero, limit], bool_f(), span);
    let (br_skip, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_skip, &[init_acc]);

    let (br_run, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (th_rid, tparams) = ctx.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(acc_fact.clone())],
    );
    let (idx, acc) = (tparams[0], tparams[1]);
    let next_acc = body_fn(ctx, th_rid, idx, acc);
    let one = emit_int(ctx, th_rid, 1, span);
    let next_idx = ctx.emit_prim(th_rid, PrimOp::Add, &[idx, one], int_f(), span);
    let cont = ctx.emit_prim(th_rid, PrimOp::Lt, &[next_idx, limit], bool_f(), span);
    ctx.set_region_results(th_rid, &[cont, next_idx, next_acc]);

    let th_res = ctx.builder.emit_theta(
        br_run,
        th_rid,
        &[zero, init_acc],
        &[int_f(), acc_fact.clone()],
        span,
    );
    let outs = ctx.try_zir(th_res, (NodeId(0), Vec::new())).1;
    let out_acc = outs.get(1).copied().unwrap_or(init_acc);
    ctx.set_region_results(br_run, &[out_acc]);

    ctx.emit_gamma(reg, has_any, &[], &[br_skip, br_run], acc_fact, span)
}

/// Emits ZIR for dynamic `m.patch(delta)` (`MapPatch`).
pub(super) fn emit_map_patch(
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
