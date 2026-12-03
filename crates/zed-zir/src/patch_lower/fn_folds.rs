//! Sticky-atom ZIR slot folders (`Set`, `Insert`, `Delete`, `Update`) for
//! [`super::fn_overlay`] and out-of-band `deleted_ranks` update helper for `Seq`.

use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::{PatchEditKind, PatchEditSpec, PatchUpdateOp};
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};

use super::LowerAtoms;
use super::fn_emit::FnEmitter;

#[expect(
    clippy::too_many_arguments,
    reason = "folds Set/Insert/Delete/Update edits with sticky failure atoms in ZIR"
)]
pub(super) fn fold_fn_edits(
    em: &mut FnEmitter<'_>,
    reg: RegionId,
    mut pres: ValueId,
    mut val: ValueId,
    edits: &[PatchEditSpec],
    val_f: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    sp: Span,
) -> (ValueId, ValueId) {
    for edit in edits {
        match edit.kind {
            PatchEditKind::Set => {
                pres = em.emit_const(reg, ConstVal::Bool(true), pure_bool_fact(), sp);
                val = em.emit_int(reg, edit.value.unwrap_or(0), sp);
            }
            PatchEditKind::Insert => {
                let ins_v = em.emit_int(reg, edit.value.unwrap_or(0), sp);
                (pres, val) = fold_fn_insert(em, reg, pres, val, ins_v, val_f, atoms.exists, sp);
            }
            PatchEditKind::Delete => {
                (pres, val) = fold_fn_delete(em, reg, pres, val, val_f, atoms.missing, sp);
            }
            PatchEditKind::Update => {
                let op = edit.update_op.unwrap_or(PatchUpdateOp::Identity);
                (pres, val) = fold_fn_update(em, reg, pres, val, op, val_f, atoms, interner, sp);
            }
        }
    }
    (pres, val)
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky Insert transitions Absent->Present(v), Present->#exists, Failed(a)->Failed(a)"
)]
fn fold_fn_insert(
    em: &mut FnEmitter<'_>,
    reg: RegionId,
    pres: ValueId,
    val: ValueId,
    ins_v: ValueId,
    val_f: &EdgeFact,
    exists: SymId,
    sp: Span,
) -> (ValueId, ValueId) {
    let out_facts = [pure_bool_fact(), val_f.clone()];
    let specs = [
        ParamSpec::new(val_f.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_abs, pa) = em.create_region(RegionKind::GammaBranch, &specs);
    let t0 = em.emit_const(br_abs, ConstVal::Bool(true), pure_bool_fact(), sp);
    em.set_results(br_abs, &[t0, pa[1]]);

    let (br_pres, pp) = em.create_region(RegionKind::GammaBranch, &specs);
    let is_atom = em.emit_prim(br_pres, PrimOp::IsAnyAtom, &[pp[0]], pure_bool_fact(), sp);
    let in_specs = [ParamSpec::new(val_f.clone())];
    let (br_val, _) = em.create_region(RegionKind::GammaBranch, &in_specs);
    let t1 = em.emit_const(br_val, ConstVal::Bool(true), pure_bool_fact(), sp);
    let ex = em.emit_const(br_val, ConstVal::Atom(exists), atom_fact(exists), sp);
    em.set_results(br_val, &[t1, ex]);
    let (br_st, ps) = em.create_region(RegionKind::GammaBranch, &in_specs);
    let t2 = em.emit_const(br_st, ConstVal::Bool(true), pure_bool_fact(), sp);
    em.set_results(br_st, &[t2, ps[0]]);
    let inner = em.emit_gamma(br_pres, is_atom, &[pp[0]], &[br_val, br_st], &out_facts, sp);
    em.set_results(br_pres, &inner);

    let outs = em.emit_gamma(reg, pres, &[val, ins_v], &[br_abs, br_pres], &out_facts, sp);
    (outs[0], outs[1])
}

fn fold_fn_delete(
    em: &mut FnEmitter<'_>,
    reg: RegionId,
    pres: ValueId,
    val: ValueId,
    val_f: &EdgeFact,
    missing: SymId,
    sp: Span,
) -> (ValueId, ValueId) {
    let out_facts = [pure_bool_fact(), val_f.clone()];
    let specs = [ParamSpec::new(val_f.clone())];
    let (br_abs, _) = em.create_region(RegionKind::GammaBranch, &specs);
    let t0 = em.emit_const(br_abs, ConstVal::Bool(true), pure_bool_fact(), sp);
    let m = em.emit_const(br_abs, ConstVal::Atom(missing), atom_fact(missing), sp);
    em.set_results(br_abs, &[t0, m]);

    let (br_pres, pp) = em.create_region(RegionKind::GammaBranch, &specs);
    let is_atom = em.emit_prim(br_pres, PrimOp::IsAnyAtom, &[pp[0]], pure_bool_fact(), sp);
    let (br_ok, po) = em.create_region(RegionKind::GammaBranch, &specs);
    let f = em.emit_const(br_ok, ConstVal::Bool(false), pure_bool_fact(), sp);
    em.set_results(br_ok, &[f, po[0]]);
    let (br_st, ps) = em.create_region(RegionKind::GammaBranch, &specs);
    let t2 = em.emit_const(br_st, ConstVal::Bool(true), pure_bool_fact(), sp);
    em.set_results(br_st, &[t2, ps[0]]);
    let inner = em.emit_gamma(br_pres, is_atom, &[pp[0]], &[br_ok, br_st], &out_facts, sp);
    em.set_results(br_pres, &inner);

    let outs = em.emit_gamma(reg, pres, &[val], &[br_abs, br_pres], &out_facts, sp);
    (outs[0], outs[1])
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky Update transitions Absent->#missing, Present->op(v), Failed(a)->Failed(a)"
)]
fn fold_fn_update(
    em: &mut FnEmitter<'_>,
    reg: RegionId,
    pres: ValueId,
    val: ValueId,
    op: PatchUpdateOp,
    val_f: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    sp: Span,
) -> (ValueId, ValueId) {
    let out_facts = [pure_bool_fact(), val_f.clone()];
    let specs = [ParamSpec::new(val_f.clone())];
    let (br_abs, _) = em.create_region(RegionKind::GammaBranch, &specs);
    let t0 = em.emit_const(br_abs, ConstVal::Bool(true), pure_bool_fact(), sp);
    let m = em.emit_const(
        br_abs,
        ConstVal::Atom(atoms.missing),
        atom_fact(atoms.missing),
        sp,
    );
    em.set_results(br_abs, &[t0, m]);

    let (br_pres, pp) = em.create_region(RegionKind::GammaBranch, &specs);
    let is_atom = em.emit_prim(br_pres, PrimOp::IsAnyAtom, &[pp[0]], pure_bool_fact(), sp);
    let (br_ok, po) = em.create_region(RegionKind::GammaBranch, &specs);
    let t1 = em.emit_const(br_ok, ConstVal::Bool(true), pure_bool_fact(), sp);
    let nv = match op {
        PatchUpdateOp::Identity => po[0],
        PatchUpdateOp::AddConst(d) => {
            let dv = em.emit_int(br_ok, d, sp);
            em.emit_prim(br_ok, PrimOp::Add, &[po[0], dv], val_f.clone(), sp)
        }
        PatchUpdateOp::MulConst(k) => {
            let kv = em.emit_int(br_ok, k, sp);
            em.emit_prim(br_ok, PrimOp::Mul, &[po[0], kv], val_f.clone(), sp)
        }
        PatchUpdateOp::EmitFailureAtom(id) => {
            let sym = atoms.intern_custom(id, interner);
            em.emit_const(br_ok, ConstVal::Atom(sym), atom_fact(sym), sp)
        }
    };
    em.set_results(br_ok, &[t1, nv]);
    let (br_st, ps) = em.create_region(RegionKind::GammaBranch, &specs);
    let t2 = em.emit_const(br_st, ConstVal::Bool(true), pure_bool_fact(), sp);
    em.set_results(br_st, &[t2, ps[0]]);
    let inner = em.emit_gamma(br_pres, is_atom, &[pp[0]], &[br_ok, br_st], &out_facts, sp);
    em.set_results(br_pres, &inner);

    let outs = em.emit_gamma(reg, pres, &[val], &[br_abs, br_pres], &out_facts, sp);
    (outs[0], outs[1])
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq entry rank-update helper updates (cur_entries, deleted_ranks) without in-band value sentinels"
)]
pub(crate) fn emit_seq_entry_update_at_rank(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur_entries: ValueId,
    deleted_ranks: ValueId,
    rank: ValueId,
    key_v: ValueId,
    ops: &[PatchEditSpec],
    coll_fact: &EdgeFact,
    del_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> (ValueId, ValueId) {
    let old_pair = a.emit_prim(
        reg,
        PrimOp::ArrayGet,
        &[cur_entries, rank],
        pair_fact.clone(),
        span,
    );
    let old_v = a.emit_prim(
        reg,
        PrimOp::TupleGet(1),
        &[old_pair],
        val_fact.clone(),
        span,
    );
    let init_t = a.emit_const(reg, ConstVal::Bool(true), pure_bool_fact(), span);
    let (fp, fv) =
        super::fold_slot_edits_zir(a, reg, init_t, old_v, ops, val_fact, atoms, interner, span);
    emit_seq_rank_gamma(
        a,
        reg,
        (fp, cur_entries, deleted_ranks, rank, key_v, fv),
        coll_fact,
        del_fact,
        pair_fact,
        val_fact,
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "rank Gamma branch marks deleted_ranks or writes updated (key, val) pair"
)]
fn emit_seq_rank_gamma(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    inputs: (ValueId, ValueId, ValueId, ValueId, ValueId, ValueId),
    coll_fact: &EdgeFact,
    del_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    span: Span,
) -> (ValueId, ValueId) {
    let (fp, cur_entries, deleted_ranks, rank, key_v, fv) = inputs;
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(del_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(val_fact.clone()),
    ];
    let out_facts = [coll_fact.clone(), del_fact.clone()];
    let (br_del, pd) = a.create_region(RegionKind::GammaBranch, &specs);
    let t_b = a.emit_const(br_del, ConstVal::Bool(true), pure_bool_fact(), span);
    let marked = a.emit_prim(
        br_del,
        PrimOp::MapSet,
        &[pd[1], pd[2], t_b],
        del_fact.clone(),
        span,
    );
    a.set_region_results(br_del, &[pd[0], marked]);

    let (br_keep, pk) = a.create_region(RegionKind::GammaBranch, &specs);
    let new_pair = a.emit_prim(
        br_keep,
        PrimOp::TupleMake,
        &[pk[3], pk[4]],
        pair_fact.clone(),
        span,
    );
    let updated = a.emit_prim(
        br_keep,
        PrimOp::ArraySet,
        &[pk[0], pk[2], new_pair],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_keep, &[updated, pk[1]]);

    let outs = a.emit_gamma(
        reg,
        fp,
        &[cur_entries, deleted_ranks, rank, key_v, fv],
        &[br_del, br_keep],
        &out_facts,
        span,
    );
    (outs[0], outs[1])
}
