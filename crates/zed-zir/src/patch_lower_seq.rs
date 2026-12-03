//! Faithful `O(E)` RVSDG lowering for origin-keyed `Seq` `patch` and atomic-wave
//! `splice` backing [`crate::patch_lower`], tracking deleted ranks out-of-band
//! via `Map(Int, Bool)` so arbitrary user atom values round-trip losslessly.

use zed_intern::Interner;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{CostHint, EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::{PatchEditKind, PatchEditSpec, PatchPlan};
use crate::patch_lower::{
    LowerAtoms, deleted_ranks_fact, elem_val_fact, emit_seq_entry_update_at_rank,
    fold_slot_edits_zir, pure_fact, seq_index_fact, seq_pair_fact,
};
use crate::patch_lower_seq_loops::{
    assemble_seq_splice_theta, build_origin_index_theta, compact_deleted_seq_theta,
    emit_seq_tail_inserts,
};
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};

pub(crate) fn lower_seq_patch(
    a: &mut ZirAppender<'_>,
    body: RegionId,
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
    let pair_fact = seq_pair_fact(plan, &val_fact);
    let idx_fact = seq_index_fact(plan);
    let del_fact = deleted_ranks_fact();
    let idx_map = build_origin_index_theta(a, body, target, coll_fact, &pair_fact, &idx_fact, span);
    let mut cur_entries = target;
    let mut deleted_ranks = a.emit_prim(body, PrimOp::MapMake, &[], del_fact.clone(), span);
    let mut appends = a.emit_prim(body, PrimOp::ArrayMake, &[], coll_fact.clone(), span);
    let mut has_delete = false;
    let mut i = 0usize;
    while i < plan.edits.len() {
        let key = plan.edits[i].key;
        let start = i;
        while i < plan.edits.len() && plan.edits[i].key == key {
            if plan.edits[i].kind == PatchEditKind::Delete {
                has_delete = true;
            }
            i += 1;
        }
        let group = &plan.edits[start..i];
        (cur_entries, deleted_ranks, appends) = emit_seq_patch_group(
            a,
            body,
            (cur_entries, deleted_ranks, appends, idx_map),
            key,
            group,
            (coll_fact, &del_fact, &pair_fact, &val_fact, &idx_fact),
            atoms,
            interner,
            span,
        );
    }
    let kept = if has_delete {
        compact_deleted_seq_theta(
            a,
            body,
            cur_entries,
            deleted_ranks,
            coll_fact,
            &del_fact,
            &pair_fact,
            span,
        )
    } else {
        cur_entries
    };
    a.emit_prim(
        body,
        PrimOp::ArrayConcat,
        &[kept, appends],
        coll_fact.clone(),
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq patch group helper threads appender, region, carrier tuple, key, group, facts, atoms, interner, and span"
)]
fn emit_seq_patch_group(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    state: (ValueId, ValueId, ValueId, ValueId),
    key: i64,
    group: &[PatchEditSpec],
    facts: (&EdgeFact, &EdgeFact, &EdgeFact, &EdgeFact, &EdgeFact),
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> (ValueId, ValueId, ValueId) {
    let (cur_entries, deleted_ranks, appends, idx_map) = state;
    let (coll_fact, del_fact, pair_fact, val_fact, idx_fact) = facts;
    let key_v = a.emit_int(reg, key, span);
    let has = a.emit_prim(
        reg,
        PrimOp::MapContains,
        &[idx_map, key_v],
        pure_bool_fact(),
        span,
    );
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(del_fact.clone()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(idx_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let out_facts = [coll_fact.clone(), del_fact.clone(), coll_fact.clone()];
    let br_abs = emit_seq_patch_absent_branch(
        a, &specs, group, coll_fact, pair_fact, val_fact, atoms, interner, span,
    );
    let br_pres = emit_seq_patch_present_branch(
        a, &specs, group, coll_fact, del_fact, pair_fact, val_fact, atoms, interner, span,
    );
    let outs = a.emit_gamma(
        reg,
        has,
        &[cur_entries, deleted_ranks, appends, idx_map, key_v],
        &[br_abs, br_pres],
        &out_facts,
        span,
    );
    (outs[0], outs[1], outs[2])
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq patch absent-branch helper threads appender, specs, group, facts, atoms, interner, and span"
)]
fn emit_seq_patch_absent_branch(
    a: &mut ZirAppender<'_>,
    specs: &[ParamSpec],
    group: &[PatchEditSpec],
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> RegionId {
    let (br_abs, pa) = a.create_region(RegionKind::GammaBranch, specs);
    let init_f = a.emit_const(br_abs, ConstVal::Bool(false), pure_bool_fact(), span);
    let init_m = a.emit_const(
        br_abs,
        ConstVal::Atom(atoms.missing),
        atom_fact(atoms.missing),
        span,
    );
    let (fp, fv) = fold_slot_edits_zir(
        a, br_abs, init_f, init_m, group, val_fact, atoms, interner, span,
    );
    let app_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(val_fact.clone()),
    ];
    let (br_skip, ps) = a.create_region(RegionKind::GammaBranch, &app_specs);
    a.set_region_results(br_skip, &[ps[0]]);
    let (br_push, pp) = a.create_region(RegionKind::GammaBranch, &app_specs);
    let tup = a.emit_prim(
        br_push,
        PrimOp::TupleMake,
        &[pp[1], pp[2]],
        pair_fact.clone(),
        span,
    );
    let pushed = a.emit_prim(
        br_push,
        PrimOp::ArrayPush,
        &[pp[0], tup],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_push, &[pushed]);
    let next_app = a
        .emit_gamma(
            br_abs,
            fp,
            &[pa[2], pa[4], fv],
            &[br_skip, br_push],
            std::slice::from_ref(coll_fact),
            span,
        )
        .first()
        .copied()
        .unwrap_or(pa[2]);
    a.set_region_results(br_abs, &[pa[0], pa[1], next_app]);
    br_abs
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq patch present-branch helper threads appender, specs, group, facts, atoms, interner, and span"
)]
fn emit_seq_patch_present_branch(
    a: &mut ZirAppender<'_>,
    specs: &[ParamSpec],
    group: &[PatchEditSpec],
    coll_fact: &EdgeFact,
    del_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> RegionId {
    let (br_pres, pr) = a.create_region(RegionKind::GammaBranch, specs);
    let rank = a.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[pr[3], pr[4]],
        pure_int_fact(),
        span,
    );
    let (next_entries, next_del) = emit_seq_entry_update_at_rank(
        a, br_pres, pr[0], pr[1], rank, pr[4], group, coll_fact, del_fact, pair_fact, val_fact,
        atoms, interner, span,
    );
    a.set_region_results(br_pres, &[next_entries, next_del, pr[2]]);
    br_pres
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq splice lowerer threads appender, region, target, plan, facts, atoms, and interner"
)]
pub(crate) fn lower_seq_splice(
    a: &mut ZirAppender<'_>,
    body: RegionId,
    target: ValueId,
    plan: &PatchPlan,
    coll_fact: &EdgeFact,
    out_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> ValueId {
    if plan.edits.is_empty() {
        return target;
    }
    let span = plan.span;
    let val_fact = elem_val_fact(plan, atoms);
    let pair_fact = seq_pair_fact(plan, &val_fact);
    let idx_fact = seq_index_fact(plan);
    let idx_map = build_origin_index_theta(a, body, target, coll_fact, &pair_fact, &idx_fact, span);
    if !plan.domain_prune.may_emit_missing {
        return emit_seq_splice_wave(
            a, body, target, idx_map, plan, coll_fact, &pair_fact, &val_fact, atoms, interner,
        );
    }
    let all_found = emit_all_keys_found(a, body, idx_map, &plan.edits, span);
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(idx_fact.clone()),
    ];
    let (br_miss, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let miss_v = a.emit_const(
        br_miss,
        ConstVal::Atom(atoms.missing),
        atom_fact(atoms.missing),
        span,
    );
    a.set_region_results(br_miss, &[miss_v]);

    let (br_ok, pok) = a.create_region(RegionKind::GammaBranch, &specs);
    let spliced = emit_seq_splice_wave(
        a, br_ok, pok[0], pok[1], plan, coll_fact, &pair_fact, &val_fact, atoms, interner,
    );
    a.set_region_results(br_ok, &[spliced]);

    a.emit_gamma(
        body,
        all_found,
        &[target, idx_map],
        &[br_miss, br_ok],
        std::slice::from_ref(out_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(target)
}

fn emit_all_keys_found(
    a: &mut ZirAppender<'_>,
    body: RegionId,
    idx_map: ValueId,
    edits: &[PatchEditSpec],
    span: Span,
) -> ValueId {
    let mut all_found = a.emit_const(body, ConstVal::Bool(true), pure_bool_fact(), span);
    let mut i = 0usize;
    while i < edits.len() {
        let e = &edits[i];
        let key_id = (e.is_seq_end, e.key);
        while i < edits.len() && (edits[i].is_seq_end, edits[i].key) == key_id {
            i += 1;
        }
        if !e.is_seq_end {
            let kv = a.emit_int(body, e.key, span);
            let found = a.emit_prim(
                body,
                PrimOp::MapContains,
                &[idx_map, kv],
                pure_bool_fact(),
                span,
            );
            all_found = a.emit_prim(
                body,
                PrimOp::And,
                &[all_found, found],
                pure_bool_fact(),
                span,
            );
        }
    }
    all_found
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq splice wave helper threads appender, region, target, idx_map, plan, facts, atoms, and interner"
)]
fn emit_seq_splice_wave(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    target: ValueId,
    idx_map: ValueId,
    plan: &PatchPlan,
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> ValueId {
    let span = plan.span;
    let gap_map_fact = pure_fact(
        ZirType::Map(Box::new(ZirType::Int), Box::new(coll_fact.ty.clone())),
        CostHint::Linear,
    );
    let del_fact = deleted_ranks_fact();
    let mut cur_entries = target;
    let mut deleted_ranks = a.emit_prim(reg, PrimOp::MapMake, &[], del_fact.clone(), span);
    let mut gap_inserts = a.emit_prim(reg, PrimOp::MapMake, &[], gap_map_fact.clone(), span);
    let mut tail_inserts = a.emit_prim(reg, PrimOp::ArrayMake, &[], coll_fact.clone(), span);
    let mut i = 0usize;
    let mut ins_pairs: Vec<ValueId> = Vec::new();
    while i < plan.edits.len() {
        let is_end = plan.edits[i].is_seq_end;
        let key = plan.edits[i].key;
        let start = i;
        while i < plan.edits.len() && (plan.edits[i].is_seq_end, plan.edits[i].key) == (is_end, key)
        {
            i += 1;
        }
        let group = &plan.edits[start..i];
        if is_end {
            tail_inserts =
                emit_seq_tail_inserts(a, reg, tail_inserts, group, coll_fact, pair_fact, span);
            continue;
        }
        (cur_entries, deleted_ranks, gap_inserts) = emit_seq_splice_origin_group(
            a,
            reg,
            (cur_entries, deleted_ranks, gap_inserts, idx_map),
            key,
            group,
            &mut ins_pairs,
            (coll_fact, &del_fact, pair_fact, val_fact, &gap_map_fact),
            atoms,
            interner,
            span,
        );
    }
    let assembled = assemble_seq_splice_theta(
        a,
        reg,
        cur_entries,
        deleted_ranks,
        gap_inserts,
        coll_fact,
        &del_fact,
        pair_fact,
        &gap_map_fact,
        span,
    );
    a.emit_prim(
        reg,
        PrimOp::ArrayConcat,
        &[assembled, tail_inserts],
        coll_fact.clone(),
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq splice origin-group helper threads appender, region, carrier tuple, key, group, scratch vec, facts, atoms, interner, and span"
)]
fn emit_seq_splice_origin_group(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    state: (ValueId, ValueId, ValueId, ValueId),
    key: i64,
    group: &[PatchEditSpec],
    ins_pairs: &mut Vec<ValueId>,
    facts: (&EdgeFact, &EdgeFact, &EdgeFact, &EdgeFact, &EdgeFact),
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> (ValueId, ValueId, ValueId) {
    let (mut cur_entries, mut deleted_ranks, mut gap_inserts, idx_map) = state;
    let (coll_fact, del_fact, pair_fact, val_fact, gap_map_fact) = facts;
    let key_v = a.emit_int(reg, key, span);
    let rank = a.emit_prim(
        reg,
        PrimOp::MapGet,
        &[idx_map, key_v],
        pure_int_fact(),
        span,
    );
    ins_pairs.clear();
    let mut has_entry_ops = false;
    for e in group {
        if e.kind == PatchEditKind::Insert {
            let ik = a.emit_int(reg, e.insert_origin_key.unwrap_or(0), span);
            let iv = a.emit_int(reg, e.value.unwrap_or(0), span);
            ins_pairs.push(a.emit_prim(reg, PrimOp::TupleMake, &[ik, iv], pair_fact.clone(), span));
        } else {
            has_entry_ops = true;
        }
    }
    if !ins_pairs.is_empty() {
        let chunk = a.emit_prim(reg, PrimOp::ArrayMake, ins_pairs, coll_fact.clone(), span);
        gap_inserts = a.emit_prim(
            reg,
            PrimOp::MapSet,
            &[gap_inserts, rank, chunk],
            gap_map_fact.clone(),
            span,
        );
    }
    if has_entry_ops {
        (cur_entries, deleted_ranks) = emit_seq_entry_update_at_rank(
            a,
            reg,
            cur_entries,
            deleted_ranks,
            rank,
            key_v,
            group,
            coll_fact,
            del_fact,
            pair_fact,
            val_fact,
            atoms,
            interner,
            span,
        );
    }
    (cur_entries, deleted_ranks, gap_inserts)
}
