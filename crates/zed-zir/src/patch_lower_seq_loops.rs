//! Constant-size `Theta` loop helpers for origin-keyed `Seq` `patch` and `splice`
//! lowering (`build_origin_index_theta`, `compact_deleted_seq_theta`,
//! `assemble_seq_splice_theta`) backing [`crate::patch_lower_seq`].

use zed_intern::SymId;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::PatchEditSpec;
use crate::theta_lower::{ZirAppender, pure_bool_fact, pure_int_fact};

/// Emits a `Gamma`-guarded `Theta` loop indexing `(origin_key, val)` pairs into
/// `Map(K, Int)` mapping each existing `origin_key` to its 0-based rank.
pub(crate) fn build_origin_index_theta(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    entries: ValueId,
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    idx_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let len_v = a.emit_prim(reg, PrimOp::ArrayLen, &[entries], pure_int_fact(), span);
    let zero = a.emit_int(reg, 0, span);
    let empty_map = a.emit_prim(reg, PrimOp::MapMake, &[], idx_fact.clone(), span);
    let non_empty = a.emit_prim(reg, PrimOp::Lt, &[zero, len_v], pure_bool_fact(), span);
    let g_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(idx_fact.clone()),
    ];
    let (br_empty, pe) = a.create_region(RegionKind::GammaBranch, &g_specs);
    a.set_region_results(br_empty, &[pe[2]]);

    let (br_loop, pl) = a.create_region(RegionKind::GammaBranch, &g_specs);
    let th_body = emit_origin_index_theta_body(a, coll_fact, pair_fact, idx_fact, span);
    let z2 = a.emit_int(br_loop, 0, span);
    let out_facts = [
        pure_int_fact(),
        idx_fact.clone(),
        coll_fact.clone(),
        pure_int_fact(),
    ];
    let (_, th_outs) = a.emit_theta(
        br_loop,
        th_body,
        &[z2, pl[2], pl[0], pl[1]],
        &out_facts,
        span,
    );
    a.set_region_results(br_loop, &[th_outs[1]]);

    a.emit_gamma(
        reg,
        non_empty,
        &[entries, len_v, empty_map],
        &[br_empty, br_loop],
        std::slice::from_ref(idx_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(empty_map)
}

fn emit_origin_index_theta_body(
    a: &mut ZirAppender<'_>,
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    idx_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let t_specs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(idx_fact.clone()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (th_body, tp) = a.create_region(RegionKind::ThetaBody, &t_specs);
    let pair = a.emit_prim(
        th_body,
        PrimOp::ArrayGet,
        &[tp[2], tp[0]],
        pair_fact.clone(),
        span,
    );
    let orig_k = a.emit_prim(th_body, PrimOp::TupleGet(0), &[pair], pure_int_fact(), span);
    let next_map = a.emit_prim(
        th_body,
        PrimOp::MapSet,
        &[tp[1], orig_k, tp[0]],
        idx_fact.clone(),
        span,
    );
    let one = a.emit_int(th_body, 1, span);
    let next_i = a.emit_prim(th_body, PrimOp::Add, &[tp[0], one], pure_int_fact(), span);
    let cont = a.emit_prim(
        th_body,
        PrimOp::Lt,
        &[next_i, tp[3]],
        pure_bool_fact(),
        span,
    );
    a.set_region_results(th_body, &[cont, next_i, next_map, tp[2], tp[3]]);
    th_body
}

/// Emits a `Gamma`-guarded `Theta` compaction loop omitting entries tombstoned
/// with `deleted_sentinel` while preserving exact relative order.
#[expect(
    clippy::too_many_arguments,
    reason = "Seq compaction Theta helper threads appender, region, entries, sentinel, facts, and span"
)]
pub(crate) fn compact_deleted_seq_theta(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    entries: ValueId,
    deleted_sentinel: SymId,
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let len_v = a.emit_prim(reg, PrimOp::ArrayLen, &[entries], pure_int_fact(), span);
    let zero = a.emit_int(reg, 0, span);
    let empty_out = a.emit_prim(reg, PrimOp::ArrayMake, &[], coll_fact.clone(), span);
    let non_empty = a.emit_prim(reg, PrimOp::Lt, &[zero, len_v], pure_bool_fact(), span);
    let g_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(coll_fact.clone()),
    ];
    let (br_empty, pe) = a.create_region(RegionKind::GammaBranch, &g_specs);
    a.set_region_results(br_empty, &[pe[2]]);

    let (br_loop, pl) = a.create_region(RegionKind::GammaBranch, &g_specs);
    let t_specs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (th_body, tp) = a.create_region(RegionKind::ThetaBody, &t_specs);
    let next_out = emit_keep_unless_deleted(
        a,
        th_body,
        tp[1],
        tp[2],
        tp[0],
        deleted_sentinel,
        coll_fact,
        pair_fact,
        val_fact,
        span,
    );
    let one = a.emit_int(th_body, 1, span);
    let next_i = a.emit_prim(th_body, PrimOp::Add, &[tp[0], one], pure_int_fact(), span);
    let cont = a.emit_prim(
        th_body,
        PrimOp::Lt,
        &[next_i, tp[3]],
        pure_bool_fact(),
        span,
    );
    a.set_region_results(th_body, &[cont, next_i, next_out, tp[2], tp[3]]);
    let z2 = a.emit_int(br_loop, 0, span);
    let out_facts = [
        pure_int_fact(),
        coll_fact.clone(),
        coll_fact.clone(),
        pure_int_fact(),
    ];
    let (_, th_outs) = a.emit_theta(
        br_loop,
        th_body,
        &[z2, pl[2], pl[0], pl[1]],
        &out_facts,
        span,
    );
    a.set_region_results(br_loop, &[th_outs[1]]);

    a.emit_gamma(
        reg,
        non_empty,
        &[entries, len_v, empty_out],
        &[br_empty, br_loop],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(empty_out)
}

/// Emits a `Gamma`-guarded `Theta` assembly loop splicing `gap_inserts[i]`
/// before each non-deleted entry `entries[i]` in exact atomic-wave order.
#[expect(
    clippy::too_many_arguments,
    reason = "Seq splice assembly Theta helper threads appender, region, entries, gap_inserts, sentinel, facts, and span"
)]
pub(crate) fn assemble_seq_splice_theta(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    entries: ValueId,
    gap_inserts: ValueId,
    deleted_sentinel: SymId,
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    gap_map_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let len_v = a.emit_prim(reg, PrimOp::ArrayLen, &[entries], pure_int_fact(), span);
    let zero = a.emit_int(reg, 0, span);
    let empty_out = a.emit_prim(reg, PrimOp::ArrayMake, &[], coll_fact.clone(), span);
    let non_empty = a.emit_prim(reg, PrimOp::Lt, &[zero, len_v], pure_bool_fact(), span);
    let g_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(gap_map_fact.clone()),
        ParamSpec::new(coll_fact.clone()),
    ];
    let (br_empty, pe) = a.create_region(RegionKind::GammaBranch, &g_specs);
    a.set_region_results(br_empty, &[pe[3]]);

    let (br_loop, pl) = a.create_region(RegionKind::GammaBranch, &g_specs);
    let th_body = emit_seq_splice_theta_body(
        a,
        deleted_sentinel,
        coll_fact,
        pair_fact,
        val_fact,
        gap_map_fact,
        span,
    );
    let z2 = a.emit_int(br_loop, 0, span);
    let out_facts = [
        pure_int_fact(),
        coll_fact.clone(),
        coll_fact.clone(),
        gap_map_fact.clone(),
        pure_int_fact(),
    ];
    let (_, th_outs) = a.emit_theta(
        br_loop,
        th_body,
        &[z2, pl[3], pl[0], pl[2], pl[1]],
        &out_facts,
        span,
    );
    a.set_region_results(br_loop, &[th_outs[1]]);

    a.emit_gamma(
        reg,
        non_empty,
        &[entries, len_v, gap_inserts, empty_out],
        &[br_empty, br_loop],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(empty_out)
}

fn emit_seq_splice_theta_body(
    a: &mut ZirAppender<'_>,
    deleted_sentinel: SymId,
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    gap_map_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let t_specs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(gap_map_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (th_body, tp) = a.create_region(RegionKind::ThetaBody, &t_specs);
    let after_ins = emit_concat_gap_inserts(
        a,
        th_body,
        tp[1],
        tp[3],
        tp[0],
        coll_fact,
        gap_map_fact,
        span,
    );
    let next_out = emit_keep_unless_deleted(
        a,
        th_body,
        after_ins,
        tp[2],
        tp[0],
        deleted_sentinel,
        coll_fact,
        pair_fact,
        val_fact,
        span,
    );
    let one = a.emit_int(th_body, 1, span);
    let next_i = a.emit_prim(th_body, PrimOp::Add, &[tp[0], one], pure_int_fact(), span);
    let cont = a.emit_prim(
        th_body,
        PrimOp::Lt,
        &[next_i, tp[4]],
        pure_bool_fact(),
        span,
    );
    a.set_region_results(th_body, &[cont, next_i, next_out, tp[2], tp[3], tp[4]]);
    th_body
}

#[expect(
    clippy::too_many_arguments,
    reason = "gap insert concat helper threads appender, region, acc, gap_map, idx, facts, and span"
)]
fn emit_concat_gap_inserts(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    acc: ValueId,
    gap_map: ValueId,
    idx: ValueId,
    coll_fact: &EdgeFact,
    gap_map_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let has_ins = a.emit_prim(
        reg,
        PrimOp::MapContains,
        &[gap_map, idx],
        pure_bool_fact(),
        span,
    );
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(gap_map_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_no, pno) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_no, &[pno[0]]);
    let (br_yes, py) = a.create_region(RegionKind::GammaBranch, &specs);
    let chunk = a.emit_prim(
        br_yes,
        PrimOp::MapGet,
        &[py[1], py[2]],
        coll_fact.clone(),
        span,
    );
    let cat = a.emit_prim(
        br_yes,
        PrimOp::ArrayConcat,
        &[py[0], chunk],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_yes, &[cat]);
    a.emit_gamma(
        reg,
        has_ins,
        &[acc, gap_map, idx],
        &[br_no, br_yes],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(acc)
}

#[expect(
    clippy::too_many_arguments,
    reason = "entry retention helper threads appender, region, acc, entries, idx, sentinel, facts, and span"
)]
fn emit_keep_unless_deleted(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    acc: ValueId,
    entries: ValueId,
    idx: ValueId,
    deleted_sentinel: SymId,
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let pair = a.emit_prim(
        reg,
        PrimOp::ArrayGet,
        &[entries, idx],
        pair_fact.clone(),
        span,
    );
    let val = a.emit_prim(reg, PrimOp::TupleGet(1), &[pair], val_fact.clone(), span);
    let is_del = a.emit_prim(
        reg,
        PrimOp::AtomIs(deleted_sentinel),
        &[val],
        pure_bool_fact(),
        span,
    );
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pair_fact.clone()),
    ];
    let (br_keep, pk) = a.create_region(RegionKind::GammaBranch, &specs);
    let pushed = a.emit_prim(
        br_keep,
        PrimOp::ArrayPush,
        &[pk[0], pk[1]],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_keep, &[pushed]);
    let (br_skip, ps) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_skip, &[ps[0]]);
    a.emit_gamma(
        reg,
        is_del,
        &[acc, pair],
        &[br_keep, br_skip],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(acc)
}

/// Appends `#end` tail-gap `(insert_origin_key, value)` pairs onto `tail_inserts`.
pub(crate) fn emit_seq_tail_inserts(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    mut tail_inserts: ValueId,
    group: &[PatchEditSpec],
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    for e in group {
        let ik = a.emit_int(reg, e.insert_origin_key.unwrap_or(0), span);
        let iv = a.emit_int(reg, e.value.unwrap_or(0), span);
        let pair = a.emit_prim(reg, PrimOp::TupleMake, &[ik, iv], pair_fact.clone(), span);
        tail_inserts = a.emit_prim(
            reg,
            PrimOp::ArrayPush,
            &[tail_inserts, pair],
            coll_fact.clone(),
            span,
        );
    }
    tail_inserts
}
