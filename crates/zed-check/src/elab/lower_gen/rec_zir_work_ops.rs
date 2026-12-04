//! Contraction, algebra, and container-collection phases backing
//! [`super::rec_zir_work`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::rec_fold::elab_shape::{RecShapeGraph, ShapeNode};

use super::rec_zir_work::{
    OP_ARR_COLLECT, OP_ENTER, OP_MAP_COLLECT, StepEnv, WorkTypes, emit_maybe_abort_push,
};

pub(super) fn build_rebuild_op_branch(
    ctx: &mut ZirLowerer<'_>,
    shape: &RecShapeGraph,
    env: StepEnv,
    wt: &WorkTypes,
    span: Span,
) -> Result<RegionId, ElabError> {
    let (br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (work, res, _, id, _, _, abort_default) = env;
    let mut branches = Vec::with_capacity(shape.nodes.len().max(1));
    for snode in &shape.nodes {
        let (nbr, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let f_b = ctx.emit_const(nbr, ConstVal::Bool(false), wt.bool_f.clone(), span);
        let next_res = emit_rebuild_node(ctx, nbr, snode, res, wt, span);
        ctx.set_region_results(nbr, &[work, next_res, f_b, abort_default]);
        branches.push(nbr);
    }
    if branches.is_empty() {
        let f_b = ctx.emit_const(br, ConstVal::Bool(false), wt.bool_f.clone(), span);
        ctx.set_region_results(br, &[work, res, f_b, abort_default]);
        return Ok(br);
    }
    let (_, g) = ctx
        .builder
        .emit_gamma(br, id, &[], &branches, &wt.step_facts(), span)?;
    ctx.set_region_results(br, &g);
    Ok(br)
}

fn emit_rebuild_node(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    snode: &ShapeNode,
    res: ValueId,
    wt: &WorkTypes,
    span: Span,
) -> ValueId {
    match snode {
        ShapeNode::Atom { tag, slots } => {
            let (cur_res, items) = pop_k_res(ctx, reg, res, slots.len(), wt, span);
            let built = if items.is_empty() {
                ctx.emit_const(
                    reg,
                    ConstVal::Atom(*tag),
                    EdgeFact::typed(ZirType::Atom(Some(*tag))),
                    span,
                )
            } else {
                ctx.emit_prim(reg, PrimOp::AtomWrap(*tag), &items, wt.unk_f.clone(), span)
            };
            ctx.emit_prim(
                reg,
                PrimOp::ArrayPush,
                &[cur_res, built],
                wt.res_f.clone(),
                span,
            )
        }
        ShapeNode::Tuple { elems } => {
            let (cur_res, items) = pop_k_res(ctx, reg, res, elems.len(), wt, span);
            let built = ctx.emit_prim(reg, PrimOp::TupleMake, &items, wt.unk_f.clone(), span);
            ctx.emit_prim(
                reg,
                PrimOp::ArrayPush,
                &[cur_res, built],
                wt.res_f.clone(),
                span,
            )
        }
        ShapeNode::Record { fields } => {
            let (cur_res, items) = pop_k_res(ctx, reg, res, fields.len(), wt, span);
            let mut ops = Vec::with_capacity(fields.len() * 2);
            for ((fname, _), fval) in fields.iter().zip(items) {
                let tag = ctx.emit_const(
                    reg,
                    ConstVal::Atom(*fname),
                    EdgeFact::typed(ZirType::Atom(Some(*fname))),
                    span,
                );
                ops.push(tag);
                ops.push(fval);
            }
            let built = ctx.emit_prim(reg, PrimOp::RecordMake, &ops, wt.unk_f.clone(), span);
            ctx.emit_prim(
                reg,
                PrimOp::ArrayPush,
                &[cur_res, built],
                wt.res_f.clone(),
                span,
            )
        }
        _ => res,
    }
}

pub(super) fn build_alg_op_branch(
    ctx: &mut ZirLowerer<'_>,
    shape: &RecShapeGraph,
    env: StepEnv,
    wt: &WorkTypes,
    span: Span,
) -> Result<RegionId, ElabError> {
    let (br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (work, res, cbs, id, _, _, abort_default) = env;
    if !shape.is_fold || shape.members.is_empty() {
        let f_b = ctx.emit_const(br, ConstVal::Bool(false), wt.bool_f.clone(), span);
        ctx.set_region_results(br, &[work, res, f_b, abort_default]);
        return Ok(br);
    }
    let mut branches = Vec::with_capacity(shape.members.len());
    for (m_idx, member) in shape.members.iter().enumerate() {
        let (mbr, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (cur_res, popped) = pop_k_res(ctx, mbr, res, 1, wt, span);
        let layer_v = popped.first().copied().unwrap_or(res);
        let m_c = emit_i64(ctx, mbr, i64::try_from(m_idx).unwrap_or(0), wt, span);
        let alg_v = ctx.emit_prim(mbr, PrimOp::ArrayGet, &[cbs, m_c], wt.unk_f.clone(), span);
        let out_v = ctx.emit_apply(
            mbr,
            ApplyTarget::Indirect,
            &[alg_v, layer_v],
            &wt.unk_f,
            span,
        );
        let outs = if let Some(chk) = &member.abort_atoms {
            emit_maybe_abort_push(ctx, mbr, work, cur_res, out_v, chk, wt, span)
        } else {
            let f_b = ctx.emit_const(mbr, ConstVal::Bool(false), wt.bool_f.clone(), span);
            let pushed = ctx.emit_prim(
                mbr,
                PrimOp::ArrayPush,
                &[cur_res, out_v],
                wt.res_f.clone(),
                span,
            );
            [work, pushed, f_b, abort_default]
        };
        ctx.set_region_results(mbr, &outs);
        branches.push(mbr);
    }
    let (_, g) = ctx
        .builder
        .emit_gamma(br, id, &[], &branches, &wt.step_facts(), span)?;
    ctx.set_region_results(br, &g);
    Ok(br)
}

pub(super) fn build_arr_collect_branch(
    ctx: &mut ZirLowerer<'_>,
    env: StepEnv,
    wt: &WorkTypes,
    span: Span,
) -> RegionId {
    let (br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (work, res, _, elem_id, st_tup, acc, abort_default) = env;
    let (cur_res, popped) = pop_k_res(ctx, br, res, 1, wt, span);
    let r_item = popped.first().copied().unwrap_or(acc);
    let acc_next = ctx.emit_prim(
        br,
        PrimOp::ArrayPush,
        &[acc, r_item],
        wt.res_f.clone(),
        span,
    );
    let arr_v = ctx.emit_prim(br, PrimOp::TupleGet(0), &[st_tup], wt.res_f.clone(), span);
    let idx = ctx.emit_prim(br, PrimOp::TupleGet(1), &[st_tup], wt.int_f.clone(), span);
    let len = ctx.emit_prim(br, PrimOp::ArrayLen, &[arr_v], wt.int_f.clone(), span);
    let more = ctx.emit_prim(br, PrimOp::Lt, &[idx, len], wt.bool_f.clone(), span);
    emit_collect_loop_gamma(
        ctx,
        br,
        (more, idx, arr_v, acc_next),
        (OP_ARR_COLLECT, elem_id, &[arr_v]),
        (work, cur_res, abort_default),
        wt,
        span,
    )
}

pub(super) fn build_map_collect_branch(
    ctx: &mut ZirLowerer<'_>,
    env: StepEnv,
    wt: &WorkTypes,
    span: Span,
) -> RegionId {
    let (br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (work, res, _, val_id, st_tup, acc_map, abort_default) = env;
    let (cur_res, popped) = pop_k_res(ctx, br, res, 1, wt, span);
    let r_val = popped.first().copied().unwrap_or(acc_map);
    let keys = ctx.emit_prim(br, PrimOp::TupleGet(0), &[st_tup], wt.res_f.clone(), span);
    let mvals = ctx.emit_prim(br, PrimOp::TupleGet(1), &[st_tup], wt.res_f.clone(), span);
    let idx = ctx.emit_prim(br, PrimOp::TupleGet(2), &[st_tup], wt.int_f.clone(), span);
    let one = emit_i64(ctx, br, 1, wt, span);
    let prev_i = ctx.emit_prim(br, PrimOp::Sub, &[idx, one], wt.int_f.clone(), span);
    let key_v = ctx.emit_prim(
        br,
        PrimOp::ArrayGet,
        &[keys, prev_i],
        wt.unk_f.clone(),
        span,
    );
    let map_f = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Unknown),
        Box::new(ZirType::Unknown),
    ));
    let map_next = ctx.emit_prim(br, PrimOp::MapSet, &[acc_map, key_v, r_val], map_f, span);
    let len = ctx.emit_prim(br, PrimOp::ArrayLen, &[keys], wt.int_f.clone(), span);
    let more = ctx.emit_prim(br, PrimOp::Lt, &[idx, len], wt.bool_f.clone(), span);
    emit_collect_loop_gamma(
        ctx,
        br,
        (more, idx, mvals, map_next),
        (OP_MAP_COLLECT, val_id, &[keys, mvals]),
        (work, cur_res, abort_default),
        wt,
        span,
    )
}

fn emit_collect_loop_gamma(
    ctx: &mut ZirLowerer<'_>,
    br: RegionId,
    hdr: (ValueId, ValueId, ValueId, ValueId),
    spec: (i64, ValueId, &[ValueId]),
    env: (ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> RegionId {
    let (more, idx, items_arr, acc_next) = hdr;
    let (work, cur_res, abort_default) = env;
    let f_b = ctx.emit_const(br, ConstVal::Bool(false), wt.bool_f.clone(), span);

    let (br_done, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let res_d = ctx.emit_prim(
        br_done,
        PrimOp::ArrayPush,
        &[cur_res, acc_next],
        wt.res_f.clone(),
        span,
    );
    ctx.set_region_results(br_done, &[work, res_d, f_b, abort_default]);

    let br_more = build_collect_more_branch(
        ctx,
        (idx, items_arr, acc_next, f_b),
        spec,
        (work, cur_res, abort_default),
        wt,
        span,
    );
    if let Ok((_, g)) =
        ctx.builder
            .emit_gamma(br, more, &[], &[br_done, br_more], &wt.step_facts(), span)
    {
        ctx.set_region_results(br, &g);
    }
    br
}

fn build_collect_more_branch(
    ctx: &mut ZirLowerer<'_>,
    vals: (ValueId, ValueId, ValueId, ValueId),
    spec: (i64, ValueId, &[ValueId]),
    env: (ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> RegionId {
    let (idx, items_arr, acc_next, f_b) = vals;
    let (collect_op, child_id, st_prefix) = spec;
    let (work, cur_res, abort_default) = env;
    let (br_more, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let zero = emit_i64(ctx, br_more, 0, wt, span);
    let one = emit_i64(ctx, br_more, 1, wt, span);
    let idx1 = ctx.emit_prim(br_more, PrimOp::Add, &[idx, one], wt.int_f.clone(), span);
    let mut st_elems = st_prefix.to_vec();
    st_elems.push(idx1);
    let st1 = ctx.emit_prim(
        br_more,
        PrimOp::TupleMake,
        &st_elems,
        wt.unk_f.clone(),
        span,
    );
    let w1 = push_collect_or_enter_frame(
        ctx,
        br_more,
        work,
        (collect_op, child_id, st1, acc_next),
        wt,
        span,
    );
    let item = ctx.emit_prim(
        br_more,
        PrimOp::ArrayGet,
        &[items_arr, idx],
        wt.unk_f.clone(),
        span,
    );
    let w2 =
        push_collect_or_enter_frame(ctx, br_more, w1, (OP_ENTER, child_id, item, zero), wt, span);
    ctx.set_region_results(br_more, &[w2, cur_res, f_b, abort_default]);
    br_more
}

fn push_collect_or_enter_frame(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    work: ValueId,
    (op, child_id, val, aux): (i64, ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> ValueId {
    let op_c = emit_i64(ctx, reg, op, wt, span);
    let fr = ctx.emit_prim(
        reg,
        PrimOp::TupleMake,
        &[op_c, child_id, val, aux],
        wt.frame_f.clone(),
        span,
    );
    ctx.emit_prim(reg, PrimOp::ArrayPush, &[work, fr], wt.work_f.clone(), span)
}

fn pop_k_res(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    mut cur_res: ValueId,
    k: usize,
    wt: &WorkTypes,
    span: Span,
) -> (ValueId, Vec<ValueId>) {
    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![wt.res_f.ty.clone(), ZirType::Unknown]));
    let mut rev = Vec::with_capacity(k);
    for _ in 0..k {
        let p = ctx.emit_prim(reg, PrimOp::ArrayPop, &[cur_res], pair_f.clone(), span);
        cur_res = ctx.emit_prim(reg, PrimOp::TupleGet(0), &[p], wt.res_f.clone(), span);
        let item = ctx.emit_prim(reg, PrimOp::TupleGet(1), &[p], wt.unk_f.clone(), span);
        rev.push(item);
    }
    rev.reverse();
    (cur_res, rev)
}

pub(super) fn emit_i64(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    n: i64,
    wt: &WorkTypes,
    span: Span,
) -> ValueId {
    ctx.emit_const(reg, ConstVal::Int(Int::from(n)), wt.int_f.clone(), span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs a 4-slot (op, id, val, aux) work-stack frame tuple"
)]
pub(super) fn emit_frame(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    op: i64,
    id: i64,
    val: ValueId,
    aux: ValueId,
    wt: &WorkTypes,
    span: Span,
) -> ValueId {
    let op_c = emit_i64(ctx, reg, op, wt, span);
    let id_c = emit_i64(ctx, reg, id, wt, span);
    ctx.emit_prim(
        reg,
        PrimOp::TupleMake,
        &[op_c, id_c, val, aux],
        wt.frame_f.clone(),
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs and pushes a 4-slot work-stack frame onto work"
)]
pub(super) fn push_frame(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    work: ValueId,
    op: i64,
    id: i64,
    val: ValueId,
    aux: ValueId,
    wt: &WorkTypes,
    span: Span,
) -> ValueId {
    let fr = emit_frame(ctx, reg, op, id, val, aux, wt, span);
    ctx.emit_prim(reg, PrimOp::ArrayPush, &[work, fr], wt.work_f.clone(), span)
}
