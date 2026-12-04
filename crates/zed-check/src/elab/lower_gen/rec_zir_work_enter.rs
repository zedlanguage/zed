//! `OP_ENTER` phase shape-node worklist emitters backing [`super::rec_zir_work`].

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::rec_fold::elab_shape::{RecShapeGraph, ShapeNode, VariantDisc};

use super::rec_zir_work::{
    OP_APPLY_ALG, OP_ARR_COLLECT, OP_ENTER, OP_MAP_COLLECT, OP_REBUILD, StepEnv, WorkTypes,
    emit_maybe_abort_push,
};
use super::rec_zir_work_ops::{emit_i64, push_frame};

pub(super) fn build_enter_op_branch(
    ctx: &mut ZirLowerer<'_>,
    shape: &RecShapeGraph,
    env: StepEnv,
    wt: &WorkTypes,
    span: Span,
) -> Result<RegionId, ElabError> {
    let (br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (work, res, cbs, id, val, _, abort_default) = env;
    let mut node_branches = Vec::with_capacity(shape.nodes.len().max(1));
    for (nid, snode) in shape.nodes.iter().enumerate() {
        let (nbr, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let outs = emit_enter_shape_node(
            ctx,
            nbr,
            shape,
            nid,
            snode,
            (work, res, cbs, val, abort_default),
            wt,
            span,
        )?;
        ctx.set_region_results(nbr, &outs);
        node_branches.push(nbr);
    }
    if node_branches.is_empty() {
        let f_b = ctx.emit_const(br, ConstVal::Bool(false), wt.bool_f.clone(), span);
        ctx.set_region_results(br, &[work, res, f_b, abort_default]);
        return Ok(br);
    }
    let (_, g_out) = ctx
        .builder
        .emit_gamma(br, id, &[], &node_branches, &wt.step_facts(), span)?;
    ctx.set_region_results(br, &g_out);
    Ok(br)
}

#[expect(
    clippy::too_many_arguments,
    reason = "shape-node entry dispatches leaf/member/param nodes and delegates compounds"
)]
fn emit_enter_shape_node(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    shape: &RecShapeGraph,
    nid: usize,
    snode: &ShapeNode,
    vals: (ValueId, ValueId, ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> Result<[ValueId; 4], ElabError> {
    let (mut work, mut res, cbs, val, abort_default) = vals;
    let f_b = ctx.emit_const(reg, ConstVal::Bool(false), wt.bool_f.clone(), span);
    let zero = emit_i64(ctx, reg, 0, wt, span);
    match snode {
        ShapeNode::PassThrough => {
            res = ctx.emit_prim(reg, PrimOp::ArrayPush, &[res, val], wt.res_f.clone(), span);
            Ok([work, res, f_b, abort_default])
        }
        ShapeNode::MemberRef(m) => {
            let root_m = shape.members.get(*m as usize).map_or(0, |ms| ms.root_node);
            if shape.is_fold {
                work = push_frame(
                    ctx,
                    reg,
                    work,
                    OP_APPLY_ALG,
                    i64::from(*m),
                    zero,
                    zero,
                    wt,
                    span,
                );
            }
            work = push_frame(
                ctx,
                reg,
                work,
                OP_ENTER,
                i64::from(root_m),
                val,
                zero,
                wt,
                span,
            );
            Ok([work, res, f_b, abort_default])
        }
        ShapeNode::MappedParam(idx) => {
            let idx_c = emit_i64(ctx, reg, i64::try_from(*idx).unwrap_or(0), wt, span);
            let fn_v = ctx.emit_prim(reg, PrimOp::ArrayGet, &[cbs, idx_c], wt.unk_f.clone(), span);
            let mapped = ctx.emit_apply(reg, ApplyTarget::Indirect, &[fn_v, val], &wt.unk_f, span);
            if let Some(Some(chk)) = shape.mapper_aborts.get(*idx) {
                return Ok(emit_maybe_abort_push(
                    ctx, reg, work, res, mapped, chk, wt, span,
                ));
            }
            res = ctx.emit_prim(
                reg,
                PrimOp::ArrayPush,
                &[res, mapped],
                wt.res_f.clone(),
                span,
            );
            Ok([work, res, f_b, abort_default])
        }
        other => emit_enter_compound_node(
            ctx,
            reg,
            nid,
            other,
            (work, res, val, abort_default, zero, f_b),
            wt,
            span,
        ),
    }
}

fn emit_enter_compound_node(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    nid: usize,
    snode: &ShapeNode,
    vals: (ValueId, ValueId, ValueId, ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> Result<[ValueId; 4], ElabError> {
    let (mut work, mut res, val, abort_default, zero, f_b) = vals;
    match snode {
        ShapeNode::Atom { slots, .. } => {
            emit_enter_atom_slots(
                ctx, reg, nid, slots, val, zero, &mut work, &mut res, wt, span,
            );
        }
        ShapeNode::Tuple { elems } => {
            work = push_frame(ctx, reg, work, OP_REBUILD, nid as i64, zero, zero, wt, span);
            for (j, &eid) in elems.iter().enumerate().rev() {
                let ej = ctx.emit_prim(
                    reg,
                    PrimOp::TupleGet(u32::try_from(j).unwrap_or(0)),
                    &[val],
                    wt.unk_f.clone(),
                    span,
                );
                work = push_frame(ctx, reg, work, OP_ENTER, i64::from(eid), ej, zero, wt, span);
            }
        }
        ShapeNode::Record { fields } => {
            work = push_frame(ctx, reg, work, OP_REBUILD, nid as i64, zero, zero, wt, span);
            for &(fname, fid) in fields.iter().rev() {
                let fv = ctx.emit_prim(
                    reg,
                    PrimOp::RecordGet(fname),
                    &[val],
                    wt.unk_f.clone(),
                    span,
                );
                work = push_frame(ctx, reg, work, OP_ENTER, i64::from(fid), fv, zero, wt, span);
            }
        }
        ShapeNode::Array { elem } => {
            return emit_enter_array_node(
                ctx,
                reg,
                *elem,
                (work, res, val, abort_default),
                wt,
                span,
            );
        }
        ShapeNode::MapVal { val: val_node } => {
            return emit_enter_map_node(
                ctx,
                reg,
                *val_node,
                (work, res, val, abort_default),
                wt,
                span,
            );
        }
        ShapeNode::Union { arms } => {
            return emit_enter_union_node(
                ctx,
                reg,
                arms,
                (work, res, val, abort_default),
                wt,
                span,
            );
        }
        _ => {}
    }
    Ok([work, res, f_b, abort_default])
}

#[expect(
    clippy::too_many_arguments,
    reason = "atom-slot entry unpacks zero, single, or tuple payloads onto the work stack"
)]
fn emit_enter_atom_slots(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    nid: usize,
    slots: &[u32],
    val: ValueId,
    zero: ValueId,
    work: &mut ValueId,
    res: &mut ValueId,
    wt: &WorkTypes,
    span: Span,
) {
    if slots.is_empty() {
        *res = ctx.emit_prim(reg, PrimOp::ArrayPush, &[*res, val], wt.res_f.clone(), span);
        return;
    }
    let pay = ctx.emit_prim(reg, PrimOp::AtomPayload, &[val], wt.unk_f.clone(), span);
    *work = push_frame(
        ctx, reg, *work, OP_REBUILD, nid as i64, zero, zero, wt, span,
    );
    if slots.len() == 1 {
        *work = push_frame(
            ctx,
            reg,
            *work,
            OP_ENTER,
            i64::from(slots[0]),
            pay,
            zero,
            wt,
            span,
        );
    } else {
        for (j, &sid) in slots.iter().enumerate().rev() {
            let pj = ctx.emit_prim(
                reg,
                PrimOp::TupleGet(u32::try_from(j).unwrap_or(0)),
                &[pay],
                wt.unk_f.clone(),
                span,
            );
            *work = push_frame(
                ctx,
                reg,
                *work,
                OP_ENTER,
                i64::from(sid),
                pj,
                zero,
                wt,
                span,
            );
        }
    }
}

fn emit_enter_array_node(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    elem: u32,
    vals: (ValueId, ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> Result<[ValueId; 4], ElabError> {
    let (work, res, arr_v, abort_default) = vals;
    let zero = emit_i64(ctx, reg, 0, wt, span);
    let one = emit_i64(ctx, reg, 1, wt, span);
    let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[arr_v], wt.int_f.clone(), span);
    let non_empty = ctx.emit_prim(reg, PrimOp::Gt, &[len, zero], wt.bool_f.clone(), span);
    let empty_arr = ctx.emit_prim(reg, PrimOp::ArrayMake, &[], wt.res_f.clone(), span);
    emit_collection_enter_gamma(
        ctx,
        reg,
        (non_empty, empty_arr, arr_v, zero),
        (OP_ARR_COLLECT, elem, &[arr_v, one]),
        (work, res, abort_default),
        wt,
        span,
    )
}

fn emit_enter_map_node(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    val_node: u32,
    vals: (ValueId, ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> Result<[ValueId; 4], ElabError> {
    let (work, res, map_v, abort_default) = vals;
    let zero = emit_i64(ctx, reg, 0, wt, span);
    let one = emit_i64(ctx, reg, 1, wt, span);
    let keys = ctx.emit_prim(reg, PrimOp::MapKeys, &[map_v], wt.res_f.clone(), span);
    let mvals = ctx.emit_prim(reg, PrimOp::MapValues, &[map_v], wt.res_f.clone(), span);
    let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[keys], wt.int_f.clone(), span);
    let non_empty = ctx.emit_prim(reg, PrimOp::Gt, &[len, zero], wt.bool_f.clone(), span);
    let map_f = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Unknown),
        Box::new(ZirType::Unknown),
    ));
    let empty_map = ctx.emit_prim(reg, PrimOp::MapMake, &[], map_f, span);
    emit_collection_enter_gamma(
        ctx,
        reg,
        (non_empty, empty_map, mvals, zero),
        (OP_MAP_COLLECT, val_node, &[keys, mvals, one]),
        (work, res, abort_default),
        wt,
        span,
    )
}

fn emit_collection_enter_gamma(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    hdr: (ValueId, ValueId, ValueId, ValueId),
    spec: (i64, u32, &[ValueId]),
    env: (ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> Result<[ValueId; 4], ElabError> {
    let (non_empty, empty_acc, items_arr, zero) = hdr;
    let (collect_op, child_node, st_elems) = spec;
    let (work, res, abort_default) = env;
    let f_b = ctx.emit_const(reg, ConstVal::Bool(false), wt.bool_f.clone(), span);

    let (br_empty, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let res_e = ctx.emit_prim(
        br_empty,
        PrimOp::ArrayPush,
        &[res, empty_acc],
        wt.res_f.clone(),
        span,
    );
    ctx.set_region_results(br_empty, &[work, res_e, f_b, abort_default]);

    let (br_non, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let st = ctx.emit_prim(br_non, PrimOp::TupleMake, st_elems, wt.unk_f.clone(), span);
    let w1 = push_frame(
        ctx,
        br_non,
        work,
        collect_op,
        i64::from(child_node),
        st,
        empty_acc,
        wt,
        span,
    );
    let item0 = ctx.emit_prim(
        br_non,
        PrimOp::ArrayGet,
        &[items_arr, zero],
        wt.unk_f.clone(),
        span,
    );
    let w2 = push_frame(
        ctx,
        br_non,
        w1,
        OP_ENTER,
        i64::from(child_node),
        item0,
        zero,
        wt,
        span,
    );
    ctx.set_region_results(br_non, &[w2, res, f_b, abort_default]);

    let (_, g) = ctx.builder.emit_gamma(
        reg,
        non_empty,
        &[],
        &[br_empty, br_non],
        &wt.step_facts(),
        span,
    )?;
    Ok([g[0], g[1], g[2], g[3]])
}

fn emit_enter_union_node(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arms: &[(VariantDisc, u32)],
    vals: (ValueId, ValueId, ValueId, ValueId),
    wt: &WorkTypes,
    span: Span,
) -> Result<[ValueId; 4], ElabError> {
    let (work, res, val, abort_default) = vals;
    let f_b = ctx.emit_const(reg, ConstVal::Bool(false), wt.bool_f.clone(), span);
    let zero = emit_i64(ctx, reg, 0, wt, span);
    let default_sub = arms.last().map_or(0, |&(_, s)| s);
    let mut chosen = emit_i64(ctx, reg, i64::from(default_sub), wt, span);
    let is_atom = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[val], wt.bool_f.clone(), span);
    for &(ref disc, sub) in arms {
        if let VariantDisc::Atom(tag) = *disc {
            let is_t = ctx.emit_prim(reg, PrimOp::AtomIs(tag), &[val], wt.bool_f.clone(), span);
            let hit = ctx.emit_prim(reg, PrimOp::And, &[is_atom, is_t], wt.bool_f.clone(), span);
            let (br_no, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(br_no, &[chosen]);
            let (br_yes, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            let sub_c = emit_i64(ctx, br_yes, i64::from(sub), wt, span);
            ctx.set_region_results(br_yes, &[sub_c]);
            chosen = ctx.emit_gamma(reg, hit, &[], &[br_no, br_yes], &wt.int_f, span);
        }
    }
    let op_c = emit_i64(ctx, reg, OP_ENTER, wt, span);
    let fr = ctx.emit_prim(
        reg,
        PrimOp::TupleMake,
        &[op_c, chosen, val, zero],
        wt.frame_f.clone(),
        span,
    );
    let next_w = ctx.emit_prim(reg, PrimOp::ArrayPush, &[work, fr], wt.work_f.clone(), span);
    Ok([next_w, res, f_b, abort_default])
}
