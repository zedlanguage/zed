//! Pattern-matching helpers for 2D row-swapping `Theta` loop analysis
//! (`ssa_fast_loop_2d_plan` matcher submodule).

#![forbid(unsafe_code)]

use cranelift_module::Module;
use zed_rt::ObjTag;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::BoundVal;
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_2d::MAX_2D_SEED_ELEMS;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_o15b_push::resolve_bound_i64;

pub(in crate::ssa_ctrl::ssa_theta_fast_loop) fn match_row_next_slot(
    zir: &ZirModule,
    vid: ValueId,
    inner_outputs: &[ValueId],
) -> Option<usize> {
    if let Some(pos) = inner_outputs.iter().position(|&v| v == vid) {
        return Some(pos);
    }
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin) else {
        return None;
    };
    let Some(NodeKind::Prim(PrimOp::RecordGet(field))) = zir.nodes.get(node).map(|n| n.kind) else {
        return None;
    };
    let rec_vid = *zir.node_inputs(node).and_then(|s| s.first())?;
    let Some(ValueOrigin::NodeOutput { node: rnode, .. }) =
        zir.values.get(rec_vid).map(|v| v.origin)
    else {
        return None;
    };
    if !matches!(
        zir.nodes.get(rnode).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::RecordMake))
    ) {
        return None;
    }
    let rins = zir.node_inputs(rnode).unwrap_or(&[]);
    if rins.len() % 2 != 0 {
        return None;
    }
    let fval = rins.as_chunks::<2>().0.iter().find_map(|pair| {
        let Some(ValueOrigin::NodeOutput { node: kn, .. }) =
            zir.values.get(pair[0]).map(|v| v.origin)
        else {
            return None;
        };
        let Some(NodeKind::Const(cid)) = zir.nodes.get(kn).map(|n| n.kind) else {
            return None;
        };
        matches!(zir.consts.get(cid), Some(ConstVal::Atom(sym)) if *sym == field).then_some(pair[1])
    })?;
    inner_outputs.iter().position(|&v| v == fval)
}

pub(in crate::ssa_ctrl::ssa_theta_fast_loop) fn match_small_array_make(
    zir: &ZirModule,
    vid: ValueId,
    outer_body: RegionId,
) -> Option<(NodeId, Vec<ValueId>)> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin) else {
        return None;
    };
    let n = zir.nodes.get(node)?;
    if n.region != outer_body || !matches!(n.kind, NodeKind::Prim(PrimOp::ArrayMake)) {
        return None;
    }
    let elems = zir.node_inputs(node).unwrap_or(&[]).to_vec();
    if elems.is_empty() || elems.len() > MAX_2D_SEED_ELEMS {
        return None;
    }
    Some((node, elems))
}

pub(in crate::ssa_ctrl::ssa_theta_fast_loop) fn match_single_push_elem(
    zir: &ZirModule,
    push_pvid: ValueId,
    next_vid: ValueId,
) -> Option<ValueId> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(next_vid)?.origin else {
        return None;
    };
    if !matches!(
        zir.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::ArrayPush))
    ) {
        return None;
    }
    let &[arr_v, elem_v] = zir.node_inputs(node).unwrap_or(&[]) else {
        return None;
    };
    (arr_v == push_pvid).then_some(elem_v)
}

pub(super) fn is_single_flat_push<M: Module>(
    zir: &ZirModule,
    fl: &FuncLowerCtx<'_, '_, M>,
    push_pvid: ValueId,
    next_vid: ValueId,
    want_tag: ObjTag,
) -> bool {
    match_single_push_elem(zir, push_pvid, next_vid).is_some_and(|elem_v| {
        matches!(
            (want_tag, fl.mctx.opt.repr(elem_v)),
            (ObjTag::FlatI64, ValRepr::UnboxedI64) | (ObjTag::FlatF64, ValRepr::UnboxedF64)
        )
    })
}

pub(super) fn resolve_2d_bound<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    next_vids: &[ValueId],
    init_vals: &[SsaVal],
    bound_vid: ValueId,
) -> Option<BoundVal> {
    if let Some(k) = const_i64(fl.mctx.zir, bound_vid) {
        return Some(BoundVal::Const(k));
    }
    resolve_bound_i64(fl, body, body_params, next_vids, init_vals, bound_vid).map(BoundVal::Dyn)
}

pub(crate) fn const_i64_pub(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    const_i64(zir, vid)
}

fn const_i64(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind) else {
        return None;
    };
    let Some(ConstVal::Int(n)) = zir.const_val(cid) else {
        return None;
    };
    n.to_i64()
}
