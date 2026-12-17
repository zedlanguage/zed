//! Plan types and loop-nest analysis for 2D row-swapping `Theta` versioning
//! (`ssa_fast_loop_2d` planning submodule).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::ObjTag;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

#[path = "ssa_fast_loop_2d_match.rs"]
pub(in crate::ssa_ctrl::ssa_theta_fast_loop) mod matcher;
use super::inner::{ScanCtx, scan_inner_reads, scan_outer_reads};
use super::{MAX_2D_INNER_NODES, MAX_2D_OUTER_NODES};
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_o15b_push::detect_simple_induction;
pub(crate) use matcher::const_i64_pub;
use matcher::{is_single_flat_push, match_row_next_slot, match_small_array_make, resolve_2d_bound};

pub(crate) struct OuterArrayRead {
    pub(crate) ptr: Value,
    pub(crate) eff_len: Value,
    pub(crate) max_off: i64,
}

#[derive(Clone, Copy)]
pub(crate) enum BoundVal {
    Const(i64),
    Dyn(Value),
}

impl BoundVal {
    pub(crate) fn materialize(self, b: &mut cranelift_frontend::FunctionBuilder<'_>) -> Value {
        match self {
            Self::Const(k) => b.ins().iconst(types::I64, k),
            Self::Dyn(v) => v,
        }
    }
}

pub(crate) struct Fast2dPlan {
    pub(crate) outer_iv_idx: usize,
    pub(crate) outer_iv0: Value,
    pub(crate) outer_bound: BoundVal,
    pub(crate) outer_inclusive: bool,
    pub(crate) row_slot: usize,
    pub(crate) row_pvid: ValueId,
    pub(crate) row_init_tag: Value,
    pub(crate) row_init_ptr: Value,
    pub(crate) row_init_stack_uniq: bool,
    pub(crate) want_tag: ObjTag,
    pub(crate) seed_make_nid: NodeId,
    pub(crate) seed_elems: Vec<ValueId>,
    pub(crate) inner_guard: Option<Value>,
    pub(crate) inner_nid: NodeId,
    pub(crate) inner_body: RegionId,
    pub(crate) inner_inputs: Vec<ValueId>,
    pub(crate) inner_outputs: Vec<ValueId>,
    pub(crate) inner_iv_idx: usize,
    pub(crate) inner_push_slot: usize,
    pub(crate) inner_bound: BoundVal,
    pub(crate) inner_inclusive: bool,
    pub(crate) inner_row_max_off: i64,
    pub(crate) outer_reads: Vec<OuterArrayRead>,
    pub(crate) inner_ext_reads: Vec<OuterArrayRead>,
    pub(crate) pre_nodes: Vec<NodeId>,
    pub(crate) outer_cond_vid: ValueId,
    pub(crate) outer_next_iv_vid: ValueId,
}

type InnerFound = (
    usize,
    Option<Value>,
    NodeId,
    RegionId,
    Vec<ValueId>,
    Vec<ValueId>,
);

fn find_single_inner_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    nodes: &[NodeId],
    body_params: &[ValueId],
    outer_next: &[ValueId],
    init_vals: &[SsaVal],
) -> Option<InnerFound> {
    let zir = fl.mctx.zir;
    let mut inner_found: Option<InnerFound> = None;
    for (idx, &nid) in nodes.iter().enumerate() {
        match zir.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Theta { body: tb }) => {
                if inner_found.is_some() {
                    return None;
                }
                let ins = zir.node_inputs(nid).unwrap_or(&[]).to_vec();
                let outs = zir.node_outputs(nid).unwrap_or(&[]).to_vec();
                inner_found = Some((idx, None, nid, tb, ins, outs));
            }
            Some(NodeKind::Gamma { branches }) => {
                if let Some((guard_v, tnid, tb, ins, outs)) = match_guarded_inner_theta(
                    fl,
                    body,
                    body_params,
                    outer_next,
                    init_vals,
                    nid,
                    branches,
                ) {
                    if inner_found.is_some() {
                        return None;
                    }
                    inner_found = Some((idx, Some(guard_v), tnid, tb, ins, outs));
                }
            }
            Some(NodeKind::Apply { .. } | NodeKind::PortCall { .. } | NodeKind::ParBool { .. }) => {
                return None;
            }
            Some(NodeKind::Prim(PrimOp::ArraySet | PrimOp::ArrayPush | PrimOp::ArrayPop)) => {
                return None;
            }
            _ => {}
        }
    }
    inner_found
}

fn validate_seed_tag<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    seed_elems: &[ValueId],
) -> Option<ObjTag> {
    let want_tag = match fl.mctx.opt.repr(*seed_elems.first()?) {
        ValRepr::UnboxedI64 => ObjTag::FlatI64,
        ValRepr::UnboxedF64 => ObjTag::FlatF64,
        _ => return None,
    };
    for &ev in seed_elems {
        let ok = matches!(
            (want_tag, fl.mctx.opt.repr(ev)),
            (ObjTag::FlatI64, ValRepr::UnboxedI64) | (ObjTag::FlatF64, ValRepr::UnboxedF64)
        );
        if !ok {
            return None;
        }
    }
    Some(want_tag)
}

fn validate_inner_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    (outer_body, inner_body): (RegionId, RegionId),
    (outer_params, outer_next, init_vals): (&[ValueId], &[ValueId], &[SsaVal]),
    outer_iv_pvid: ValueId,
    (inner_inputs, inner_push_slot, want_tag): (&[ValueId], usize, ObjTag),
) -> Option<(usize, ValueId, BoundVal, bool)> {
    let zir = fl.mctx.zir;
    let inner_reg = zir.regions.get(inner_body).filter(|r| {
        r.nodes.len() <= MAX_2D_INNER_NODES
            && r.results
                .first()
                .is_some_and(|&c| fl.mctx.opt.repr(c) == ValRepr::UnboxedBool)
    })?;
    let (inner_iv_idx, inner_bound_vid, inner_inclusive, inner_next) =
        detect_simple_induction(zir, inner_body, &inner_reg.params)?;
    if const_i64_pub(zir, inner_inputs[inner_iv_idx]) != Some(0) {
        return None;
    }
    if inner_bound_vid == outer_iv_pvid
        || (const_i64_pub(zir, inner_bound_vid).is_none()
            && zir
                .values
                .get(inner_bound_vid)
                .is_some_and(|v| v.region == inner_body))
    {
        return None;
    }
    let inner_bound = resolve_2d_bound(
        fl,
        outer_body,
        outer_params,
        outer_next,
        init_vals,
        inner_bound_vid,
    )?;
    let inner_push_pvid = inner_reg.params[inner_push_slot];
    let inner_push_next = inner_next[inner_push_slot];
    if !is_single_flat_push(zir, fl, inner_push_pvid, inner_push_next, want_tag) {
        return None;
    }
    Some((
        inner_iv_idx,
        inner_reg.params[inner_iv_idx],
        inner_bound,
        inner_inclusive,
    ))
}

fn post_inner_nodes_ok(zir: &ZirModule, nodes: &[NodeId]) -> bool {
    nodes.iter().all(|&nid| {
        matches!(
            zir.nodes.get(nid).map(|n| n.kind),
            Some(
                NodeKind::Const(_)
                    | NodeKind::Prim(
                        PrimOp::Add
                            | PrimOp::Sub
                            | PrimOp::Lt
                            | PrimOp::Le
                            | PrimOp::Gt
                            | PrimOp::Ge
                            | PrimOp::Eq
                            | PrimOp::Ne
                            | PrimOp::RecordMake
                            | PrimOp::RecordGet(_)
                    )
            )
        )
    })
}

/// Attempts to emit a preheader-versioned, zero-call, stack-pingpong 2D fast
/// `Theta` loop nest. Returns `Ok(true)` if emitted (including the fallthrough
/// branch to `header_blk`).
struct Outer2dHeader {
    outer_cond_vid: ValueId,
    outer_iv_idx: usize,
    outer_iv0: Value,
    outer_bound: BoundVal,
    outer_inclusive: bool,
    outer_next: Vec<ValueId>,
    row_slot: usize,
    row_init_tag: Value,
    row_init_ptr: Value,
}

fn match_outer_2d_header<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
) -> Option<Outer2dHeader> {
    let zir = fl.mctx.zir;
    if !fl.mctx.opt.enabled
        || fl.mctx.ext.active_fuel.is_some()
        || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(body)
        || body_params.len() < 2
    {
        return None;
    }
    let reg = zir.regions.get(body).filter(|r| {
        r.nodes.len() <= MAX_2D_OUTER_NODES
            && r.results
                .first()
                .is_some_and(|&c| fl.mctx.opt.repr(c) == ValRepr::UnboxedBool)
    })?;
    let (outer_iv_idx, outer_bound_vid, outer_inclusive, outer_next) =
        detect_simple_induction(zir, body, body_params)?;
    let SsaVal::I64(outer_iv0) = init_vals.get(outer_iv_idx).copied()? else {
        return None;
    };
    let outer_bound = resolve_2d_bound(
        fl,
        body,
        body_params,
        &outer_next,
        init_vals,
        outer_bound_vid,
    )?;
    let mut mut_slots = body_params
        .iter()
        .zip(outer_next.iter())
        .enumerate()
        .filter_map(|(k, (&bp, &nv))| {
            (k != outer_iv_idx && nv != bp && !matches!(init_vals.get(k), Some(SsaVal::Unit)))
                .then_some(k)
        });
    let (Some(row_slot), None) = (mut_slots.next(), mut_slots.next()) else {
        return None;
    };
    let SsaVal::Word(row_init_tag, row_init_ptr) = init_vals.get(row_slot).copied()? else {
        return None;
    };
    Some(Outer2dHeader {
        outer_cond_vid: reg.results[0],
        outer_iv_idx,
        outer_iv0,
        outer_bound,
        outer_inclusive,
        outer_next,
        row_slot,
        row_init_tag,
        row_init_ptr,
    })
}

fn is_row_stack_uniq<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    row_slot: usize,
) -> bool {
    fl.mctx
        .zir
        .node_inputs(nid)
        .and_then(|ins| ins.get(row_slot))
        .is_some_and(|&iv| {
            crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_stack::is_stack_uniq_source(
                fl.mctx.zir,
                &fl.mctx.ext.o15b.stack_uniq_vids,
                iv,
            )
        })
}

pub(super) fn analyze_fast_2d_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
) -> Option<Fast2dPlan> {
    let zir = fl.mctx.zir;
    let hdr = match_outer_2d_header(fl, body, body_params, init_vals)?;
    let reg = zir.regions.get(body)?;
    let Outer2dHeader {
        outer_cond_vid,
        outer_iv_idx,
        outer_iv0,
        outer_bound,
        outer_inclusive,
        outer_next,
        row_slot,
        row_init_tag,
        row_init_ptr,
    } = hdr;
    let (outer_iv_pvid, outer_next_iv_vid, row_pvid) = (
        body_params[outer_iv_idx],
        outer_next[outer_iv_idx],
        body_params[row_slot],
    );
    let (inner_pos, inner_guard, inner_nid, inner_body, inner_inputs, inner_outputs) =
        find_single_inner_theta(fl, body, &reg.nodes, body_params, &outer_next, init_vals)?;
    // Verify `row_next_vid` comes from `inner_outputs[push_slot]` or `RecordGet(RecordMake(...))`.
    let inner_push_slot = match_row_next_slot(zir, outer_next[row_slot], &inner_outputs)?;
    let (seed_make_nid, seed_elems) =
        match_small_array_make(zir, inner_inputs[inner_push_slot], body)?;
    let want_tag = validate_seed_tag(fl, &seed_elems)?;
    let (inner_iv_idx, inner_iv_pvid, inner_bound, inner_inclusive) = validate_inner_theta(
        fl,
        (body, inner_body),
        (body_params, &outer_next, init_vals),
        outer_iv_pvid,
        (&inner_inputs, inner_push_slot, want_tag),
    )?;
    post_inner_nodes_ok(zir, &reg.nodes[(inner_pos + 1)..]).then_some(())?;
    let pre_nodes: Vec<NodeId> = reg.nodes[..inner_pos]
        .iter()
        .copied()
        .filter(|&n| n != seed_make_nid)
        .collect();
    let sc = ScanCtx::from_fl(fl);
    let outer_reads = scan_outer_reads(sc, &pre_nodes, outer_iv_pvid, row_pvid)?;
    let (inner_row_max_off, inner_ext_reads) =
        scan_inner_reads(sc, inner_body, inner_iv_pvid, row_pvid, want_tag)?;
    Some(Fast2dPlan {
        outer_iv_idx,
        outer_iv0,
        outer_bound,
        outer_inclusive,
        row_slot,
        row_pvid,
        row_init_tag,
        row_init_ptr,
        row_init_stack_uniq: is_row_stack_uniq(fl, nid, row_slot),
        want_tag,
        seed_make_nid,
        seed_elems,
        inner_guard,
        inner_nid,
        inner_body,
        inner_inputs,
        inner_outputs,
        inner_iv_idx,
        inner_push_slot,
        inner_bound,
        inner_inclusive,
        inner_row_max_off,
        outer_reads,
        inner_ext_reads,
        pre_nodes,
        outer_cond_vid,
        outer_next_iv_vid,
    })
}

type InnerGammaMatch = (Value, NodeId, RegionId, Vec<ValueId>, Vec<ValueId>);

fn match_guarded_inner_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    outer_next: &[ValueId],
    init_vals: &[SsaVal],
    gamma_nid: NodeId,
    branches: zed_zir::IdSpan,
) -> Option<InnerGammaMatch> {
    let zir = fl.mctx.zir;
    let gins = zir.node_inputs(gamma_nid).unwrap_or(&[]);
    let gouts = zir.node_outputs(gamma_nid).unwrap_or(&[]);
    let (Some(&[false_br, true_br]), Some((&pred_vid, fwd))) =
        (zir.gamma_branches(branches), gins.split_first())
    else {
        return None;
    };
    let (Some(fb), Some(tb_reg)) = (zir.regions.get(false_br), zir.regions.get(true_br)) else {
        return None;
    };
    let &[tnid] = tb_reg.nodes.as_slice() else {
        return None;
    };
    let Some(NodeKind::Theta { body: inner_body }) = zir.nodes.get(tnid).map(|n| n.kind) else {
        return None;
    };
    if !fb.nodes.is_empty() || tb_reg.results.len() != gouts.len() {
        return None;
    }
    let guard_v = if let Some(pos) = outer_params.iter().position(|&p| p == pred_vid) {
        if outer_next.get(pos).copied() != Some(pred_vid) {
            return None;
        }
        match init_vals.get(pos).copied() {
            Some(SsaVal::Bool(b)) => b,
            _ => return None,
        }
    } else if zir
        .values
        .get(pred_vid)
        .is_some_and(|v| v.region == outer_body)
    {
        return None;
    } else {
        match fl.val(pred_vid) {
            SsaVal::Bool(b) => b,
            _ => return None,
        }
    };
    let tins = zir.node_inputs(tnid).unwrap_or(&[]);
    let mut mapped_ins = Vec::with_capacity(tins.len());
    for &tv in tins {
        mapped_ins.push(
            tb_reg
                .params
                .iter()
                .position(|&p| p == tv)
                .and_then(|pidx| fwd.get(pidx).copied())
                .unwrap_or(tv),
        );
    }
    let touts = zir.node_outputs(tnid).unwrap_or(&[]);
    let mut mapped_outs = vec![ValueId(u32::MAX); touts.len()];
    for (&res_v, &gout_v) in tb_reg.results.iter().zip(gouts.iter()) {
        for (tidx, &o) in touts.iter().enumerate() {
            if o == res_v {
                mapped_outs[tidx] = gout_v;
                break;
            }
        }
    }
    Some((guard_v, tnid, inner_body, mapped_ins, mapped_outs))
}
