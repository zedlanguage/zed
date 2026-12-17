//! Outer-row setup, context construction, and single-step inner lowering for
//! 1-step skewed 2x unroll-and-jam (`ssa_fast_loop_2d_skew` step submodule).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_rt::ObjTag;
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::SkewInnerCtx;
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, canonicalize_f64_ssa};
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_2d::collect_row_aliases;
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_2d::plan::Fast2dPlan;
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::{FastLoopOptState, ShiftReadAction};
use crate::ssa_flat_licm::HoistedFlatArray;
use crate::ssa_flat_vec::FLAT_DATA_OFF;
use crate::ssa_lower::{FuncLowerCtx, lower_node, lower_region};
use crate::ssa_o15b_push::FastPushGuard;

pub(super) type OuterRowSetup = (Vec<(ValueId, SsaVal)>, Value, Vec<SsaVal>);
pub(super) type SkewedStepResult = (Value, Vec<SsaVal>, Vec<Option<Value>>);

#[expect(
    clippy::too_many_arguments,
    reason = "outer row setup threads outer body, params, plan, IV, row/out ptrs, and tag"
)]
pub(super) fn eval_outer_row_setup<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    plan: &Fast2dPlan,
    iv_val: Value,
    row_ptr: Value,
    out_ptr: Value,
    heap_tag: Value,
) -> Result<OuterRowSetup, CodegenError> {
    fl.set_val(outer_params[plan.outer_iv_idx], SsaVal::I64(iv_val));
    fl.set_val(plan.row_pvid, SsaVal::Word(heap_tag, row_ptr));
    let prev_arrs = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_arrs);
    fl.mctx
        .ext
        .o15b
        .fast_loop_arrs
        .extend(plan.outer_reads.iter().map(|r| r.ptr));
    for &nid in &plan.pre_nodes {
        lower_node(fl, outer_body, nid)?;
    }
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    let seed = match fl.val(plan.seed_elems[0]) {
        SsaVal::I64(v) => v,
        SsaVal::F64(v) => canonicalize_f64_ssa(&mut fl.builder, v),
        _ => fl.builder.ins().iconst(types::I64, 0),
    };
    if let Some(&seed_out) = fl
        .mctx
        .zir
        .node_outputs(plan.seed_make_nid)
        .and_then(|s| s.first())
    {
        fl.set_val(seed_out, SsaVal::Word(heap_tag, out_ptr));
    }
    let mut pre_vals = Vec::new();
    for &nid in &plan.pre_nodes {
        for &ov in fl.mctx.zir.node_outputs(nid).unwrap_or(&[]) {
            pre_vals.push((ov, fl.val(ov)));
        }
    }
    let mut inits = fl.vals(&plan.inner_inputs);
    inits[plan.inner_push_slot] = SsaVal::Word(heap_tag, out_ptr);
    Ok((pre_vals, seed, inits))
}

pub(super) fn build_skew_ctx<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dPlan,
    inits0: &[SsaVal],
    out_ptr: Value,
) -> Result<SkewInnerCtx, CodegenError> {
    let reg = crate::need(
        fl.mctx.zir.regions.get(plan.inner_body),
        "skew inner region",
    )?;
    let inner_params = reg.params.clone();
    let inner_next = reg.results.get(1..).unwrap_or(&[]);
    let carried_slots: Vec<usize> = (0..inner_params.len())
        .filter(|&k| {
            k != plan.inner_iv_idx
                && k != plan.inner_push_slot
                && !matches!(inits0.get(k), Some(SsaVal::Unit))
                && inner_next.get(k).copied() != Some(inner_params[k])
        })
        .collect();
    let carried_preprs: Vec<ValRepr> = carried_slots
        .iter()
        .map(|&k| fl.mctx.opt.repr(inner_params[k]))
        .collect();
    let inner_iv_pvid = inner_params[plan.inner_iv_idx];
    let push_pvid = inner_params[plan.inner_push_slot];
    let ext_ptr = plan.inner_ext_reads.first().map(|r| r.ptr);
    let elem_ty = if plan.want_tag == ObjTag::FlatF64 {
        types::F64
    } else {
        types::I64
    };
    let out_data_ptr = fl
        .builder
        .ins()
        .iadd_imm_s(out_ptr, i64::from(FLAT_DATA_OFF));
    let one8 = fl.builder.ins().iconst(types::I8, 1);
    let zero64 = fl.builder.ins().iconst(types::I64, 0);
    let guard = FastPushGuard {
        fast_ok: one8,
        base_off: zero64,
        iv_pvid: inner_iv_pvid,
        want_tag: plan.want_tag,
    };
    let carried_is_push_elem = carried_slots.len() == 1
        && carried_preprs[0]
            == if plan.want_tag == ObjTag::FlatF64 {
                ValRepr::UnboxedF64
            } else {
                ValRepr::UnboxedI64
            }
        && inner_carried_equals_push_elem(fl.mctx.zir, plan, carried_slots[0]);
    Ok(SkewInnerCtx {
        inner_params,
        carried_slots,
        carried_preprs,
        inner_iv_pvid,
        push_pvid,
        ext_ptr,
        elem_ty,
        out_data_ptr,
        guard,
        carried_is_push_elem,
    })
}

pub(super) fn install_row_licm<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dPlan,
    row_ptr: Value,
    need_cap: Value,
) -> Vec<(ValueId, Option<HoistedFlatArray>)> {
    let row_entry = HoistedFlatArray {
        ptr: row_ptr,
        eff_len: need_cap,
        want_tag: plan.want_tag,
    };
    let mut saved = Vec::new();
    for vid in collect_row_aliases(fl.mctx.zir, plan.inner_body, plan.row_pvid) {
        let prev = fl
            .mctx
            .ext
            .active_frame_slots
            .flat_licm
            .insert_entry(vid, row_entry);
        saved.push((vid, prev));
    }
    saved
}

pub(crate) fn unpack_slice(
    params: &[Value],
    mut cur: usize,
    reprs: &[ValRepr],
) -> (Vec<SsaVal>, usize) {
    let mut out = Vec::with_capacity(reprs.len());
    for &r in reprs {
        match r {
            ValRepr::UnboxedI64 => {
                out.push(SsaVal::I64(params[cur]));
                cur += 1;
            }
            ValRepr::UnboxedF64 => {
                out.push(SsaVal::F64(params[cur]));
                cur += 1;
            }
            ValRepr::UnboxedBool => {
                out.push(SsaVal::Bool(params[cur]));
                cur += 1;
            }
            ValRepr::BoxedWord => {
                out.push(SsaVal::Word(params[cur], params[cur + 1]));
                cur += 2;
            }
            ValRepr::NichedPtr(tag) => {
                out.push(SsaVal::NichedPtr(params[cur], tag));
                cur += 1;
            }
            _ => out.push(SsaVal::Unit),
        }
    }
    (out, cur)
}

#[expect(
    clippy::too_many_arguments,
    reason = "runs one pass of the inner Theta body with virtual shift/push state"
)]
pub(super) fn run_inner_step<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_iv_pvid: ValueId,
    outer_iv_val: Value,
    plan: &Fast2dPlan,
    ctx: &SkewInnerCtx,
    pre_vals: &[(ValueId, SsaVal)],
    j_val: Value,
    carried_vals: &[SsaVal],
    shift_reads: FastHashMap<(Value, i64), ShiftReadAction>,
    n_feeds: usize,
    capture_only: bool,
) -> Result<SkewedStepResult, CodegenError> {
    fl.set_val(outer_iv_pvid, SsaVal::I64(outer_iv_val));
    for &(vid, sv) in pre_vals {
        fl.set_val(vid, sv);
    }
    fl.set_val(ctx.inner_iv_pvid, SsaVal::I64(j_val));
    for (&slot, &sv) in ctx.carried_slots.iter().zip(carried_vals.iter()) {
        fl.set_val(ctx.inner_params[slot], sv);
    }
    let mut state = FastLoopOptState {
        iv_val: Some(j_val),
        pinned_arr_ptrs: FastHashMap::default(),
        pinned_push_bases: FastHashMap::default(),
        shift_reads,
        shift_next: vec![None; n_feeds],
        capture_push: if capture_only { Some(None) } else { None },
    };
    if !capture_only {
        state
            .pinned_push_bases
            .insert(ctx.push_pvid, ctx.out_data_ptr);
    }
    let prev = std::mem::replace(&mut fl.mctx.ext.o15b.fast_loop_opt, state);
    let body_res = lower_region(fl, plan.inner_body);
    let after = std::mem::replace(&mut fl.mctx.ext.o15b.fast_loop_opt, prev);
    let body_res = body_res?;
    let (_, next_all) = crate::need(body_res.split_first(), "skew inner missing cond")?;
    let next_sub: Vec<SsaVal> = ctx.carried_slots.iter().map(|&k| next_all[k]).collect();
    let captured = after
        .capture_push
        .flatten()
        .unwrap_or_else(|| fl.builder.ins().iconst(types::I64, 0));
    Ok((captured, next_sub, after.shift_next))
}

pub(crate) fn inner_carried_equals_push_elem(
    zir: &ZirModule,
    plan: &Fast2dPlan,
    slot: usize,
) -> bool {
    let Some(reg) = zir.regions.get(plan.inner_body) else {
        return false;
    };
    let Some(&next_carried) = reg.results.get(slot + 1) else {
        return false;
    };
    let Some(&next_arr) = reg.results.get(plan.inner_push_slot + 1) else {
        return false;
    };
    let Some(zed_zir::ValueOrigin::NodeOutput { node: push_nid, .. }) =
        zir.values.get(next_arr).map(|v| v.origin)
    else {
        return false;
    };
    zir.node_inputs(push_nid)
        .and_then(|ins| ins.get(1))
        .copied()
        == Some(next_carried)
}

/// Returns `true` when `plan` is eligible for 1-step skewed 2x outer unroll-and-jam.
pub(crate) fn can_skew_2x(zir: &ZirModule, plan: &Fast2dPlan) -> bool {
    if plan.seed_elems.len() != 1
        || plan.inner_row_max_off != 1
        || plan.inner_ext_reads.len() > 1
        || plan.inner_ext_reads.iter().any(|r| r.max_off != 0)
    {
        return false;
    }
    let Some(inner_reg) = zir.regions.get(plan.inner_body) else {
        return false;
    };
    let Some(&inner_iv_pvid) = inner_reg.params.get(plan.inner_iv_idx) else {
        return false;
    };
    let Some(&push_pvid) = inner_reg.params.get(plan.inner_push_slot) else {
        return false;
    };
    inner_iv_only_used_for_indexing_and_step(zir, plan.inner_body, inner_iv_pvid, push_pvid)
}

pub(crate) fn inner_iv_only_used_for_indexing_and_step(
    zir: &ZirModule,
    inner_body: RegionId,
    iv_pvid: ValueId,
    push_pvid: ValueId,
) -> bool {
    let mut iv_aliases = vec![iv_pvid];
    let mut stack = vec![inner_body];
    while let Some(rid) = stack.pop() {
        for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Prim(PrimOp::ArrayGet)) => {
                    if ins.first().copied() == Some(push_pvid) {
                        return false;
                    }
                }
                Some(NodeKind::Prim(PrimOp::ArrayPush)) => {
                    if ins.get(1).is_some_and(|v| iv_aliases.contains(v)) {
                        return false;
                    }
                }
                Some(NodeKind::Prim(PrimOp::Add)) => {
                    if ins.iter().any(|v| iv_aliases.contains(v)) {
                        // Only allowed if used solely by ArrayGet, Lt/Le cond, or region result.
                        let outs = zir.node_outputs(nid).unwrap_or(&[]);
                        if !outs
                            .iter()
                            .all(|&ov| used_only_by_index_or_cond(zir, rid, ov))
                        {
                            return false;
                        }
                    }
                }
                Some(NodeKind::ElseHandle { body: eb, .. }) => {
                    propagate_iv_aliases(zir, eb, ins, &mut iv_aliases);
                    stack.push(eb);
                }
                Some(NodeKind::Gamma { branches }) => {
                    let fwd = ins.get(1..).unwrap_or(&[]);
                    if ins.first().is_some_and(|v| iv_aliases.contains(v)) {
                        return false;
                    }
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        propagate_iv_aliases(zir, br, fwd, &mut iv_aliases);
                        stack.push(br);
                    }
                }
                _ => {
                    if ins.iter().any(|v| iv_aliases.contains(v)) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn propagate_iv_aliases(
    zir: &ZirModule,
    rid: RegionId,
    ins: &[ValueId],
    iv_aliases: &mut Vec<ValueId>,
) {
    for (&p, &a) in zir
        .regions
        .get(rid)
        .map_or(&[][..], |r| &r.params)
        .iter()
        .zip(ins.iter())
    {
        if iv_aliases.contains(&a) && !iv_aliases.contains(&p) {
            iv_aliases.push(p);
        }
    }
}

pub(crate) fn used_only_by_index_or_cond(zir: &ZirModule, rid: RegionId, vid: ValueId) -> bool {
    if zir.regions.get(rid).is_none() {
        return false;
    }
    let mut stack = vec![rid];
    while let Some(cur) = stack.pop() {
        for &nid in zir.regions.get(cur).map_or(&[][..], |r| &r.nodes) {
            if let Some(kind) = zir.nodes.get(nid).map(|n| n.kind) {
                let ins = zir.node_inputs(nid).unwrap_or(&[]);
                if ins.contains(&vid)
                    && !matches!(
                        kind,
                        NodeKind::Prim(PrimOp::ArrayGet | PrimOp::Lt | PrimOp::Le)
                    )
                {
                    return false;
                }
                crate::ssa_lower_frame::push_child_regions(zir, kind, &mut stack);
            }
        }
    }
    true
}
