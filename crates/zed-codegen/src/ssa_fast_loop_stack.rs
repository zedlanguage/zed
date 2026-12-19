//! General escape-free stack allocation (`rc = 2`, zero heap calls) for small
//! non-escaping empty arrays (`[]`) and 1D flat-push `Theta` loops (`cap <= 64`).
//!
//! When an array value never escapes the enclosing function (never returned,
//! never passed to `Apply`/`PortCall`, never stored into an aggregate or
//! closure), placing its `RcHeader` + payload in a function-frame `ExplicitSlot`
//! with `rc = 2` eliminates `rt_array_make`, `rt_flat_i64_alloc`, and `rt_dec_rc`
//! completely: inline RC decrement sees `rc == 2 -> 1` with zero runtime calls,
//! and even on any fallback path `rc` never drops to `0` so stack memory is
//! never freed.

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_stack_escape.rs"]
pub(super) mod escape;

pub(crate) use escape::{is_empty_array_origin, is_non_escaping_array, is_stack_uniq_source};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::ssa_fast_loop_2d::BoundVal;
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, canonicalize_f64_ssa};
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_o15b_push::{FastPushGuard, detect_simple_induction, resolve_bound_i64};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

pub(crate) const STACK_UNIQ_RC: i64 = 1 << 30;
const MAX_STACK_1D_ELEMS: i64 = 64;
const MAX_STACK_1D_NODES: usize = 32;

/// Emits a zero-allocation stack-resident empty array (`rc = 2, tag = Array, len = 0, cap = 0`)
/// when `nid` is an empty `ArrayMake([])` whose output never escapes the function.
pub(crate) fn try_emit_stack_empty_array<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if !fl.mctx.opt.enabled
        || fl.mctx.ext.active_fuel.is_some()
        || fl.mctx.ext.theta_depth > 0
        || out_repr != ValRepr::BoxedWord
    {
        return None;
    }
    let zir = fl.mctx.zir;
    let (node, out_vid) = (
        zir.nodes.get(nid),
        zir.node_outputs(nid).and_then(|s| s.first()).copied(),
    );
    let (Some(node), Some(out_vid)) = (node, out_vid) else {
        return None;
    };
    if !is_non_escaping_array(zir, node.region, out_vid) {
        return None;
    }
    let ss = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        FLAT_DATA_OFF as u32,
        3,
    ));
    let ptr = fl.builder.ins().stack_addr(types::I64, ss, 0);
    let mf = MachMemFlags::trusted();
    let two64 = fl.builder.ins().iconst(types::I64, STACK_UNIQ_RC);
    let tag_zero_len64 = fl.builder.ins().iconst(types::I64, ObjTag::Array as i64);
    let zero64 = fl.builder.ins().iconst(types::I64, 0);
    fl.builder.ins().store(mf, two64, ptr, FLAT_RC_OFF);
    fl.builder
        .ins()
        .store(mf, tag_zero_len64, ptr, FLAT_TAG_OFF);
    fl.builder.ins().store(mf, zero64, ptr, FLAT_CAP_OFF);
    fl.mctx.ext.ump.mark_func_stack_resident(out_vid);
    let htag = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
    Some(SsaVal::Word(htag, ptr))
}

struct Stack1dPlan {
    iv_idx: usize,
    iv0: Value,
    bound: BoundVal,
    inclusive: bool,
    arr_slot: usize,
    want_tag: ObjTag,
}

/// Attempts to emit a zero-allocation stack-resident fast path (`rc = STACK_UNIQ_RC, cap = 64`)
/// for a non-escaping 1D flat-push `Theta` loop (e.g. `init_row`), running BEFORE `setup_theta_prealloc`
/// so the fast path makes zero heap allocations and zero runtime calls.
pub(crate) fn try_emit_stack_1d_flat_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body_params: &[ValueId],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    let init_vals = fl.vals(inputs);
    let Some(plan) = analyze_stack_1d_theta(fl, body, inputs, outputs, body_params, &init_vals)
    else {
        return Ok(None);
    };
    let param_reprs: Vec<ValRepr> = body_params.iter().map(|&p| fl.mctx.opt.repr(p)).collect();
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let bound_v = plan.bound.materialize(&mut fl.builder);
    let bound_excl = if plan.inclusive {
        fl.builder.ins().iadd_imm_s(bound_v, 1)
    } else {
        bound_v
    };
    let iv_zero = fl.builder.ins().icmp_imm_s(IntCC::Equal, plan.iv0, 0);
    let b_pos = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThan, bound_excl, 0);
    let b_fits =
        fl.builder
            .ins()
            .icmp_imm_s(IntCC::SignedLessThanOrEqual, bound_excl, MAX_STACK_1D_ELEMS);
    let ok0 = fl.builder.ins().band(iv_zero, b_pos);
    let ok = fl.builder.ins().band(ok0, b_fits);

    let fast_entry = fl.builder.create_block();
    let slow_entry = fl.builder.create_block();
    let exit_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, exit_blk, &out_reprs);
    fl.builder.set_cold_block(slow_entry);
    fl.builder.ins().brif(ok, fast_entry, &[], slow_entry, &[]);

    fl.builder.switch_to_block(fast_entry);
    fl.builder.seal_block(fast_entry);
    emit_stack_1d_body(
        fl,
        body,
        inputs,
        outputs,
        body_params,
        &init_vals,
        &out_reprs,
        &plan,
        bound_excl,
        exit_blk,
    )?;

    fl.builder.switch_to_block(slow_entry);
    fl.builder.seal_block(slow_entry);
    emit_stack_1d_slow_fallback(
        fl,
        body,
        inputs,
        body_params,
        &init_vals,
        &param_reprs,
        &out_reprs,
        exit_blk,
    )?;

    fl.builder.switch_to_block(exit_blk);
    fl.builder.seal_block(exit_blk);
    Ok(Some(unpack_block_results(
        &fl.builder,
        exit_blk,
        &out_reprs,
    )?))
}

fn stack_1d_body_is_pure(
    zir: &ZirModule,
    nodes: &[zed_zir::NodeId],
    push_nid: zed_zir::NodeId,
    arr_out_vid: ValueId,
) -> bool {
    for &bnid in nodes {
        let k = zir.nodes.get(bnid).map(|n| n.kind);
        let forbidden = matches!(
            k,
            Some(
                NodeKind::Apply { .. }
                    | NodeKind::PortCall { .. }
                    | NodeKind::Theta { .. }
                    | NodeKind::Gamma { .. }
                    | NodeKind::ElseHandle { .. }
                    | NodeKind::Lambda { .. }
                    | NodeKind::ParBool { .. }
                    | NodeKind::ParFork { .. }
                    | NodeKind::DagSchedule { .. }
                    | NodeKind::Return
                    | NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::ArrayPop)
            )
        );
        if forbidden || (matches!(k, Some(NodeKind::Prim(PrimOp::ArrayPush))) && bnid != push_nid) {
            return false;
        }
    }
    let Some(ValueOrigin::NodeOutput { node: th_nid, .. }) =
        zir.values.get(arr_out_vid).map(|v| v.origin)
    else {
        return false;
    };
    zir.nodes
        .get(th_nid)
        .is_some_and(|n| is_non_escaping_array(zir, n.region, arr_out_vid))
}

fn analyze_stack_1d_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &[SsaVal],
) -> Option<Stack1dPlan> {
    let zir = fl.mctx.zir;
    if !fl.mctx.opt.enabled
        || fl.mctx.ext.active_fuel.is_some()
        || fl.mctx.ext.theta_depth > 0
        || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(body)
        || body_params.len() < 2
    {
        return None;
    }
    let reg = zir.regions.get(body).filter(|r| {
        r.nodes.len() <= MAX_STACK_1D_NODES
            && r.results
                .first()
                .is_some_and(|&c| fl.mctx.opt.repr(c) == ValRepr::UnboxedBool)
    })?;
    let (iv_idx, bound_vid, inclusive, next_vids) =
        detect_simple_induction(zir, body, body_params)?;
    let SsaVal::I64(iv0) = init_vals.get(iv_idx).copied()? else {
        return None;
    };
    let bound = super::ssa_fast_loop_2d::const_i64_pub(zir, bound_vid).map_or_else(
        || {
            resolve_bound_i64(fl, body, body_params, &next_vids, init_vals, bound_vid)
                .map(BoundVal::Dyn)
        },
        |k| Some(BoundVal::Const(k)),
    )?;
    let mut mut_slots = body_params
        .iter()
        .zip(next_vids.iter())
        .enumerate()
        .filter_map(|(k, (&bp, &nv))| {
            (k != iv_idx && nv != bp && !matches!(init_vals.get(k), Some(SsaVal::Unit)))
                .then_some(k)
        });
    let (Some(arr_slot), None) = (mut_slots.next(), mut_slots.next()) else {
        return None;
    };
    let (arr_pvid, arr_init_vid) = (body_params[arr_slot], inputs[arr_slot]);
    if !is_empty_array_origin(zir, arr_init_vid) {
        return None;
    }
    let ValueOrigin::NodeOutput { node: push_nid, .. } =
        zir.values.get(next_vids[arr_slot])?.origin
    else {
        return None;
    };
    let &[pa, elem_v] = zir.node_inputs(push_nid).unwrap_or(&[]) else {
        return None;
    };
    if zir.nodes.get(push_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::ArrayPush))
        || pa != arr_pvid
    {
        return None;
    }
    let want_tag = match fl.mctx.opt.repr(elem_v) {
        ValRepr::UnboxedI64 => ObjTag::FlatI64,
        ValRepr::UnboxedF64 => ObjTag::FlatF64,
        _ => return None,
    };
    stack_1d_body_is_pure(zir, &reg.nodes, push_nid, outputs[arr_slot]).then_some(Stack1dPlan {
        iv_idx,
        iv0,
        bound,
        inclusive,
        arr_slot,
        want_tag,
    })
}

fn lower_stack_1d_region<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    arr_pvid: ValueId,
    guard: FastPushGuard,
    data_ptr: Value,
) -> Result<Vec<SsaVal>, CodegenError> {
    let o15b = &mut fl.mctx.ext.o15b;
    let prev_pushes = std::mem::take(&mut o15b.fast_loop_pushes);
    let prev_guard = o15b.fast_push_guards.insert(arr_pvid, guard);
    let prev_base = o15b
        .fast_loop_opt
        .pinned_push_bases
        .insert(arr_pvid, data_ptr);
    o15b.fast_loop_pushes.insert(arr_pvid);
    fl.mctx.ext.theta_depth += 1;
    let body_res = lower_region(fl, body);
    crate::ssa_lower_frame::drop_frame_scope_slots(fl, body);
    fl.mctx.ext.theta_depth -= 1;
    let o15b = &mut fl.mctx.ext.o15b;
    o15b.fast_loop_pushes = prev_pushes;
    restore_opt_entry(&mut o15b.fast_push_guards, arr_pvid, prev_guard);
    restore_opt_entry(
        &mut o15b.fast_loop_opt.pinned_push_bases,
        arr_pvid,
        prev_base,
    );
    body_res
}

fn init_stack_1d_header<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    want_tag: ObjTag,
    bound_excl: Value,
) -> (Value, Value) {
    let slot_bytes = (FLAT_DATA_OFF as u32) + (MAX_STACK_1D_ELEMS as u32) * 8;
    let ss = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        slot_bytes,
        3,
    ));
    let stack_ptr = fl.builder.ins().stack_addr(types::I64, ss, 0);
    let mf = MachMemFlags::trusted();
    let rc64 = fl.builder.ins().iconst(types::I64, STACK_UNIQ_RC);
    let tag_flags32 = fl.builder.ins().iconst(types::I32, want_tag as i64);
    let len32 = fl.builder.ins().ireduce(types::I32, bound_excl);
    let cap64 = fl.builder.ins().iconst(types::I64, MAX_STACK_1D_ELEMS);
    fl.builder.ins().store(mf, rc64, stack_ptr, FLAT_RC_OFF);
    fl.builder
        .ins()
        .store(mf, tag_flags32, stack_ptr, FLAT_TAG_OFF);
    fl.builder.ins().store(mf, len32, stack_ptr, FLAT_LEN_OFF);
    fl.builder.ins().store(mf, cap64, stack_ptr, FLAT_CAP_OFF);
    let heap_tag = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
    (heap_tag, stack_ptr)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits stack-allocated 1D flat-push loop"
)]
fn emit_stack_1d_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    plan: &Stack1dPlan,
    bound_excl: Value,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    if let Some(&arr_init_vid) = inputs.get(plan.arr_slot) {
        crate::ssa_restitute::emit_unconditional_dec_rc(fl, arr_init_vid);
    }
    let (heap_tag, stack_ptr) = init_stack_1d_header(fl, plan.want_tag, bound_excl);

    if let Some(&arr_out_vid) = outputs.get(plan.arr_slot) {
        fl.mctx.ext.o15b.stack_uniq_vids.insert(arr_out_vid);
    }

    let iv_pvid = body_params[plan.iv_idx];
    let arr_pvid = body_params[plan.arr_slot];
    let data_ptr = fl
        .builder
        .ins()
        .iadd_imm_s(stack_ptr, i64::from(FLAT_DATA_OFF));
    let zero64 = fl.builder.ins().iconst(types::I64, 0);
    let one8 = fl.builder.ins().iconst(types::I8, 1);
    let guard = FastPushGuard {
        fast_ok: one8,
        base_off: zero64,
        iv_pvid,
        want_tag: plan.want_tag,
    };

    for (k, (&bp, &iv)) in body_params.iter().zip(init_vals.iter()).enumerate() {
        if k != plan.iv_idx && k != plan.arr_slot {
            fl.set_val(bp, iv);
        }
    }
    fl.set_val(arr_pvid, SsaVal::Word(heap_tag, stack_ptr));

    let hdr = fl.builder.create_block();
    fl.builder.append_block_param(hdr, types::I64);
    fl.builder.ins().jump(hdr, &[BlockArg::Value(zero64)]);

    fl.builder.switch_to_block(hdr);
    let j_val = fl.builder.block_params(hdr)[0];
    fl.set_val(iv_pvid, SsaVal::I64(j_val));

    let body_res = lower_stack_1d_region(fl, body, arr_pvid, guard, data_ptr)?;
    let (&cond_val, _) = crate::need(body_res.split_first(), "stack 1d missing cond")?;
    let cond_b = expect_bool_cond(cond_val, "stack 1d cond not bool")?;
    let j_next = fl.builder.ins().iadd_imm_s(j_val, 1);
    let done_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(cond_b, hdr, &[BlockArg::Value(j_next)], done_blk, &[]);
    fl.builder.seal_block(hdr);

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    let mut exit_vals = init_vals.to_vec();
    exit_vals[plan.iv_idx] = SsaVal::I64(j_next);
    exit_vals[plan.arr_slot] = SsaVal::Word(heap_tag, stack_ptr);
    let _ = canonicalize_f64_ssa;
    jump_with_results(&mut fl.builder, exit_blk, &exit_vals, out_reprs);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits heap fallback for 1D flat-push loop when bound > 64"
)]
fn emit_stack_1d_slow_fallback<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    exit_blk: Block,
) -> Result<(), CodegenError> {
    let mut iv = init_vals.to_vec();
    let fp_scope =
        crate::ssa_o15b_push::setup_theta_prealloc(fl, body, inputs, body_params, &mut iv);
    let licm_arr = crate::ssa_flat_licm::hoist_theta_flat_arrays(fl, body);
    let header_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, header_blk, param_reprs);
    jump_with_results(&mut fl.builder, header_blk, &iv, param_reprs);
    fl.builder.switch_to_block(header_blk);
    let carried = unpack_block_results(&fl.builder, header_blk, param_reprs)?;
    for (&pvid, val) in body_params.iter().zip(carried) {
        fl.set_val(pvid, val);
    }
    fl.mctx.ext.theta_depth += 1;
    let body_res = lower_region(fl, body);
    crate::ssa_lower_frame::drop_frame_scope_slots(fl, body);
    fl.mctx.ext.theta_depth -= 1;
    crate::ssa_o15b_push::restore_theta_scopes(fl, licm_arr, fp_scope);
    let body_res = body_res?;
    let (&cond_val, next_carried) =
        crate::need(body_res.split_first(), "stack 1d slow missing cond")?;
    let cond_b = expect_bool_cond(cond_val, "stack 1d slow cond not bool")?;
    let back_args = super::ssa_fast_loop_opt::pack_ssa_block_args(fl, next_carried, param_reprs);
    let exit_args = super::ssa_fast_loop_opt::pack_ssa_block_args(fl, next_carried, out_reprs);
    fl.builder
        .ins()
        .brif(cond_b, header_blk, &back_args, exit_blk, &exit_args);
    fl.builder.seal_block(header_blk);
    Ok(())
}

pub(crate) fn expect_bool_cond(v: SsaVal, msg: &str) -> Result<Value, CodegenError> {
    match v {
        SsaVal::Bool(b) => Ok(b),
        _ => Err(CodegenError::Backend(msg.into())),
    }
}

pub(crate) fn restore_opt_entry<K: Eq + std::hash::Hash, V>(
    map: &mut zed_hash::FastHashMap<K, V>,
    key: K,
    prev: Option<V>,
) {
    match prev {
        Some(v) => {
            map.insert(key, v);
        }
        None => {
            map.remove(&key);
        }
    }
}
