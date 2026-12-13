//! Direct mutual (`return_call`) and self-tail loop jump lowering plus
//! borrowed-parameter ownership mask transfer (`R2-04` `tail-codegen`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, Signature, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_zir::{FuncId, NodeId, OwnershipMode, RcOp, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_entry::{emit_rc_ops, func_specialized_sig};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_ext::emit_tail_jump_frame_and_fuel;
use crate::ssa_lower_frame::drop_all_frame_slots;
use crate::ssa_lower_fuel::{
    ActiveFuelCtx, emit_dec_ssa_val, emit_fuel_exhausted_return, emit_fuel_step_branch,
    mark_fuel_tripped,
};
use crate::ssa_share::{emit_node_promotions, emit_region_exit_promotions};
use crate::tail_call::tail_borrow::TailBorrowPlan;
use crate::tail_call::value_needs_rc;
use crate::tail_lower::tail_return_indirect::emit_conditional_clo_drop;
use crate::tail_lower::{BorrowedLoopSlot, LambdaCloOwned, RegionOutcome, jump_with_results};

/// Builds the `CallConv::Tail` signature for internal function `fid`,
/// appending `tail_borrow_mask: I64` when `borrow.has_mask(fid)` is `true`.
#[must_use]
pub(crate) fn func_tail_sig<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    clif: &M,
    fid: FuncId,
    body: RegionId,
    borrow: &TailBorrowPlan,
) -> Signature {
    let mut sig = func_specialized_sig(zir, opt, clif, body);
    if borrow.has_mask(fid) {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig
}

/// Extracts per-parameter `I8` ownership flags from optional `tail_borrow_mask: I64`.
pub(crate) fn init_borrowed_flags_from_mask(
    builder: &mut FunctionBuilder<'_>,
    borrowed_meta: &[(usize, ValueId)],
    tail_borrow_mask: Option<Value>,
) -> Vec<Value> {
    let mut flags = Vec::with_capacity(borrowed_meta.len());
    for &(param_idx, _) in borrowed_meta {
        let flag = if let Some(mask) = tail_borrow_mask {
            let shifted = if param_idx == 0 {
                mask
            } else {
                builder.ins().ushr_imm_u(mask, param_idx as i64)
            };
            let bit = builder.ins().band_imm_u(shifted, 1);
            builder.ins().ireduce(types::I8, bit)
        } else {
            builder.ins().iconst(types::I8, 0)
        };
        flags.push(flag);
    }
    flags
}

/// Drops any RC-tracked `Borrowed` formal parameters of `fid` whose bit is set
/// in `mask_val` (used on `#stackOverflow` prologue and fueled trampoline early exits).
pub(crate) fn emit_tail_borrow_mask_prologue_drops<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    fid: FuncId,
    mask_val: Value,
    get_val: impl Fn(usize, ValueId) -> Option<SsaVal>,
) {
    let borrowed: Vec<(usize, ValueId)> = mctx.ext.tail_borrow.borrowed_of(fid).to_vec();
    for (idx, pvid) in borrowed {
        if idx >= 64 {
            continue;
        }
        let Some(val) = get_val(idx, pvid) else {
            continue;
        };
        let bit = builder.ins().iconst(types::I64, 1i64 << idx);
        let masked = builder.ins().band(mask_val, bit);
        let is_set = builder.ins().icmp_imm_s(IntCC::NotEqual, masked, 0);
        let (drop_blk, next_blk) = (builder.create_block(), builder.create_block());
        builder.ins().brif(is_set, drop_blk, &[], next_blk, &[]);
        builder.switch_to_block(drop_blk);
        builder.seal_block(drop_blk);
        let (wt, wp) = box_to_word(builder, val);
        let dec_sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
        let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
        builder.ins().call(dec, &[ctx_val, wt, wp]);
        builder.ins().jump(next_blk, &[]);
        builder.switch_to_block(next_blk);
        builder.seal_block(next_blk);
    }
}

pub(crate) fn find_drop_pos(ops: &[RcOp], target: ValueId) -> Option<usize> {
    ops.iter().position(
        |&op| matches!(op, RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. } if v == target),
    )
}

pub(crate) fn emit_conditional_drop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    owned_flag: Value,
    pvid: ValueId,
) {
    let (drop_blk, cont_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder
        .ins()
        .brif(owned_flag, drop_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(drop_blk);
    fl.builder.seal_block(drop_blk);
    let val = fl.val(pvid);
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, pvid);
    let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

fn find_unforwarded_caller_slot(
    slots: &[BorrowedLoopSlot],
    forwarded: &[bool],
    target: ValueId,
) -> Option<usize> {
    slots
        .iter()
        .enumerate()
        .position(|(i, s)| !forwarded[i] && s.param_vid == target)
}

/// Computes the `I8` ownership transfer flag (`0` = caller keeps ownership, `1` = callee
/// must `dec_rc`) for passing `arg_vid` (`arg_val`) into a borrowed callee slot or closure
/// receiver across a tail jump / `return_call` / `return_call_indirect`.
pub(crate) fn compute_transfer_owned_flag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arg_vid: ValueId,
    arg_val: SsaVal,
    caller_slots: &[BorrowedLoopSlot],
    forwarded: &mut [bool],
    cleanups: &mut Vec<RcOp>,
) -> Value {
    if !value_needs_rc(fl.mctx.zir, arg_vid) {
        return fl.builder.ins().iconst(types::I8, 0);
    }
    if find_drop_pos(cleanups, arg_vid).is_none()
        && let Some(cs_i) = find_unforwarded_caller_slot(caller_slots, forwarded, arg_vid)
    {
        forwarded[cs_i] = true;
        return caller_slots[cs_i].owned_flag;
    }
    if let Some(drop_pos) = find_drop_pos(cleanups, arg_vid) {
        cleanups.remove(drop_pos);
        return fl.builder.ins().iconst(types::I8, 1);
    }
    let (wt, wp) = box_to_word(&mut fl.builder, arg_val);
    let inc_sym = fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, arg_vid);
    let inc = fl.mctx.clif.declare_func_in_func(inc_sym, fl.builder.func);
    fl.builder.ins().call(inc, &[fl.ctx_val, wt, wp]);
    fl.builder.ins().iconst(types::I8, 1)
}

pub(crate) type TailCleanupSnapshot = (
    Vec<BorrowedLoopSlot>,
    bool,
    Option<LambdaCloOwned>,
    Vec<RcOp>,
);

pub(crate) fn snapshot_tail_cleanup<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
) -> Result<TailCleanupSnapshot, CodegenError> {
    let tl = crate::need(fl.tail_loop.as_ref(), "missing tail loop state")?;
    let ops: Vec<RcOp> = tl
        .cleanup_stack
        .iter()
        .rev()
        .flat_map(|frame| frame.iter().copied())
        .collect();
    Ok((
        tl.borrowed_slots.clone(),
        tl.needs_stack_guard,
        tl.lambda_clo,
        ops,
    ))
}

pub(crate) fn finish_caller_tail_cleanup<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    cleanups: &[RcOp],
    caller_slots: &[BorrowedLoopSlot],
    forwarded: &[bool],
    lambda_clo: Option<LambdaCloOwned>,
) {
    emit_rc_ops(fl, rid, cleanups, None);
    for (idx, slot) in caller_slots.iter().enumerate() {
        if !forwarded[idx] {
            emit_conditional_drop(fl, slot.owned_flag, slot.param_vid);
        }
    }
    if let Some(lclo) = lambda_clo {
        emit_conditional_clo_drop(
            fl.mctx,
            &mut fl.builder,
            fl.ctx_val,
            lclo.clo_t,
            lclo.clo_p,
            lclo.clo_owned,
            lclo.use_atomic,
        );
    }
    drop_all_frame_slots(fl);
}

/// Emits a zero-frame self-tail-call SSA loop back-edge jump.
pub(crate) fn emit_self_tail_jump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
    pre_ops: &[RcOp],
    inputs: &[ValueId],
) -> Result<RegionOutcome, CodegenError> {
    emit_rc_ops(fl, rid, pre_ops, None);
    emit_node_promotions(fl, nid);
    emit_region_exit_promotions(fl, rid);
    let next_args = fl.vals(inputs);
    let (body_rid, header_blk, param_reprs, carried_indices, borrowed_slots, mut cleanups) = {
        let tl = crate::need(fl.tail_loop.as_ref(), "missing tail loop state")?;
        let blk = crate::need(tl.header_blk, "missing self-tail header block")?;
        let ops: Vec<RcOp> = tl
            .cleanup_stack
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().copied())
            .collect();
        (
            tl.body_rid,
            blk,
            tl.param_reprs.clone(),
            tl.carried_indices.clone(),
            tl.borrowed_slots.clone(),
            ops,
        )
    };

    let mut full_vals = next_args;
    let mut flag_vals = Vec::with_capacity(borrowed_slots.len());
    let mut forwarded = vec![false; borrowed_slots.len()];
    for slot in &borrowed_slots {
        let arg_vid = inputs[slot.param_idx];
        let next_owned = compute_transfer_owned_flag(
            fl,
            arg_vid,
            full_vals[slot.param_idx],
            &borrowed_slots,
            &mut forwarded,
            &mut cleanups,
        );
        flag_vals.push(SsaVal::Bool(next_owned));
        full_vals.push(SsaVal::Bool(next_owned));
    }

    emit_rc_ops(fl, rid, &cleanups, None);
    for (slot_i, slot) in borrowed_slots.iter().enumerate() {
        if !forwarded[slot_i] {
            emit_conditional_drop(fl, slot.owned_flag, slot.param_vid);
        }
    }
    emit_tail_jump_frame_and_fuel(fl, body_rid, param_reprs.len(), &full_vals, &borrowed_slots);
    let mut jump_vals: Vec<SsaVal> = carried_indices.iter().map(|&i| full_vals[i]).collect();
    let mut jump_reprs: Vec<ValRepr> = carried_indices.iter().map(|&i| param_reprs[i]).collect();
    jump_vals.extend(flag_vals);
    jump_reprs.resize(jump_vals.len(), ValRepr::UnboxedBool);
    jump_with_results(&mut fl.builder, header_blk, &jump_vals, &jump_reprs);
    Ok(RegionOutcome::TailJumped)
}

/// Emits a zero-frame direct cross-function Cranelift `return_call` with full
/// Perceus RC cleanup, borrowed-parameter mask transfer, and intra-SCC fuel check.
pub(crate) fn emit_direct_tail_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
    target_fid: FuncId,
    pre_ops: &[RcOp],
    inputs: &[ValueId],
) -> Result<RegionOutcome, CodegenError> {
    emit_rc_ops(fl, rid, pre_ops, None);
    emit_node_promotions(fl, nid);
    emit_region_exit_promotions(fl, rid);
    let next_args = fl.vals(inputs);
    let (caller_slots, needs_stack_guard, lambda_clo, mut cleanups) = snapshot_tail_cleanup(fl)?;

    let target_has_mask = fl.mctx.ext.tail_borrow.has_mask(target_fid);
    let target_borrowed: Vec<(usize, ValueId)> = if target_has_mask {
        fl.mctx.ext.tail_borrow.borrowed_of(target_fid).to_vec()
    } else {
        Vec::new()
    };
    let mut forwarded = vec![false; caller_slots.len()];
    let next_borrow_mask = build_next_borrow_mask(
        fl,
        target_has_mask,
        &target_borrowed,
        inputs,
        &next_args,
        &caller_slots,
        &mut forwarded,
        &mut cleanups,
    );
    finish_caller_tail_cleanup(fl, rid, &cleanups, &caller_slots, &forwarded, lambda_clo);

    let fueled_target = fl.mctx.ext.active_fuel.and_then(|af| {
        fl.mctx
            .ext
            .fuel_scc
            .in_same_scc(af.func_id, target_fid)
            .then(|| fl.mctx.ext.fueled_workers.get(&target_fid).copied())
            .flatten()
            .map(|wid| (af, wid))
    });
    if let Some((af, worker_id)) = fueled_target {
        emit_fueled_direct_return_call(
            fl,
            af,
            worker_id,
            target_fid,
            &next_args,
            &target_borrowed,
            next_borrow_mask,
            needs_stack_guard,
        )?;
        return Ok(RegionOutcome::TailJumped);
    }

    if needs_stack_guard {
        let leave = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.stack_leave, fl.builder.func);
        fl.builder.ins().call(leave, &[fl.ctx_val]);
    }
    let target_meta = *crate::need(fl.mctx.funcs.get(target_fid), "missing tail callee meta")?;
    let call_args = build_direct_tail_args(fl, target_meta.body, &next_args, next_borrow_mask)?;
    let callee_ref = fl
        .mctx
        .clif
        .declare_func_in_func(target_meta.clif_id, fl.builder.func);
    fl.builder.ins().return_call(callee_ref, &call_args);
    Ok(RegionOutcome::TailJumped)
}

#[expect(
    clippy::too_many_arguments,
    reason = "borrow mask assembly transfers caller slots and cleanups across direct return_call"
)]
fn build_next_borrow_mask<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    target_has_mask: bool,
    target_borrowed: &[(usize, ValueId)],
    inputs: &[ValueId],
    next_args: &[SsaVal],
    caller_slots: &[BorrowedLoopSlot],
    forwarded: &mut [bool],
    cleanups: &mut Vec<RcOp>,
) -> Option<Value> {
    if !target_has_mask {
        return None;
    }
    let mut acc = fl.builder.ins().iconst(types::I64, 0);
    for &(t_idx, _) in target_borrowed {
        let bit_i8 = compute_transfer_owned_flag(
            fl,
            inputs[t_idx],
            next_args[t_idx],
            caller_slots,
            forwarded,
            cleanups,
        );
        let bit_i64 = fl.builder.ins().uextend(types::I64, bit_i8);
        let placed = if t_idx == 0 {
            bit_i64
        } else {
            fl.builder.ins().ishl_imm_u(bit_i64, t_idx as i64)
        };
        acc = fl.builder.ins().bor(acc, placed);
    }
    Some(acc)
}

fn build_direct_tail_args<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    target_body: RegionId,
    next_args: &[SsaVal],
    next_borrow_mask: Option<Value>,
) -> Result<Vec<Value>, CodegenError> {
    let reg = crate::need(fl.mctx.zir.regions.get(target_body), "missing tail body")?;
    let p_reprs: Vec<ValRepr> = reg.params.iter().map(|&p| fl.mctx.opt.repr(p)).collect();
    let mut call_args = vec![fl.ctx_val];
    for (&val, &prepr) in next_args.iter().zip(p_reprs.iter()) {
        convert_repr(&mut fl.builder, val, prepr).push_values(&mut call_args);
    }
    if let Some(mask) = next_borrow_mask {
        call_args.push(mask);
    }
    Ok(call_args)
}

#[expect(
    clippy::too_many_arguments,
    reason = "fueled direct return_call coordinates active fuel, worker target, callee args, borrowed mask, and stack guard"
)]
fn emit_fueled_direct_return_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    af: ActiveFuelCtx,
    worker_id: ClifFuncId,
    target_fid: FuncId,
    next_args: &[SsaVal],
    target_borrowed: &[(usize, ValueId)],
    next_borrow_mask: Option<Value>,
    needs_stack_guard: bool,
) -> Result<(), CodegenError> {
    let (_, exh_blk) = emit_fuel_step_branch(&mut fl.builder, af.fuel_ptr);
    if needs_stack_guard {
        let leave = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.stack_leave, fl.builder.func);
        fl.builder.ins().call(leave, &[fl.ctx_val]);
    }
    let target_body = crate::need(fl.mctx.zir.funcs.get(target_fid), "missing callee func")?.body;
    let mut call_args = build_direct_tail_args(fl, target_body, next_args, next_borrow_mask)?;
    call_args.push(af.fuel_ptr);
    let callee_ref = fl
        .mctx
        .clif
        .declare_func_in_func(worker_id, fl.builder.func);
    fl.builder.ins().return_call(callee_ref, &call_args);

    fl.builder.switch_to_block(exh_blk);
    fl.builder.seal_block(exh_blk);
    mark_fuel_tripped(&mut fl.builder, af.fuel_ptr);
    let target_params: Vec<ValueId> = fl
        .mctx
        .zir
        .regions
        .get(target_body)
        .map_or(&[][..], |r| &r.params)
        .to_vec();
    let target_modes = fl.mctx.rc.func_params(target_fid).to_vec();
    for (idx, (&pvid, &mode)) in target_params.iter().zip(target_modes.iter()).enumerate() {
        if mode == OwnershipMode::Owned && value_needs_rc(fl.mctx.zir, pvid) {
            emit_dec_ssa_val(fl, pvid, next_args[idx]);
        }
    }
    if let Some(mask_val) = next_borrow_mask {
        for &(idx, pvid) in target_borrowed {
            let bit = fl.builder.ins().iconst(types::I64, 1i64 << idx);
            let masked = fl.builder.ins().band(mask_val, bit);
            let is_set = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, masked, 0);
            let (d_blk, n_blk) = (fl.builder.create_block(), fl.builder.create_block());
            fl.builder.ins().brif(is_set, d_blk, &[], n_blk, &[]);
            fl.builder.switch_to_block(d_blk);
            fl.builder.seal_block(d_blk);
            emit_dec_ssa_val(fl, pvid, next_args[idx]);
            fl.builder.ins().jump(n_blk, &[]);
            fl.builder.switch_to_block(n_blk);
            fl.builder.seal_block(n_blk);
        }
    }
    let caller_body = crate::need(fl.mctx.zir.funcs.get(af.func_id), "missing caller func")?.body;
    let res_reprs: Vec<ValRepr> = fl
        .mctx
        .zir
        .regions
        .get(caller_body)
        .map_or(&[][..], |r| &r.results)
        .iter()
        .map(|&r| fl.mctx.opt.repr(r))
        .collect();
    emit_fuel_exhausted_return(fl, needs_stack_guard, &res_reprs);
    Ok(())
}
