//! Cranelift SSA lowering for [`NodeKind::ParFork`] (`Always`, `Guarded`, and
//! thunk definition paths) (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    InstBuilder, MachMemFlags, SourceLoc, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{ForkMode, IdSpan, JoinMode, NodeId, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_ctrl::ssa_lower_par_bool::emit_entry_cancel_check;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx, lower_region};
use crate::ssa_lower_frame::drop_frame_scope_slots;
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

use super::inline::emit_par_fork_inline;
use super::{ParForkLaneMeta, ParForkMeta};

pub(super) fn define_one_par_fork_thunk<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: &ParForkMeta,
    lane_idx: usize,
    lane: &ParForkLaneMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let br_params = crate::need(
        mctx.zir.regions.get(lane.branch),
        "missing par_fork branch region",
    )?
    .params
    .clone();
    let span = mctx
        .zir
        .node_spans
        .get(meta.node.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(span)
    } else {
        SourceLoc::default()
    };
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = make_sig(
        mctx.clif,
        &[types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    );

    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        builder.set_srcloc(init_loc);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let params = builder.block_params(entry).to_vec();
        let (ctx_val, env_ptr, cancel_ptr) = (params[0], params[1], params[2]);
        emit_entry_cancel_check(&mut builder, cancel_ptr);

        let val_map = load_fork_env(mctx, &mut builder, meta, lane, &br_params, env_ptr);
        mctx.ext.active_frame_slots.prepare_for_root(
            mctx.zir,
            &mctx.ext.frame_index,
            lane.branch,
            false,
            &mut builder,
        );
        mctx.ext
            .active_frame_slots
            .init_scope_slots(&mut builder, lane.branch);
        mctx.par_bool.active_cancel_flag = Some(cancel_ptr);

        let fl = FuncLowerCtx {
            mctx,
            builder,
            ctx_val,
            val_map,
            tail_loop: None,
            restitute_mask: None,
            rc_ledger: crate::ssa_lower_fuel::ledger::FuelRcLedger::new(false),
        };
        finish_fork_thunk(fl, lane.branch, target_cfg)?;
    }

    mctx.clif.define_function(lane.clif_id, &mut ctx)?;
    mctx.record_compiled_debug(
        lane.clif_id,
        format!("zed_par_fork_{}_{}", meta.node.0, lane_idx),
        span,
        &ctx,
    );
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

fn load_fork_env<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: &ParForkMeta,
    lane: &ParForkLaneMeta,
    br_params: &[ValueId],
    env_ptr: Value,
) -> crate::ssa_ctrl_branch::FuncValMap {
    let mut val_map = mctx.take_val_map();
    let mf = MachMemFlags::trusted();
    for (slot_idx, &pvid) in br_params.iter().take(meta.fwd_len).enumerate() {
        let off = (slot_idx * 16) as i32;
        let wt = builder.ins().load(types::I64, mf, env_ptr, off);
        let wp = builder.ins().load(types::I64, mf, env_ptr, off + 8);
        let repr = mctx.opt.repr(pvid);
        val_map.insert(pvid, unbox_from_word(builder, repr, wt, wp));
    }
    for &(slot_idx, vid) in &lane.outer_bindings {
        let off = (slot_idx * 16) as i32;
        let wt = builder.ins().load(types::I64, mf, env_ptr, off);
        let wp = builder.ins().load(types::I64, mf, env_ptr, off + 8);
        let repr = mctx.opt.repr(vid);
        val_map.insert(vid, unbox_from_word(builder, repr, wt, wp));
    }
    val_map
}

fn finish_fork_thunk<M: Module>(
    mut fl: FuncLowerCtx<'_, '_, M>,
    branch: RegionId,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
) -> Result<(), CodegenError> {
    let res = lower_region(&mut fl, branch);
    fl.mctx.par_bool.active_cancel_flag = None;
    let results = match res {
        Ok(r) => r,
        Err(err) => {
            let val_map = fl.val_map;
            fl.mctx.return_val_map(val_map);
            return Err(err);
        }
    };
    drop_frame_scope_slots(&mut fl, branch);
    let ret_val = results.first().copied().unwrap_or(SsaVal::Unit);
    let (rt, rp) = box_to_word(&mut fl.builder, ret_val);
    fl.builder.ins().return_(&[rt, rp]);
    fl.builder.finalize(target_cfg);
    let val_map = fl.val_map;
    fl.mctx.return_val_map(val_map);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "ParFork lowering threads FuncLowerCtx, node id, join/fork modes, arm mask, branches, inputs, and outputs"
)]
pub(super) fn emit_par_fork<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    join_mode: JoinMode,
    fork_mode: ForkMode,
    spec_arm_mask: u32,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let has_guard = matches!(fork_mode, ForkMode::Guarded);
    let fwd = if has_guard {
        inputs.get(1..).unwrap_or(&[])
    } else {
        inputs
    };
    if matches!(fork_mode, ForkMode::Inline) || fl.mctx.ext.active_fuel.is_some() {
        return emit_par_fork_inline(fl, join_mode, branches, fwd, outputs);
    }
    if matches!(fork_mode, ForkMode::Always) {
        return emit_par_fork_parallel(fl, nid, join_mode, spec_arm_mask, outputs);
    }
    emit_par_fork_guarded(
        fl,
        nid,
        join_mode,
        spec_arm_mask,
        branches,
        inputs[0],
        fwd,
        outputs,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "Guarded ParFork diamond needs guard value, join mode, mask, branches, forwarded inputs, and outputs"
)]
fn emit_par_fork_guarded<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    join_mode: JoinMode,
    spec_arm_mask: u32,
    branches: IdSpan,
    guard_vid: ValueId,
    fwd: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let guard_val = fl.val(guard_vid);
    let guard_bool = eval_guard_bool(&mut fl.builder, guard_val);
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let par_blk = fl.builder.create_block();
    let inline_blk = fl.builder.create_block();
    let join_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, join_blk, &out_reprs);

    fl.builder
        .ins()
        .brif(guard_bool, par_blk, &[], inline_blk, &[]);

    fl.builder.switch_to_block(par_blk);
    fl.builder.seal_block(par_blk);
    let par_vals = emit_par_fork_parallel(fl, nid, join_mode, spec_arm_mask, outputs)?;
    jump_with_results(&mut fl.builder, join_blk, &par_vals, &out_reprs);

    fl.builder.switch_to_block(inline_blk);
    fl.builder.seal_block(inline_blk);
    let inl_vals = emit_par_fork_inline(fl, join_mode, branches, fwd, outputs)?;
    jump_with_results(&mut fl.builder, join_blk, &inl_vals, &out_reprs);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    unpack_block_results(&fl.builder, join_blk, &out_reprs)
}

pub(super) fn eval_guard_bool(builder: &mut FunctionBuilder<'_>, val: SsaVal) -> Value {
    match val {
        SsaVal::Bool(b) => builder.ins().icmp_imm_s(IntCC::NotEqual, b, 0),
        other => {
            let (_, wp) = box_to_word(builder, other);
            builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0)
        }
    }
}

fn emit_par_fork_parallel<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    join_mode: JoinMode,
    spec_arm_mask: u32,
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let meta_idx = *crate::need(
        fl.mctx.par_bool.par_fork.fork_by_node.get(&nid),
        "missing par_fork meta",
    )?;
    let meta = fl.mctx.par_bool.par_fork.forks[meta_idx].clone();
    let env_vals = fl.vals(&meta.env_values);
    let (env_ptr, env_len) = pack_words_to_slot(&mut fl.builder, &env_vals);
    let k = meta.lanes.len();
    let lanes_slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (k * 8) as u32,
        3,
    ));
    for (idx, lane) in meta.lanes.iter().enumerate() {
        let fref = fl
            .mctx
            .clif
            .declare_func_in_func(lane.clif_id, fl.builder.func);
        let faddr = fl.builder.ins().func_addr(types::I64, fref);
        fl.builder
            .ins()
            .stack_store(types::I64, faddr, lanes_slot, (idx * 8) as i32);
    }
    let lanes_ptr = fl.builder.ins().stack_addr(types::I64, lanes_slot, 0);
    let lane_count = fl.builder.ins().iconst(types::I64, k as i64);

    match join_mode {
        JoinMode::All => {
            emit_par_fork_all_call(fl, lanes_ptr, lane_count, env_ptr, env_len, outputs)
        }
        JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => {
            let op_tag = i64::from(matches!(join_mode, JoinMode::CancelOnTrue));
            let op_val = fl.builder.ins().iconst(types::I8, op_tag);
            let run_fn = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.par_bool_run, fl.builder.func);
            let call = fl.builder.ins().call(
                run_fn,
                &[fl.ctx_val, op_val, lanes_ptr, lane_count, env_ptr, env_len],
            );
            let (rt, rp) = {
                let r = fl.builder.inst_results(call);
                (r[0], r[1])
            };
            let repr = outputs
                .first()
                .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
            Ok(vec![unbox_from_word(&mut fl.builder, repr, rt, rp)])
        }
        JoinMode::SpeculativeSelect => emit_par_fork_spec_call(
            fl,
            lanes_ptr,
            lane_count,
            spec_arm_mask,
            meta.headroom_pct,
            env_ptr,
            env_len,
            outputs,
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "SpeculativeSelect runtime call threads lanes, mask, headroom, env, and outputs"
)]
fn emit_par_fork_spec_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    lanes_ptr: Value,
    lane_count: Value,
    spec_arm_mask: u32,
    headroom_pct: u8,
    env_ptr: Value,
    env_len: Value,
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let mask_val = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(spec_arm_mask));
    let hr_val = fl.builder.ins().iconst(types::I8, i64::from(headroom_pct));
    let run_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.par_fork_spec_select, fl.builder.func);
    let call = fl.builder.ins().call(
        run_fn,
        &[
            fl.ctx_val, lanes_ptr, lane_count, mask_val, hr_val, env_ptr, env_len,
        ],
    );
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let repr = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
    Ok(vec![unbox_from_word(&mut fl.builder, repr, rt, rp)])
}

fn emit_par_fork_all_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    lanes_ptr: Value,
    lane_count: Value,
    env_ptr: Value,
    env_len: Value,
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let k = outputs.len().max(1);
    let out_slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (k * 16) as u32,
        3,
    ));
    let out_ptr = fl.builder.ins().stack_addr(types::I64, out_slot, 0);
    let run_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.par_fork_all, fl.builder.func);
    let call = fl.builder.ins().call(
        run_fn,
        &[fl.ctx_val, lanes_ptr, lane_count, env_ptr, env_len, out_ptr],
    );
    let (st, sp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let is_err = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, st, tag::UNIT as i64);
    let mf = MachMemFlags::trusted();
    let mut vals = Vec::with_capacity(outputs.len());
    for (idx, &ovid) in outputs.iter().enumerate() {
        let off = (idx * 16) as i32;
        let wt = fl.builder.ins().load(types::I64, mf, out_ptr, off);
        let wp = fl.builder.ins().load(types::I64, mf, out_ptr, off + 8);
        let (ft, fp) = if idx == 0 {
            (
                fl.builder.ins().select(is_err, st, wt),
                fl.builder.ins().select(is_err, sp, wp),
            )
        } else {
            (wt, wp)
        };
        let repr = fl.mctx.opt.repr(ovid);
        vals.push(unbox_from_word(&mut fl.builder, repr, ft, fp));
    }
    Ok(vals)
}
