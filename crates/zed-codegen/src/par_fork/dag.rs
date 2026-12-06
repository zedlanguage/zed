//! Cranelift SSA lowering for [`NodeKind::DagSchedule`] (`Inline`, `Always`,
//! and `Guarded` runtime-diamond paths) (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    InstBuilder, MachMemFlags, SourceLoc, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::abi::RtDagScheduleDesc;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{DagInputSource, DagSchedulePlan, ForkMode, IdSpan, NodeId, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_ctrl::ssa_lower_par_bool::emit_entry_cancel_check;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx, lower_region};
use crate::ssa_lower_frame::drop_frame_scope_slots;
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

use super::DagChunkThunkMeta;
use super::dag_inline::emit_dag_inline;
use super::lower::eval_guard_bool;

const _: () = assert!(std::mem::size_of::<RtDagScheduleDesc>() == 120);

pub(super) fn define_one_dag_chunk_thunk<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    nid: NodeId,
    chunk_idx: usize,
    ch: &DagChunkThunkMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let ch_params = crate::need(
        mctx.zir.regions.get(ch.region),
        "missing dag_schedule chunk region",
    )?
    .params
    .clone();
    let span = mctx
        .zir
        .node_spans
        .get(nid.index())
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
        &[types::I64, types::I64, types::I64, types::I64],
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
        let (ctx_val, in_ptr, cancel_ptr, out_ptr) = (params[0], params[1], params[2], params[3]);
        emit_entry_cancel_check(&mut builder, cancel_ptr);
        let val_map =
            load_dag_chunk_inputs(mctx, &mut builder, &ch_params, &ch.outer_bindings, in_ptr);
        init_dag_chunk_frame(mctx, &mut builder, ch.region, cancel_ptr);

        let fl = FuncLowerCtx {
            mctx,
            builder,
            ctx_val,
            val_map,
            tail_loop: None,
            restitute_mask: None,
            rc_ledger: crate::ssa_lower_fuel::ledger::FuelRcLedger::new(false),
        };
        finish_dag_chunk_thunk(fl, ch.region, out_ptr, target_cfg)?;
    }

    mctx.clif.define_function(ch.clif_id, &mut ctx)?;
    mctx.record_compiled_debug(
        ch.clif_id,
        format!("zed_dag_chunk_{}_{}", nid.0, chunk_idx),
        span,
        &ctx,
    );
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

fn init_dag_chunk_frame<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    region: RegionId,
    cancel_ptr: Value,
) {
    mctx.ext.active_frame_slots.prepare_for_root(
        mctx.zir,
        &mctx.ext.frame_index,
        region,
        false,
        builder,
    );
    mctx.ext
        .active_frame_slots
        .init_scope_slots(builder, region);
    mctx.par_bool.active_cancel_flag = Some(cancel_ptr);
}

fn load_dag_chunk_inputs<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ch_params: &[ValueId],
    outer_bindings: &[(usize, ValueId)],
    in_ptr: Value,
) -> crate::ssa_ctrl_branch::FuncValMap {
    let mut val_map = mctx.take_val_map();
    let mf = MachMemFlags::trusted();
    for (slot_idx, &pvid) in ch_params.iter().enumerate() {
        let off = (slot_idx * 16) as i32;
        let wt = builder.ins().load(types::I64, mf, in_ptr, off);
        let wp = builder.ins().load(types::I64, mf, in_ptr, off + 8);
        let repr = mctx.opt.repr(pvid);
        val_map.insert(pvid, unbox_from_word(builder, repr, wt, wp));
    }
    let base = ch_params.len();
    for (k, &(_env_slot, vid)) in outer_bindings.iter().enumerate() {
        let off = ((base + k) * 16) as i32;
        let wt = builder.ins().load(types::I64, mf, in_ptr, off);
        let wp = builder.ins().load(types::I64, mf, in_ptr, off + 8);
        let repr = mctx.opt.repr(vid);
        val_map.insert(vid, unbox_from_word(builder, repr, wt, wp));
    }
    val_map
}

fn finish_dag_chunk_thunk<M: Module>(
    mut fl: FuncLowerCtx<'_, '_, M>,
    region: zed_zir::RegionId,
    out_ptr: Value,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
) -> Result<(), CodegenError> {
    let res = lower_region(&mut fl, region);
    fl.mctx.par_bool.active_cancel_flag = None;
    let results = match res {
        Ok(r) => r,
        Err(err) => {
            let val_map = fl.val_map;
            fl.mctx.return_val_map(val_map);
            return Err(err);
        }
    };
    drop_frame_scope_slots(&mut fl, region);
    let mf = MachMemFlags::trusted();
    for (idx, &val) in results.iter().enumerate() {
        let (wt, wp) = box_to_word(&mut fl.builder, val);
        let off = (idx * 16) as i32;
        fl.builder.ins().store(mf, wt, out_ptr, off);
        fl.builder.ins().store(mf, wp, out_ptr, off + 8);
    }
    let ut = fl.builder.ins().iconst(types::I64, tag::UNIT as i64);
    let up = fl.builder.ins().iconst(types::I64, 0);
    fl.builder.ins().return_(&[ut, up]);
    fl.builder.finalize(target_cfg);
    let val_map = fl.val_map;
    fl.mctx.return_val_map(val_map);
    Ok(())
}

pub(super) fn emit_dag_schedule<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    fork_mode: ForkMode,
    _chunks: IdSpan,
    schedule_idx: u32,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let plan = crate::need(
        fl.mctx.zir.dag_schedule_plan(schedule_idx),
        "missing dag_schedule plan",
    )?
    .clone();
    let has_guard = matches!(fork_mode, ForkMode::Guarded);
    let outer = if has_guard {
        inputs.get(1..).unwrap_or(&[])
    } else {
        inputs
    };
    if matches!(fork_mode, ForkMode::Inline) || fl.mctx.ext.active_fuel.is_some() {
        return emit_dag_inline(fl, &plan, outer, outputs);
    }
    if matches!(fork_mode, ForkMode::Always) {
        return emit_dag_parallel(fl, nid, &plan, outputs);
    }
    let guard_val = fl.val(inputs[0]);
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
    let par_vals = emit_dag_parallel(fl, nid, &plan, outputs)?;
    jump_with_results(&mut fl.builder, join_blk, &par_vals, &out_reprs);

    fl.builder.switch_to_block(inline_blk);
    fl.builder.seal_block(inline_blk);
    let inl_vals = emit_dag_inline(fl, &plan, outer, outputs)?;
    jump_with_results(&mut fl.builder, join_blk, &inl_vals, &out_reprs);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    unpack_block_results(&fl.builder, join_blk, &out_reprs)
}

fn emit_dag_parallel<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    plan: &DagSchedulePlan,
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let meta_idx = *crate::need(
        fl.mctx.par_bool.par_fork.dag_by_node.get(&nid),
        "missing dag_schedule meta",
    )?;
    let meta = fl.mctx.par_bool.par_fork.dags[meta_idx].clone();
    let env_vals = fl.vals(&meta.env_values);
    let (env_ptr, env_len) = pack_words_to_slot(&mut fl.builder, &env_vals);

    let desc_ptr = build_stack_dag_desc(fl, plan, &meta)?;
    let out_len = outputs.len();
    let out_slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (out_len.max(1) * 16) as u32,
        3,
    ));
    let out_ptr = fl.builder.ins().stack_addr(types::I64, out_slot, 0);
    let out_len_v = fl.builder.ins().iconst(types::I64, out_len as i64);
    let run_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.dag_schedule_run, fl.builder.func);
    let call = fl.builder.ins().call(
        run_fn,
        &[fl.ctx_val, desc_ptr, env_ptr, env_len, out_ptr, out_len_v],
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
    let mut vals = Vec::with_capacity(out_len);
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

struct FlatDagInputs {
    offsets: Vec<u32>,
    kind: Vec<u8>,
    a: Vec<u32>,
    b: Vec<u32>,
    res_cnts: Vec<u32>,
}

fn flatten_dag_inputs(plan: &DagSchedulePlan, meta: &super::DagScheduleMeta) -> FlatDagInputs {
    let n = plan.chunks.len();
    let mut offsets = Vec::with_capacity(n + 1);
    let mut kind = Vec::new();
    let mut a = Vec::new();
    let mut b = Vec::new();
    let mut res_cnts = Vec::with_capacity(n);
    for (ci, ch) in plan.chunks.iter().enumerate() {
        offsets.push(kind.len() as u32);
        res_cnts.push(ch.result_count);
        for &src in &ch.input_sources {
            match src {
                DagInputSource::OuterInput(slot) => {
                    kind.push(0u8);
                    a.push(slot);
                    b.push(0);
                }
                DagInputSource::ChunkOutput { chunk, result_idx } => {
                    kind.push(1u8);
                    a.push(chunk);
                    b.push(result_idx);
                }
            }
        }
        if let Some(ch_meta) = meta.chunks.get(ci) {
            for &(env_slot, _) in &ch_meta.outer_bindings {
                kind.push(0u8);
                a.push(env_slot as u32);
                b.push(0);
            }
        }
    }
    offsets.push(kind.len() as u32);
    FlatDagInputs {
        offsets,
        kind,
        a,
        b,
        res_cnts,
    }
}

fn build_stack_dag_desc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &DagSchedulePlan,
    meta: &super::DagScheduleMeta,
) -> Result<Value, CodegenError> {
    let n = plan.chunks.len();
    let fns_slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (n * 8) as u32,
        3,
    ));
    for (ci, ch) in meta.chunks.iter().enumerate() {
        let fref = fl
            .mctx
            .clif
            .declare_func_in_func(ch.clif_id, fl.builder.func);
        let faddr = fl.builder.ins().func_addr(types::I64, fref);
        fl.builder
            .ins()
            .stack_store(types::I64, faddr, fns_slot, (ci * 8) as i32);
    }
    let fns_ptr = fl.builder.ins().stack_addr(types::I64, fns_slot, 0);

    let ranks: Vec<u64> = plan.chunks.iter().map(|c| c.heft_rank).collect();
    let efrom: Vec<u32> = plan.edges.iter().map(|e| e.from_chunk).collect();
    let eto: Vec<u32> = plan.edges.iter().map(|e| e.to_chunk).collect();
    let flat = flatten_dag_inputs(plan, meta);
    let out_ch: Vec<u32> = plan.output_sources.iter().map(|&(c, _)| c).collect();
    let out_ri: Vec<u32> = plan.output_sources.iter().map(|&(_, r)| r).collect();

    let fields = [
        fns_ptr,
        fl.builder.ins().iconst(types::I64, n as i64),
        store_u64_slice(&mut fl.builder, &ranks),
        store_u32_slice(&mut fl.builder, &efrom),
        store_u32_slice(&mut fl.builder, &eto),
        fl.builder.ins().iconst(types::I64, plan.edges.len() as i64),
        store_u32_slice(&mut fl.builder, &flat.offsets),
        store_u8_slice(&mut fl.builder, &flat.kind),
        store_u32_slice(&mut fl.builder, &flat.a),
        store_u32_slice(&mut fl.builder, &flat.b),
        fl.builder.ins().iconst(types::I64, flat.kind.len() as i64),
        store_u32_slice(&mut fl.builder, &flat.res_cnts),
        store_u32_slice(&mut fl.builder, &out_ch),
        store_u32_slice(&mut fl.builder, &out_ri),
        fl.builder
            .ins()
            .iconst(types::I64, plan.output_sources.len() as i64),
    ];
    let desc_slot =
        fl.builder
            .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 120, 3));
    for (i, val) in fields.into_iter().enumerate() {
        fl.builder
            .ins()
            .stack_store(types::I64, val, desc_slot, (i * 8) as i32);
    }
    Ok(fl.builder.ins().stack_addr(types::I64, desc_slot, 0))
}

fn store_u64_slice(builder: &mut FunctionBuilder<'_>, data: &[u64]) -> Value {
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (data.len().max(1) * 8) as u32,
        3,
    ));
    for (i, &v) in data.iter().enumerate() {
        let iv = builder.ins().iconst(types::I64, v as i64);
        builder
            .ins()
            .stack_store(types::I64, iv, slot, (i * 8) as i32);
    }
    builder.ins().stack_addr(types::I64, slot, 0)
}

fn store_u32_slice(builder: &mut FunctionBuilder<'_>, data: &[u32]) -> Value {
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (data.len().max(1) * 4) as u32,
        2,
    ));
    for (i, &v) in data.iter().enumerate() {
        let iv = builder.ins().iconst(types::I32, i64::from(v));
        builder
            .ins()
            .stack_store(types::I64, iv, slot, (i * 4) as i32);
    }
    builder.ins().stack_addr(types::I64, slot, 0)
}

fn store_u8_slice(builder: &mut FunctionBuilder<'_>, data: &[u8]) -> Value {
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        data.len().max(1) as u32,
        0,
    ));
    for (i, &v) in data.iter().enumerate() {
        let iv = builder.ins().iconst(types::I8, i64::from(v));
        builder.ins().stack_store(types::I64, iv, slot, i as i32);
    }
    builder.ins().stack_addr(types::I64, slot, 0)
}
