//! Native Cranelift JIT and AOT lowering for flat N-ary [`NodeKind::ParBool`]
//! (`&&&` / `|||`) nodes (`design/03-02 §2.6`).
//!
//! - **`full_scan == true` (`@cryptosafe`):** Lowers every operand branch eagerly
//!   inline with zero short-circuit branches. Pure `UnboxedBool` operands reduce
//!   through branchless `band` / `bor`; atom-admitting operands combine through
//!   `zed_rt_par_bool_combine_full_scan` with full Perceus cleanup.
//! - **`full_scan == false` (temporal short-circuit):** Outlines each branch into
//!   a local C-ABI thunk `zed_par_bool_{nid}_{i}(ctx, env_ptr, cancel_ptr) -> Word`,
//!   executes all lanes concurrently via `zed_rt_par_bool_run` (`CancelGroup` +
//!   `HeartbeatScheduler`), and checks cooperative cancellation at thunk entry,
//!   `Theta` back-edges, and `zed_rt_stack_enter` frames (`live_objects() == 0`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    InstBuilder, MachMemFlags, SourceLoc, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_rt::abi::PAR_BOOL_CANCELLED_ATOM;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{
    IdSpan, NodeId, NodeKind, ParBoolOp, RegionId, ValueId, ZirModule,
    collect_branch_outer_captures,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx, lower_region};
use crate::ssa_lower_frame::drop_frame_scope_slots;

#[derive(Clone, Debug)]
pub(crate) struct ParBoolLaneMeta {
    pub(crate) branch: RegionId,
    pub(crate) clif_id: ClifFuncId,
    pub(crate) outer_bindings: Vec<(usize, ValueId)>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParBoolMeta {
    pub(crate) node: NodeId,
    pub(crate) lanes: Vec<ParBoolLaneMeta>,
    pub(crate) env_values: Vec<ValueId>,
    pub(crate) fwd_len: usize,
}

/// Module-wide `ParBool` thunk registry and active cancellation-flag pointer.
#[derive(Default)]
pub(crate) struct ParBoolLowerState {
    pub(crate) list: Vec<ParBoolMeta>,
    pub(crate) by_node: FastHashMap<NodeId, usize>,
    pub(crate) has_par_bool: bool,
    pub(crate) active_cancel_flag: Option<Value>,
}

/// Discovers every parallel (`full_scan == false`) `NodeKind::ParBool` in `zir`
/// and declares local Cranelift branch thunks `zed_par_bool_{nid}_{i}`.
pub(crate) fn declare_par_bool_thunks<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
) -> Result<ParBoolLowerState, CodegenError> {
    let sig = make_sig(
        clif,
        &[types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    );
    let mut state = ParBoolLowerState::default();
    for (nid, node) in zir.nodes.iter_enumerated() {
        let NodeKind::ParBool {
            full_scan: false,
            branches,
            ..
        } = node.kind
        else {
            continue;
        };
        state.has_par_bool = true;
        let br_ids = zir.par_bool_branches(branches).unwrap_or(&[]);
        let fwd_ins = zir.node_inputs(nid).unwrap_or(&[]);
        let mut env_values: Vec<ValueId> = fwd_ins.to_vec();
        let mut slot_of: FastHashMap<ValueId, usize> = FastHashMap::default();
        for (idx, &vid) in env_values.iter().enumerate() {
            slot_of.entry(vid).or_insert(idx);
        }
        let mut lanes = Vec::with_capacity(br_ids.len());
        for (lane_idx, &br_rid) in br_ids.iter().enumerate() {
            let outer = collect_branch_outer_captures(zir, br_rid);
            let mut outer_bindings = Vec::with_capacity(outer.len());
            for vid in outer {
                let slot = *slot_of.entry(vid).or_insert_with(|| {
                    let next = env_values.len();
                    env_values.push(vid);
                    next
                });
                outer_bindings.push((slot, vid));
            }
            let name = format!("zed_par_bool_{}_{}", nid.0, lane_idx);
            let clif_id = clif.declare_function(&name, Linkage::Local, &sig)?;
            lanes.push(ParBoolLaneMeta {
                branch: br_rid,
                clif_id,
                outer_bindings,
            });
        }
        let meta_idx = state.list.len();
        state.by_node.insert(nid, meta_idx);
        state.list.push(ParBoolMeta {
            node: nid,
            lanes,
            env_values,
            fwd_len: fwd_ins.len(),
        });
    }
    Ok(state)
}

/// Defines every declared Cranelift `ParBool` branch thunk in `mctx`.
pub(crate) fn define_par_bool_thunks<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let metas = mctx.par_bool.list.clone();
    for meta in &metas {
        for (lane_idx, lane) in meta.lanes.iter().enumerate() {
            mctx.ext.clear_func();
            define_one_par_bool_thunk(mctx, meta, lane_idx, lane, fb_ctx)?;
        }
    }
    Ok(())
}

fn define_one_par_bool_thunk<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: &ParBoolMeta,
    lane_idx: usize,
    lane: &ParBoolLaneMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let br_params = crate::need(
        mctx.zir.regions.get(lane.branch),
        "missing par_bool branch region",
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

        let val_map = load_thunk_env(mctx, &mut builder, meta, lane, &br_params, env_ptr);
        mctx.ext.active_frame_slots.prepare_for_root(
            mctx.zir,
            &mctx.ext.frame_index,
            lane.branch,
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
        finish_thunk_body(fl, lane.branch, target_cfg)?;
    }

    mctx.clif.define_function(lane.clif_id, &mut ctx)?;
    mctx.record_compiled_debug(
        lane.clif_id,
        format!("zed_par_bool_{}_{}", meta.node.0, lane_idx),
        span,
        &ctx,
    );
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

fn emit_entry_cancel_check(builder: &mut FunctionBuilder<'_>, cancel_ptr: Value) {
    let flag = builder
        .ins()
        .load(types::I8, MachMemFlags::trusted(), cancel_ptr, 0);
    let is_cancelled = builder.ins().icmp_imm_s(IntCC::NotEqual, flag, 0);
    let cancelled_blk = builder.create_block();
    let run_blk = builder.create_block();
    builder
        .ins()
        .brif(is_cancelled, cancelled_blk, &[], run_blk, &[]);

    builder.switch_to_block(cancelled_blk);
    builder.seal_block(cancelled_blk);
    let ct = builder.ins().iconst(types::I64, tag::ATOM as i64);
    let cp = builder
        .ins()
        .iconst(types::I64, i64::from(PAR_BOOL_CANCELLED_ATOM));
    builder.ins().return_(&[ct, cp]);

    builder.switch_to_block(run_blk);
    builder.seal_block(run_blk);
}

fn load_thunk_env<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: &ParBoolMeta,
    lane: &ParBoolLaneMeta,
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

fn finish_thunk_body<M: Module>(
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

/// Lowers `NodeKind::ParBool` either inline branch-free (`full_scan == true`)
/// or via `zed_rt_par_bool_run` over outlined `CancelGroup` thunks (`full_scan == false`).
pub(crate) fn emit_par_bool<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: ParBoolOp,
    full_scan: bool,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let out_repr = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
    if full_scan {
        return emit_par_bool_full_scan(fl, op, branches, inputs, out_repr);
    }
    let meta_idx = *crate::need(fl.mctx.par_bool.by_node.get(&nid), "missing par_bool meta")?;
    let meta = fl.mctx.par_bool.list[meta_idx].clone();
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
    let op_val = fl.builder.ins().iconst(types::I8, i64::from(op.to_tag()));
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
    let out_val = unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    crate::ssa_lower_fuel::emit_post_non_scc_fuel_check(fl, nid, None, outputs, &[out_val]);
    Ok(vec![out_val])
}

fn emit_par_bool_full_scan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: ParBoolOp,
    branches: IdSpan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<Vec<SsaVal>, CodegenError> {
    let br_ids = fl
        .mctx
        .zir
        .par_bool_branches(branches)
        .unwrap_or(&[])
        .to_vec();
    let fwd_vals = fl.vals(inputs);
    let mut vals = Vec::with_capacity(br_ids.len());
    for &br in &br_ids {
        bind_region_params(fl, br, &fwd_vals);
        let res = lower_region(fl, br)?;
        vals.push(res.first().copied().unwrap_or(SsaVal::Unit));
    }
    if out_repr == ValRepr::UnboxedBool
        && vals.iter().all(|v| matches!(v, SsaVal::Bool(_)))
        && let Some(&SsaVal::Bool(first)) = vals.first()
    {
        let mut acc = first;
        for &v in &vals[1..] {
            if let SsaVal::Bool(b) = v {
                acc = match op {
                    ParBoolOp::And => fl.builder.ins().band(acc, b),
                    ParBoolOp::Or => fl.builder.ins().bor(acc, b),
                };
            }
        }
        return Ok(vec![SsaVal::Bool(acc)]);
    }
    let (words_ptr, words_len) = pack_words_to_slot(&mut fl.builder, &vals);
    let op_val = fl.builder.ins().iconst(types::I8, i64::from(op.to_tag()));
    let combine_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.par_bool_combine_full_scan, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(combine_fn, &[fl.ctx_val, op_val, words_ptr, words_len]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    Ok(vec![unbox_from_word(&mut fl.builder, out_repr, rt, rp)])
}

/// Cooperatively forces a `Theta` loop's continue predicate to `false` when the
/// current execution lane has been cancelled by a winning `ParBool` sibling.
///
/// Emits **zero instructions** in modules without parallel `ParBool` nodes.
pub(crate) fn mask_theta_cond_for_cancel<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cond_val: SsaVal,
) -> SsaVal {
    let flag = if let Some(cancel_ptr) = fl.mctx.par_bool.active_cancel_flag {
        fl.builder
            .ins()
            .load(types::I8, MachMemFlags::trusted(), cancel_ptr, 0)
    } else if fl.mctx.par_bool.has_par_bool {
        let check_fn = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.ctx_is_cancelled, fl.builder.func);
        let call = fl.builder.ins().call(check_fn, &[fl.ctx_val]);
        fl.builder.inst_results(call)[0]
    } else {
        return cond_val;
    };
    let is_cancelled = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, flag, 0);
    match cond_val {
        SsaVal::Bool(b) => {
            let zero = fl.builder.ins().iconst(types::I8, 0);
            SsaVal::Bool(fl.builder.ins().select(is_cancelled, zero, b))
        }
        SsaVal::Word(t, p) => {
            let is_bool = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, t, tag::BOOL as i64);
            let is_true = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, p, 0);
            let bool_true = fl.builder.ins().band(is_bool, is_true);
            let stop_now = fl.builder.ins().band(is_cancelled, bool_true);
            let zero = fl.builder.ins().iconst(types::I64, 0);
            let mp = fl.builder.ins().select(stop_now, zero, p);
            SsaVal::Word(t, mp)
        }
        other => other,
    }
}
