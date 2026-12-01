//! Cranelift SSA loop-header setup, lazy merge blocks, loop-carried borrowed
//! parameter ownership tracking, and zero-frame self-tail-call back-edge jump
//! emission (`R2-04` `tail-codegen`).

use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, SourceLoc, Type, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::Module;
use zed_ds::Id;
use zed_zir::{NodeId, NodeKind, RcOp, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_ctrl::{emit_else_handle_outcome, emit_gamma_outcome};
use crate::ssa_entry::{
    FuncMeta, emit_rc_ops, emit_stack_guard_prologue, finish_top_func_body, func_specialized_sig,
};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
use crate::tail_call::{
    FuncTailPlan, analyze_func_tail_calls, region_has_non_tail_calls, value_needs_rc,
};

/// Control-flow completion state of lowering one RVSDG region.
pub(crate) enum RegionOutcome {
    /// At least one path completed normally, yielding `Vec<SsaVal>` in the open block.
    Value(Vec<SsaVal>),
    /// Every path terminated via a zero-frame self-tail-call back-edge jump.
    TailJumped,
}

impl RegionOutcome {
    #[inline]
    pub(crate) fn into_values(self) -> Vec<SsaVal> {
        match self {
            Self::Value(vals) => vals,
            Self::TailJumped => Vec::new(),
        }
    }
}

/// Loop-carried ownership flag for one RC-tracked `Borrowed` formal parameter.
#[derive(Clone, Copy)]
pub(crate) struct BorrowedLoopSlot {
    pub(crate) param_idx: usize,
    pub(crate) param_vid: ValueId,
    /// `I8` SSA block param on `header_blk`: `0` = external caller owns it,
    /// `1` = transferred owned from the previous tail iteration (must `dec_rc`).
    pub(crate) owned_flag: Value,
}

/// Active loop-header state threaded through [`FuncLowerCtx`] while lowering
/// a top-level function with at least one self-tail-call.
pub(crate) struct TailLoopState {
    pub(crate) header_blk: Block,
    pub(crate) param_reprs: Vec<ValRepr>,
    pub(crate) borrowed_slots: Vec<BorrowedLoopSlot>,
    pub(crate) plan: FuncTailPlan,
    pub(crate) cleanup_stack: Vec<Vec<RcOp>>,
}

pub(crate) fn append_merge_params(
    builder: &mut FunctionBuilder<'_>,
    blk: Block,
    reprs: &[ValRepr],
) {
    let mut tys: Vec<Type> = Vec::new();
    for &r in reprs {
        r.push_block_types(&mut tys);
    }
    for ty in tys {
        builder.append_block_param(blk, ty);
    }
}

pub(crate) fn jump_with_results(
    builder: &mut FunctionBuilder<'_>,
    target: Block,
    vals: &[SsaVal],
    reprs: &[ValRepr],
) {
    let mut raw: Vec<Value> = Vec::new();
    for (idx, &r) in reprs.iter().enumerate() {
        let v = vals.get(idx).copied().unwrap_or(SsaVal::Unit);
        let conv = convert_repr(builder, v, r);
        conv.push_values(&mut raw);
    }
    let args: Vec<BlockArg> = raw.into_iter().map(BlockArg::Value).collect();
    builder.ins().jump(target, &args);
}

pub(crate) fn unpack_block_results(
    builder: &FunctionBuilder<'_>,
    blk: Block,
    reprs: &[ValRepr],
) -> Result<Vec<SsaVal>, CodegenError> {
    let raw = builder.block_params(blk);
    let mut pos = 0;
    let mut out = Vec::with_capacity(reprs.len());
    for &r in reprs {
        out.push(SsaVal::from_slice(r, raw, &mut pos)?);
    }
    Ok(out)
}

/// Creates a Cranelift SSA loop-header block after the prologue when
/// `tail_plan` contains self-tail-calls, updating `val_map` to bind formal
/// parameters to the loop-header block parameters (plus one `I8` ownership flag
/// per RC-tracked `Borrowed` formal parameter).
pub(crate) fn enter_tail_loop_header(
    builder: &mut FunctionBuilder<'_>,
    opt: &ModuleOptPlan,
    param_vids: &[ValueId],
    val_map: &mut FuncValMap,
    tail_plan: FuncTailPlan,
) -> Result<Option<TailLoopState>, CodegenError> {
    if tail_plan.is_empty() {
        return Ok(None);
    }
    let borrowed_meta = tail_plan.borrowed_rc_params().to_vec();
    let mut header_reprs: Vec<ValRepr> = param_vids.iter().map(|&p| opt.repr(p)).collect();
    let param_reprs = header_reprs.clone();
    let mut init_vals: Vec<SsaVal> = param_vids
        .iter()
        .map(|&p| val_map.get(p).copied().unwrap_or(SsaVal::Unit))
        .collect();
    for _ in &borrowed_meta {
        header_reprs.push(ValRepr::UnboxedBool);
        let zero = builder.ins().iconst(types::I8, 0);
        init_vals.push(SsaVal::Bool(zero));
    }

    let header_blk = builder.create_block();
    append_merge_params(builder, header_blk, &header_reprs);
    jump_with_results(builder, header_blk, &init_vals, &header_reprs);
    builder.switch_to_block(header_blk);

    let carried = unpack_block_results(builder, header_blk, &header_reprs)?;
    for (&pvid, &val) in param_vids.iter().zip(carried.iter()) {
        val_map.insert(pvid, val);
    }
    let mut borrowed_slots = Vec::with_capacity(borrowed_meta.len());
    for (slot_i, &(param_idx, param_vid)) in borrowed_meta.iter().enumerate() {
        if let SsaVal::Bool(owned_flag) = carried[param_vids.len() + slot_i] {
            borrowed_slots.push(BorrowedLoopSlot {
                param_idx,
                param_vid,
                owned_flag,
            });
        }
    }
    Ok(Some(TailLoopState {
        header_blk,
        param_reprs,
        borrowed_slots,
        plan: tail_plan,
        cleanup_stack: Vec::new(),
    }))
}

/// Pushes one frame of pending tail-exit RC drops onto the active tail loop.
pub(crate) fn push_tail_cleanup<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    post_ops: &[RcOp],
    exit_ops: &[RcOp],
) {
    if let Some(tl) = &mut fl.tail_loop {
        let mut frame = Vec::with_capacity(post_ops.len() + exit_ops.len());
        frame.extend_from_slice(post_ops);
        frame.extend_from_slice(exit_ops);
        tl.cleanup_stack.push(frame);
    }
}

/// Pops the most recently pushed pending tail-exit cleanup frame.
pub(crate) fn pop_tail_cleanup<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) {
    if let Some(tl) = &mut fl.tail_loop {
        let _ = tl.cleanup_stack.pop();
    }
}

/// Emits conditional `dec_rc` cleanup for any loop-owned `Borrowed` parameters
/// immediately before a top-level function returns normally.
pub(crate) fn emit_tail_borrowed_exit_drops<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) {
    let slots = fl
        .tail_loop
        .as_ref()
        .map_or_else(Vec::new, |tl| tl.borrowed_slots.clone());
    for slot in slots {
        emit_conditional_drop(fl, slot.owned_flag, slot.param_vid);
    }
}

/// Lowers one tail-position node (`Apply` self-tail-call, `Gamma`, or `ElseHandle`)
/// while threading pending cleanup drops across nested tail control flow.
pub(crate) fn lower_tail_node<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
    exit_ops: &[RcOp],
) -> Result<RegionOutcome, CodegenError> {
    if fl.mctx.record_debug
        && let Some(&sp) = fl.mctx.zir.node_spans.get(nid.index())
        && !sp.is_synthetic()
    {
        let loc = fl.mctx.alloc_srcloc(sp);
        fl.builder.set_srcloc(loc);
    }
    let kind = fl
        .mctx
        .zir
        .nodes
        .get(nid)
        .map_or(NodeKind::Return, |n| n.kind);
    let inputs = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = fl.mctx.zir.node_outputs(nid).unwrap_or(&[]).to_vec();
    let nops = fl.mctx.rc.node(nid).cloned().unwrap_or_default();
    let opt = fl.mctx.opt.node(nid);

    push_tail_cleanup(fl, &nops.post, exit_ops);
    let is_self_apply = fl
        .tail_loop
        .as_ref()
        .is_some_and(|tl| tl.plan.is_self_tail_apply(nid));
    let outcome = if is_self_apply {
        emit_self_tail_jump(fl, rid, &nops.pre, &inputs)?
    } else {
        emit_rc_ops(fl, rid, &nops.pre, opt.reuse_from);
        if let NodeKind::Gamma { branches } = kind {
            emit_gamma_outcome(fl, Some(nid), branches, &inputs, &outputs, opt, true)?
        } else if let NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } = kind
        {
            emit_else_handle_outcome(fl, rid, body, arms, default_arm, &inputs, &outputs, true)?
        } else {
            RegionOutcome::TailJumped
        }
    };
    pop_tail_cleanup(fl);

    match outcome {
        RegionOutcome::TailJumped => Ok(RegionOutcome::TailJumped),
        RegionOutcome::Value(out_vals) => {
            for (&ovid, val) in outputs.iter().zip(out_vals) {
                let want = fl.mctx.opt.repr(ovid);
                let conv = convert_repr(&mut fl.builder, val, want);
                fl.set_val(ovid, conv);
            }
            emit_rc_ops(fl, rid, &nops.post, None);
            Ok(RegionOutcome::Value(Vec::new()))
        }
    }
}

fn emit_self_tail_jump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    pre_ops: &[RcOp],
    inputs: &[ValueId],
) -> Result<RegionOutcome, CodegenError> {
    emit_rc_ops(fl, rid, pre_ops, None);
    let next_args = fl.vals(inputs);
    let (header_blk, mut jump_reprs, borrowed_slots, mut cleanups) = {
        let tl = crate::need(fl.tail_loop.as_ref(), "missing tail loop state")?;
        let ops: Vec<RcOp> = tl
            .cleanup_stack
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().copied())
            .collect();
        (
            tl.header_blk,
            tl.param_reprs.clone(),
            tl.borrowed_slots.clone(),
            ops,
        )
    };

    let mut jump_vals = next_args;
    let mut forwarded = vec![false; borrowed_slots.len()];
    for (slot_i, slot) in borrowed_slots.iter().enumerate() {
        let arg_vid = inputs[slot.param_idx];
        let next_owned = if !value_needs_rc(fl.mctx.zir, arg_vid) {
            fl.builder.ins().iconst(types::I8, 0)
        } else if arg_vid == slot.param_vid && find_drop_pos(&cleanups, arg_vid).is_none() {
            forwarded[slot_i] = true;
            slot.owned_flag
        } else if let Some(drop_pos) = find_drop_pos(&cleanups, arg_vid) {
            cleanups.remove(drop_pos);
            fl.builder.ins().iconst(types::I8, 1)
        } else {
            let (wt, wp) = box_to_word(&mut fl.builder, jump_vals[slot.param_idx]);
            let inc = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
            fl.builder.ins().call(inc, &[fl.ctx_val, wt, wp]);
            fl.builder.ins().iconst(types::I8, 1)
        };
        jump_vals.push(SsaVal::Bool(next_owned));
        jump_reprs.push(ValRepr::UnboxedBool);
    }

    emit_rc_ops(fl, rid, &cleanups, None);
    for (slot_i, slot) in borrowed_slots.iter().enumerate() {
        if !forwarded[slot_i] {
            emit_conditional_drop(fl, slot.owned_flag, slot.param_vid);
        }
    }
    jump_with_results(&mut fl.builder, header_blk, &jump_vals, &jump_reprs);
    Ok(RegionOutcome::TailJumped)
}

fn find_drop_pos(ops: &[RcOp], target: ValueId) -> Option<usize> {
    ops.iter().position(
        |&op| matches!(op, RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. } if v == target),
    )
}

fn emit_conditional_drop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    owned_flag: Value,
    pvid: ValueId,
) {
    let drop_blk = fl.builder.create_block();
    let cont_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(owned_flag, drop_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(drop_blk);
    fl.builder.seal_block(drop_blk);
    let val = fl.val(pvid);
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let dec = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

/// Lazily creates `merge_blk` on first normal branch completion and jumps to it.
pub(crate) fn jump_to_lazy_merge(
    builder: &mut FunctionBuilder<'_>,
    merge_blk: &mut Option<Block>,
    vals: &[SsaVal],
    out_reprs: &[ValRepr],
) {
    let target = *merge_blk.get_or_insert_with(|| {
        let blk = builder.create_block();
        append_merge_params(builder, blk, out_reprs);
        blk
    });
    jump_with_results(builder, target, vals, out_reprs);
}

/// Finishes a lazy merge block: returns [`RegionOutcome::TailJumped`] when no
/// branch reached the merge, or unpacks merged SSA results otherwise.
pub(crate) fn finish_lazy_merge(
    builder: &mut FunctionBuilder<'_>,
    merge_blk: Option<Block>,
    out_reprs: &[ValRepr],
) -> Result<RegionOutcome, CodegenError> {
    let Some(blk) = merge_blk else {
        return Ok(RegionOutcome::TailJumped);
    };
    builder.switch_to_block(blk);
    builder.seal_block(blk);
    Ok(RegionOutcome::Value(unpack_block_results(
        builder, blk, out_reprs,
    )?))
}

/// Seals the function's tail-loop header block once all back-edges are emitted.
pub(crate) fn seal_tail_loop_header<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) {
    if let Some(tl) = &fl.tail_loop {
        fl.builder.seal_block(tl.header_blk);
    }
}

/// Defines one top-level ZIR function, placing a zero-frame SSA loop header
/// after any required stack-guard prologue when self-tail-calls are present.
pub(crate) fn define_top_function<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let param_vids: Vec<ValueId> = mctx
        .zir
        .regions
        .get(meta.body)
        .map_or(&[][..], |r| &r.params)
        .to_vec();
    let result_reprs: Vec<ValRepr> = mctx
        .zir
        .regions
        .get(meta.body)
        .map_or(&[][..], |r| &r.results)
        .iter()
        .map(|&r| mctx.opt.repr(r))
        .collect();
    let tail_plan = analyze_func_tail_calls(mctx.zir, mctx.rc, mctx.opt, meta.zir_id, meta.body);
    let tail_count = tail_plan.tail_call_count();
    mctx.tail_calls_lowered += tail_count;
    let needs_stack_guard = region_has_non_tail_calls(mctx.zir, mctx.opt, meta.body, &tail_plan);
    if needs_stack_guard && (result_reprs.len() != 1 || result_reprs[0] != ValRepr::BoxedWord) {
        return Err(CodegenError::Backend(
            "stack-guarded function must return a single boxed word".to_owned(),
        ));
    }
    let target_cfg = mctx.clif.target_config();
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(meta.span)
    } else {
        SourceLoc::default()
    };
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body);
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        builder.set_srcloc(init_loc);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let raw_params = builder.block_params(entry).to_vec();
        let ctx_val = raw_params[0];
        let mut val_map = mctx.take_val_map();
        let mut pos = 1usize;
        for &pvid in &param_vids {
            val_map.insert(
                pvid,
                SsaVal::from_slice(mctx.opt.repr(pvid), &raw_params, &mut pos)?,
            );
        }
        if needs_stack_guard {
            emit_stack_guard_prologue(
                mctx,
                &mut builder,
                ctx_val,
                meta.body,
                &param_vids,
                &val_map,
                None,
            );
        }
        let tail_loop =
            enter_tail_loop_header(&mut builder, mctx.opt, &param_vids, &mut val_map, tail_plan)?;
        let fl = FuncLowerCtx {
            mctx,
            builder,
            ctx_val,
            val_map,
            tail_loop,
            restitute_mask: None,
        };
        finish_top_func_body(fl, meta.body, &result_reprs, needs_stack_guard, target_cfg)?;
    }
    finalize_top_function(mctx, meta, tail_count, &mut ctx)
}

fn finalize_top_function<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    tail_count: usize,
    ctx: &mut cranelift_codegen::Context,
) -> Result<(), CodegenError> {
    if let Some(buf) = &mut mctx.clif_dump {
        use std::fmt::Write as _;
        let _ = writeln!(
            buf,
            "; zed_fn_{} clif=u0:{} tail_calls={} lambdas={}",
            meta.zir_id.0,
            meta.clif_id.as_u32(),
            tail_count,
            mctx.lambdas.len()
        );
        buf.push_str(&ctx.func.display().to_string());
        buf.push('\n');
    }
    mctx.clif.define_function(meta.clif_id, ctx)?;
    let dbg_name = mctx.func_debug_name(meta);
    mctx.record_compiled_debug(meta.clif_id, dbg_name, meta.span, ctx);
    mctx.clif.clear_context(ctx);
    Ok(())
}
