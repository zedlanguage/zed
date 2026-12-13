//! Cranelift SSA loop-header setup, lazy merge blocks, loop-carried borrowed
//! parameter ownership tracking, and tail-call dispatch (`R2-04` `tail-codegen`).

#[cfg(test)]
pub(crate) use self::tail_return_call::find_drop_pos;
#[path = "tail_return_call.rs"]
pub(crate) mod tail_return_call;
#[path = "tail_return_indirect.rs"]
pub(crate) mod tail_return_indirect;

use cranelift_codegen::ir::{Block, SourceLoc, Value};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::Module;
use zed_ds::Id;
use zed_zir::{ApplyTarget, NodeId, NodeKind, RcOp, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
pub(crate) use crate::abi_map::{append_merge_params, jump_with_results, unpack_block_results};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_ctrl::{emit_else_handle_outcome, emit_gamma_outcome};
use crate::ssa_entry::{FuncMeta, emit_rc_ops};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
use crate::ssa_lower_ext::{build_top_func_ir, finish_top_func_define, top_func_signature};
use crate::ssa_share::emit_node_promotions;
use crate::tail_call::{
    FuncTailPlan, analyze_func_tail_calls_with_plan, region_has_non_tail_calls_with_leaves,
};

use self::tail_return_call::{
    emit_conditional_drop, emit_direct_tail_call, emit_self_tail_jump,
    init_borrowed_flags_from_mask,
};
use self::tail_return_indirect::{emit_conditional_clo_drop, emit_indirect_tail_call};

/// Control-flow completion state of lowering one RVSDG region.
pub(crate) enum RegionOutcome {
    /// At least one path completed normally, yielding `Vec<SsaVal>` in the open block.
    Value(Vec<SsaVal>),
    /// Every path terminated via a zero-frame tail loop jump, `return_call`, or `return_call_indirect`.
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

/// Loop-carried or mask-transferred ownership flag for one RC-tracked `Borrowed` formal parameter.
#[derive(Clone, Copy)]
pub(crate) struct BorrowedLoopSlot {
    pub(crate) param_idx: usize,
    pub(crate) param_vid: ValueId,
    /// `I8` ownership flag: `0` = external caller owns it, `1` = transferred owned (must `dec_rc`).
    pub(crate) owned_flag: Value,
}

/// Active closure-receiver ownership tracking for a `CallConv::Tail` lambda body.
#[derive(Clone, Copy)]
pub(crate) struct LambdaCloOwned {
    pub(crate) clo_t: Value,
    pub(crate) clo_p: Value,
    pub(crate) clo_owned: Value,
    pub(crate) use_atomic: bool,
}

/// Active tail-call state threaded through [`FuncLowerCtx`] while lowering
/// a top-level function or lambda with tail calls or incoming borrowed ownership.
pub(crate) struct TailLoopState {
    pub(crate) body_rid: RegionId,
    pub(crate) header_blk: Option<Block>,
    pub(crate) param_reprs: Vec<ValRepr>,
    pub(crate) carried_indices: Vec<usize>,
    pub(crate) borrowed_slots: Vec<BorrowedLoopSlot>,
    pub(crate) needs_stack_guard: bool,
    pub(crate) lambda_clo: Option<LambdaCloOwned>,
    pub(crate) plan: FuncTailPlan,
    pub(crate) cleanup_stack: Vec<Vec<RcOp>>,
}

impl TailLoopState {
    pub(crate) fn for_lambda(
        body_rid: RegionId,
        plan: FuncTailPlan,
        needs_stack_guard: bool,
        lambda_clo: LambdaCloOwned,
    ) -> Self {
        Self {
            body_rid,
            header_blk: None,
            param_reprs: Vec::new(),
            carried_indices: Vec::new(),
            borrowed_slots: Vec::new(),
            needs_stack_guard,
            lambda_clo: Some(lambda_clo),
            plan,
            cleanup_stack: Vec::new(),
        }
    }
}

fn build_mask_only_tail_state(
    body_rid: RegionId,
    active_borrowed: &[(usize, ValueId)],
    init_flags: Vec<Value>,
    tail_plan: FuncTailPlan,
    needs_stack_guard: bool,
) -> TailLoopState {
    let borrowed_slots = active_borrowed
        .iter()
        .zip(init_flags)
        .map(|(&(param_idx, param_vid), owned_flag)| BorrowedLoopSlot {
            param_idx,
            param_vid,
            owned_flag,
        })
        .collect();
    TailLoopState {
        body_rid,
        header_blk: None,
        param_reprs: Vec::new(),
        carried_indices: Vec::new(),
        borrowed_slots,
        needs_stack_guard,
        lambda_clo: None,
        plan: tail_plan,
        cleanup_stack: Vec::new(),
    }
}

/// Initializes tail-call state after the prologue, creating an SSA loop-header
/// block when `tail_plan.has_self_tail()` is `true` and extracting initial
/// borrowed-parameter ownership flags from optional `tail_borrow_mask`.
#[expect(
    clippy::too_many_arguments,
    reason = "tail header setup coordinates builder, opt plan, params, val_map, tail plan, borrowed meta, borrow mask, and stack guard"
)]
pub(crate) fn enter_tail_loop_header(
    builder: &mut FunctionBuilder<'_>,
    zir: &zed_zir::ZirModule,
    opt: &ModuleOptPlan,
    body_rid: RegionId,
    param_vids: &[ValueId],
    val_map: &mut FuncValMap,
    tail_plan: FuncTailPlan,
    borrowed_meta: &[(usize, ValueId)],
    tail_borrow_mask: Option<Value>,
    needs_stack_guard: bool,
) -> Result<Option<TailLoopState>, CodegenError> {
    if tail_plan.is_empty() && tail_borrow_mask.is_none() {
        return Ok(None);
    }
    let active_borrowed: Vec<(usize, ValueId)> = if tail_plan.has_self_tail() {
        tail_plan.borrowed_rc_params().to_vec()
    } else if tail_borrow_mask.is_some() {
        borrowed_meta.to_vec()
    } else {
        Vec::new()
    };
    let init_flags = init_borrowed_flags_from_mask(builder, &active_borrowed, tail_borrow_mask);
    if !tail_plan.has_self_tail() {
        return Ok(Some(build_mask_only_tail_state(
            body_rid,
            &active_borrowed,
            init_flags,
            tail_plan,
            needs_stack_guard,
        )));
    }

    let param_reprs: Vec<ValRepr> = param_vids.iter().map(|&p| opt.repr(p)).collect();
    let carried_indices = crate::ssa_restitute_ops::compute_self_tail_carried_params(
        zir,
        body_rid,
        param_vids,
        &tail_plan.self_tail_apply_ids(),
    );
    let mut header_reprs: Vec<ValRepr> = carried_indices.iter().map(|&i| param_reprs[i]).collect();
    let mut init_vals: Vec<SsaVal> = carried_indices
        .iter()
        .map(|&i| val_map.get(param_vids[i]).copied().unwrap_or(SsaVal::Unit))
        .collect();
    for flag in init_flags {
        header_reprs.push(ValRepr::UnboxedBool);
        init_vals.push(SsaVal::Bool(flag));
    }

    let header_blk = builder.create_block();
    append_merge_params(builder, header_blk, &header_reprs);
    jump_with_results(builder, header_blk, &init_vals, &header_reprs);
    builder.switch_to_block(header_blk);

    let carried = unpack_block_results(builder, header_blk, &header_reprs)?;
    for (&pidx, &val) in carried_indices.iter().zip(carried.iter()) {
        val_map.insert(param_vids[pidx], val);
    }
    let mut borrowed_slots = Vec::with_capacity(active_borrowed.len());
    for (slot_i, &(param_idx, param_vid)) in active_borrowed.iter().enumerate() {
        if let SsaVal::Bool(owned_flag) = carried[carried_indices.len() + slot_i] {
            borrowed_slots.push(BorrowedLoopSlot {
                param_idx,
                param_vid,
                owned_flag,
            });
        }
    }
    Ok(Some(TailLoopState {
        body_rid,
        header_blk: Some(header_blk),
        param_reprs,
        carried_indices,
        borrowed_slots,
        needs_stack_guard,
        lambda_clo: None,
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

/// Emits conditional `dec_rc` cleanup for any tail-owned `Borrowed` parameters
/// and owned closure receivers immediately before normal function/lambda return.
pub(crate) fn emit_tail_borrowed_exit_drops<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) {
    let (slots, lambda_clo) = fl.tail_loop.as_ref().map_or((Vec::new(), None), |tl| {
        (tl.borrowed_slots.clone(), tl.lambda_clo)
    });
    for slot in slots {
        emit_conditional_drop(fl, slot.owned_flag, slot.param_vid);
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
}

enum TailDispatchKind {
    SelfLoop,
    DirectReturn(zed_zir::FuncId),
    IndirectReturn,
    ControlFlow,
}

fn classify_tail_dispatch<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    kind: NodeKind,
) -> TailDispatchKind {
    fl.tail_loop
        .as_ref()
        .map_or(TailDispatchKind::ControlFlow, |tl| match kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(_),
            } if tl.plan.is_self_tail_apply(nid) => TailDispatchKind::SelfLoop,
            NodeKind::Apply {
                target: ApplyTarget::Direct(target_fid),
            } if tl.plan.is_direct_tail_apply(nid) => TailDispatchKind::DirectReturn(target_fid),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } if tl.plan.is_indirect_tail_apply(nid) => TailDispatchKind::IndirectReturn,
            _ => TailDispatchKind::ControlFlow,
        })
}

/// Lowers one tail-position node (self-tail loop, direct `return_call`,
/// indirect `return_call_indirect`, `Gamma`, or `ElseHandle`).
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
    let outcome = match classify_tail_dispatch(fl, nid, kind) {
        TailDispatchKind::SelfLoop => emit_self_tail_jump(fl, rid, nid, &nops.pre, &inputs)?,
        TailDispatchKind::DirectReturn(target_fid) => {
            emit_direct_tail_call(fl, rid, nid, target_fid, &nops.pre, &inputs)?
        }
        TailDispatchKind::IndirectReturn => {
            emit_indirect_tail_call(fl, rid, nid, &nops.pre, &inputs)?
        }
        TailDispatchKind::ControlFlow => {
            fl.rc_ledger
                .before_node(fl.mctx.zir, fl.mctx.rc, rid, nid, true);
            emit_rc_ops(fl, rid, &nops.pre, opt.reuse_from);
            emit_node_promotions(fl, nid);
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
        }
    };
    pop_tail_cleanup(fl);
    if matches!(outcome, RegionOutcome::Value(_)) {
        fl.rc_ledger
            .after_node(fl.mctx.zir, fl.mctx.rc, rid, nid, true);
    }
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
    if let Some(tl) = &fl.tail_loop
        && let Some(blk) = tl.header_blk
    {
        fl.builder.seal_block(blk);
    }
}

/// Defines one top-level ZIR function, placing a zero-frame SSA loop header
/// when self-tail-calls exist and lowering direct/indirect tail calls to
/// Cranelift `return_call` / `return_call_indirect`.
pub(crate) fn define_top_function<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    if crate::intrinsics_emit::try_define_tier_dispatcher(mctx, meta, fb_ctx)?
        || crate::ffi_call::lower_ssa::try_define_foreign_stub(mctx, meta, fb_ctx)?
        || crate::linalg::lower_bridge::try_define_linalg_func(mctx, meta, fb_ctx)?
    {
        return Ok(());
    }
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
    let tail_plan = analyze_func_tail_calls_with_plan(
        mctx.zir,
        mctx.rc,
        mctx.opt,
        &mctx.ext.tail_borrow,
        Some(&mctx.ext.fuel_scc),
        meta.zir_id,
        meta.body,
    );
    let tail_count = tail_plan.tail_call_count();
    mctx.tail_calls_lowered += tail_count;
    let (sig, fuel_worker) = top_func_signature(mctx, meta);
    let needs_stack_guard = region_has_non_tail_calls_with_leaves(
        mctx.zir,
        (
            mctx.opt,
            mctx.clif.isa(),
            &mctx.ext.tier_index,
            Some(meta.zir_id),
        ),
        meta.body,
        &tail_plan,
        mctx.ext.tail_borrow.leaf_funcs(),
    );
    if (needs_stack_guard || fuel_worker.is_some())
        && (result_reprs.len() != 1
            || !matches!(result_reprs[0], ValRepr::BoxedWord | ValRepr::NichedPtr(_)))
    {
        return Err(CodegenError::Backend(
            "stack-guarded or fueled function must return a single boxed word".to_owned(),
        ));
    }
    let target_cfg = mctx.clif.target_config();
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(meta.span)
    } else {
        SourceLoc::default()
    };
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig;
    build_top_func_ir(
        mctx,
        meta,
        &param_vids,
        &result_reprs,
        tail_plan,
        fuel_worker,
        needs_stack_guard,
        init_loc,
        target_cfg,
        &mut ctx,
        fb_ctx,
    )?;
    finish_top_func_define(mctx, meta, fuel_worker, tail_count, &mut ctx, fb_ctx)
}

/// Returns `true` iff `reprs` is a single boxed word plus zero or more trailing zero-register
/// `UnboxedUnit` phantom state tokens.
pub(crate) fn is_single_boxed_word_return(reprs: &[ValRepr]) -> bool {
    reprs.first() == Some(&ValRepr::BoxedWord)
        && reprs[1..].iter().all(|&r| r == ValRepr::UnboxedUnit)
}
