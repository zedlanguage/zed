//! Preheader loop unswitching for self-tail mutable flat-vector loops whose
//! `invariant_ok` certificate proves every `ArrayGet`/`ArraySet` stays in-bounds
//! and uniquely owned (`rc == 1`, matching `ObjTag`).
//!
//! Emits a single preheader branch on `all_ok`:
//! - **Fast path**: lowers the self-tail loop with `hoisted_mut_flat_vecs.set_unswitched(true)`,
//!   letting fused `ArrayGet`/`ArraySet` lower directly to single load/store instructions with
//!   zero per-access slow blocks, zero runtime helper calls, and zero register spills.
//! - **Slow path (cold)**: clears `hoisted_mut_flat_vecs` and lowers the standard guarded loop
//!   from the pre-loop parameter bindings so out-of-bounds or shared inputs remain 100% sound.

use cranelift_codegen::ir::{Block, InstBuilder, Value};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::ObjTag;
use zed_zir::{RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::ssa_entry::{FuncMeta, finish_top_func_body};
use crate::ssa_flat_vec::{FlatElemSsa, emit_flat_elem_store, emit_flat_get_load};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx, lower_region_outcome};
use crate::ssa_lower_ext::finish_top_frame_and_fuel;
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::tail_call::FuncTailPlan;
use crate::tail_lower::{
    RegionOutcome, TailLoopState, emit_tail_borrowed_exit_drops, enter_tail_loop_header,
    seal_tail_loop_header,
};

struct TailSetup<'a> {
    body: RegionId,
    param_vids: &'a [ValueId],
    borrowed_meta: &'a [(usize, ValueId)],
    tail_borrow_mask: Option<Value>,
    needs_stack_guard: bool,
}

fn enter_and_init_tail_loop<M: Module>(
    builder: &mut FunctionBuilder<'_>,
    mctx: &mut LowerModuleCtx<'_, M>,
    setup: &TailSetup<'_>,
    val_map: &mut FuncValMap,
    tail_plan: FuncTailPlan,
) -> Result<Option<TailLoopState>, CodegenError> {
    let tail_loop = enter_tail_loop_header(
        builder,
        mctx.zir,
        mctx.opt,
        setup.body,
        setup.param_vids,
        val_map,
        tail_plan,
        setup.borrowed_meta,
        setup.tail_borrow_mask,
        setup.needs_stack_guard,
        &mut mctx.ext.active_frame_slots.flat_licm,
    )?;
    mctx.ext
        .active_frame_slots
        .init_scope_slots(builder, setup.body);
    Ok(tail_loop)
}

fn lower_tail_branch_no_finalize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    result_reprs: &[ValRepr],
    needs_stack_guard: bool,
) -> Result<(), CodegenError> {
    let outcome = lower_region_outcome(fl, body, true)?;
    seal_tail_loop_header(fl);
    if let RegionOutcome::Value(results) = outcome {
        emit_tail_borrowed_exit_drops(fl);
        finish_top_frame_and_fuel(fl, body, &results, result_reprs, needs_stack_guard);
        if needs_stack_guard {
            crate::ssa_stack_fast::emit_stack_leave_inline(&mut fl.builder, fl.ctx_val);
        }
        crate::ssa_memo::emit_memo_epilogue(fl, &results, result_reprs);
        let mut ret_raw = Vec::new();
        if !crate::scalar_ret_lower::try_push_scalar_return(fl, body, &mut ret_raw) {
            for (idx, &repr) in result_reprs.iter().enumerate() {
                let v = results.get(idx).copied().unwrap_or(SsaVal::Unit);
                convert_repr(&mut fl.builder, v, repr).push_values(&mut ret_raw);
            }
        }
        fl.builder.ins().return_(&ret_raw);
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "unswitched dual-branch lowering threads builder, context, setup, and plan"
)]
fn lower_unswitched_tail_body<M: Module>(
    mut builder: FunctionBuilder<'_>,
    mctx: &mut LowerModuleCtx<'_, M>,
    ctx_val: Value,
    setup: &TailSetup<'_>,
    mut val_map: FuncValMap,
    result_reprs: &[ValRepr],
    tail_plan: FuncTailPlan,
    inv_oks: &[Value],
    target_cfg: TargetFrontendConfig,
) -> Result<(), CodegenError> {
    let mut all_ok = inv_oks[0];
    for &v in &inv_oks[1..] {
        all_ok = builder.ins().band(all_ok, v);
    }
    let init_params: Vec<SsaVal> = setup
        .param_vids
        .iter()
        .map(|&v| val_map.get(v).copied().unwrap_or(SsaVal::Unit))
        .collect();
    let fast_blk = builder.create_block();
    let slow_blk = builder.create_block();
    builder.set_cold_block(slow_blk);
    builder.ins().brif(all_ok, fast_blk, &[], slow_blk, &[]);

    // 1. Unswitched fast path: invariant_ok is statically guaranteed.
    builder.switch_to_block(fast_blk);
    builder.seal_block(fast_blk);
    mctx.ext.hoisted_mut_flat_vecs.set_unswitched(true);
    let fast_tail =
        enter_and_init_tail_loop(&mut builder, mctx, setup, &mut val_map, tail_plan.clone())?;
    let mut fl = FuncLowerCtx {
        mctx,
        builder,
        ctx_val,
        val_map,
        tail_loop: fast_tail,
        restitute_mask: None,
        rc_ledger: FuelRcLedger::new(false),
    };
    let mut res =
        lower_tail_branch_no_finalize(&mut fl, setup.body, result_reprs, setup.needs_stack_guard);
    if res.is_ok() {
        // 2. Cold fallback path: standard guarded lowering with pre-loop bindings.
        fl.builder.switch_to_block(slow_blk);
        fl.builder.seal_block(slow_blk);
        fl.mctx.ext.hoisted_mut_flat_vecs.clear();
        fl.mctx.ext.active_frame_slots.flat_licm.clear();
        fl.val_map.clear();
        for (&pvid, &sv) in setup.param_vids.iter().zip(&init_params) {
            fl.val_map.insert(pvid, sv);
        }
        res = enter_and_init_tail_loop(&mut fl.builder, fl.mctx, setup, &mut fl.val_map, tail_plan)
            .and_then(|tl| {
                fl.tail_loop = tl;
                lower_tail_branch_no_finalize(
                    &mut fl,
                    setup.body,
                    result_reprs,
                    setup.needs_stack_guard,
                )
            });
    }
    let vm = fl.val_map;
    fl.mctx.return_val_map(vm);
    res?;
    fl.builder.finalize(target_cfg);
    Ok(())
}

/// Lowers the self-tail loop body of a top-level function, unswitching into a
/// zero-guard fast loop and a cold fallback loop whenever preheader BCE certifies
/// `invariant_ok` on hoisted mutable flat vectors.
#[expect(
    clippy::too_many_arguments,
    reason = "top-level tail body lowering threads module context, metadata, plans, and builder"
)]
pub(crate) fn lower_top_func_tail_body<M: Module>(
    mut builder: FunctionBuilder<'_>,
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    ctx_val: Value,
    param_vids: &[ValueId],
    mut val_map: FuncValMap,
    result_reprs: &[ValRepr],
    tail_plan: FuncTailPlan,
    borrowed_meta: &[(usize, ValueId)],
    tail_borrow_mask: Option<Value>,
    needs_stack_guard: bool,
    target_cfg: TargetFrontendConfig,
) -> Result<(), CodegenError> {
    super::hoist_tail(&mut builder, mctx, meta.body, &val_map, &tail_plan);
    let setup = TailSetup {
        body: meta.body,
        param_vids,
        borrowed_meta,
        tail_borrow_mask,
        needs_stack_guard,
    };
    let inv_oks = mctx.ext.hoisted_mut_flat_vecs.invariant_ok_values();
    if !inv_oks.is_empty() && tail_plan.has_self_tail() && mctx.ext.active_fuel.is_none() {
        return lower_unswitched_tail_body(
            builder,
            mctx,
            ctx_val,
            &setup,
            val_map,
            result_reprs,
            tail_plan,
            &inv_oks,
            target_cfg,
        );
    }
    let tail_loop = enter_and_init_tail_loop(&mut builder, mctx, &setup, &mut val_map, tail_plan)?;
    let rc_ledger = FuelRcLedger::new(mctx.ext.active_fuel.is_some());
    let fl = FuncLowerCtx {
        mctx,
        builder,
        ctx_val,
        val_map,
        tail_loop,
        restitute_mask: None,
        rc_ledger,
    };
    finish_top_func_body(fl, meta.body, result_reprs, needs_stack_guard, target_cfg)
}

/// Emits a zero-guard direct load for an `ElseHandle`-wrapped `ArrayGet` inside
/// a preheader-unswitched `invariant_ok` self-tail loop.
pub(crate) fn try_unswitched_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx_ok: Option<Value>,
    idx_reg: Value,
    out_repr: ValRepr,
    elide: bool,
) -> Option<SsaVal> {
    let tbl = &fl.mctx.ext.hoisted_mut_flat_vecs;
    if !tbl.is_unswitched() || idx_ok.is_some() {
        return None;
    }
    let mh = inputs.first().and_then(|&v| tbl.get(v))?;
    if mh.invariant_ok.is_none()
        || !matches!(
            (mh.known_tag, out_repr),
            (Some(ObjTag::FlatI64), ValRepr::UnboxedI64)
                | (Some(ObjTag::FlatF64), ValRepr::UnboxedF64)
        )
        || !(elide || tbl.proves_idx(inputs.get(1).copied(), mh))
    {
        return None;
    }
    Some(emit_flat_get_load(
        &mut fl.builder,
        mh.pre_ptr,
        idx_reg,
        mh.obj_tag,
        out_repr,
    ))
}

/// Emits a zero-guard direct store for an `ElseHandle`-wrapped `ArraySet` inside
/// a preheader-unswitched `invariant_ok` self-tail loop.
#[expect(
    clippy::too_many_arguments,
    reason = "unswitched flat-vec store helper"
)]
pub(crate) fn try_unswitched_set<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    at: Value,
    idx_ok: Option<Value>,
    idx_reg: Value,
    elem: FlatElemSsa,
    out_repr: ValRepr,
    elide: bool,
) -> Option<SsaVal> {
    let tbl = &fl.mctx.ext.hoisted_mut_flat_vecs;
    let want_tag = match elem {
        FlatElemSsa::I64(_) => Some(ObjTag::FlatI64),
        FlatElemSsa::F64(_) => Some(ObjTag::FlatF64),
        _ => None,
    };
    if !tbl.is_unswitched() || idx_ok.is_some() || want_tag.is_none() {
        return None;
    }
    let mh = inputs.first().and_then(|&v| tbl.get(v))?;
    if mh.invariant_ok.is_none()
        || mh.known_tag != want_tag
        || !(elide || tbl.proves_idx(inputs.get(1).copied(), mh))
    {
        return None;
    }
    let off = fl.builder.ins().ishl_imm_s(idx_reg, 3);
    let ptr = fl.builder.ins().iadd(mh.pre_ptr, off);
    emit_flat_elem_store(&mut fl.builder, ptr, elem);
    Some(convert_repr(
        &mut fl.builder,
        SsaVal::Word(at, mh.pre_ptr),
        out_repr,
    ))
}

/// Result of attempting to fuse an `ElseHandle` wrapping a flat-vector op.
pub(crate) enum FusedElse {
    /// Zero-guard direct value emitted in an unswitched `invariant_ok` fast loop.
    Direct(SsaVal),
    /// Standard guarded merge block plus slow-path `(tag, payload)` result.
    Guarded(Block, Value, Value),
}

impl FusedElse {
    /// Wraps a `(merge_blk, slow_tag, slow_payload)` tuple as `FusedElse::Guarded`.
    pub(crate) fn guarded((m, t, p): (Block, Value, Value)) -> Self {
        Self::Guarded(m, t, p)
    }
}
