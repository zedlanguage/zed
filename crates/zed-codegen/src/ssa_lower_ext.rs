//! Orchestration helpers for `FrameCallable` scopes and `@fuel(n)` lowering (`0` `unsafe`).

use cranelift_codegen::ir::{Block, InstBuilder, MaybeRelSourceLoc, SourceLoc, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{FuncId, ModuleRcPlan, NodeId, RegionId, RegionKind, ValueId, ZirModule};

#[path = "ssa_theta_pingpong.rs"]
pub(crate) mod ssa_theta_pingpong;
#[path = "ssa_ump_arena.rs"]
pub(crate) mod ssa_ump_arena;
#[path = "ssa_ump_elide.rs"]
pub(crate) mod ssa_ump_elide;
#[path = "ssa_ump_reuse.rs"]
pub(crate) mod ssa_ump_reuse;

use crate::scalar_ret_lower as sr;
use crate::ssa_entry::{FuncDebugInfo, FuncMeta, PrologueGuardMask, emit_stack_guard_prologue};
use crate::ssa_flat_mut_licm::lower_top_func_tail_body;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_frame::{
    FrameLowerIndex, FuncFrameSlots, declare_fueled_rest_workers, drop_frame_scope_slots,
    emit_frame_callable_alloc,
};
use crate::ssa_lower_fuel::{
    ActiveFuelCtx, FuelLimits, FuelSccPlan, declare_fueled_workers, define_fuel_trampoline_sig,
    emit_fuel_return_check, emit_fuel_tail_jump_check, emit_fueled_self_apply,
    emit_post_external_direct_fuel_check, emit_theta_fuel_backedge, fueled_worker_sig,
};
use crate::ssa_restitute::compute_call_restitute_mask;
use crate::tail_call::{FuncTailPlan, tail_borrow::TailBorrowPlan};
use crate::tail_lower::tail_return_call::func_tail_sig;
use crate::tail_lower::{BorrowedLoopSlot, append_merge_params};
use crate::{
    CodegenError,
    abi_map::{SsaVal, ValRepr},
    closure_gen::emit_lambda_alloc,
    intrinsics::define_func_with_tier_isa,
    intrinsics_emit::TierVariantIndex,
    proof_opts::ModuleOptPlan,
    ssa_ctrl_branch::emit_theta_cond_branch,
};

/// Combined per-module `FrameCallable`, `@fuel(n)`, and tail-borrow lowering state.
#[derive(Default)]
pub(crate) struct LowerExtState {
    pub(crate) frame_index: FrameLowerIndex,
    pub(crate) active_frame_slots: FuncFrameSlots,
    pub(crate) fuel_limits: FuelLimits,
    pub(crate) fuel_scc: FuelSccPlan,
    pub(crate) fueled_workers: FastHashMap<FuncId, ClifFuncId>,
    pub(crate) fueled_rest_workers: FastHashMap<FuncId, ClifFuncId>,
    pub(crate) active_fuel: Option<ActiveFuelCtx>,
    pub(crate) active_func_id: Option<FuncId>,
    pub(crate) tail_borrow: TailBorrowPlan,
    pub(crate) active_memo: Option<crate::ssa_memo::FuncMemoState>,
    pub(crate) par_fork_policy: crate::ssa_par_fork::ParForkPolicyState,
    pub(crate) tier_index: TierVariantIndex,
    pub(crate) theta_depth: u32,
    pub(crate) scalar: sr::ScalarRetState,
    pub(crate) hoisted_flat_vecs: crate::ssa_flat_header_licm::HoistedFlatTable,
    pub(crate) o15b: crate::ssa_o15b_fast::O15bLowerState,
    pub(crate) hoisted_mut_flat_vecs: crate::ssa_flat_mut_licm::HoistedMutFlatTable,
    pub(crate) hoisted_strs: crate::ssa_str_fast::ssa_str_licm::HoistedStrTable,
    pub(crate) pingpong: ssa_theta_pingpong::PingPongState,
    pub(crate) ump: ssa_ump_elide::UmpLowerState,
    pub(crate) loop_hot_funcs: crate::ssa_loop_hot::LoopHotFuncs,
    pub(crate) static_str_eq: crate::ssa_str_eq_static::StaticStrEqPlan,
}

impl LowerExtState {
    pub(crate) fn build<M: Module>(
        zir: &ZirModule,
        rc: &ModuleRcPlan,
        opt: &ModuleOptPlan,
        rest_funcs: &FastHashMap<FuncId, ClifFuncId>,
        fuel_limits: Option<&FuelLimits>,
        clif: &mut M,
    ) -> Result<Self, CodegenError> {
        let tail_borrow = TailBorrowPlan::build(zir, rc);
        let fuel_scc = FuelSccPlan::build(zir, &fuel_limits.cloned().unwrap_or_default());
        let fl = fuel_scc.effective.clone();
        let fueled_workers = declare_fueled_workers(zir, opt, &fl, &tail_borrow, clif)?;
        let fueled_rest_workers = declare_fueled_rest_workers(zir, opt, rest_funcs, &fl, clif)?;
        let tier_index = TierVariantIndex::build(zir, clif.isa())?;
        let scalar = sr::build_scalar_ret_plan(zir, opt, &tail_borrow, &fueled_workers, rest_funcs);
        let frame_index = FrameLowerIndex::build(zir, rc, opt, &fuel_scc, &tail_borrow);
        let ump = if opt.enabled {
            ssa_ump_elide::UmpLowerState::build(zir, rc, opt, &frame_index, &scalar)
        } else {
            ssa_ump_elide::UmpLowerState::disabled()
        };
        Ok(Self {
            frame_index,
            fueled_workers,
            fueled_rest_workers,
            fuel_limits: fl,
            fuel_scc,
            tail_borrow,
            tier_index,
            scalar,
            ump,
            loop_hot_funcs: crate::ssa_loop_hot::LoopHotFuncs::build(zir),
            ..Self::default()
        })
    }

    pub(crate) fn clear_func(&mut self) {
        (self.active_fuel, self.active_func_id, self.active_memo) = (None, None, None);
        self.active_frame_slots.clear();
        self.scalar.clear();
        self.o15b.clear();
        self.pingpong.clear();
        self.ump.clear_func();
    }

    pub(crate) fn prepare_root(
        &mut self,
        z: &ZirModule,
        rid: RegionId,
        b: &mut FunctionBuilder<'_>,
    ) {
        let inl = self.active_fuel.is_some();
        self.active_frame_slots
            .prepare_for_root(z, &self.frame_index, rid, inl, b);
    }
}

pub(crate) fn enter_lambda_frame_scope<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
) -> bool {
    let is_lambda = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .is_some_and(|r| r.kind == RegionKind::Lambda);
    if is_lambda {
        fl.mctx.ext.prepare_root(fl.mctx.zir, rid, &mut fl.builder);
        fl.mctx
            .ext
            .active_frame_slots
            .init_scope_slots(&mut fl.builder, rid);
    }
    is_lambda
}

pub(crate) fn lower_lambda_node<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    reuse_from: Option<ValueId>,
) -> Result<Vec<SsaVal>, CodegenError> {
    if fl.mctx.ext.frame_index.is_frame_callable(nid) {
        emit_frame_callable_alloc(fl, nid, inputs, reuse_from).map(|v| vec![v])
    } else {
        emit_lambda_alloc(fl, nid, inputs, reuse_from).map(|v| vec![v])
    }
}

pub(crate) fn finish_top_frame_and_fuel<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    results: &[SsaVal],
    result_reprs: &[ValRepr],
    needs_stack_guard: bool,
) {
    drop_frame_scope_slots(fl, body);
    emit_fuel_return_check(fl, body, results, result_reprs, needs_stack_guard);
}

#[expect(
    clippy::too_many_arguments,
    reason = "Theta branch lowering forwards condition, carried values, reprs, and CFG merge blocks"
)]
pub(crate) fn emit_theta_branch_with_fuel<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    cond_val: SsaVal,
    next_carried: &[SsaVal],
    body_params: &[ValueId],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    drop_frame_scope_slots(fl, body);
    let has_fuel = fl.mctx.ext.active_fuel.is_some();
    let target_blk = if has_fuel {
        let backedge_blk = fl.builder.create_block();
        append_merge_params(&mut fl.builder, backedge_blk, param_reprs);
        backedge_blk
    } else {
        header_blk
    };
    emit_theta_cond_branch(
        fl,
        body,
        cond_val,
        next_carried,
        param_reprs,
        out_reprs,
        target_blk,
        exit_blk,
    );
    if has_fuel {
        emit_theta_fuel_backedge(fl, body, target_blk, header_blk, body_params, param_reprs)?;
    }
    Ok(())
}

pub(crate) fn emit_direct_call_or_fueled<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    fid: FuncId,
    fmeta: FuncMeta,
    _inputs: &[ValueId],
    mut call_args: Vec<Value>,
    ret_reprs: &[ValRepr],
) -> Result<Vec<Value>, CodegenError> {
    if let Some(af) = fl.mctx.ext.active_fuel
        && fl.mctx.ext.fuel_scc.in_same_scc(af.func_id, fid)
    {
        if let Some(mask_val) = compute_call_restitute_mask(fl, nid)
            && let Some(&rest_worker_id) = fl.mctx.ext.fueled_rest_workers.get(&fid)
        {
            call_args.push(mask_val);
            return emit_fueled_self_apply(fl, nid, rest_worker_id, Some(fid), call_args);
        }
        if let Some(&worker_id) = fl.mctx.ext.fueled_workers.get(&fid) {
            if fl.mctx.ext.tail_borrow.has_mask(fid) {
                call_args.push(fl.builder.ins().iconst(types::I64, 0));
            }
            return emit_fueled_self_apply(fl, nid, worker_id, None, call_args);
        }
    }
    let (target_clif_id, used_rest) = if let Some(mask_val) = compute_call_restitute_mask(fl, nid)
        && let Some(&rest_id) = fl.mctx.rest_funcs.get(&fid)
    {
        call_args.push(mask_val);
        (rest_id, true)
    } else {
        if fl.mctx.ext.tail_borrow.has_mask(fid) {
            call_args.push(fl.builder.ins().iconst(types::I64, 0));
        }
        (fmeta.clif_id, false)
    };
    let callee_ref = fl
        .mctx
        .clif
        .declare_func_in_func(target_clif_id, fl.builder.func);
    let call = fl.builder.ins().call(callee_ref, &call_args);
    let raw_res = fl.builder.inst_results(call).to_vec();
    if fl.mctx.ext.active_fuel.is_some() {
        emit_post_external_direct_fuel_check(
            fl,
            nid,
            used_rest.then_some(fid),
            ret_reprs,
            &raw_res,
        )?;
    }
    Ok(raw_res)
}

pub(crate) fn emit_tail_jump_frame_and_fuel<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body_rid: RegionId,
    param_count: usize,
    jump_vals: &[SsaVal],
    borrowed_slots: &[BorrowedLoopSlot],
) {
    ssa_ump_arena::emit_arena_leave_all_active(fl);
    drop_frame_scope_slots(fl, body_rid);
    if fl.mctx.ext.active_fuel.is_some() {
        let res = fl
            .mctx
            .zir
            .regions
            .get(body_rid)
            .map_or(&[][..], |r| &r.results);
        let reprs: Vec<ValRepr> = res.iter().map(|&r| fl.mctx.opt.repr(r)).collect();
        emit_fuel_tail_jump_check(fl, param_count, jump_vals, borrowed_slots, &reprs);
    }
}

pub(crate) fn top_func_signature<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    meta: FuncMeta,
) -> (cranelift_codegen::ir::Signature, Option<ClifFuncId>) {
    let worker = mctx.ext.fueled_workers.get(&meta.zir_id).copied();
    let sig = if worker.is_some() {
        fueled_worker_sig(
            mctx.zir,
            mctx.opt,
            mctx.clif,
            meta.zir_id,
            meta.body,
            &mctx.ext.tail_borrow,
        )
    } else {
        sr::top_func_tail_sig(mctx, &meta)
    };
    (sig, worker)
}

pub(crate) fn init_top_func_ext<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fuel_worker: Option<ClifFuncId>,
    needs_stack_guard: bool,
    raw_params: &[Value],
    pos: usize,
    builder: &mut FunctionBuilder<'_>,
) {
    mctx.ext.active_func_id = Some(meta.zir_id);
    mctx.ext.active_fuel = fuel_worker.map(|_| ActiveFuelCtx {
        func_id: meta.zir_id,
        fuel_ptr: raw_params[pos],
        needs_stack_guard,
        fuel_shadow_mask: 0,
    });
    mctx.ext.prepare_root(mctx.zir, meta.body, builder);
}

fn unpack_top_params<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    fid: FuncId,
    param_vids: &[ValueId],
    raw_params: &[Value],
) -> Result<(crate::ssa_lower::FuncValMap, Option<Value>, usize), CodegenError> {
    let mut val_map = mctx.take_val_map();
    let mut pos = 1usize;
    for &pvid in param_vids {
        val_map.insert(
            pvid,
            SsaVal::from_slice(mctx.opt.repr(pvid), raw_params, &mut pos)?,
        );
    }
    let tail_borrow_mask = mctx.ext.tail_borrow.has_mask(fid).then(|| {
        let m = raw_params[pos];
        pos += 1;
        m
    });
    Ok((val_map, tail_borrow_mask, pos))
}
#[expect(
    clippy::too_many_arguments,
    reason = "top-level function IR lowering threads module context, metadata, plans, and builder"
)]
pub(crate) fn build_top_func_ir<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    param_vids: &[ValueId],
    result_reprs: &[ValRepr],
    tail_plan: FuncTailPlan,
    fuel_worker: Option<ClifFuncId>,
    needs_stack_guard: bool,
    init_loc: SourceLoc,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
    builder.set_srcloc(init_loc);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let raw_params = builder.block_params(entry).to_vec();
    let ctx_val = raw_params[0];
    let (val_map, tail_borrow_mask, pos) =
        unpack_top_params(mctx, meta.zir_id, param_vids, &raw_params)?;
    init_top_func_ext(
        mctx,
        meta,
        fuel_worker,
        needs_stack_guard,
        &raw_params,
        pos,
        &mut builder,
    );
    mctx.ext.active_memo = crate::ssa_memo::emit_memo_prologue(
        mctx,
        &mut builder,
        ctx_val,
        meta,
        param_vids,
        &val_map,
        result_reprs,
    );
    if needs_stack_guard {
        let guard_mask = tail_borrow_mask.map_or(PrologueGuardMask::None, |m| {
            PrologueGuardMask::TailBorrow(meta.zir_id, m)
        });
        emit_stack_guard_prologue(
            mctx,
            &mut builder,
            ctx_val,
            meta.body,
            param_vids,
            &val_map,
            guard_mask,
        );
    }
    let borrowed_meta = mctx.ext.tail_borrow.borrowed_of(meta.zir_id).to_vec();
    mctx.ext.o15b.init_borrowed(mctx.zir, meta.body, mctx.rc);
    lower_top_func_tail_body(
        builder,
        mctx,
        meta,
        ctx_val,
        param_vids,
        val_map,
        result_reprs,
        tail_plan,
        &borrowed_meta,
        tail_borrow_mask,
        needs_stack_guard,
        target_cfg,
    )
}

pub(crate) fn finish_top_func_define<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fuel_worker: Option<ClifFuncId>,
    tail_count: usize,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    mctx.ext.clear_func();
    if let Some(worker_id) = fuel_worker {
        let limit = mctx.ext.fuel_limits.limit_of(meta.zir_id).unwrap_or(0);
        let tier_isa = mctx.ext.tier_index.tier_isa_for_func(meta.zir_id);
        define_func_with_tier_isa(mctx.clif, worker_id, tier_isa, ctx)?;
        mctx.clif.clear_context(ctx);
        let sig = func_tail_sig(
            mctx.zir,
            mctx.opt,
            mctx.clif,
            meta.zir_id,
            meta.body,
            &mctx.ext.tail_borrow,
        );
        define_fuel_trampoline_sig(
            mctx,
            meta,
            meta.clif_id,
            sig,
            worker_id,
            limit,
            false,
            fb_ctx,
        )
    } else {
        crate::code_inspect::define_and_capture_top(mctx, meta, tail_count, ctx)
    }
}

pub(crate) fn resolve_mach_srcloc(loc: MaybeRelSourceLoc, base: SourceLoc) -> SourceLoc {
    if loc.is_abs() {
        loc.as_abs()
    } else {
        loc.relocate(base)
    }
}

pub(crate) fn extract_compiled_debug(
    clif_id: ClifFuncId,
    name: String,
    span: Span,
    span_table: &[Span],
    ctx: &cranelift_codegen::Context,
) -> Option<FuncDebugInfo> {
    let code = ctx.compiled_code()?;
    let code_size = code.buffer.data().len() as u32;
    let base = ctx.func.params.base_srcloc();
    let mut line_locs = Vec::new();
    for msl in code.buffer.get_srclocs_sorted() {
        let sl = resolve_mach_srcloc(msl.loc, base);
        if let Some(&sp) = span_table.get(sl.bits() as usize)
            && !sp.is_synthetic()
        {
            line_locs.push((msl.start, sp));
        }
    }
    Some(FuncDebugInfo {
        clif_id,
        name,
        span,
        code_size,
        line_locs,
    })
}

pub(crate) use crate::ssa_o15b_fast::is_compound_node;
