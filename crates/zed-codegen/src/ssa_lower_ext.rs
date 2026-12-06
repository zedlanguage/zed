//! Cohesive orchestration helpers for stack `FrameCallable` scopes and runtime
//! `@fuel(n)` lowering inside [`crate::ssa_lower::LowerModuleCtx`] (`0` `unsafe`).

use cranelift_codegen::ir::{Block, InstBuilder, SourceLoc, Value};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr};
use crate::atom_table::AtomTable;
use crate::closure_gen::emit_lambda_alloc;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_ctrl_branch::emit_theta_cond_branch;
use crate::ssa_entry::{
    FuncMeta, emit_stack_guard_prologue, finish_top_func_body, func_specialized_sig,
};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_frame::{
    FrameLowerIndex, FuncFrameSlots, declare_fueled_rest_workers, drop_frame_scope_slots,
    emit_frame_callable_alloc, push_child_regions,
};
use crate::ssa_lower_fuel::{
    ActiveFuelCtx, FuelLimits, FuelSccPlan, declare_fueled_workers, define_fuel_trampoline_sig,
    emit_fuel_return_check, emit_fuel_tail_jump_check, emit_fueled_self_apply,
    emit_post_external_direct_fuel_check, emit_theta_fuel_backedge, fueled_worker_sig,
};
use crate::ssa_restitute::compute_call_restitute_mask;
use crate::tail_call::FuncTailPlan;
use crate::tail_lower::{BorrowedLoopSlot, append_merge_params, enter_tail_loop_header};

/// Combined per-module `FrameCallable` and `@fuel(n)` lowering state.
#[derive(Default)]
pub(crate) struct LowerExtState {
    pub(crate) frame_index: FrameLowerIndex,
    pub(crate) active_frame_slots: FuncFrameSlots,
    pub(crate) fuel_limits: FuelLimits,
    pub(crate) fuel_scc: FuelSccPlan,
    pub(crate) fueled_workers: FastHashMap<FuncId, ClifFuncId>,
    pub(crate) fueled_rest_workers: FastHashMap<FuncId, ClifFuncId>,
    pub(crate) active_fuel: Option<ActiveFuelCtx>,
}

impl LowerExtState {
    pub(crate) fn build<M: Module>(
        zir: &ZirModule,
        _rc: &ModuleRcPlan,
        opt: &ModuleOptPlan,
        rest_funcs: &FastHashMap<FuncId, ClifFuncId>,
        fuel_limits: Option<&FuelLimits>,
        _atoms: AtomTable,
        clif: &mut M,
    ) -> Result<Self, CodegenError> {
        let frame_index = FrameLowerIndex::build(zir);
        let raw_fuel = fuel_limits.cloned().unwrap_or_default();
        let fuel_scc = FuelSccPlan::build(zir, &raw_fuel);
        let fuel_limits = fuel_scc.effective.clone();
        let fueled_workers = declare_fueled_workers(zir, opt, &fuel_limits, clif)?;
        let fueled_rest_workers =
            declare_fueled_rest_workers(zir, opt, rest_funcs, &fuel_limits, clif)?;
        Ok(Self {
            frame_index,
            active_frame_slots: FuncFrameSlots::default(),
            fuel_limits,
            fuel_scc,
            fueled_workers,
            fueled_rest_workers,
            active_fuel: None,
        })
    }

    pub(crate) fn clear_func(&mut self) {
        self.active_fuel = None;
        self.active_frame_slots.clear();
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
    let regions = &fl.mctx.zir.regions;
    let is_lambda = regions
        .get(rid)
        .is_some_and(|r| r.kind == RegionKind::Lambda);
    if is_lambda {
        let ext = &mut fl.mctx.ext;
        ext.prepare_root(fl.mctx.zir, rid, &mut fl.builder);
        ext.active_frame_slots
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
    if fl.mctx.ext.active_fuel.is_some() {
        let backedge_blk = fl.builder.create_block();
        append_merge_params(&mut fl.builder, backedge_blk, param_reprs);
        emit_theta_cond_branch(
            fl,
            body,
            cond_val,
            next_carried,
            param_reprs,
            out_reprs,
            backedge_blk,
            exit_blk,
        );
        emit_theta_fuel_backedge(fl, body, backedge_blk, header_blk, body_params, param_reprs)?;
    } else {
        emit_theta_cond_branch(
            fl,
            body,
            cond_val,
            next_carried,
            param_reprs,
            out_reprs,
            header_blk,
            exit_blk,
        );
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
            return emit_fueled_self_apply(fl, nid, worker_id, None, call_args);
        }
    }
    let (target_clif_id, used_rest) = if let Some(mask_val) = compute_call_restitute_mask(fl, nid)
        && let Some(&rest_id) = fl.mctx.rest_funcs.get(&fid)
    {
        call_args.push(mask_val);
        (rest_id, true)
    } else {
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
    drop_frame_scope_slots(fl, body_rid);
    if fl.mctx.ext.active_fuel.is_some() {
        let res_reprs: Vec<ValRepr> = fl
            .mctx
            .zir
            .regions
            .get(body_rid)
            .map_or(&[][..], |r| &r.results)
            .iter()
            .map(|&r| fl.mctx.opt.repr(r))
            .collect();
        emit_fuel_tail_jump_check(fl, param_count, jump_vals, borrowed_slots, &res_reprs);
    }
}

pub(crate) fn top_func_signature<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    meta: FuncMeta,
) -> (cranelift_codegen::ir::Signature, Option<ClifFuncId>) {
    let worker = mctx.ext.fueled_workers.get(&meta.zir_id).copied();
    let sig = if worker.is_some() {
        fueled_worker_sig(mctx.zir, mctx.opt, mctx.clif, meta.body)
    } else {
        func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body)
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
    mctx.ext.active_fuel = fuel_worker.map(|_| ActiveFuelCtx {
        func_id: meta.zir_id,
        fuel_ptr: raw_params[pos],
        needs_stack_guard,
        fuel_shadow_mask: 0,
    });
    mctx.ext.prepare_root(mctx.zir, meta.body, builder);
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
    let mut val_map = mctx.take_val_map();
    let mut pos = 1usize;
    for &pvid in param_vids {
        val_map.insert(
            pvid,
            SsaVal::from_slice(mctx.opt.repr(pvid), &raw_params, &mut pos)?,
        );
    }
    init_top_func_ext(
        mctx,
        meta,
        fuel_worker,
        needs_stack_guard,
        &raw_params,
        pos,
        &mut builder,
    );
    if needs_stack_guard {
        emit_stack_guard_prologue(
            mctx,
            &mut builder,
            ctx_val,
            meta.body,
            param_vids,
            &val_map,
            None,
        );
    }
    let tail_loop = enter_tail_loop_header(
        &mut builder,
        mctx.opt,
        meta.body,
        param_vids,
        &mut val_map,
        tail_plan,
    )?;
    mctx.ext
        .active_frame_slots
        .init_scope_slots(&mut builder, meta.body);
    let rc_ledger =
        crate::ssa_lower_fuel::ledger::FuelRcLedger::new(mctx.ext.active_fuel.is_some());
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
        mctx.clif.define_function(worker_id, ctx)?;
        mctx.clif.clear_context(ctx);
        let sig = func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body);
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

/// Disables stack `FrameCallable` lowering for any `Lambda` inside function `fid`
/// that can flow into a self-recursive `Apply::Direct(fid)` argument (`O(V + E)`).
pub(crate) fn disable_self_tail_arg_lambdas(zir: &ZirModule, is_frame: &mut [bool]) {
    if !is_frame.iter().any(|&b| b) {
        return;
    }
    let mut reg_work = Vec::new();
    let mut child_buf = Vec::new();
    let mut parent_node: FastHashMap<RegionId, NodeId> = FastHashMap::default();
    let mut val_work = Vec::new();
    let mut visited_gen = vec![0u32; zir.values.len()];
    let mut gen_stamp = 0u32;
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        parent_node.clear();
        val_work.clear();
        reg_work.push(fdef.body);
        while let Some(rid) = reg_work.pop() {
            if let Some(reg) = zir.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = zir.nodes.get(nid) {
                        if node.kind
                            == (NodeKind::Apply {
                                target: ApplyTarget::Direct(fid),
                            })
                        {
                            val_work.extend_from_slice(zir.node_inputs(nid).unwrap_or(&[]));
                        }
                        child_buf.clear();
                        push_child_regions(zir, node.kind, &mut child_buf);
                        for &child in &child_buf {
                            parent_node.insert(child, nid);
                            reg_work.push(child);
                        }
                    }
                }
            }
        }
        if !val_work.is_empty() {
            gen_stamp = gen_stamp.wrapping_add(1);
            mark_reaching_lambdas(
                zir,
                &parent_node,
                &mut val_work,
                &mut child_buf,
                &mut visited_gen,
                gen_stamp,
                is_frame,
            );
        }
    }
}

fn mark_reaching_lambdas(
    zir: &ZirModule,
    parent_node: &FastHashMap<RegionId, NodeId>,
    val_work: &mut Vec<ValueId>,
    child_buf: &mut Vec<RegionId>,
    visited_gen: &mut [u32],
    gen_stamp: u32,
    is_frame: &mut [bool],
) {
    while let Some(vid) = val_work.pop() {
        if let Some(seen) = visited_gen.get_mut(vid.index())
            && *seen != gen_stamp
        {
            *seen = gen_stamp;
            if let Some(vd) = zir.values.get(vid) {
                match vd.origin {
                    ValueOrigin::NodeOutput { node, .. } => {
                        if let Some(nd) = zir.nodes.get(node) {
                            if matches!(nd.kind, NodeKind::Lambda { .. }) {
                                if let Some(slot) = is_frame.get_mut(node.index()) {
                                    *slot = false;
                                }
                            } else {
                                val_work.extend_from_slice(zir.node_inputs(node).unwrap_or(&[]));
                                if let NodeKind::LoadParam { index } = nd.kind
                                    && let Some(&pv) = zir
                                        .regions
                                        .get(nd.region)
                                        .and_then(|r| r.params.get(index as usize))
                                {
                                    val_work.push(pv);
                                }
                                child_buf.clear();
                                push_child_regions(zir, nd.kind, child_buf);
                                for &child in child_buf.iter() {
                                    if let Some(creg) = zir.regions.get(child) {
                                        val_work.extend_from_slice(&creg.results);
                                    }
                                }
                            }
                        }
                    }
                    ValueOrigin::RegionParam { region, .. } => {
                        if let Some(&pnode) = parent_node.get(&region) {
                            val_work.extend_from_slice(zir.node_inputs(pnode).unwrap_or(&[]));
                            if matches!(
                                zir.nodes.get(pnode).map(|n| n.kind),
                                Some(NodeKind::Theta { .. })
                            ) && let Some(treg) = zir.regions.get(region)
                            {
                                val_work.extend_from_slice(&treg.results);
                            }
                        }
                    }
                }
            }
        }
    }
}
