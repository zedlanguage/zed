//! Cranelift SSA lowering helpers for §2.4.1 outcome-conditioned restitution
//! (`zed_fn_{fid}_rest` companions, dynamic mask propagation, and guarded drops).

use std::collections::BTreeSet;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, SourceLoc, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_zir::{ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::intrinsics::define_func_with_tier_isa;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_entry::{
    FuncMeta, PrologueGuardMask, emit_stack_guard_prologue, finish_top_func_body,
    func_specialized_sig,
};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_fuel::{ActiveFuelCtx, define_fuel_trampoline_sig, emit_fuel_shadow_inc};
pub(crate) use crate::ssa_restitute_ops::{
    emit_array_push_fast, emit_array_set_fast, emit_else_fast_atom_check,
    emit_else_unhandled_drops, emit_extra_callee_tag_drops, emit_region_refills,
    has_dismantle_take, release_discarded_else_body_results, try_emit_pvec_pop_restitute,
};

/// Declares companion `zed_fn_{fid}_rest(..., restitute_mask: I64)` functions
/// ONLY for `FuncId`s reached by an active restituting call in `rc`.
pub(crate) fn declare_restitute_funcs<M: Module>(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    clif: &mut M,
) -> Result<FastHashMap<FuncId, ClifFuncId>, CodegenError> {
    validate_restitute_bitmask_limits(rc)?;
    let needed = collect_needed_restitute_funcs(zir, rc);
    let mut map = FastHashMap::default();
    for fid in needed {
        if let Some(fdef) = zir.funcs.get(fid) {
            let pcount = zir.regions.get(fdef.body).map_or(0, |r| r.params.len());
            if pcount >= 64 {
                return Err(CodegenError::Backend(format!(
                    "restitution requires fewer than 64 parameters (got {pcount})"
                )));
            }
            let mut sig = func_specialized_sig(zir, opt, clif, fdef.body);
            sig.params.push(AbiParam::new(types::I64));
            let cid =
                clif.declare_function(&format!("zed_fn_{}_rest", fid.0), Linkage::Local, &sig)?;
            map.insert(fid, cid);
        }
    }
    Ok(map)
}

fn validate_restitute_bitmask_limits(rc: &ModuleRcPlan) -> Result<(), CodegenError> {
    let cr = rc.callee_restitute();
    let prop_bad = cr
        .propagated_calls
        .iter()
        .any(|(&(_, slot), &parent_p)| slot >= 64 || parent_p >= 64);
    let guard_bad = cr.guarded_drops.values().any(|&p| p >= 64)
        || cr.guarded_unhandled_drops.values().any(|&p| p >= 64)
        || cr.extra_callee_tag_drops.values().any(|&p| p >= 64);
    if prop_bad || guard_bad {
        return Err(CodegenError::Backend(
            "restitution bitmask does not support parameter index >= 64".to_owned(),
        ));
    }
    Ok(())
}

pub(crate) fn collect_needed_restitute_funcs(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
) -> BTreeSet<FuncId> {
    let mut needed: BTreeSet<FuncId> = BTreeSet::new();
    let mut work: Vec<FuncId> = Vec::new();
    for &nid in rc.restituted_calls.keys() {
        if let Some(NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        }) = zir.nodes.get(nid).map(|n| n.kind)
            && needed.insert(fid)
        {
            work.push(fid);
        }
    }
    if work.is_empty() {
        return needed;
    }
    let reg_owner = map_regions_to_funcs(zir);
    let mut prop_edges: FastHashMap<FuncId, Vec<FuncId>> = FastHashMap::default();
    for &(nid, _) in rc.callee_restitute().propagated_calls.keys() {
        if let Some(node) = zir.nodes.get(nid)
            && let Some(caller_fid) = reg_owner.get(node.region).copied().flatten()
            && let NodeKind::Apply {
                target: ApplyTarget::Direct(callee_fid),
            } = node.kind
        {
            prop_edges.entry(caller_fid).or_default().push(callee_fid);
        }
    }
    while let Some(caller_fid) = work.pop() {
        if let Some(callees) = prop_edges.get(&caller_fid) {
            for &callee_fid in callees {
                if needed.insert(callee_fid) {
                    work.push(callee_fid);
                }
            }
        }
    }
    needed
}

fn map_regions_to_funcs(zir: &ZirModule) -> DenseMap<RegionId, Option<FuncId>> {
    let mut owner: DenseMap<RegionId, Option<FuncId>> = DenseMap::with_capacity(zir.regions.len());
    for (rid, _) in zir.regions.iter_enumerated() {
        owner.insert(rid, None);
    }
    let mut stack: Vec<(RegionId, FuncId)> = Vec::new();
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        owner.insert(fdef.body, Some(fid));
        stack.push((fdef.body, fid));
    }
    while let Some((rid, fid)) = stack.pop() {
        for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            if let Some(node) = zir.nodes.get(nid) {
                match node.kind {
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => {
                        for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                            owner.insert(br, Some(fid));
                            stack.push((br, fid));
                        }
                    }
                    NodeKind::Theta { body } => {
                        owner.insert(body, Some(fid));
                        stack.push((body, fid));
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        owner.insert(body, Some(fid));
                        stack.push((body, fid));
                        for arm in zir.else_arms(arms).unwrap_or(&[]) {
                            owner.insert(arm.handler, Some(fid));
                            stack.push((arm.handler, fid));
                        }
                        if let Some(def_rid) = default_arm {
                            owner.insert(def_rid, Some(fid));
                            stack.push((def_rid, fid));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    owner
}

/// Defines all companion `zed_fn_{fid}_rest` functions required by `mctx`.
pub(crate) fn define_restitute_funcs<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    func_metas: &[FuncMeta],
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    for meta in func_metas {
        if let Some(&rest_clif_id) = mctx.rest_funcs.get(&meta.zir_id) {
            define_restitute_function(mctx, *meta, rest_clif_id, fb_ctx)?;
        }
    }
    Ok(())
}

/// Computes the bitmask of formal parameters proven untouched on failure `atom`.
pub(crate) fn atom_untouched_mask(
    rc: &ModuleRcPlan,
    fid: FuncId,
    param_count: usize,
    atom: SymId,
) -> u64 {
    let Some(summary) = rc.outcomes().func_summary(fid) else {
        return 0;
    };
    let mut mask = 0u64;
    for p in 0..param_count.min(64) {
        if summary.is_param_untouched(p, atom) {
            mask |= 1u64 << p;
        }
    }
    mask
}

/// Defines a companion `zed_fn_{fid}_rest(..., restitute_mask: I64)` function
/// that skips guarded parameter drops, lowers `FrameCallable` scopes, and honors `@fuel(n)`.
fn define_restitute_function<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    rest_clif_id: ClifFuncId,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let body_reg = mctx.zir.regions.get(meta.body);
    let param_vids: Vec<ValueId> = body_reg.map_or(&[][..], |r| &r.params).to_vec();
    let result_reprs: Vec<ValRepr> = body_reg
        .map_or(&[][..], |r| &r.results)
        .iter()
        .map(|&r| mctx.opt.repr(r))
        .collect();
    let needs_stack_guard = mctx.opt.region_has_calls(meta.body);
    if needs_stack_guard && (result_reprs.len() != 1 || result_reprs[0] != ValRepr::BoxedWord) {
        return Err(CodegenError::Backend(
            "stack-guarded restitute companion must return a single boxed word".to_owned(),
        ));
    }
    let ovf_untouched = atom_untouched_mask(
        mctx.rc,
        meta.zir_id,
        param_vids.len(),
        SymId(mctx.atoms.stack_overflow),
    );
    let fuel_worker = mctx.ext.fueled_rest_workers.get(&meta.zir_id).copied();
    let target_cfg = mctx.clif.target_config();
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(meta.span)
    } else {
        SourceLoc::default()
    };

    let mut ctx = mctx.clif.make_context();
    let mut sig = func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body);
    sig.params.push(AbiParam::new(types::I64));
    if fuel_worker.is_some() {
        sig.params.push(AbiParam::new(types::I64));
    }
    ctx.func.signature = sig;
    let body_res = build_restitute_body(
        mctx,
        meta,
        &param_vids,
        &result_reprs,
        needs_stack_guard,
        ovf_untouched,
        fuel_worker.is_some(),
        init_loc,
        target_cfg,
        &mut ctx,
        fb_ctx,
    );
    mctx.ext.clear_func();
    body_res?;
    finish_restitute_define(mctx, meta, rest_clif_id, fuel_worker, &mut ctx, fb_ctx)
}

#[expect(
    clippy::too_many_arguments,
    reason = "restitute body builder threads module context, metadata, reprs, stack-guard flags, and builder"
)]
fn build_restitute_body<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    param_vids: &[ValueId],
    result_reprs: &[ValRepr],
    needs_stack_guard: bool,
    ovf_untouched: u64,
    has_fuel_ptr: bool,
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
    let rest_mask = *crate::need(raw_params.get(pos), "missing restitute_mask param")?;
    let exhaust_sym = SymId(mctx.atoms.fuel_exhausted);
    let fuel_shadow_mask = if has_fuel_ptr {
        atom_untouched_mask(mctx.rc, meta.zir_id, param_vids.len(), exhaust_sym)
    } else {
        0
    };
    mctx.ext.active_func_id = Some(meta.zir_id);
    mctx.ext.active_fuel = has_fuel_ptr.then(|| ActiveFuelCtx {
        func_id: meta.zir_id,
        fuel_ptr: raw_params[pos + 1],
        needs_stack_guard,
        fuel_shadow_mask,
    });
    mctx.ext.prepare_root(mctx.zir, meta.body, &mut builder);
    if needs_stack_guard {
        emit_stack_guard_prologue(
            mctx,
            &mut builder,
            ctx_val,
            meta.body,
            param_vids,
            &val_map,
            PrologueGuardMask::Restitute(rest_mask, ovf_untouched),
        );
    }
    mctx.ext
        .active_frame_slots
        .init_scope_slots(&mut builder, meta.body);
    let mut fl = FuncLowerCtx {
        mctx,
        builder,
        ctx_val,
        val_map,
        tail_loop: None,
        restitute_mask: Some(rest_mask),
        rc_ledger: crate::ssa_lower_fuel::ledger::FuelRcLedger::new(has_fuel_ptr),
    };
    if fuel_shadow_mask != 0 {
        emit_fuel_shadow_inc(&mut fl, param_vids, rest_mask, fuel_shadow_mask);
    }
    finish_top_func_body(fl, meta.body, result_reprs, needs_stack_guard, target_cfg)
}

fn finish_restitute_define<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    rest_clif_id: ClifFuncId,
    fuel_worker: Option<ClifFuncId>,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let tier_isa = mctx.ext.tier_index.tier_isa_for_func(meta.zir_id);
    if let Some(worker_id) = fuel_worker {
        define_func_with_tier_isa(mctx.clif, worker_id, tier_isa, ctx)?;
        let dbg_name = format!("{}_rest_fueled", mctx.func_debug_name(meta));
        mctx.record_compiled_debug(worker_id, dbg_name, meta.span, ctx);
        mctx.clif.clear_context(ctx);
        let mut tramp_sig = func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body);
        tramp_sig.params.push(AbiParam::new(types::I64));
        let limit = mctx.ext.fuel_limits.limit_of(meta.zir_id).unwrap_or(0);
        define_fuel_trampoline_sig(
            mctx,
            meta,
            rest_clif_id,
            tramp_sig,
            worker_id,
            limit,
            true,
            fb_ctx,
        )
    } else {
        define_func_with_tier_isa(mctx.clif, rest_clif_id, tier_isa, ctx)?;
        let dbg_name = format!("{}_rest", mctx.func_debug_name(meta));
        mctx.record_compiled_debug(rest_clif_id, dbg_name, meta.span, ctx);
        mctx.clif.clear_context(ctx);
        Ok(())
    }
}

/// Computes the active `I64` restitution bitmask for call/primitive node `nid`,
/// combining any static caller `restituted_calls` bits with dynamic propagated
/// bits (`O(log M + k)` lookup via `BTreeMap::range`).
pub(crate) fn compute_call_restitute_mask<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
) -> Option<Value> {
    let static_mask = fl
        .mctx
        .rc
        .restituted_call(nid)
        .map_or(0u64, |s| s.slot_mask);
    let prop_pairs: Vec<(u32, u32)> = if fl.restitute_mask.is_some() {
        fl.mctx
            .rc
            .callee_restitute()
            .propagated_calls
            .range((nid, 0)..=(nid, u32::MAX))
            .filter(|&(&(_, slot), &parent_p)| slot < 64 && parent_p < 64)
            .map(|(&(_, slot), &parent_p)| (slot, parent_p))
            .collect()
    } else {
        Vec::new()
    };
    if static_mask == 0 && prop_pairs.is_empty() {
        return None;
    }
    let mut acc = fl.builder.ins().iconst(types::I64, static_mask as i64);
    if let Some(pmask) = fl.restitute_mask {
        let one = fl.builder.ins().iconst(types::I64, 1);
        for (slot, parent_p) in prop_pairs {
            let shifted = if parent_p == 0 {
                pmask
            } else {
                fl.builder.ins().ushr_imm_u(pmask, i64::from(parent_p))
            };
            let bit = fl.builder.ins().band(shifted, one);
            let placed = if slot == 0 {
                bit
            } else {
                fl.builder.ins().ishl_imm_u(bit, i64::from(slot))
            };
            acc = fl.builder.ins().bor(acc, placed);
        }
    }
    Some(acc)
}

/// Emits `dec_rc(vid)`, guarded by `(restitute_mask & (1 << param_idx)) == 0`
/// when lowering a leaf guarded drop inside a companion `zed_fn_*_rest` function.
pub(crate) fn emit_guarded_drop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    vid: ValueId,
) {
    let guard = fl.restitute_mask.and_then(|mask| {
        fl.mctx
            .rc
            .callee_restitute()
            .guarded_drops
            .get(&(rid, vid))
            .copied()
            .filter(|&p| p < 64)
            .map(|p| (mask, p))
    });
    emit_maybe_masked_dec_rc(fl, guard, vid);
}

/// Emits `dec_rc(vid)` for an `ElseHandle` unmatched-atom fallthrough, guarded
/// by the tag-specific `guarded_unhandled_drops` entry inside `zed_fn_*_rest`.
pub(crate) fn emit_guarded_unhandled_drop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    vid: ValueId,
    tag: SymId,
) {
    let guard = fl.restitute_mask.and_then(|mask| {
        fl.mctx
            .rc
            .callee_restitute()
            .guarded_unhandled_drops
            .get(&(rid, vid, tag))
            .copied()
            .filter(|&p| p < 64)
            .map(|p| (mask, p))
    });
    emit_maybe_masked_dec_rc(fl, guard, vid);
}

pub(crate) fn emit_maybe_masked_dec_rc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    guard: Option<(Value, u32)>,
    vid: ValueId,
) {
    if let Some((mask_val, p_idx)) = guard {
        let bit = fl.builder.ins().iconst(types::I64, 1i64 << p_idx);
        let masked = fl.builder.ins().band(mask_val, bit);
        let zero = fl.builder.ins().iconst(types::I64, 0);
        let should_drop = fl.builder.ins().icmp(IntCC::Equal, masked, zero);
        let drop_blk = fl.builder.create_block();
        let cont_blk = fl.builder.create_block();
        fl.builder
            .ins()
            .brif(should_drop, drop_blk, &[], cont_blk, &[]);
        fl.builder.switch_to_block(drop_blk);
        fl.builder.seal_block(drop_blk);
        emit_unconditional_dec_rc(fl, vid);
        fl.builder.ins().jump(cont_blk, &[]);
        fl.builder.switch_to_block(cont_blk);
        fl.builder.seal_block(cont_blk);
    } else {
        emit_unconditional_dec_rc(fl, vid);
    }
}

/// Emits an unconditional RC decrement call on `vid` (atomic or non-atomic per `SharePlan`).
pub(crate) fn emit_unconditional_dec_rc<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId) {
    let val = fl.val(vid);
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, vid);
    let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
}
