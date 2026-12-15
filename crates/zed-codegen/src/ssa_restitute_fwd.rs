//! Compact forwarding stubs for top-level functions that already emit a
//! companion `zed_fn_{fid}_rest(..., restitute_mask: I64)` body.
//!
//! When a non-fueled, non-scalar-return, non-memoized function has a
//! restitution companion (and any tail-call / `tail_borrow_mask` usage lies in
//! a finite acyclic direct-call DAG), `zed_fn_{fid}` forwards directly to
//! `zed_fn_{fid}_rest(params..., 0)` instead of duplicating the full function
//! body in native AOT binaries.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Signature, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::SsaVal;
use crate::intrinsics::define_func_with_tier_isa;
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::LowerModuleCtx;
use crate::tail_lower::tail_return_call::emit_tail_borrow_mask_prologue_drops;

/// Minimum ZIR node count in a function's region tree before `zed_fn_{fid}`
/// forwards to `zed_fn_{fid}_rest(..., 0)` instead of duplicating its body.
const REST_FORWARD_MIN_NODES: usize = 8;

/// Handles tier dispatchers, foreign stubs, and linalg bridge functions before
/// general top-level function lowering.
pub(crate) fn try_define_special_top_func<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    Ok(
        crate::intrinsics_emit::try_define_tier_dispatcher(mctx, meta, fb_ctx)?
            || crate::ffi_call::lower_ssa::try_define_foreign_stub(mctx, meta, fb_ctx)?
            || crate::linalg::lower_bridge::try_define_linalg_func(mctx, meta, fb_ctx)?,
    )
}

fn push_nested_regions(zir: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                stack.push(arm.handler);
            }
            stack.extend(default_arm);
        }
        _ => {}
    }
}

/// Counts total ZIR nodes reachable within `root` and its nested regions,
/// stopping early once `limit` is reached.
pub(crate) fn region_tree_node_count_capped(
    zir: &ZirModule,
    root: RegionId,
    limit: usize,
) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        count += reg.nodes.len();
        if count >= limit {
            return count;
        }
        for &nid in &reg.nodes {
            if let Some(node) = zir.nodes.get(nid) {
                push_nested_regions(zir, node.kind, &mut stack);
            }
        }
    }
    count
}

fn collect_func_callees(zir: &ZirModule, fid: FuncId) -> Option<Vec<FuncId>> {
    let fdef = zir.funcs.get(fid)?;
    let mut stack = vec![fdef.body];
    let mut callees = Vec::new();
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => return None,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => callees.push(callee),
                kind => push_nested_regions(zir, kind, &mut stack),
            }
        }
    }
    Some(callees)
}

/// Returns `true` iff the entire transitive call graph reachable from
/// `start_fid` consists solely of direct calls and contains zero cycles.
pub(crate) fn func_is_acyclic_direct_dag(zir: &ZirModule, start_fid: FuncId) -> bool {
    let mut state = vec![0u8; zir.funcs.len()];
    let mut dfs = vec![(start_fid, false)];
    while let Some((fid, exiting)) = dfs.pop() {
        let idx = fid.0 as usize;
        if idx >= state.len() {
            return false;
        }
        if exiting {
            state[idx] = 2;
            continue;
        }
        if state[idx] == 2 {
            continue;
        }
        state[idx] = 1;
        dfs.push((fid, true));
        let Some(callees) = collect_func_callees(zir, fid) else {
            return false;
        };
        for callee in callees {
            let cidx = callee.0 as usize;
            if cidx >= state.len() || state[cidx] == 1 {
                return false;
            }
            if state[cidx] == 0 {
                dfs.push((callee, false));
            }
        }
    }
    true
}

fn emit_tail_borrow_forwarder_ir<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: FuncMeta,
    rest_clif_id: ClifFuncId,
    raw_params: &[Value],
) -> Result<(), CodegenError> {
    let (&tail_mask, base_args) = crate::need(raw_params.split_last(), "missing tail_borrow_mask")?;
    let ctx_val = *crate::need(base_args.first(), "missing ctx param")?;
    let param_vids: Vec<ValueId> = mctx
        .zir
        .regions
        .get(meta.body)
        .map_or(&[][..], |r| &r.params)
        .to_vec();
    let mut param_vals = Vec::with_capacity(param_vids.len());
    let mut pos = 1usize;
    for &pvid in &param_vids {
        param_vals.push(SsaVal::from_slice(
            mctx.opt.repr(pvid),
            base_args,
            &mut pos,
        )?);
    }
    let mut rest_args = base_args.to_vec();
    rest_args.push(builder.ins().iconst(types::I64, 0));
    let rest_ref = mctx.clif.declare_func_in_func(rest_clif_id, builder.func);
    let is_zero = builder.ins().icmp_imm_s(IntCC::Equal, tail_mask, 0);
    let fast_blk = builder.create_block();
    let drop_blk = builder.create_block();
    builder.set_cold_block(drop_blk);
    builder.ins().brif(is_zero, fast_blk, &[], drop_blk, &[]);

    builder.switch_to_block(fast_blk);
    builder.seal_block(fast_blk);
    builder.ins().return_call(rest_ref, &rest_args);

    builder.switch_to_block(drop_blk);
    builder.seal_block(drop_blk);
    let call = builder.ins().call(rest_ref, &rest_args);
    let rets = builder.inst_results(call).to_vec();
    emit_tail_borrow_mask_prologue_drops(
        mctx,
        builder,
        ctx_val,
        meta.zir_id,
        tail_mask,
        |idx, _| param_vals.get(idx).copied(),
    );
    builder.ins().return_(&rets);
    Ok(())
}

/// Emits a compact forwarding stub `zed_fn_{fid}(params...) -> zed_fn_{fid}_rest(params..., 0)`
/// when `meta` already has a restitution companion with a compatible ABI and no
/// fuel/scalar-ret/memo divergence. Returns `Ok(true)` if the stub was emitted.
pub(crate) fn try_define_rest_forwarder<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    sig: &Signature,
    fuel_worker: Option<ClifFuncId>,
    tail_count: usize,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    let has_tail_borrow_mask = mctx.ext.tail_borrow.has_mask(meta.zir_id);
    if fuel_worker.is_some()
        || mctx.ext.fueled_rest_workers.contains_key(&meta.zir_id)
        || mctx.ext.scalar.plan.get(meta.zir_id).is_some()
        || mctx.zir.is_memoized_func(meta.zir_id)
        || mctx.clif_dump.is_some()
        || mctx.inspect_capture.is_some()
    {
        return Ok(false);
    }
    let Some(&rest_clif_id) = mctx.rest_funcs.get(&meta.zir_id) else {
        return Ok(false);
    };
    if (tail_count > 0 || has_tail_borrow_mask)
        && !func_is_acyclic_direct_dag(mctx.zir, meta.zir_id)
    {
        return Ok(false);
    }
    if region_tree_node_count_capped(mctx.zir, meta.body, REST_FORWARD_MIN_NODES)
        < REST_FORWARD_MIN_NODES
    {
        return Ok(false);
    }
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig.clone();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let raw_params = builder.block_params(entry).to_vec();
        if has_tail_borrow_mask {
            emit_tail_borrow_forwarder_ir(mctx, &mut builder, meta, rest_clif_id, &raw_params)?;
        } else {
            let mut call_args = raw_params;
            call_args.push(builder.ins().iconst(types::I64, 0));
            let rest_ref = mctx.clif.declare_func_in_func(rest_clif_id, builder.func);
            builder.ins().return_call(rest_ref, &call_args);
        }
        builder.finalize(target_cfg);
    }
    let tier_isa = mctx.ext.tier_index.tier_isa_for_func(meta.zir_id);
    define_func_with_tier_isa(mctx.clif, meta.clif_id, tier_isa, &mut ctx)?;
    let dbg_name = mctx.func_debug_name(meta);
    mctx.record_compiled_debug(meta.clif_id, dbg_name, meta.span, &ctx);
    mctx.clif.clear_context(&mut ctx);
    Ok(true)
}

#[cfg(test)]
#[path = "ssa_restitute_fwd_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "ssa_restitute_fwd_extra_tests.rs"]
mod extra_tests;
