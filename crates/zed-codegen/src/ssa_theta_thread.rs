//! Direct state-to-state CFG threading and dispatch fallback for state-machine
//! `Theta` loops (`Wave O21`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, types};
use cranelift_module::Module;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::match_gen::emit_switch_dispatch;
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_entry::emit_rc_ops;
use crate::ssa_lower::{FuncLowerCtx, lower_node, lower_region};
use crate::ssa_restitute::emit_region_refills;
use crate::ssa_share::emit_node_promotions;
use crate::ssa_slp::lower_region_nodes;
use crate::ssa_theta_dispatch::{SmLowerCtx, const_bool, const_int, pack_sm_active_vals};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

pub(crate) fn emit_sm_switch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_val: SsaVal,
    active_vals: &[SsaVal],
    ctx: &SmLowerCtx,
) {
    let sel_i64 = match sel_val {
        SsaVal::I64(v) => v,
        SsaVal::Bool(b) => fl.builder.ins().uextend(types::I64, b),
        other => box_to_word(&mut fl.builder, other).1,
    };
    let k_count = ctx.state_blks.len();
    let tramps: Vec<Block> = (0..k_count).map(|_| fl.builder.create_block()).collect();
    if k_count == 2 {
        let zero = fl.builder.ins().iconst(types::I64, 0);
        let is_one = fl.builder.ins().icmp(IntCC::NotEqual, sel_i64, zero);
        fl.builder
            .ins()
            .brif(is_one, tramps[1], &[], tramps[0], &[]);
    } else {
        let default_blk = tramps[k_count - 1];
        let cases: Vec<(i64, Block)> = tramps[..k_count - 1]
            .iter()
            .enumerate()
            .map(|(i, &b)| (i as i64, b))
            .collect();
        emit_switch_dispatch(&mut fl.builder, sel_i64, &cases, default_blk);
    }
    for (s, &tramp) in tramps.iter().enumerate() {
        fl.builder.switch_to_block(tramp);
        fl.builder.seal_block(tramp);
        let packed = pack_sm_active_vals(fl, active_vals, ctx);
        jump_with_results(
            &mut fl.builder,
            ctx.state_blks[s],
            &packed,
            &ctx.active_reprs,
        );
    }
}

pub(crate) fn emit_sm_entry_jump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    init_state_vid: ValueId,
    init_state_val: SsaVal,
    active_inits: &[SsaVal],
    ctx: &SmLowerCtx,
) {
    if let Some(s0) = const_int(fl.mctx.zir, init_state_vid)
        && let Ok(idx) = usize::try_from(s0)
        && idx < ctx.state_blks.len()
    {
        let packed = pack_sm_active_vals(fl, active_inits, ctx);
        jump_with_results(
            &mut fl.builder,
            ctx.state_blks[idx],
            &packed,
            &ctx.active_reprs,
        );
        return;
    }
    emit_sm_switch(fl, init_state_val, active_inits, ctx);
}

fn ensure_dispatch_blk<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, ctx: &mut SmLowerCtx) -> Block {
    if let Some(blk) = ctx.dispatch_blk {
        return blk;
    }
    let blk = fl.builder.create_block();
    let mut reprs = Vec::with_capacity(1 + ctx.param_reprs.len());
    reprs.push(ValRepr::UnboxedBool);
    reprs.extend_from_slice(&ctx.param_reprs);
    append_merge_params(&mut fl.builder, blk, &reprs);
    ctx.dispatch_blk = Some(blk);
    blk
}

fn emit_sm_jump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    res_vids: &[ValueId],
    res_vals: &[SsaVal],
    ctx: &mut SmLowerCtx,
) {
    let next_carried = res_vals.get(1..).unwrap_or(&[]);
    if let (Some(&cond_vid), Some(&st_vid)) = (res_vids.first(), res_vids.get(1)) {
        match const_bool(fl.mctx.zir, cond_vid) {
            Some(false) => {
                jump_with_results(&mut fl.builder, ctx.exit_blk, next_carried, &ctx.out_reprs);
                return;
            }
            Some(true) => {
                if let Some(target) = const_int(fl.mctx.zir, st_vid)
                    && let Ok(t) = usize::try_from(target)
                    && t < ctx.state_blks.len()
                {
                    let active_next: Vec<SsaVal> = ctx
                        .active_slots
                        .iter()
                        .map(|&k| next_carried.get(k).copied().unwrap_or(SsaVal::Unit))
                        .collect();
                    let packed = pack_sm_active_vals(fl, &active_next, ctx);
                    jump_with_results(
                        &mut fl.builder,
                        ctx.state_blks[t],
                        &packed,
                        &ctx.active_reprs,
                    );
                    return;
                }
            }
            None => {}
        }
    }
    let dblk = ensure_dispatch_blk(fl, ctx);
    let mut reprs = Vec::with_capacity(1 + ctx.param_reprs.len());
    reprs.push(ValRepr::UnboxedBool);
    reprs.extend_from_slice(&ctx.param_reprs);
    jump_with_results(&mut fl.builder, dblk, res_vals, &reprs);
}

fn can_thread_tail_gamma<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
    exit_ops_empty: bool,
    region_results: &[ValueId],
) -> bool {
    if !exit_ops_empty
        || fl.mctx.share.has_region_exit_promotions(rid)
        || fl.mctx.share.has_node_promotions(nid)
        || fl.mctx.rc.node(nid).is_some_and(|n| !n.post.is_empty())
    {
        return false;
    }
    let Some(NodeKind::Gamma { .. }) = fl.mctx.zir.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    let (Some(g_in), Some(g_out)) = (fl.mctx.zir.node_inputs(nid), fl.mctx.zir.node_outputs(nid))
    else {
        return false;
    };
    g_out == region_results
        && g_in.first().is_some_and(|&s| {
            matches!(
                fl.mctx.opt.repr(s),
                ValRepr::UnboxedBool | ValRepr::UnboxedI64
            )
        })
}

pub(crate) fn emit_tail_gamma_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_val: SsaVal,
    br_blocks: &[Block],
) -> Result<(), CodegenError> {
    if br_blocks.len() == 2 {
        match sel_val {
            SsaVal::Bool(b) => {
                fl.builder
                    .ins()
                    .brif(b, br_blocks[1], &[], br_blocks[0], &[]);
            }
            other => {
                let v = match other {
                    SsaVal::I64(x) => x,
                    w => box_to_word(&mut fl.builder, w).1,
                };
                let zero = fl.builder.ins().iconst(types::I64, 0);
                let is_nz = fl.builder.ins().icmp(IntCC::NotEqual, v, zero);
                fl.builder
                    .ins()
                    .brif(is_nz, br_blocks[1], &[], br_blocks[0], &[]);
            }
        }
        return Ok(());
    }
    let sel_i64 = match sel_val {
        SsaVal::I64(v) => v,
        SsaVal::Bool(b) => fl.builder.ins().uextend(types::I64, b),
        other => box_to_word(&mut fl.builder, other).1,
    };
    let default_blk = *crate::need(br_blocks.last(), "empty gamma branches")?;
    let cases: Vec<(i64, Block)> = br_blocks[..br_blocks.len() - 1]
        .iter()
        .enumerate()
        .map(|(i, &blk)| (i as i64, blk))
        .collect();
    emit_switch_dispatch(&mut fl.builder, sel_i64, &cases, default_blk);
    Ok(())
}

fn lower_sm_tail_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    last_nid: NodeId,
    ctx: &mut SmLowerCtx,
) -> Result<(), CodegenError> {
    let opt = fl.mctx.opt.node(last_nid);
    let nops_pre = fl
        .mctx
        .rc
        .node(last_nid)
        .map_or_else(Vec::new, |n| n.pre.clone());
    emit_node_promotions(fl, last_nid);
    emit_rc_ops(fl, rid, &nops_pre, opt.reuse_from);
    let NodeKind::Gamma { branches } = fl
        .mctx
        .zir
        .nodes
        .get(last_nid)
        .map_or(NodeKind::Return, |n| n.kind)
    else {
        return Err(CodegenError::Backend("expected tail gamma".to_owned()));
    };
    let br_ids = fl.mctx.zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let g_in = fl.mctx.zir.node_inputs(last_nid).unwrap_or(&[]).to_vec();
    let (&sel_vid, fwd_vids) = crate::need(g_in.split_first(), "gamma missing selector")?;
    let fwd_vals = fl.vals(fwd_vids);
    if let Some(chosen) = opt.static_gamma_branch
        && let Some(&br_rid) = br_ids.get(chosen)
    {
        bind_region_params(fl, br_rid, &fwd_vals);
        return lower_sm_region(fl, br_rid, ctx);
    }
    let br_blocks: Vec<Block> = br_ids.iter().map(|_| fl.builder.create_block()).collect();
    emit_tail_gamma_dispatch(fl, fl.val(sel_vid), &br_blocks)?;
    for (&br_rid, &blk) in br_ids.iter().zip(br_blocks.iter()) {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        bind_region_params(fl, br_rid, &fwd_vals);
        lower_sm_region(fl, br_rid, ctx)?;
    }
    Ok(())
}

pub(crate) fn lower_sm_region<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    ctx: &mut SmLowerCtx,
) -> Result<(), CodegenError> {
    let (entry_ops, node_order, exit_ops) =
        fl.mctx.rc.region(rid).map_or_else(Default::default, |r| {
            (
                r.entry_ops.clone(),
                r.node_order.clone(),
                r.exit_ops.clone(),
            )
        });
    let region_results = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or(&[][..], |r| &r.results)
        .to_vec();
    let skip_sw = crate::match_plan::collect_region_switch_skip_nodes(fl.mctx, rid, &node_order);
    let eff_order: Vec<NodeId> = if skip_sw.is_empty() {
        node_order
    } else {
        node_order
            .into_iter()
            .filter(|n| !skip_sw.contains(n))
            .collect()
    };
    let Some(&last_nid) = eff_order.last() else {
        let res = lower_region(fl, rid)?;
        emit_sm_jump(fl, &region_results, &res, ctx);
        return Ok(());
    };
    if !can_thread_tail_gamma(fl, rid, last_nid, exit_ops.is_empty(), &region_results) {
        let res = lower_region(fl, rid)?;
        emit_sm_jump(fl, &region_results, &res, ctx);
        return Ok(());
    }
    fl.rc_ledger.enter_region(fl.mctx.zir, fl.mctx.rc, rid);
    emit_rc_ops(fl, rid, &entry_ops, None);
    emit_region_refills(fl, rid);
    let prefix = &eff_order[..eff_order.len() - 1];
    lower_region_nodes(fl, rid, prefix, None, |fl, nid| {
        lower_node(fl, rid, nid).map(|()| false)
    })?;
    let res = lower_sm_tail_gamma(fl, rid, last_nid, ctx);
    fl.rc_ledger.pop_scope();
    res
}

pub(crate) fn finish_dispatch_blk<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ctx: &SmLowerCtx,
) -> Result<(), CodegenError> {
    let Some(dblk) = ctx.dispatch_blk else {
        return Ok(());
    };
    fl.builder.switch_to_block(dblk);
    fl.builder.seal_block(dblk);
    let mut reprs = Vec::with_capacity(1 + ctx.param_reprs.len());
    reprs.push(ValRepr::UnboxedBool);
    reprs.extend_from_slice(&ctx.param_reprs);
    let vals = unpack_block_results(&fl.builder, dblk, &reprs)?;
    let SsaVal::Bool(cond_b) = vals[0] else {
        return Err(CodegenError::Backend("dispatch cond not bool".to_owned()));
    };
    let next_carried = &vals[1..];
    let cont_blk = fl.builder.create_block();
    let ex_tramp = fl.builder.create_block();
    fl.builder.ins().brif(cond_b, cont_blk, &[], ex_tramp, &[]);

    fl.builder.switch_to_block(ex_tramp);
    fl.builder.seal_block(ex_tramp);
    jump_with_results(&mut fl.builder, ctx.exit_blk, next_carried, &ctx.out_reprs);

    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
    let active_next: Vec<SsaVal> = ctx
        .active_slots
        .iter()
        .map(|&k| next_carried.get(k).copied().unwrap_or(SsaVal::Unit))
        .collect();
    emit_sm_switch(fl, next_carried[0], &active_next, ctx);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "fast-theta branch terminator threads body, reprs, blocks, and opt_scope"
)]
pub(crate) fn finish_fast_theta_branch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_res: &[SsaVal],
    body_params: &[ValueId],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    fast_header: Block,
    fast_exit: Block,
    has_extra: bool,
    opt_scope: crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::FastHeaderOptScope,
) -> Result<(), CodegenError> {
    let (&cond_val, next_carried) =
        crate::need(body_res.split_first(), "fast theta missing continue pred")?;
    let cond_val = crate::ssa_ctrl::ssa_lower_par_bool::mask_theta_cond_for_cancel(fl, cond_val);
    if has_extra && let SsaVal::Bool(cond_b) = cond_val {
        crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::emit_fast_branch_with_opt(
            fl,
            body,
            cond_b,
            next_carried,
            param_reprs,
            out_reprs,
            fast_header,
            fast_exit,
            opt_scope,
        );
    } else {
        opt_scope.restore(fl);
        crate::ssa_lower_ext::emit_theta_branch_with_fuel(
            fl,
            body,
            cond_val,
            next_carried,
            body_params,
            param_reprs,
            out_reprs,
            fast_header,
            fast_exit,
        )?;
    }
    Ok(())
}
