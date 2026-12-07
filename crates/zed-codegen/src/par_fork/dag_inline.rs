//! Inline sequential Cranelift lowering for [`NodeKind::DagSchedule`]
//! (`ForkMode::Inline`, `@fuel` fallback, and `ForkMode::Guarded` false arm)
//! with inter-chunk failure short-circuiting and exact Perceus RC cleanup
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::InstBuilder;
use cranelift_module::Module;
use zed_zir::{DagInputSource, DagSchedulePlan, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

use super::inline::{emit_broadcast_err_outputs, emit_dec_word_atomic, emit_is_failure_word};

pub(super) fn emit_dag_inline<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &DagSchedulePlan,
    outer: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let n = plan.chunks.len();
    let topo = dag_plan_topo_order(plan);
    let outer_vals = fl.vals(outer);
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);

    let mut chunk_outs: Vec<Vec<SsaVal>> = vec![Vec::new(); n];
    let mut chunk_res_vids: Vec<Vec<ValueId>> = vec![Vec::new(); n];
    let mut completed: Vec<usize> = Vec::with_capacity(n);
    for ci in topo {
        let meta = &plan.chunks[ci];
        let mut c_ins = Vec::with_capacity(meta.input_sources.len());
        for &src in &meta.input_sources {
            let v = match src {
                DagInputSource::OuterInput(slot) => outer_vals
                    .get(slot as usize)
                    .copied()
                    .unwrap_or(SsaVal::Unit),
                DagInputSource::ChunkOutput { chunk, result_idx } => chunk_outs
                    .get(chunk as usize)
                    .and_then(|v| v.get(result_idx as usize))
                    .copied()
                    .unwrap_or(SsaVal::Unit),
            };
            c_ins.push(v);
        }
        bind_region_params(fl, meta.region, &c_ins);
        let c_res = lower_region(fl, meta.region)?;
        let rvids = fl
            .mctx
            .zir
            .regions
            .get(meta.region)
            .map_or_else(Vec::new, |r| r.results.clone());
        emit_dag_chunk_fail_guards(
            fl,
            &c_res,
            &completed,
            &chunk_outs,
            outputs,
            merge_blk,
            &out_reprs,
        );
        chunk_outs[ci] = c_res;
        chunk_res_vids[ci] = rvids;
        completed.push(ci);
    }
    let ok_outs = collect_and_reclaim_dag_outputs(fl, plan, &chunk_outs, &chunk_res_vids)?;
    jump_with_results(&mut fl.builder, merge_blk, &ok_outs, &out_reprs);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

fn emit_dag_chunk_fail_guards<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    c_res: &[SsaVal],
    completed: &[usize],
    chunk_outs: &[Vec<SsaVal>],
    outputs: &[ValueId],
    merge_blk: cranelift_codegen::ir::Block,
    out_reprs: &[ValRepr],
) {
    for (ri, &val) in c_res.iter().enumerate() {
        let (wt, wp) = box_to_word(&mut fl.builder, val);
        let is_err = emit_is_failure_word(fl, wt, wp);
        let err_blk = fl.builder.create_block();
        let ok_blk = fl.builder.create_block();
        fl.builder.ins().brif(is_err, err_blk, &[], ok_blk, &[]);
        fl.builder.switch_to_block(err_blk);
        fl.builder.seal_block(err_blk);
        for (k, &other) in c_res.iter().enumerate() {
            if k != ri {
                let (ot, op) = box_to_word(&mut fl.builder, other);
                emit_dec_word_atomic(fl, ot, op);
            }
        }
        for &prev_ci in completed {
            for &pv in &chunk_outs[prev_ci] {
                let (pt, pp) = box_to_word(&mut fl.builder, pv);
                emit_dec_word_atomic(fl, pt, pp);
            }
        }
        emit_broadcast_err_outputs(fl, (wt, wp), outputs, merge_blk, out_reprs);
        fl.builder.switch_to_block(ok_blk);
        fl.builder.seal_block(ok_blk);
    }
}

fn collect_and_reclaim_dag_outputs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &DagSchedulePlan,
    chunk_outs: &[Vec<SsaVal>],
    chunk_res_vids: &[Vec<ValueId>],
) -> Result<Vec<SsaVal>, CodegenError> {
    let mut out_ref_cnt: Vec<Vec<u32>> = chunk_outs.iter().map(|v| vec![0u32; v.len()]).collect();
    for &(c, ridx) in &plan.output_sources {
        if let Some(slot) = out_ref_cnt
            .get_mut(c as usize)
            .and_then(|v| v.get_mut(ridx as usize))
        {
            *slot = slot.saturating_add(1);
        }
    }
    let mut out_vals = Vec::with_capacity(plan.output_sources.len());
    let mut emitted: Vec<Vec<u32>> = chunk_outs.iter().map(|v| vec![0u32; v.len()]).collect();
    for &(c, ridx) in &plan.output_sources {
        let (ci, ri) = (c as usize, ridx as usize);
        let v = chunk_outs
            .get(ci)
            .and_then(|v| v.get(ri))
            .copied()
            .unwrap_or(SsaVal::Unit);
        if let Some(ec) = emitted.get_mut(ci).and_then(|e| e.get_mut(ri)) {
            if *ec > 0
                && let Some(&rvid) = chunk_res_vids.get(ci).and_then(|rv| rv.get(ri))
            {
                emit_inline_rc_if_needed(fl, rvid, v, true);
            }
            *ec += 1;
        }
        out_vals.push(v);
    }
    for (ci, outs) in chunk_outs.iter().enumerate() {
        for (ri, &v) in outs.iter().enumerate() {
            if out_ref_cnt[ci][ri] == 0
                && let Some(&rvid) = chunk_res_vids[ci].get(ri)
            {
                emit_inline_rc_if_needed(fl, rvid, v, false);
            }
        }
    }
    Ok(out_vals)
}

fn emit_inline_rc_if_needed<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    val: SsaVal,
    is_inc: bool,
) {
    if !fl.mctx.zir.edge_fact(vid).is_some_and(|f| f.needs_rc()) {
        return;
    }
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let sym = if is_inc {
        fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, vid)
    } else {
        fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, vid)
    };
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
}

fn dag_plan_topo_order(plan: &DagSchedulePlan) -> Vec<usize> {
    let n = plan.chunks.len();
    let mut adj = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    for &e in &plan.edges {
        let (u, v) = (e.from_chunk as usize, e.to_chunk as usize);
        adj[u].push(v);
        indeg[v] += 1;
    }
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut topo = Vec::with_capacity(n);
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        topo.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push(v);
            }
        }
    }
    topo
}
