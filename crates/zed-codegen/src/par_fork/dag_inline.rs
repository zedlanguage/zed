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

use super::inline::{
    emit_broadcast_err_outputs, emit_dec_word_atomic, emit_is_failure_word, is_provably_non_failure,
};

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
        if is_provably_non_failure(val) {
            continue;
        }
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

#[cfg(test)]
mod c5_dag_tests {
    use super::*;
    use crate::{JitConfig, JitModule};
    use zed_intern::SymId;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DagChunkEdge, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ForkMode, JoinMode,
        ModuleBuilder, ParBoolOp, ParForkEmitSpec, RegionId, RegionKind, WorkQuantum, ZirType,
        plan_module_rc,
    };

    #[test]
    fn dag_plan_topo_order_and_inline_fork_dag_compile() {
        let mk = |id: u32| DagChunkMeta {
            region: RegionId(id),
            quantum: WorkQuantum::default(),
            heft_rank: 1,
            lpt_rank: 1,
            heft_lane: 0,
            input_sources: Vec::new(),
            result_count: 1,
        };
        let plan = DagSchedulePlan {
            node: zed_zir::NodeId(0),
            fork_mode: ForkMode::Inline,
            chunks: vec![mk(0), mk(1), mk(2)],
            edges: vec![
                DagChunkEdge {
                    from_chunk: 0,
                    to_chunk: 1,
                },
                DagChunkEdge {
                    from_chunk: 1,
                    to_chunk: 2,
                },
            ],
            output_sources: vec![(2, 0)],
        };
        assert_eq!(dag_plan_topo_order(&plan), vec![0, 1, 2]);

        // Compile inline ParFork CancelOnTrue (Bool) + inline DagSchedule with 2-result Str chunk and duplicate output_sources
        let sp = Span::synthetic();
        let bf = EdgeFact::typed(ZirType::Bool);
        let sf = EdgeFact::typed(ZirType::Str);
        let mut b = ModuleBuilder::new();
        let (fr, _) = b.create_region(RegionKind::Function, &[]).unwrap();
        let (b0, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
        let (_, t0) = b
            .emit_const(b0, ConstVal::Bool(false), bf.clone(), sp)
            .unwrap();
        b.set_region_results(b0, &[t0]).unwrap();
        let (b1, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
        let (_, t1) = b
            .emit_const(b1, ConstVal::Bool(true), bf.clone(), sp)
            .unwrap();
        b.set_region_results(b1, &[t1]).unwrap();
        let _ = b
            .emit_par_fork(
                fr,
                ParForkEmitSpec {
                    join_mode: JoinMode::CancelOnTrue,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[],
                    branches: &[b0, b1],
                    out_facts: std::slice::from_ref(&bf),
                    branch_quanta: vec![WorkQuantum::default(); 2],
                    cryptosafe: false,
                    spec_mem_headroom_pct: 100,
                },
                sp,
            )
            .unwrap();

        for op in [ParBoolOp::And, ParBoolOp::Or] {
            let (p0, _) = b.create_region(RegionKind::ParBoolBranch, &[]).unwrap();
            let (_, v0) = b
                .emit_const(p0, ConstVal::Bool(true), bf.clone(), sp)
                .unwrap();
            b.set_region_results(p0, &[v0]).unwrap();
            let (p1, _) = b.create_region(RegionKind::ParBoolBranch, &[]).unwrap();
            let (_, v1) = b
                .emit_const(p1, ConstVal::Bool(false), bf.clone(), sp)
                .unwrap();
            b.set_region_results(p1, &[v1]).unwrap();
            let _ = b
                .emit_par_bool(fr, op, false, &[], &[p0, p1], bf.clone(), sp)
                .unwrap();
        }
        let (f0, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
        let (_, fv0) = b
            .emit_const(f0, ConstVal::Bool(true), bf.clone(), sp)
            .unwrap();
        b.set_region_results(f0, &[fv0]).unwrap();
        let (f1, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
        let (_, fv1) = b
            .emit_const(f1, ConstVal::Bool(false), bf.clone(), sp)
            .unwrap();
        b.set_region_results(f1, &[fv1]).unwrap();
        let _ = b
            .emit_par_fork(
                fr,
                ParForkEmitSpec {
                    join_mode: JoinMode::CancelOnFalse,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[],
                    branches: &[f0, f1],
                    out_facts: std::slice::from_ref(&bf),
                    branch_quanta: vec![WorkQuantum::default(); 2],
                    cryptosafe: false,
                    spec_mem_headroom_pct: 100,
                },
                sp,
            )
            .unwrap();

        let uf = EdgeFact::typed(ZirType::Unknown);
        let (u0, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
        let (_, uv0) = b
            .emit_const(u0, ConstVal::Bool(false), uf.clone(), sp)
            .unwrap();
        b.set_region_results(u0, &[uv0]).unwrap();
        let (u1, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
        let (_, uv1) = b
            .emit_const(u1, ConstVal::Bool(true), uf.clone(), sp)
            .unwrap();
        b.set_region_results(u1, &[uv1]).unwrap();
        let _ = b
            .emit_par_fork(
                fr,
                ParForkEmitSpec {
                    join_mode: JoinMode::CancelOnTrue,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[],
                    branches: &[u0, u1],
                    out_facts: &[uf],
                    branch_quanta: vec![WorkQuantum::default(); 2],
                    cryptosafe: false,
                    spec_mem_headroom_pct: 100,
                },
                sp,
            )
            .unwrap();
        let (c0, _) = b.create_region(RegionKind::DagChunk, &[]).unwrap();
        let (_, s0) = b
            .emit_const(c0, ConstVal::Str("a".into()), sf.clone(), sp)
            .unwrap();
        let (_, s1) = b
            .emit_const(c0, ConstVal::Str("b".into()), sf.clone(), sp)
            .unwrap();
        b.set_region_results(c0, &[s0, s1]).unwrap();
        let (c1, _) = b.create_region(RegionKind::DagChunk, &[]).unwrap();
        let (_, s2) = b
            .emit_const(c1, ConstVal::Str("c".into()), sf.clone(), sp)
            .unwrap();
        b.set_region_results(c1, &[s2]).unwrap();
        let (_, douts) = b
            .emit_dag_schedule(
                fr,
                DagScheduleEmitSpec {
                    fork_mode: ForkMode::Inline,
                    guard: None,
                    outer_inputs: &[],
                    chunks: vec![
                        DagChunkMeta {
                            region: c0,
                            quantum: WorkQuantum::default(),
                            heft_rank: 1,
                            lpt_rank: 1,
                            heft_lane: 0,
                            input_sources: Vec::new(),
                            result_count: 2,
                        },
                        DagChunkMeta {
                            region: c1,
                            quantum: WorkQuantum::default(),
                            heft_rank: 1,
                            lpt_rank: 1,
                            heft_lane: 0,
                            input_sources: Vec::new(),
                            result_count: 1,
                        },
                    ],
                    edges: Vec::new(),
                    output_sources: vec![(0, 0), (0, 0)],
                    out_facts: &[sf.clone(), sf],
                },
                sp,
            )
            .unwrap();
        b.set_region_results(fr, &[douts[0]]).unwrap();
        let fid = b.add_function(SymId(1), fr, true, sp).unwrap();
        let mut z = b.finish();
        z.entry = Some(fid);
        let rc = plan_module_rc(&z).expect("rc");
        let _jit = JitModule::compile(&z, &rc, JitConfig::default()).expect("jit");
    }
}
