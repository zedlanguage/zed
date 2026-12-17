//! Same-condition adjacent `Gamma` fusion (`Wave O21`, `#![forbid(unsafe_code)]`).
//!
//! When two consecutive 2-branch `Gamma` nodes in a region test the exact same
//! boolean SSA selector `sel: ValueId`, fusing them into a single `brif`
//! eliminates the redundant branch, eliminates intermediate merge phis, and
//! prevents backend `select` rematerialization of values computed in the first
//! `Gamma` and consumed only in the matching arm of the second `Gamma`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Block, InstBuilder};
use cranelift_module::Module;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::ssa_entry::emit_rc_ops;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

struct GammaSpec {
    sel: ValueId,
    br_f: RegionId,
    br_t: RegionId,
    fwd: Vec<ValueId>,
    outs: Vec<ValueId>,
    out_reprs: Vec<ValRepr>,
}

fn extract_binary_gamma<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, nid: NodeId) -> Option<GammaSpec> {
    let node = fl.mctx.zir.nodes.get(nid)?;
    let NodeKind::Gamma { branches } = node.kind else {
        return None;
    };
    let brs = fl.mctx.zir.gamma_branches(branches)?;
    let [br_f, br_t] = *brs else {
        return None;
    };
    let ins = fl.mctx.zir.node_inputs(nid)?;
    let outs = fl.mctx.zir.node_outputs(nid)?;
    if ins.is_empty() || outs.is_empty() {
        return None;
    }
    let out_reprs = outs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    Some(GammaSpec {
        sel: ins[0],
        br_f,
        br_t,
        fwd: ins[1..].to_vec(),
        outs: outs.to_vec(),
        out_reprs,
    })
}

fn bind_branch_params<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, br: RegionId, fwd: &[ValueId]) {
    let params = fl
        .mctx
        .zir
        .regions
        .get(br)
        .map_or_else(Vec::new, |r| r.params.clone());
    for (&bp, &iv) in params.iter().zip(fwd) {
        let v = fl.val(iv);
        fl.set_val(bp, v);
    }
}

fn lower_fused_arm<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    br1: RegionId,
    br2: RegionId,
    g1: &GammaSpec,
    g2: &GammaSpec,
    merge_blk: Block,
    all_reprs: &[ValRepr],
) -> Result<(), CodegenError> {
    bind_branch_params(fl, br1, &g1.fwd);
    let raw1 = lower_region(fl, br1)?;
    let mut conv1 = Vec::with_capacity(g1.outs.len());
    for ((&ov, &rv), &repr) in g1.outs.iter().zip(&raw1).zip(&g1.out_reprs) {
        let c = convert_repr(&mut fl.builder, rv, repr);
        fl.set_val(ov, c);
        conv1.push(c);
    }
    bind_branch_params(fl, br2, &g2.fwd);
    let raw2 = lower_region(fl, br2)?;
    let mut all_vals: Vec<SsaVal> = Vec::with_capacity(all_reprs.len());
    all_vals.extend(conv1);
    all_vals.extend(raw2);
    jump_with_results(&mut fl.builder, merge_blk, &all_vals, all_reprs);
    Ok(())
}

/// Fuses two adjacent 2-branch `Gamma` nodes `n1`, `n2` when they test the
/// exact same boolean selector `ValueId` and have no intervening RC ops.
pub(crate) fn try_emit_fused_same_cond_gammas<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    n1: NodeId,
    n2: NodeId,
) -> Result<bool, CodegenError> {
    if !fl.mctx.opt.enabled || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(rid) {
        return Ok(false);
    }
    let (Some(g1), Some(g2)) = (extract_binary_gamma(fl, n1), extract_binary_gamma(fl, n2)) else {
        return Ok(false);
    };
    if g1.sel != g2.sel {
        return Ok(false);
    }
    let SsaVal::Bool(cond) = fl.val(g1.sel) else {
        return Ok(false);
    };
    let (pre1, post1) = fl
        .mctx
        .rc
        .node(n1)
        .map_or((&[][..], &[][..]), |p| (&p.pre[..], &p.post[..]));
    let (pre2, post2) = fl
        .mctx
        .rc
        .node(n2)
        .map_or((&[][..], &[][..]), |p| (&p.pre[..], &p.post[..]));
    if !post1.is_empty() || !pre2.is_empty() {
        return Ok(false);
    }
    let pre1_owned = pre1.to_vec();
    let post2_owned = post2.to_vec();
    emit_rc_ops(fl, rid, &pre1_owned, None);

    let mut all_reprs = g1.out_reprs.clone();
    all_reprs.extend_from_slice(&g2.out_reprs);
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &all_reprs);

    let blk_t = fl.builder.create_block();
    let blk_f = fl.builder.create_block();
    fl.builder.ins().brif(cond, blk_t, &[], blk_f, &[]);

    fl.builder.switch_to_block(blk_t);
    fl.builder.seal_block(blk_t);
    lower_fused_arm(fl, g1.br_t, g2.br_t, &g1, &g2, merge_blk, &all_reprs)?;

    fl.builder.switch_to_block(blk_f);
    fl.builder.seal_block(blk_f);
    lower_fused_arm(fl, g1.br_f, g2.br_f, &g1, &g2, merge_blk, &all_reprs)?;

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let merged = unpack_block_results(&fl.builder, merge_blk, &all_reprs)?;
    let split = g1.outs.len();
    for (&ov, &val) in g1.outs.iter().zip(&merged[..split]) {
        fl.set_val(ov, val);
    }
    for (&ov, &val) in g2.outs.iter().zip(&merged[split..]) {
        fl.set_val(ov, val);
    }
    emit_rc_ops(fl, rid, &post2_owned, None);
    Ok(true)
}

pub(crate) fn emit_gamma_branches<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_i64: cranelift_codegen::ir::Value,
    br_ids: &[RegionId],
    fwd_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    in_tail: bool,
    mut merge_blk: Option<Block>,
) -> Result<crate::tail_lower::RegionOutcome, CodegenError> {
    let br_blocks: Vec<Block> = br_ids.iter().map(|_| fl.builder.create_block()).collect();
    if br_blocks.len() == 2 {
        let zero = fl
            .builder
            .ins()
            .iconst(cranelift_codegen::ir::types::I64, 0);
        let is_one = fl.builder.ins().icmp(
            cranelift_codegen::ir::condcodes::IntCC::NotEqual,
            sel_i64,
            zero,
        );
        fl.builder
            .ins()
            .brif(is_one, br_blocks[1], &[], br_blocks[0], &[]);
    } else {
        let default_blk = *crate::need(br_blocks.last(), "empty gamma branches")?;
        let cases: Vec<(i64, Block)> = br_blocks[..br_blocks.len() - 1]
            .iter()
            .enumerate()
            .map(|(idx, &blk)| (idx as i64, blk))
            .collect();
        crate::match_gen::emit_switch_dispatch(&mut fl.builder, sel_i64, &cases, default_blk);
    }
    for (&br_rid, &blk) in br_ids.iter().zip(br_blocks.iter()) {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        crate::ssa_ctrl::bind_region_params(fl, br_rid, fwd_vals);
        if let crate::tail_lower::RegionOutcome::Value(res) =
            crate::ssa_lower::lower_region_outcome(fl, br_rid, in_tail)?
        {
            crate::tail_lower::jump_to_lazy_merge(&mut fl.builder, &mut merge_blk, &res, out_reprs);
        }
    }
    crate::tail_lower::finish_lazy_merge(&mut fl.builder, merge_blk, out_reprs)
}
