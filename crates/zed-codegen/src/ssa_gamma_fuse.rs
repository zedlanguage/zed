//! Same- and inverted-condition adjacent `Gamma` fusion (`Wave O21` + branchless
//! `select` fusion + unboxed merge refinement + dead intermediate phi pruning).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_ds::Id;
use zed_zir::{NodeId, NodeKind, PrimOp, RcOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_ctrl_branch::{FuncValMap, GammaSel};
use crate::ssa_entry::emit_rc_ops;
use crate::ssa_lower::{FuncLowerCtx, lower_region, lower_region_outcome};
use crate::ssa_niche_pair::{emit_is_niched_heap_ptr, emit_niched_is_node};
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_small_inline::{
    InlinePlanEnv, eval_small_pure_arm, fits_fused_branchless_budget, is_non_rc_unboxed_repr,
    plan_small_pure_arm, refine_gamma_merge_reprs, select_ssa_slot,
};
use crate::tail_lower::{
    RegionOutcome, append_merge_params, finish_lazy_merge, jump_to_lazy_merge, jump_with_results,
    unpack_block_results,
};

struct FuseEnv<'a> {
    zir: &'a ZirModule,
    opt: &'a ModuleOptPlan,
    share: &'a ShareLowerIndex,
    val_uses: &'a [u32],
    val_map: &'a FuncValMap,
}

struct GammaSpec {
    sel: ValueId,
    br_f: RegionId,
    br_t: RegionId,
    fwd: Vec<ValueId>,
    outs: Vec<ValueId>,
    out_reprs: Vec<ValRepr>,
}

fn extract_binary_gamma(e: &FuseEnv<'_>, nid: NodeId) -> Option<GammaSpec> {
    let node = e.zir.nodes.get(nid)?;
    let nopt = e.opt.node(nid);
    let skip = nopt.is_dead || nopt.static_gamma_branch.is_some() || nopt.const_fold.is_some();
    if skip || e.share.has_node_promotions(nid) {
        return None;
    }
    let NodeKind::Gamma { branches } = node.kind else {
        return None;
    };
    let [br_f, br_t] = *e.zir.gamma_branches(branches)? else {
        return None;
    };
    let (&sel, fwd_slice) = e.zir.node_inputs(nid)?.split_first()?;
    let (fwd, outs) = (fwd_slice.to_vec(), e.zir.node_outputs(nid)?.to_vec());
    let out_reprs = outs.iter().map(|&v| e.opt.repr(v)).collect();
    Some(GammaSpec {
        sel,
        br_f,
        br_t,
        fwd,
        outs,
        out_reprs,
    })
}

const fn cmp_code(op: PrimOp) -> Option<u8> {
    match op {
        PrimOp::Eq => Some(0),
        PrimOp::Ne => Some(1),
        PrimOp::Lt => Some(2),
        PrimOp::Ge => Some(3),
        PrimOp::Le => Some(4),
        PrimOp::Gt => Some(5),
        _ => None,
    }
}

const fn cmp_invert_relation(op1: PrimOp, op2: PrimOp, swapped: bool) -> Option<bool> {
    let (Some(mut c1), Some(c2)) = (cmp_code(op1), cmp_code(op2)) else {
        return None;
    };
    if swapped && c1 >= 2 {
        c1 = [0, 1, 5, 4, 3, 2][c1 as usize];
    }
    if c2 == c1 {
        Some(false)
    } else if c2 == (c1 ^ 1) {
        Some(true)
    } else {
        None
    }
}

fn prim_def(zir: &ZirModule, vid: ValueId) -> Option<(PrimOp, &[ValueId])> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = zir.nodes.get(node)?.kind else {
        return None;
    };
    Some((op, zir.node_inputs(node)?))
}

fn match_fused_cond(
    b: &mut FunctionBuilder<'_>,
    e: &FuseEnv<'_>,
    sel1: ValueId,
    sel2: ValueId,
) -> Option<(Value, bool)> {
    let v1 = e.val_map.get(sel1).copied().unwrap_or(SsaVal::Unit);
    if sel1 == sel2 {
        return match v1 {
            SsaVal::Bool(c) => Some((c, false)),
            SsaVal::I64(v) => Some((b.ins().icmp_imm_s(IntCC::NotEqual, v, 0), false)),
            _ => None,
        };
    }
    let SsaVal::Bool(c1) = v1 else { return None };
    if matches!(prim_def(e.zir, sel2), Some((PrimOp::Not, &[x])) if x == sel1)
        || matches!(prim_def(e.zir, sel1), Some((PrimOp::Not, &[x])) if x == sel2)
    {
        return Some((c1, true));
    }
    let ((op1, &[a1, b1]), (op2, &[a2, b2])) = (prim_def(e.zir, sel1)?, prim_def(e.zir, sel2)?)
    else {
        return None;
    };
    let int_like = |v| {
        matches!(
            e.opt.repr(v),
            ValRepr::UnboxedI64 | ValRepr::UnboxedBool | ValRepr::UnboxedAtom
        )
    };
    if !int_like(a1) || !int_like(b1) {
        return None;
    }
    if (a1, b1) == (a2, b2) {
        cmp_invert_relation(op1, op2, false).map(|inv| (c1, inv))
    } else if (a1, b1) == (b2, a2) {
        cmp_invert_relation(op1, op2, true).map(|inv| (c1, inv))
    } else {
        None
    }
}

fn count_uses_in_node(zir: &ZirModule, root_nid: NodeId, target: ValueId) -> u32 {
    let mut count = 0u32;
    for &inp in zir.node_inputs(root_nid).unwrap_or(&[]) {
        count += u32::from(inp == target);
    }
    let mut stack = Vec::new();
    if let Some(node) = zir.nodes.get(root_nid) {
        crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
    }
    while let Some(rid) = stack.pop() {
        if let Some(reg) = zir.regions.get(rid) {
            for &res in &reg.results {
                count += u32::from(res == target);
            }
            for &nid in &reg.nodes {
                for &inp in zir.node_inputs(nid).unwrap_or(&[]) {
                    count += u32::from(inp == target);
                }
                if let Some(child) = zir.nodes.get(nid) {
                    crate::ssa_lower_frame::push_child_regions(zir, child.kind, &mut stack);
                }
            }
        }
    }
    count
}

fn compute_g1_live_mask(e: &FuseEnv<'_>, n2: NodeId, g1: &GammaSpec) -> Vec<bool> {
    g1.outs
        .iter()
        .zip(&g1.out_reprs)
        .map(|(&ov, &or)| {
            !is_non_rc_unboxed_repr(or)
                || count_uses_in_node(e.zir, n2, ov)
                    < e.val_uses.get(ov.index()).copied().unwrap_or(1)
        })
        .collect()
}

fn refine_pair(e: &FuseEnv<'_>, g: &GammaSpec, fwd: &[SsaVal]) -> Vec<ValRepr> {
    let brs = [g.br_f, g.br_t];
    refine_gamma_merge_reprs(e.zir, e.opt, e.val_map, &brs, fwd, &g.out_reprs, true)
}

fn try_fuse_branchless_pair<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (rid, cond, invert_g2): (RegionId, Value, bool),
    (g1, g2): (&GammaSpec, &GammaSpec),
    (g1_merge, g2_merge, g1_live): (&[ValRepr], &[ValRepr], &[bool]),
    (pre1, post2): (&[RcOp], &[RcOp]),
) -> Result<bool, CodegenError> {
    let bad_arity =
        g1.outs.is_empty() || g2.outs.is_empty() || g1.outs.len() > 4 || g2.outs.len() > 4;
    if bad_arity || g1_merge.contains(&ValRepr::BoxedWord) || g2_merge.contains(&ValRepr::BoxedWord)
    {
        return Ok(false);
    }
    let penv = InlinePlanEnv {
        zir: fl.mctx.zir,
        opt: fl.mctx.opt,
        rc: fl.mctx.rc,
        share: &fl.mctx.share,
    };
    let (Some(p1_f), Some(p1_t), Some(p2_f), Some(p2_t)) = (
        plan_small_pure_arm(&penv, g1.br_f, g1.fwd.len(), g1.outs.len(), 1, false),
        plan_small_pure_arm(&penv, g1.br_t, g1.fwd.len(), g1.outs.len(), 1, false),
        plan_small_pure_arm(&penv, g2.br_f, g2.fwd.len(), g2.outs.len(), 1, false),
        plan_small_pure_arm(&penv, g2.br_t, g2.fwd.len(), g2.outs.len(), 1, false),
    ) else {
        return Ok(false);
    };
    if !fits_fused_branchless_budget([p1_f.cost, p1_t.cost, p2_f.cost, p2_t.cost]) {
        return Ok(false);
    }
    emit_rc_ops(fl, rid, pre1, None);
    let fwd1_vals = fl.vals(&g1.fwd);
    let (g2_br_f, p2_false, g2_br_t, p2_true) = if invert_g2 {
        (g2.br_t, &p2_t, g2.br_f, &p2_f)
    } else {
        (g2.br_f, &p2_f, g2.br_t, &p2_t)
    };
    let mut arms = Vec::with_capacity(2);
    for (b1, p1, b2, p2) in [
        (g1.br_f, &p1_f, g2_br_f, p2_false),
        (g1.br_t, &p1_t, g2_br_t, p2_true),
    ] {
        let v1 = eval_small_pure_arm(fl, b1, &fwd1_vals, p1, g1_merge)?;
        for (&ov, &vv) in g1.outs.iter().zip(&v1) {
            fl.set_val(ov, vv);
        }
        let fwd2 = fl.vals(&g2.fwd);
        let v2 = eval_small_pure_arm(fl, b2, &fwd2, p2, g2_merge)?;
        arms.push((v1, v2));
    }
    let (v1_t, v2_t) = arms.pop().unwrap_or_default();
    let (v1_f, v2_f) = arms.pop().unwrap_or_default();

    let c1 = (cond, g1.br_f, g1.br_t);
    for (k, &ov) in g1.outs.iter().enumerate() {
        if g1_live[k] {
            let sv = select_ssa_slot(fl, c1, (v1_t[k], v1_f[k]), (g1_merge[k], g1.out_reprs[k]));
            fl.set_val(ov, sv);
        }
    }
    let c2 = (cond, g2_br_f, g2_br_t);
    for (k, &ov) in g2.outs.iter().enumerate() {
        let sv = select_ssa_slot(fl, c2, (v2_t[k], v2_f[k]), (g2_merge[k], g2.out_reprs[k]));
        fl.set_val(ov, sv);
    }
    emit_rc_ops(fl, rid, post2, None);
    Ok(true)
}

struct FusedCfgSpec<'a> {
    g1: &'a GammaSpec,
    g2: &'a GammaSpec,
    g1_merge: &'a [ValRepr],
    g2_merge: &'a [ValRepr],
    g1_live: &'a [bool],
    all_reprs: &'a [ValRepr],
    merge_blk: Block,
}

fn lower_fused_arm<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    br1: RegionId,
    br2: RegionId,
    s: &FusedCfgSpec<'_>,
) -> Result<(), CodegenError> {
    let fwd1 = fl.vals(&s.g1.fwd);
    crate::ssa_ctrl::bind_region_params(fl, br1, &fwd1);
    let raw1 = lower_region(fl, br1)?;
    let mut all_vals = Vec::with_capacity(s.all_reprs.len());
    for (k, &ov) in s.g1.outs.iter().enumerate() {
        let rv = raw1.get(k).copied().unwrap_or(SsaVal::Unit);
        let c = convert_repr(&mut fl.builder, rv, s.g1_merge[k]);
        fl.set_val(ov, c);
        if s.g1_live[k] {
            all_vals.push(c);
        }
    }
    let fwd2 = fl.vals(&s.g2.fwd);
    crate::ssa_ctrl::bind_region_params(fl, br2, &fwd2);
    let raw2 = lower_region(fl, br2)?;
    for (k, &mr) in s.g2_merge.iter().enumerate() {
        let rv = raw2.get(k).copied().unwrap_or(SsaVal::Unit);
        all_vals.push(convert_repr(&mut fl.builder, rv, mr));
    }
    jump_with_results(&mut fl.builder, s.merge_blk, &all_vals, s.all_reprs);
    Ok(())
}

fn emit_fused_cfg_pair<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (rid, cond, invert_g2): (RegionId, Value, bool),
    (g1, g2): (&GammaSpec, &GammaSpec),
    (g1_merge, g2_merge, g1_live): (&[ValRepr], &[ValRepr], &[bool]),
    (pre1, post2): (&[RcOp], &[RcOp]),
) -> Result<bool, CodegenError> {
    emit_rc_ops(fl, rid, pre1, None);
    let mut all_reprs: Vec<ValRepr> = g1_merge
        .iter()
        .copied()
        .zip(g1_live)
        .filter_map(|(r, &live)| live.then_some(r))
        .collect();
    all_reprs.extend_from_slice(g2_merge);

    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &all_reprs);
    let (blk_t, blk_f) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.ins().brif(cond, blk_t, &[], blk_f, &[]);

    let (g2_t, g2_f) = if invert_g2 {
        (g2.br_f, g2.br_t)
    } else {
        (g2.br_t, g2.br_f)
    };
    let s = FusedCfgSpec {
        g1,
        g2,
        g1_merge,
        g2_merge,
        g1_live,
        all_reprs: &all_reprs,
        merge_blk,
    };
    for (blk, b1, b2) in [(blk_t, g1.br_t, g2_t), (blk_f, g1.br_f, g2_f)] {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        lower_fused_arm(fl, b1, b2, &s)?;
    }

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let merged = unpack_block_results(&fl.builder, merge_blk, &all_reprs)?;
    let mut pos = 0usize;
    for (k, &ov) in g1.outs.iter().enumerate() {
        if g1_live[k] {
            let conv = convert_repr(&mut fl.builder, merged[pos], g1.out_reprs[k]);
            fl.set_val(ov, conv);
            pos += 1;
        }
    }
    for (k, &ov) in g2.outs.iter().enumerate() {
        let conv = convert_repr(&mut fl.builder, merged[pos + k], g2.out_reprs[k]);
        fl.set_val(ov, conv);
    }
    emit_rc_ops(fl, rid, post2, None);
    Ok(true)
}

/// Fuses two adjacent 2-branch `Gamma` nodes `n1`, `n2` when they test the same
/// (or logically negated) condition and have no intervening RC ops, preferring
/// zero-branch `select` fusion for small pure regions and unboxed CFG merges otherwise.
pub(crate) fn try_emit_fused_same_cond_gammas<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    n1: NodeId,
    n2: NodeId,
) -> Result<bool, CodegenError> {
    if !fl.mctx.opt.enabled
        || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(rid)
        || fl.mctx.ext.active_fuel.is_some()
    {
        return Ok(false);
    }
    let env = FuseEnv {
        zir: fl.mctx.zir,
        opt: fl.mctx.opt,
        share: &fl.mctx.share,
        val_uses: &fl.mctx.val_uses,
        val_map: &fl.val_map,
    };
    let (Some(g1), Some(g2)) = (
        extract_binary_gamma(&env, n1),
        extract_binary_gamma(&env, n2),
    ) else {
        return Ok(false);
    };
    let rc_of = |nid| {
        fl.mctx
            .rc
            .node(nid)
            .map_or((&[][..], &[][..]), |p| (&p.pre, &p.post))
    };
    let ((pre1, post1), (pre2, post2)) = (rc_of(n1), rc_of(n2));
    if !post1.is_empty() || !pre2.is_empty() {
        return Ok(false);
    }
    let Some((cond, invert_g2)) = match_fused_cond(&mut fl.builder, &env, g1.sel, g2.sel) else {
        return Ok(false);
    };
    let fwd1: Vec<SsaVal> = g1
        .fwd
        .iter()
        .map(|&v| env.val_map.get(v).copied().unwrap_or(SsaVal::Unit))
        .collect();
    let g1_merge = refine_pair(&env, &g1, &fwd1);
    let fwd2: Vec<SsaVal> = g2
        .fwd
        .iter()
        .map(|&v| env.val_map.get(v).copied().unwrap_or(SsaVal::Unit))
        .collect();
    let g2_merge = refine_pair(&env, &g2, &fwd2);
    let g1_live = compute_g1_live_mask(&env, n2, &g1);
    let (pre1_v, post2_v) = (pre1.to_vec(), post2.to_vec());
    let hdr = (rid, cond, invert_g2);
    let reprs = (g1_merge.as_slice(), g2_merge.as_slice(), g1_live.as_slice());
    let rc_pair = (pre1_v.as_slice(), post2_v.as_slice());
    if try_fuse_branchless_pair(fl, hdr, (&g1, &g2), reprs, rc_pair)? {
        return Ok(true);
    }
    emit_fused_cfg_pair(fl, hdr, (&g1, &g2), reprs, rc_pair)
}

pub(crate) fn emit_gamma_branches<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel: GammaSel,
    br_ids: &[RegionId],
    fwd_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    in_tail: bool,
    mut merge_blk: Option<Block>,
) -> Result<RegionOutcome, CodegenError> {
    let merge_reprs = refine_gamma_merge_reprs(
        fl.mctx.zir,
        fl.mctx.opt,
        &fl.val_map,
        br_ids,
        fwd_vals,
        out_reprs,
        merge_blk.is_none(),
    );
    let br_blocks: Vec<Block> = br_ids.iter().map(|_| fl.builder.create_block()).collect();
    if br_blocks.len() == 2 {
        let cond = match sel {
            GammaSel::Bool(b) => b,
            GammaSel::Niched(raw) => emit_is_niched_heap_ptr(&mut fl.builder, raw),
            GammaSel::Index(v) => fl.builder.ins().icmp_imm_s(IntCC::NotEqual, v, 0),
        };
        fl.builder
            .ins()
            .brif(cond, br_blocks[1], &[], br_blocks[0], &[]);
    } else {
        let default_blk = *crate::need(br_blocks.last(), "empty gamma branches")?;
        let sel_i64 = match sel {
            GammaSel::Bool(b) => fl.builder.ins().uextend(types::I64, b),
            GammaSel::Niched(raw) => emit_niched_is_node(&mut fl.builder, raw),
            GammaSel::Index(v) => v,
        };
        let cases: Vec<(i64, Block)> = br_blocks[..br_blocks.len() - 1]
            .iter()
            .enumerate()
            .map(|(i, &b)| (i as i64, b))
            .collect();
        crate::match_gen::emit_switch_dispatch(&mut fl.builder, sel_i64, &cases, default_blk);
    }
    for (&br_rid, &blk) in br_ids.iter().zip(br_blocks.iter()) {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        crate::ssa_ctrl::bind_region_params(fl, br_rid, fwd_vals);
        if let RegionOutcome::Value(res) = lower_region_outcome(fl, br_rid, in_tail)? {
            jump_to_lazy_merge(&mut fl.builder, &mut merge_blk, &res, &merge_reprs);
        }
    }
    match finish_lazy_merge(&mut fl.builder, merge_blk, &merge_reprs)? {
        RegionOutcome::TailJumped => Ok(RegionOutcome::TailJumped),
        RegionOutcome::Value(vals) => Ok(RegionOutcome::Value(
            vals.into_iter()
                .zip(out_reprs.iter().copied())
                .map(|(v, r)| convert_repr(&mut fl.builder, v, r))
                .collect(),
        )),
    }
}
