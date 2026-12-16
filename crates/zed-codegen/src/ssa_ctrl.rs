//! Structured RVSDG control-flow (`Gamma`, `Theta`, `ElseHandle`, `ParBool`), direct
//! call (`ApplyTarget::Direct`), and port-call SSA CFG lowering (`R1-08a`).

#[path = "ssa_lower_par_bool.rs"]
pub(crate) mod ssa_lower_par_bool;
#[path = "ssa_theta_fast_loop.rs"]
pub(crate) mod ssa_theta_fast_loop;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_zir::{FuncId, IdSpan, NodeId, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::NodeOptInfo;
use crate::scalar_ret_lower as sr;
use crate::ssa_ctrl_branch::{find_gamma_node, lower_gamma_selector};
use crate::ssa_flat_else::try_emit_fused_else_flat_op;
use crate::ssa_flat_header_licm::hoist_theta_flat_headers;
use crate::ssa_flat_mut_licm::FusedElse;
use crate::ssa_lower::{FuncLowerCtx, lower_region, lower_region_outcome};
use crate::ssa_lower_ext::{
    emit_direct_call_or_fueled, emit_theta_branch_with_fuel, ssa_theta_pingpong as pp,
};
pub use crate::ssa_ports::emit_port_call;
use crate::ssa_restitute::{
    emit_else_unhandled_drops, emit_extra_callee_tag_drops, release_discarded_else_body_results,
};
use crate::tail_lower::{
    RegionOutcome, append_merge_params, finish_lazy_merge, jump_to_lazy_merge, jump_with_results,
    unpack_block_results,
};

pub(crate) fn bind_region_params<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    args: &[SsaVal],
) {
    let Some(params) = fl.mctx.zir.regions.get(rid).map(|r| r.params.clone()) else {
        return;
    };
    for (idx, &pvid) in params.iter().enumerate() {
        let val = args.get(idx).copied().unwrap_or(SsaVal::Unit);
        let converted = convert_repr(&mut fl.builder, val, fl.mctx.opt.repr(pvid));
        fl.set_val(pvid, converted);
    }
}

/// Lowers `NodeKind::Gamma` into an SSA CFG (or direct live branch when folded).
pub fn emit_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
    opt: NodeOptInfo,
) -> Result<Vec<SsaVal>, CodegenError> {
    let gamma_nid = find_gamma_node(fl, outputs);
    emit_gamma_outcome(fl, gamma_nid, branches, inputs, outputs, opt, false)
        .map(RegionOutcome::into_values)
}

pub(crate) fn emit_gamma_outcome<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    gamma_nid: Option<NodeId>,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
    opt: NodeOptInfo,
    in_tail: bool,
) -> Result<RegionOutcome, CodegenError> {
    let br_ids = fl.mctx.zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let (&sel_vid, fwd_vids) = crate::need(inputs.split_first(), "gamma missing selector")?;
    let fwd_vals = fl.vals(fwd_vids);
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    if let Some(chosen) = opt.static_gamma_branch
        && let Some(&br_rid) = br_ids.get(chosen)
    {
        bind_region_params(fl, br_rid, &fwd_vals);
        return match lower_region_outcome(fl, br_rid, in_tail)? {
            RegionOutcome::TailJumped => Ok(RegionOutcome::TailJumped),
            RegionOutcome::Value(res) => Ok(RegionOutcome::Value(
                res.into_iter()
                    .zip(out_reprs)
                    .map(|(v, r)| convert_repr(&mut fl.builder, v, r))
                    .collect(),
            )),
        };
    }
    if br_ids.len() == 2
        && let Some(res) = crate::match_gen::try_emit_gamma_switch_chain(
            fl, sel_vid, fwd_vids, br_ids[0], br_ids[1], outputs, &out_reprs, in_tail,
        )?
    {
        return Ok(res);
    }

    if let Some(sel_res) = ssa_theta_fast_loop::ssa_min_reassoc::try_emit_reassoc_min_gamma(
        fl, sel_vid, &br_ids, fwd_vids, &out_reprs,
    ) {
        return Ok(RegionOutcome::Value(vec![sel_res]));
    }
    if let Some(sel_res) = crate::ssa_flat_else::try_emit_select_gamma(
        fl, sel_vid, &br_ids, fwd_vids, &fwd_vals, &out_reprs,
    )? {
        return Ok(RegionOutcome::Value(vec![sel_res]));
    }

    let mut merge_blk: Option<Block> = None;
    let Some(sel_i64) = lower_gamma_selector(
        fl,
        gamma_nid,
        sel_vid,
        &fwd_vals,
        &out_reprs,
        &mut merge_blk,
    ) else {
        return finish_lazy_merge(&mut fl.builder, merge_blk, &out_reprs);
    };

    let br_blocks: Vec<Block> = br_ids.iter().map(|_| fl.builder.create_block()).collect();
    if br_blocks.len() == 2 {
        let zero = fl.builder.ins().iconst(types::I64, 0);
        let is_one = fl.builder.ins().icmp(IntCC::NotEqual, sel_i64, zero);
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
        bind_region_params(fl, br_rid, &fwd_vals);
        if let RegionOutcome::Value(res) = lower_region_outcome(fl, br_rid, in_tail)? {
            jump_to_lazy_merge(&mut fl.builder, &mut merge_blk, &res, &out_reprs);
        }
    }

    finish_lazy_merge(&mut fl.builder, merge_blk, &out_reprs)
}

/// Lowers `NodeKind::Theta` using SSA loop-header and exit block parameters.
pub fn emit_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    if let Some(res) =
        crate::ssa_theta_dispatch::try_emit_state_machine_theta(fl, body, inputs, outputs)?
    {
        return Ok(res);
    }
    let z = fl.mctx.zir;
    let bp = z
        .regions
        .get(body)
        .map_or_else(Vec::new, |r| r.params.clone());
    let preprs: Vec<ValRepr> = bp.iter().map(|&p| fl.mctx.opt.repr(p)).collect();
    let oreprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let mut iv = fl.vals(inputs);
    let fp_scope = crate::ssa_o15b_push::setup_theta_prealloc(fl, body, inputs, &bp, &mut iv);
    let pp_scope = pp::enter_outer_pingpong(fl, body, &bp);
    let licm_arr = crate::ssa_flat_licm::hoist_theta_flat_arrays(fl, body);
    let mut_licm = crate::ssa_flat_mut_licm::hoist_theta_mut_flat_headers(fl, body, &bp, &iv);
    let mut licm = hoist_theta_flat_headers(fl, body, &bp, inputs, &iv);
    let (header_blk, exit_blk) = (fl.builder.create_block(), fl.builder.create_block());
    append_merge_params(&mut fl.builder, header_blk, &preprs);
    append_merge_params(&mut fl.builder, exit_blk, &oreprs);
    ssa_theta_fast_loop::emit_theta_entry_or_fast_path(
        fl, nid, body, &bp, &iv, &preprs, &oreprs, header_blk, exit_blk,
    )?;
    fl.builder.switch_to_block(header_blk);
    let carried = unpack_block_results(&fl.builder, header_blk, &preprs)?;
    licm.bind_carried(fl, &carried);
    for (&pvid, val) in bp.iter().zip(carried) {
        fl.set_val(pvid, val);
    }
    fl.mctx
        .ext
        .active_frame_slots
        .init_scope_slots(&mut fl.builder, body);
    fl.mctx.ext.theta_depth += 1;
    let body_res = crate::ssa_gen::try_lower_theta_gen(fl, body, &bp)
        .map_or_else(|| lower_region(fl, body), Ok);
    fl.mctx.ext.theta_depth -= 1;
    mut_licm.restore(fl);
    licm.restore(fl);
    crate::ssa_o15b_push::restore_theta_scopes(fl, licm_arr, fp_scope);
    let body_res = body_res?;
    let (&cond_val, next_carried) =
        crate::need(body_res.split_first(), "theta missing continue pred")?;
    let cond_val = ssa_lower_par_bool::mask_theta_cond_for_cancel(fl, cond_val);
    pp_scope.recycle_prev_before_backedge(fl);
    emit_theta_branch_with_fuel(
        fl,
        body,
        cond_val,
        next_carried,
        &bp,
        &preprs,
        &oreprs,
        header_blk,
        exit_blk,
    )?;
    fl.builder.seal_block(header_blk);
    fl.builder.switch_to_block(exit_blk);
    fl.builder.seal_block(exit_blk);
    pp_scope.finish_on_exit(fl);
    unpack_block_results(&fl.builder, exit_blk, &oreprs)
}

/// Lowers `NodeKind::ElseHandle` with atom-tag dispatch to handler arms or `default_arm`.
pub fn emit_else_handle<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    parent_rid: RegionId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    emit_else_handle_outcome(
        fl,
        parent_rid,
        body,
        arms,
        default_arm,
        inputs,
        outputs,
        false,
    )
    .map(RegionOutcome::into_values)
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle outcome lowering threads body, arms, inputs, outputs, and tail flag"
)]
pub(crate) fn emit_else_handle_outcome<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    parent_rid: RegionId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    outputs: &[ValueId],
    in_tail: bool,
) -> Result<RegionOutcome, CodegenError> {
    let fwd_vals = fl.vals(inputs);
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let arm_list = fl.mctx.zir.else_arms(arms).unwrap_or(&[]).to_vec();

    let fused = try_emit_fused_else_flat_op(fl, body, &fwd_vals, outputs, &out_reprs)?;
    let (merge_blk, bt, bp, body_res, fused_cold) = match fused {
        Some(FusedElse::Direct(v)) => return Ok(RegionOutcome::Value(vec![v])),
        Some(FusedElse::Guarded(m, t, p)) => (m, t, p, vec![SsaVal::Word(t, p)], true),
        None => {
            bind_region_params(fl, body, &fwd_vals);
            let res = lower_region(fl, body)?;
            let first_val = res.first().copied().unwrap_or(SsaVal::Unit);
            if !matches!(
                first_val.repr(),
                ValRepr::BoxedWord | ValRepr::UnboxedAtom | ValRepr::NichedPtr(_)
            ) {
                let vals = res
                    .into_iter()
                    .zip(out_reprs)
                    .map(|(v, r)| convert_repr(&mut fl.builder, v, r))
                    .collect();
                return Ok(RegionOutcome::Value(vals));
            }
            let (t, p) = box_to_word(&mut fl.builder, first_val);
            let mb = fl.builder.create_block();
            append_merge_params(&mut fl.builder, mb, &out_reprs);
            (mb, t, p, res, false)
        }
    };

    let dispatch_blk = fl.builder.create_block();
    fl.builder.set_cold_block(dispatch_blk);
    fl.builder.append_block_param(dispatch_blk, types::I64);
    let ok_blk = fl.builder.create_block();
    crate::ssa_restitute::emit_else_fast_atom_check(fl, bt, bp, ok_blk, dispatch_blk, fused_cold);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    jump_with_results(&mut fl.builder, merge_blk, &body_res, &out_reprs);

    fl.builder.switch_to_block(dispatch_blk);
    fl.builder.seal_block(dispatch_blk);
    let atom_id_val = fl.builder.block_params(dispatch_blk)[0];
    let ectx = ElseCtx {
        parent_rid,
        body,
        atom_id_val,
        caught: (bt, bp),
        fwd_vals: &fwd_vals,
        body_res: &body_res,
        merge_blk,
        out_reprs: &out_reprs,
        in_tail,
    };
    emit_else_dispatch(fl, &arm_list, default_arm, &ectx)?;

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    Ok(RegionOutcome::Value(unpack_block_results(
        &fl.builder,
        merge_blk,
        &out_reprs,
    )?))
}

struct ElseCtx<'a> {
    parent_rid: RegionId,
    body: RegionId,
    atom_id_val: Value,
    caught: (Value, Value),
    fwd_vals: &'a [SsaVal],
    body_res: &'a [SsaVal],
    merge_blk: Block,
    out_reprs: &'a [ValRepr],
    in_tail: bool,
}

fn emit_else_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arm_list: &[zed_zir::ElseArm],
    default_arm: Option<RegionId>,
    ectx: &ElseCtx<'_>,
) -> Result<(), CodegenError> {
    if arm_list.len() >= 3 {
        emit_else_switch(fl, arm_list, ectx)?;
    } else {
        for arm in arm_list {
            let hit_blk = fl.builder.create_block();
            let next_blk = fl.builder.create_block();
            fl.builder.set_cold_block(hit_blk);
            fl.builder.set_cold_block(next_blk);
            let target_id = fl.builder.ins().iconst(types::I64, i64::from(arm.atom.0));
            let matches = fl
                .builder
                .ins()
                .icmp(IntCC::Equal, ectx.atom_id_val, target_id);
            fl.builder.ins().brif(matches, hit_blk, &[], next_blk, &[]);

            fl.builder.switch_to_block(hit_blk);
            fl.builder.seal_block(hit_blk);
            emit_else_arm(fl, arm.handler, ectx)?;

            fl.builder.switch_to_block(next_blk);
            fl.builder.seal_block(next_blk);
        }
    }

    if let Some(def_rid) = default_arm {
        emit_else_arm(fl, def_rid, ectx)?;
    } else {
        emit_else_unhandled_drops(fl, ectx.parent_rid, ectx.body, ectx.atom_id_val);
        jump_with_results(
            &mut fl.builder,
            ectx.merge_blk,
            ectx.body_res,
            ectx.out_reprs,
        );
    }
    Ok(())
}

fn emit_else_switch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arm_list: &[zed_zir::ElseArm],
    ectx: &ElseCtx<'_>,
) -> Result<(), CodegenError> {
    let mut key_map: std::collections::BTreeMap<i64, Block> = std::collections::BTreeMap::new();
    let mut arm_blocks: Vec<(Block, RegionId)> = Vec::with_capacity(arm_list.len());
    for arm in arm_list {
        if let std::collections::btree_map::Entry::Vacant(slot) =
            key_map.entry(i64::from(arm.atom.0))
        {
            let blk = fl.builder.create_block();
            slot.insert(blk);
            arm_blocks.push((blk, arm.handler));
        }
    }
    let default_blk = fl.builder.create_block();
    let cases: Vec<(i64, Block)> = key_map.into_iter().collect();
    crate::match_gen::emit_switch_dispatch(&mut fl.builder, ectx.atom_id_val, &cases, default_blk);
    for (blk, handler) in arm_blocks {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        emit_else_arm(fl, handler, ectx)?;
    }
    fl.builder.switch_to_block(default_blk);
    fl.builder.seal_block(default_blk);
    Ok(())
}

fn emit_else_arm<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    handler: RegionId,
    ectx: &ElseCtx<'_>,
) -> Result<(), CodegenError> {
    let released =
        release_untracked_handler_atom(fl, ectx.body, handler, ectx.caught.0, ectx.caught.1);
    release_discarded_else_body_results(fl, ectx.body, handler, ectx.body_res);
    let first = if released {
        SsaVal::Atom(ectx.atom_id_val)
    } else {
        SsaVal::Word(ectx.caught.0, ectx.caught.1)
    };
    let mut args = Vec::with_capacity(ectx.fwd_vals.len() + 1);
    args.push(first);
    args.extend_from_slice(ectx.fwd_vals);
    bind_region_params(fl, handler, &args);
    if let RegionOutcome::Value(hres) = lower_region_outcome(fl, handler, ectx.in_tail)? {
        jump_with_results(&mut fl.builder, ectx.merge_blk, &hres, ectx.out_reprs);
    }
    Ok(())
}

fn release_untracked_handler_atom<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    handler: RegionId,
    bt: Value,
    bp: Value,
) -> bool {
    let zir = fl.mctx.zir;
    let p0 = zir
        .regions
        .get(handler)
        .and_then(|r| r.params.first().copied());
    let untracked = p0
        .and_then(|v| zir.edge_fact(v))
        .is_some_and(|f| !f.needs_rc());
    if untracked {
        let bv = zir
            .regions
            .get(body)
            .and_then(|r| r.results.first().copied());
        let atomic = fl.mctx.share.is_region_parallel(handler)
            || bv.is_some_and(|v| fl.mctx.share.is_atomic(zir, v));
        let sym = fl.mctx.share.rc_dec_for_flag(&fl.mctx.rt, atomic);
        let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder.ins().call(dec, &[fl.ctx_val, bt, bp]);
    }
    untracked
}

/// Lowers `ApplyTarget::Direct(fid)` using the callee's specialized SSA signature
/// (or companion `zed_fn_{fid}_rest` when §2.4.1 restitution is active at `nid`).
pub fn emit_direct_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    match crate::intrinsics_emit::try_emit_intrinsic_apply(fl, nid, fid, inputs, outputs)? {
        Some(res) => Ok(res),
        None => emit_direct_apply_call(fl, nid, fid, inputs, outputs),
    }
}

pub(crate) fn emit_direct_apply_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let fmeta = *crate::need(fl.mctx.funcs.get(fid), "missing func meta")?;
    let reg = crate::need(fl.mctx.zir.regions.get(fmeta.body), "missing func body")?;
    let opt = fl.mctx.opt;
    let p_reprs: Vec<ValRepr> = reg.params.iter().map(|&p| opt.repr(p)).collect();
    let scalar_spec = fl.mctx.ext.scalar.plan.get(fid);
    let r_reprs = sr::call_result_reprs(scalar_spec, reg, opt);
    let mut call_args = vec![fl.ctx_val];
    for (&inp, &prepr) in inputs.iter().zip(p_reprs.iter()) {
        let v = fl.val(inp);
        convert_repr(&mut fl.builder, v, prepr).push_values(&mut call_args);
    }
    let raw_res = emit_direct_call_or_fueled(fl, nid, fid, fmeta, inputs, call_args, &r_reprs)?;
    let out = sr::bind_direct_call_outputs(fl, scalar_spec, outputs, &r_reprs, &raw_res)?;
    emit_extra_callee_tag_drops(fl, nid, inputs, &out);
    Ok(out)
}
