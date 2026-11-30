//! Structured RVSDG control-flow (`Gamma`, `Theta`, `ElseHandle`), direct
//! call (`ApplyTarget::Direct`), and port-call SSA CFG lowering (`R1-08a`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, Type, Value, types};
use cranelift_module::Module;
use zed_zir::{FuncId, IdSpan, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::NodeOptInfo;
pub use crate::ssa_entry::emit_port_call;
use crate::ssa_lower::{FuncLowerCtx, lower_region};

pub(crate) fn bind_region_params<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    args: &[SsaVal],
) {
    let params = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.params.clone());
    for (idx, &pvid) in params.iter().enumerate() {
        let target = fl.mctx.opt.repr(pvid);
        let val = args.get(idx).copied().unwrap_or(SsaVal::Unit);
        let converted = convert_repr(&mut fl.builder, val, target);
        fl.set_val(pvid, converted);
    }
}

pub(crate) fn append_merge_params(
    builder: &mut cranelift_frontend::FunctionBuilder<'_>,
    blk: Block,
    reprs: &[ValRepr],
) {
    let mut tys: Vec<Type> = Vec::new();
    for &r in reprs {
        r.push_block_types(&mut tys);
    }
    for ty in tys {
        builder.append_block_param(blk, ty);
    }
}

pub(crate) fn jump_with_results(
    builder: &mut cranelift_frontend::FunctionBuilder<'_>,
    target: Block,
    vals: &[SsaVal],
    reprs: &[ValRepr],
) {
    let mut raw: Vec<Value> = Vec::new();
    for (idx, &r) in reprs.iter().enumerate() {
        let v = vals.get(idx).copied().unwrap_or(SsaVal::Unit);
        let conv = convert_repr(builder, v, r);
        conv.push_values(&mut raw);
    }
    let args: Vec<BlockArg> = raw.into_iter().map(BlockArg::Value).collect();
    builder.ins().jump(target, &args);
}

pub(crate) fn unpack_block_results(
    builder: &cranelift_frontend::FunctionBuilder<'_>,
    blk: Block,
    reprs: &[ValRepr],
) -> Result<Vec<SsaVal>, CodegenError> {
    let raw = builder.block_params(blk);
    let mut pos = 0;
    let mut out = Vec::with_capacity(reprs.len());
    for &r in reprs {
        out.push(SsaVal::from_slice(r, raw, &mut pos)?);
    }
    Ok(out)
}

/// Lowers `NodeKind::Gamma` into an SSA CFG with block-parameter merges, or
/// directly lowers the single live branch when `proof_opts` folded the selector.
pub fn emit_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
    opt: NodeOptInfo,
) -> Result<Vec<SsaVal>, CodegenError> {
    let br_ids = fl.mctx.zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let (&sel_vid, fwd_vids) = crate::need(inputs.split_first(), "gamma missing selector")?;
    let fwd_vals = fl.vals(fwd_vids);
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();

    if let Some(chosen) = opt.static_gamma_branch
        && let Some(&br_rid) = br_ids.get(chosen)
    {
        bind_region_params(fl, br_rid, &fwd_vals);
        let res = lower_region(fl, br_rid)?;
        return Ok(res
            .into_iter()
            .zip(out_reprs)
            .map(|(v, r)| convert_repr(&mut fl.builder, v, r))
            .collect());
    }

    if br_ids.len() == 2
        && fwd_vids.is_empty()
        && let Some(res) = crate::match_gen::try_emit_gamma_switch_chain(
            fl, sel_vid, br_ids[0], br_ids[1], outputs, &out_reprs,
        )?
    {
        return Ok(res);
    }

    let sel_i64 = selector_as_i64(fl, sel_vid);
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);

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
        let res = lower_region(fl, br_rid)?;
        jump_with_results(&mut fl.builder, merge_blk, &res, &out_reprs);
    }

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

fn selector_as_i64<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, sel_vid: ValueId) -> Value {
    match fl.val(sel_vid) {
        SsaVal::Bool(b) => fl.builder.ins().uextend(types::I64, b),
        SsaVal::I64(v) | SsaVal::Atom(v) | SsaVal::Word(_, v) => v,
        SsaVal::Unit | SsaVal::F64(_) => fl.builder.ins().iconst(types::I64, 0),
    }
}

/// Lowers structured tail-controlled loop `NodeKind::Theta` using SSA loop-header
/// and exit block parameters (zero stack spilling).
pub fn emit_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let body_params = fl
        .mctx
        .zir
        .regions
        .get(body)
        .map_or_else(Vec::new, |r| r.params.clone());
    let param_reprs: Vec<ValRepr> = body_params.iter().map(|&p| fl.mctx.opt.repr(p)).collect();
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();

    let init_vals = fl.vals(inputs);
    let header_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, header_blk, &param_reprs);
    jump_with_results(&mut fl.builder, header_blk, &init_vals, &param_reprs);

    fl.builder.switch_to_block(header_blk);
    let carried = unpack_block_results(&fl.builder, header_blk, &param_reprs)?;
    for (&pvid, val) in body_params.iter().zip(carried) {
        fl.set_val(pvid, val);
    }

    let body_res = lower_region(fl, body)?;
    let (&cond_val, next_carried) =
        crate::need(body_res.split_first(), "theta missing continue pred")?;
    let cond_i8 = match convert_repr(&mut fl.builder, cond_val, ValRepr::UnboxedBool) {
        SsaVal::Bool(b) => b,
        _ => fl.builder.ins().iconst(types::I8, 0),
    };

    let exit_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, exit_blk, &out_reprs);

    let mut back_raw = Vec::new();
    for (idx, &r) in param_reprs.iter().enumerate() {
        let v = next_carried.get(idx).copied().unwrap_or(SsaVal::Unit);
        convert_repr(&mut fl.builder, v, r).push_values(&mut back_raw);
    }
    let mut exit_raw = Vec::new();
    for (idx, &r) in out_reprs.iter().enumerate() {
        let v = next_carried.get(idx).copied().unwrap_or(SsaVal::Unit);
        convert_repr(&mut fl.builder, v, r).push_values(&mut exit_raw);
    }
    let back_args: Vec<BlockArg> = back_raw.into_iter().map(BlockArg::Value).collect();
    let exit_args: Vec<BlockArg> = exit_raw.into_iter().map(BlockArg::Value).collect();
    fl.builder
        .ins()
        .brif(cond_i8, header_blk, &back_args, exit_blk, &exit_args);
    fl.builder.seal_block(header_blk);

    fl.builder.switch_to_block(exit_blk);
    fl.builder.seal_block(exit_blk);
    unpack_block_results(&fl.builder, exit_blk, &out_reprs)
}

/// Lowers `NodeKind::ElseHandle` by evaluating `body`, inspecting whether its
/// result is a user/failure atom, and dispatching to the matching handler arm or
/// `default_arm` (passing the caught failure atom owned as `params[0]`).
pub fn emit_else_handle<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let fwd_vals = fl.vals(inputs);
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();

    bind_region_params(fl, body, &fwd_vals);
    let body_res = lower_region(fl, body)?;
    let first_val = body_res.first().copied().unwrap_or(SsaVal::Unit);

    if matches!(
        first_val.repr(),
        ValRepr::UnboxedUnit | ValRepr::UnboxedBool | ValRepr::UnboxedI64 | ValRepr::UnboxedF64
    ) {
        return Ok(body_res
            .into_iter()
            .zip(out_reprs)
            .map(|(v, r)| convert_repr(&mut fl.builder, v, r))
            .collect());
    }

    let arm_list = fl.mctx.zir.else_arms(arms).unwrap_or(&[]).to_vec();
    let (bt, bp) = box_to_word(&mut fl.builder, first_val);
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, bt, bp]);
    let atom_id_val = fl.builder.inst_results(id_call)[0];

    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);

    let neg1 = fl.builder.ins().iconst(types::I64, -1);
    let is_atom = fl.builder.ins().icmp(IntCC::NotEqual, atom_id_val, neg1);
    let dispatch_blk = fl.builder.create_block();
    let ok_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_atom, dispatch_blk, &[], ok_blk, &[]);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    jump_with_results(&mut fl.builder, merge_blk, &body_res, &out_reprs);

    fl.builder.switch_to_block(dispatch_blk);
    fl.builder.seal_block(dispatch_blk);
    emit_else_dispatch(
        fl,
        &arm_list,
        default_arm,
        atom_id_val,
        (bt, bp),
        &fwd_vals,
        &body_res,
        merge_blk,
        &out_reprs,
    )?;

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits ElseHandle atom-id dispatch chain into merge_blk"
)]
fn emit_else_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arm_list: &[zed_zir::ElseArm],
    default_arm: Option<RegionId>,
    atom_id_val: Value,
    caught: (Value, Value),
    fwd_vals: &[SsaVal],
    body_res: &[SsaVal],
    merge_blk: Block,
    out_reprs: &[ValRepr],
) -> Result<(), CodegenError> {
    let mut handler_args = Vec::with_capacity(fwd_vals.len() + 1);
    handler_args.push(SsaVal::Word(caught.0, caught.1));
    handler_args.extend_from_slice(fwd_vals);

    if arm_list.len() >= 3 {
        emit_else_switch(
            fl,
            arm_list,
            atom_id_val,
            caught,
            &handler_args,
            merge_blk,
            out_reprs,
        )?;
    } else {
        for arm in arm_list {
            let hit_blk = fl.builder.create_block();
            let next_blk = fl.builder.create_block();
            let target_id = fl.builder.ins().iconst(types::I64, i64::from(arm.atom.0));
            let matches = fl.builder.ins().icmp(IntCC::Equal, atom_id_val, target_id);
            fl.builder.ins().brif(matches, hit_blk, &[], next_blk, &[]);

            fl.builder.switch_to_block(hit_blk);
            fl.builder.seal_block(hit_blk);
            emit_else_arm(
                fl,
                arm.handler,
                caught,
                atom_id_val,
                &handler_args,
                merge_blk,
                out_reprs,
            )?;

            fl.builder.switch_to_block(next_blk);
            fl.builder.seal_block(next_blk);
        }
    }

    if let Some(def_rid) = default_arm {
        emit_else_arm(
            fl,
            def_rid,
            caught,
            atom_id_val,
            &handler_args,
            merge_blk,
            out_reprs,
        )?;
    } else {
        jump_with_results(&mut fl.builder, merge_blk, body_res, out_reprs);
    }
    Ok(())
}

fn emit_else_switch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arm_list: &[zed_zir::ElseArm],
    atom_id_val: Value,
    caught: (Value, Value),
    handler_args: &[SsaVal],
    merge_blk: Block,
    out_reprs: &[ValRepr],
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
    crate::match_gen::emit_switch_dispatch(&mut fl.builder, atom_id_val, &cases, default_blk);
    for (blk, handler) in arm_blocks {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        emit_else_arm(
            fl,
            handler,
            caught,
            atom_id_val,
            handler_args,
            merge_blk,
            out_reprs,
        )?;
    }
    fl.builder.switch_to_block(default_blk);
    fl.builder.seal_block(default_blk);
    Ok(())
}

fn emit_else_arm<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    handler: RegionId,
    caught: (Value, Value),
    atom_id_val: Value,
    handler_args: &[SsaVal],
    merge_blk: Block,
    out_reprs: &[ValRepr],
) -> Result<(), CodegenError> {
    let released = release_untracked_handler_atom(fl, handler, caught.0, caught.1);
    if released {
        let mut bare_args = handler_args.to_vec();
        if let Some(first) = bare_args.first_mut() {
            *first = SsaVal::Atom(atom_id_val);
        }
        bind_region_params(fl, handler, &bare_args);
    } else {
        bind_region_params(fl, handler, handler_args);
    }
    let hres = lower_region(fl, handler)?;
    jump_with_results(&mut fl.builder, merge_blk, &hres, out_reprs);
    Ok(())
}

fn release_untracked_handler_atom<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    handler: RegionId,
    bt: Value,
    bp: Value,
) -> bool {
    let untracked = fl
        .mctx
        .zir
        .regions
        .get(handler)
        .and_then(|r| r.params.first())
        .and_then(|&p0| fl.mctx.zir.edge_fact(p0))
        .is_some_and(|f| !f.needs_rc());
    if untracked {
        let dec = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
        fl.builder.ins().call(dec, &[fl.ctx_val, bt, bp]);
    }
    untracked
}

/// Lowers `ApplyTarget::Direct(fid)` using the callee's specialized SSA signature.
pub fn emit_direct_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let fmeta = *crate::need(fl.mctx.funcs.get(fid), "missing func meta")?;
    let callee_reg = crate::need(fl.mctx.zir.regions.get(fmeta.body), "missing func body")?;
    let param_reprs: Vec<ValRepr> = callee_reg
        .params
        .iter()
        .map(|&p| fl.mctx.opt.repr(p))
        .collect();
    let ret_reprs: Vec<ValRepr> = callee_reg
        .results
        .iter()
        .map(|&r| fl.mctx.opt.repr(r))
        .collect();

    let mut call_args = vec![fl.ctx_val];
    for (&inp, &prepr) in inputs.iter().zip(param_reprs.iter()) {
        let v = fl.val(inp);
        convert_repr(&mut fl.builder, v, prepr).push_values(&mut call_args);
    }

    let callee_ref = fl
        .mctx
        .clif
        .declare_func_in_func(fmeta.clif_id, fl.builder.func);
    let call = fl.builder.ins().call(callee_ref, &call_args);
    let raw_res = fl.builder.inst_results(call).to_vec();

    let mut pos = 0;
    let mut out = Vec::with_capacity(outputs.len());
    for (idx, &out_vid) in outputs.iter().enumerate() {
        let rr = ret_reprs.get(idx).copied().unwrap_or(ValRepr::BoxedWord);
        let raw_val = SsaVal::from_slice(rr, &raw_res, &mut pos)?;
        let want = fl.mctx.opt.repr(out_vid);
        out.push(convert_repr(&mut fl.builder, raw_val, want));
    }
    Ok(out)
}
