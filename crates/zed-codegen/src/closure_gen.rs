//! Closure environment packing, trampoline function generation, and indirect
//! `call_indirect` codegen (`R1-08a` `closure-gen`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, SourceLoc, StackSlotData, StackSlotKind, Value,
    types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, closure_trampoline_sig, unbox_from_word};
use crate::ssa_ctrl_branch::{emit_drop_args, emit_lambda_param_tag_guard};
use crate::ssa_entry::{expected_word_tag, param_i64_bounds};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx, lower_region};

/// Metadata for one discovered `NodeKind::Lambda` trampoline.
#[derive(Clone, Copy, Debug)]
pub struct LambdaMeta {
    /// Source `NodeKind::Lambda` node handle.
    pub node: NodeId,
    /// Lambda body region handle.
    pub body: RegionId,
    /// Formal call argument count (`body.params[0..param_count]`).
    pub param_count: u32,
    /// Captured environment slot count (`body.params[param_count..]`).
    pub capture_count: u32,
    /// Declared Cranelift trampoline function handle.
    pub clif_id: ClifFuncId,
}

/// Discovers and declares Cranelift trampoline functions for every `NodeKind::Lambda`
/// in `module` in deterministic node-ID order.
pub fn declare_lambdas<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
) -> Result<(Vec<LambdaMeta>, FastHashMap<NodeId, LambdaMeta>), CodegenError> {
    let sig = closure_trampoline_sig(clif);
    let mut list = Vec::new();
    let mut by_node = FastHashMap::default();
    for (nid, node) in zir.nodes.iter_enumerated() {
        if let NodeKind::Lambda {
            body, param_count, ..
        } = node.kind
        {
            let cap_count =
                u32::try_from(zir.node_inputs(nid).map_or(0, <[ValueId]>::len)).unwrap_or(u32::MAX);
            let name = format!("zed_lam_{}", nid.0);
            let clif_id = clif.declare_function(&name, Linkage::Local, &sig)?;
            let meta = LambdaMeta {
                node: nid,
                body,
                param_count,
                capture_count: cap_count,
                clif_id,
            };
            list.push(meta);
            by_node.insert(nid, meta);
        }
    }
    Ok((list, by_node))
}

/// Emits stack-packed `[Word; N]` storage for `vals` and returns `(ptr: I64, len: I64)`.
pub fn pack_words_to_slot(builder: &mut FunctionBuilder<'_>, vals: &[SsaVal]) -> (Value, Value) {
    let len = builder.ins().iconst(types::I64, vals.len() as i64);
    if vals.is_empty() {
        let null = builder.ins().iconst(types::I64, 0);
        return (null, len);
    }
    let byte_size = (vals.len() * 16) as u32;
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        byte_size,
        3,
    ));
    for (idx, &v) in vals.iter().enumerate() {
        let (t, p) = box_to_word(builder, v);
        let off = (idx * 16) as i32;
        builder.ins().stack_store(types::I64, t, slot, off);
        builder.ins().stack_store(types::I64, p, slot, off + 8);
    }
    let ptr = builder.ins().stack_addr(types::I64, slot, 0);
    (ptr, len)
}

/// Lowers `NodeKind::Lambda` by allocating a refcounted closure holding `captures`.
pub fn emit_lambda_alloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    captures: &[ValueId],
    reuse_from: Option<ValueId>,
) -> Result<SsaVal, CodegenError> {
    let meta = *crate::need(fl.mctx.lambdas.get(&nid), "missing lambda meta")?;
    let cap_vals = fl.vals(captures);
    let (cap_ptr, cap_len) = pack_words_to_slot(&mut fl.builder, &cap_vals);
    let func_ref = fl
        .mctx
        .clif
        .declare_func_in_func(meta.clif_id, fl.builder.func);
    let fn_addr = fl.builder.ins().func_addr(types::I64, func_ref);
    let arity = fl
        .builder
        .ins()
        .iconst(types::I16, i64::from(meta.param_count));

    let atoms_ptr = fl.atoms_ptr_val();
    let call = if let Some(old_vid) = reuse_from {
        let old_val = fl.val(old_vid);
        let (ot, op) = box_to_word(&mut fl.builder, old_val);
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.closure_reuse, fl.builder.func);
        fl.builder.ins().call(
            callee,
            &[
                fl.ctx_val, atoms_ptr, ot, op, fn_addr, arity, cap_ptr, cap_len,
            ],
        )
    } else {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.closure_new, fl.builder.func);
        fl.builder.ins().call(
            callee,
            &[fl.ctx_val, atoms_ptr, fn_addr, arity, cap_ptr, cap_len],
        )
    };
    let res = fl.builder.inst_results(call);
    Ok(SsaVal::Word(res[0], res[1]))
}

/// Lowers `ApplyTarget::Indirect` via `zed_rt_closure_fn_ptr` + Cranelift `call_indirect`.
pub fn emit_indirect_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let (&clo_vid, arg_vids) = crate::need(inputs.split_first(), "indirect apply missing callee")?;
    let clo_val = fl.val(clo_vid);
    let (ct, cp) = box_to_word(&mut fl.builder, clo_val);
    let arg_vals = fl.vals(arg_vids);
    let (args_ptr, args_len) = pack_words_to_slot(&mut fl.builder, &arg_vals);

    let fn_ptr_callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.closure_fn_ptr, fl.builder.func);
    let fn_ptr_call = fl.builder.ins().call(fn_ptr_callee, &[fl.ctx_val, ct, cp]);
    let fn_ptr = fl.builder.inst_results(fn_ptr_call)[0];

    let zero = fl.builder.ins().iconst(types::I64, 0);
    let is_valid = fl.builder.ins().icmp(IntCC::NotEqual, fn_ptr, zero);

    let call_blk = fl.builder.create_block();
    let bad_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(is_valid, call_blk, &[], bad_blk, &[]);

    fl.builder.switch_to_block(call_blk);
    fl.builder.seal_block(call_blk);
    let sig = closure_trampoline_sig(fl.mctx.clif);
    let sig_ref = fl.builder.import_signature(sig);
    let icall =
        fl.builder
            .ins()
            .call_indirect(sig_ref, fn_ptr, &[fl.ctx_val, ct, cp, args_ptr, args_len]);
    let ires = fl.builder.inst_results(icall);
    let (rt, rp) = (ires[0], ires[1]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(bad_blk);
    fl.builder.seal_block(bad_blk);
    emit_indirect_bad_callee(fl, clo_vid, ct, cp, args_ptr, args_len, merge_blk);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let mparams = fl.builder.block_params(merge_blk);
    let (mt, mp) = (mparams[0], mparams[1]);
    let res = unbox_from_word(&mut fl.builder, out_repr, mt, mp);
    crate::ssa_lower_fuel::emit_post_non_scc_fuel_check(fl, nid, None, outputs, &[res]);
    Ok(res)
}

fn emit_indirect_bad_callee<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    clo_vid: ValueId,
    ct: Value,
    cp: Value,
    args_ptr: Value,
    args_len: Value,
    merge_blk: Block,
) {
    let drop_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.drop_words, fl.builder.func);
    fl.builder
        .ins()
        .call(drop_fn, &[fl.ctx_val, args_ptr, args_len]);

    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, ct, cp]);
    let atom_id = fl.builder.inst_results(id_call)[0];
    let neg1 = fl.builder.ins().iconst(types::I64, -1);
    let is_atom = fl.builder.ins().icmp(IntCC::NotEqual, atom_id, neg1);

    let atom_blk = fl.builder.create_block();
    let tm_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_atom, atom_blk, &[], tm_blk, &[]);

    fl.builder.switch_to_block(atom_blk);
    fl.builder.seal_block(atom_blk);
    let inc_sym = fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, clo_vid);
    let inc_fn = fl.mctx.clif.declare_func_in_func(inc_sym, fl.builder.func);
    fl.builder.ins().call(inc_fn, &[fl.ctx_val, ct, cp]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(ct), BlockArg::Value(cp)]);

    fl.builder.switch_to_block(tm_blk);
    fl.builder.seal_block(tm_blk);
    let err_t = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let err_p = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.type_mismatch));
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(err_t), BlockArg::Value(err_p)]);
}

/// Defines the Cranelift trampoline function body for `meta`.
pub fn define_lambda_function<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: LambdaMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let region_params = crate::need(mctx.zir.regions.get(meta.body), "missing lambda region")?
        .params
        .clone();
    let needs_stack_guard = mctx.opt.region_has_calls(meta.body);
    let lam_span = mctx
        .zir
        .node_spans
        .get(meta.node.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(lam_span)
    } else {
        SourceLoc::default()
    };
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = closure_trampoline_sig(mctx.clif);

    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        builder.set_srcloc(init_loc);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let params = builder.block_params(entry).to_vec();
        let (ctx_val, clo_t, clo_p, args_ptr, args_len) =
            (params[0], params[1], params[2], params[3], params[4]);
        emit_lambda_arity_guard(
            mctx,
            &mut builder,
            meta.param_count,
            ctx_val,
            args_ptr,
            args_len,
        );
        if needs_stack_guard {
            emit_lambda_stack_guard(mctx, &mut builder, ctx_val, args_ptr, args_len);
        }
        let val_map = load_lambda_params(
            mctx,
            &mut builder,
            meta,
            &region_params,
            needs_stack_guard,
            ctx_val,
            (clo_t, clo_p),
            (args_ptr, args_len),
        );

        let fl = FuncLowerCtx {
            mctx,
            builder,
            ctx_val,
            val_map,
            tail_loop: None,
            restitute_mask: None,
            rc_ledger: crate::ssa_lower_fuel::ledger::FuelRcLedger::new(false),
        };
        finish_lambda_body(fl, meta.body, needs_stack_guard, target_cfg)?;
    }

    mctx.clif.define_function(meta.clif_id, &mut ctx)?;
    mctx.record_compiled_debug(
        meta.clif_id,
        format!("zed_lam_{}", meta.node.0),
        lam_span,
        &ctx,
    );
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

fn finish_lambda_body<M: Module>(
    mut fl: FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    needs_stack_guard: bool,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
) -> Result<(), CodegenError> {
    let res = lower_region(&mut fl, body);
    let results = match res {
        Ok(r) => r,
        Err(err) => {
            let val_map = fl.val_map;
            fl.mctx.return_val_map(val_map);
            return Err(err);
        }
    };
    if needs_stack_guard {
        let leave_fn = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.stack_leave, fl.builder.func);
        fl.builder.ins().call(leave_fn, &[fl.ctx_val]);
    }
    let ret_val = results.first().copied().unwrap_or(SsaVal::Unit);
    let (rt, rp) = box_to_word(&mut fl.builder, ret_val);
    fl.builder.ins().return_(&[rt, rp]);
    fl.builder.finalize(target_cfg);
    let val_map = fl.val_map;
    fl.mctx.return_val_map(val_map);
    Ok(())
}

fn emit_lambda_early_word<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    cond: Value,
    ret_word: (Value, Value),
    ctx_val: Value,
    args_ptr: Value,
    args_len: Value,
) {
    let body_blk = builder.create_block();
    let fail_blk = builder.create_block();
    builder.ins().brif(cond, body_blk, &[], fail_blk, &[]);
    builder.switch_to_block(fail_blk);
    builder.seal_block(fail_blk);
    emit_drop_args(mctx, builder, ctx_val, args_ptr, args_len, false);
    builder.ins().return_(&[ret_word.0, ret_word.1]);
    builder.switch_to_block(body_blk);
    builder.seal_block(body_blk);
}

fn emit_lambda_stack_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    args_ptr: Value,
    args_len: Value,
) {
    let enter_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.stack_enter, builder.func);
    let call = builder.ins().call(enter_fn, &[ctx_val]);
    let (st, sp) = {
        let r = builder.inst_results(call);
        (r[0], r[1])
    };
    let unit_tag = builder.ins().iconst(types::I64, tag::UNIT as i64);
    let ok = builder.ins().icmp(IntCC::Equal, st, unit_tag);
    let cancel_id = builder
        .ins()
        .iconst(types::I64, i64::from(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM));
    let is_cancel = builder.ins().icmp(IntCC::Equal, sp, cancel_id);
    let ovf_id = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.stack_overflow));
    let ret_p = builder.ins().select(is_cancel, sp, ovf_id);
    emit_lambda_early_word(mctx, builder, ok, (st, ret_p), ctx_val, args_ptr, args_len);
}

fn emit_lambda_arity_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    param_count: u32,
    ctx_val: Value,
    args_ptr: Value,
    args_len: Value,
) {
    let expected = builder.ins().iconst(types::I64, i64::from(param_count));
    let ok = builder.ins().icmp(IntCC::Equal, args_len, expected);
    let et = builder.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.arity_mismatch));
    emit_lambda_early_word(mctx, builder, ok, (et, ep), ctx_val, args_ptr, args_len);
}

#[expect(
    clippy::too_many_arguments,
    reason = "unpacks closure call args with tag validation and captured environment slots into SSA registers"
)]
fn load_lambda_params<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: LambdaMeta,
    region_params: &[ValueId],
    needs_stack_guard: bool,
    ctx_val: Value,
    clo: (Value, Value),
    args: (Value, Value),
) -> FuncValMap {
    let (clo_t, clo_p) = clo;
    let (args_ptr, args_len) = args;
    let param_count = meta.param_count as usize;
    let mut val_map = mctx.take_val_map();
    let mf = MachMemFlags::trusted();
    let par_body = mctx.share.is_region_parallel(meta.body);
    for (idx, &pvid) in region_params.iter().enumerate() {
        let repr = mctx.opt.repr(pvid);
        let (wt, wp) = if idx < param_count {
            let off = (idx * 16) as i32;
            let wt = builder.ins().load(types::I64, mf, args_ptr, off);
            let wp = builder.ins().load(types::I64, mf, args_ptr, off + 8);
            if let Some(want_tag) = expected_word_tag(repr) {
                let bounds = param_i64_bounds(mctx.zir, pvid, repr);
                let use_atomic = par_body || mctx.share.value_is_shared(pvid);
                emit_lambda_param_tag_guard(
                    mctx,
                    builder,
                    want_tag,
                    bounds,
                    needs_stack_guard,
                    use_atomic,
                    ctx_val,
                    args_ptr,
                    args_len,
                    wt,
                    wp,
                );
            }
            (wt, wp)
        } else {
            let cap_idx = builder.ins().iconst(types::I64, (idx - param_count) as i64);
            let cap_fn = mctx
                .clif
                .declare_func_in_func(mctx.rt.closure_capture, builder.func);
            let call = builder
                .ins()
                .call(cap_fn, &[ctx_val, clo_t, clo_p, cap_idx]);
            let res = builder.inst_results(call);
            (res[0], res[1])
        };
        val_map.insert(pvid, unbox_from_word(builder, repr, wt, wp));
    }
    val_map
}
