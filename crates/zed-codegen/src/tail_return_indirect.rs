//! Direct-argument `CallConv::Tail` indirect closure calls (`call_indirect` and
//! `return_call_indirect`), zero-alloc call-site arity verification, and C-ABI
//! closure adapter emission (`R2-04` `tail-codegen`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{NodeId, RcOp, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{
    ValRepr, box_to_word, closure_tail_sig, closure_trampoline_sig, unbox_from_word,
};
use crate::closure_gen::LambdaMeta;
use crate::ssa_ctrl_branch::emit_drop_args;
use crate::ssa_entry::emit_rc_ops;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_share::{emit_node_promotions, emit_region_exit_promotions};
use crate::tail_call::value_needs_rc;
use crate::tail_lower::RegionOutcome;
use crate::tail_lower::tail_return_call::{
    compute_transfer_owned_flag, finish_caller_tail_cleanup, snapshot_tail_cleanup,
};

pub(crate) use crate::closure_gen_entry::emit_direct_word_drops;

/// Drops direct SSA `(tag, payload)` words using each argument's `SharePlan` RC symbol.
pub(crate) fn emit_direct_arg_drops<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arg_vids: &[ValueId],
    arg_words: &[(Value, Value)],
) {
    for (&vid, &(wt, wp)) in arg_vids.iter().zip(arg_words.iter()) {
        if value_needs_rc(fl.mctx.zir, vid) {
            let dec_sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, vid);
            let dec = fl.mctx.clif.declare_func_in_func(dec_sym, fl.builder.func);
            fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
        }
    }
}

/// Emits `if clo_owned != 0 { dec_rc(ctx, ct, cp); }`.
pub(crate) fn emit_conditional_clo_drop<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    ct: Value,
    cp: Value,
    clo_owned: Value,
    use_atomic: bool,
) {
    let drop_blk = builder.create_block();
    let cont_blk = builder.create_block();
    builder.ins().brif(clo_owned, drop_blk, &[], cont_blk, &[]);
    builder.switch_to_block(drop_blk);
    builder.seal_block(drop_blk);
    let dec_sym = mctx.share.rc_dec_for_flag(&mctx.rt, use_atomic);
    let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
    builder.ins().call(dec, &[ctx_val, ct, cp]);
    builder.ins().jump(cont_blk, &[]);
    builder.switch_to_block(cont_blk);
    builder.seal_block(cont_blk);
}

/// Defines the thin SystemV/C-ABI adapter `zed_lam_{nid}_c(ctx, ct, cp, args_ptr, args_len)`
/// that forwards to `zed_lam_{nid}` (`CallConv::Tail`) with `clo_owned = 0` so runtime
/// collection shims (`invoke_closure_borrowed`) invoke compiled closures cleanly.
pub(crate) fn emit_c_closure_wrapper<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: LambdaMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = closure_trampoline_sig(mctx.clif);
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let params = builder.block_params(entry).to_vec();
        let (ctx_val, clo_t, clo_p, args_ptr, args_len) =
            (params[0], params[1], params[2], params[3], params[4]);
        let ok = builder
            .ins()
            .icmp_imm_s(IntCC::Equal, args_len, i64::from(meta.param_count));
        let (ok_blk, bad_blk) = (builder.create_block(), builder.create_block());
        builder.ins().brif(ok, ok_blk, &[], bad_blk, &[]);

        builder.switch_to_block(bad_blk);
        builder.seal_block(bad_blk);
        emit_drop_args(mctx, &mut builder, ctx_val, args_ptr, args_len, false);
        let et = builder.ins().iconst(types::I64, tag::ATOM as i64);
        let ep = builder
            .ins()
            .iconst(types::I64, i64::from(mctx.atoms.arity_mismatch));
        builder.ins().return_(&[et, ep]);

        builder.switch_to_block(ok_blk);
        builder.seal_block(ok_blk);
        let clo_owned = builder.ins().iconst(types::I8, 0);
        let mut call_args = Vec::with_capacity(4 + (meta.param_count as usize) * 2);
        call_args.extend_from_slice(&[ctx_val, clo_t, clo_p, clo_owned]);
        let mf = MachMemFlags::trusted();
        for idx in 0..(meta.param_count as usize) {
            let off = (idx * 16) as i32;
            call_args.push(builder.ins().load(types::I64, mf, args_ptr, off));
            call_args.push(builder.ins().load(types::I64, mf, args_ptr, off + 8));
        }
        let target_ref = mctx.clif.declare_func_in_func(meta.clif_id, builder.func);
        let call = builder.ins().call(target_ref, &call_args);
        let res = builder.inst_results(call).to_vec();
        builder.ins().return_(&[res[0], res[1]]);
        builder.finalize(target_cfg);
    }
    mctx.clif.define_function(meta.c_clif_id, &mut ctx)?;
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

/// Lowers non-tail `ApplyTarget::Indirect` via zero-alloc arity check + direct-arg
/// `CallConv::Tail` `call_indirect`.
pub fn emit_indirect_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<crate::abi_map::SsaVal, CodegenError> {
    let (&clo_vid, arg_vids) = crate::need(inputs.split_first(), "indirect apply missing callee")?;
    let clo_val = fl.val(clo_vid);
    let (ct, cp) = box_to_word(&mut fl.builder, clo_val);
    let arg_vals = fl.vals(arg_vids);
    let arg_words: Vec<(Value, Value)> = arg_vals
        .iter()
        .map(|&v| box_to_word(&mut fl.builder, v))
        .collect();

    let fn_ptr_callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.closure_fn_ptr, fl.builder.func);
    let fn_ptr_call = fl.builder.ins().call(fn_ptr_callee, &[fl.ctx_val, ct, cp]);
    let fn_ptr = fl.builder.inst_results(fn_ptr_call)[0];
    let is_valid = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, fn_ptr, 0);

    let (arity_blk, bad_blk, merge_blk) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder
        .ins()
        .brif(is_valid, arity_blk, &[], bad_blk, &[]);

    fl.builder.switch_to_block(arity_blk);
    fl.builder.seal_block(arity_blk);
    emit_indirect_arity_and_call(fl, fn_ptr, (ct, cp), arg_vids, &arg_words, merge_blk);

    fl.builder.switch_to_block(bad_blk);
    fl.builder.seal_block(bad_blk);
    emit_indirect_bad_callee(fl, clo_vid, ct, cp, arg_vids, &arg_words, merge_blk);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let mparams = fl.builder.block_params(merge_blk);
    let (mt, mp) = (mparams[0], mparams[1]);
    let res = unbox_from_word(&mut fl.builder, out_repr, mt, mp);
    crate::ssa_lower_fuel::emit_post_non_scc_fuel_check(fl, nid, None, outputs, &[res]);
    Ok(res)
}

fn emit_indirect_arity_and_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fn_ptr: Value,
    clo: (Value, Value),
    arg_vids: &[ValueId],
    arg_words: &[(Value, Value)],
    merge_blk: Block,
) {
    let (ct, cp) = clo;
    let arity_raw = fl
        .builder
        .ins()
        .load(types::I16, MachMemFlags::trusted(), cp, 10);
    let arity = fl.builder.ins().uextend(types::I64, arity_raw);
    let arity_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, arity, arg_vids.len() as i64);

    let (call_blk, bad_arity_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder
        .ins()
        .brif(arity_ok, call_blk, &[], bad_arity_blk, &[]);

    fl.builder.switch_to_block(bad_arity_blk);
    fl.builder.seal_block(bad_arity_blk);
    emit_direct_arg_drops(fl, arg_vids, arg_words);
    let et = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.arity_mismatch));
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);

    fl.builder.switch_to_block(call_blk);
    fl.builder.seal_block(call_blk);
    let (tail_blk, c_blk) = crate::closure_gen::emit_split_closure_dispatch(fl, fn_ptr);
    fl.builder.switch_to_block(tail_blk);
    fl.builder.seal_block(tail_blk);
    let tail_fn = fl.builder.block_params(tail_blk)[0];
    let clo_owned = fl.builder.ins().iconst(types::I8, 0);
    let sig_ref = fl
        .builder
        .import_signature(closure_tail_sig(fl.mctx.clif, arg_vids.len()));
    let mut call_args = Vec::with_capacity(4 + arg_words.len() * 2);
    call_args.extend_from_slice(&[fl.ctx_val, ct, cp, clo_owned]);
    for &(at, ap) in arg_words {
        call_args.push(at);
        call_args.push(ap);
    }
    let icall = fl.builder.ins().call_indirect(sig_ref, tail_fn, &call_args);
    let ires = fl.builder.inst_results(icall);
    let (rt, rp) = (ires[0], ires[1]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    fl.builder.switch_to_block(c_blk);
    fl.builder.seal_block(c_blk);
    let c_fn = fl.builder.block_params(c_blk)[0];
    let (crt, crp) = crate::closure_gen::emit_c_abi_closure_call(fl, c_fn, (ct, cp), arg_words);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(crt), BlockArg::Value(crp)]);
}

fn emit_indirect_bad_callee<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    clo_vid: ValueId,
    ct: Value,
    cp: Value,
    arg_vids: &[ValueId],
    arg_words: &[(Value, Value)],
    merge_blk: Block,
) {
    emit_direct_arg_drops(fl, arg_vids, arg_words);
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, ct, cp]);
    let atom_id = fl.builder.inst_results(id_call)[0];
    let is_atom = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, atom_id, -1);

    let (atom_blk, tm_blk) = (fl.builder.create_block(), fl.builder.create_block());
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

/// Emits a zero-frame indirect closure Cranelift `return_call_indirect` with
/// zero-allocation call-site arity verification, full Perceus RC cleanup, and
/// `clo_owned: I8` ownership transfer.
pub(crate) fn emit_indirect_tail_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
    pre_ops: &[RcOp],
    inputs: &[ValueId],
) -> Result<RegionOutcome, CodegenError> {
    emit_rc_ops(fl, rid, pre_ops, None);
    emit_node_promotions(fl, nid);
    emit_region_exit_promotions(fl, rid);
    let (&clo_vid, arg_vids) = crate::need(inputs.split_first(), "indirect tail missing callee")?;
    let clo_val = fl.val(clo_vid);
    let (ct, cp) = box_to_word(&mut fl.builder, clo_val);
    let arg_words: Vec<_> = fl
        .vals(arg_vids)
        .into_iter()
        .map(|v| box_to_word(&mut fl.builder, v))
        .collect();
    let (caller_slots, needs_stack_guard, lambda_clo, mut cleanups) = snapshot_tail_cleanup(fl)?;
    let mut forwarded = vec![false; caller_slots.len()];
    let next_clo_owned = compute_transfer_owned_flag(
        fl,
        clo_vid,
        clo_val,
        &caller_slots,
        &mut forwarded,
        &mut cleanups,
    );
    finish_caller_tail_cleanup(fl, rid, &cleanups, &caller_slots, &forwarded, lambda_clo);
    if needs_stack_guard {
        let leave = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.stack_leave, fl.builder.func);
        fl.builder.ins().call(leave, &[fl.ctx_val]);
    }
    emit_indirect_tail_dispatch(fl, clo_vid, (ct, cp, next_clo_owned), arg_vids, &arg_words);
    Ok(RegionOutcome::TailJumped)
}

fn emit_indirect_tail_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    clo_vid: ValueId,
    clo: (Value, Value, Value),
    arg_vids: &[ValueId],
    arg_words: &[(Value, Value)],
) {
    let (ct, cp, next_clo_owned) = clo;
    let clo_atomic = fl.mctx.share.is_atomic(fl.mctx.zir, clo_vid);
    let fn_ptr_callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.closure_fn_ptr, fl.builder.func);
    let fn_ptr_call = fl.builder.ins().call(fn_ptr_callee, &[fl.ctx_val, ct, cp]);
    let fn_ptr = fl.builder.inst_results(fn_ptr_call)[0];
    let is_valid = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, fn_ptr, 0);

    let (arity_blk, bad_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder
        .ins()
        .brif(is_valid, arity_blk, &[], bad_blk, &[]);

    fl.builder.switch_to_block(bad_blk);
    fl.builder.seal_block(bad_blk);
    emit_indirect_tail_bad_callee(fl, clo_vid, clo, clo_atomic, arg_vids, arg_words);

    fl.builder.switch_to_block(arity_blk);
    fl.builder.seal_block(arity_blk);
    let arity_raw = fl
        .builder
        .ins()
        .load(types::I16, MachMemFlags::trusted(), cp, 10);
    let arity = fl.builder.ins().uextend(types::I64, arity_raw);
    let arity_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, arity, arg_vids.len() as i64);

    let (call_blk, bad_arity_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder
        .ins()
        .brif(arity_ok, call_blk, &[], bad_arity_blk, &[]);

    fl.builder.switch_to_block(bad_arity_blk);
    fl.builder.seal_block(bad_arity_blk);
    emit_indirect_tail_arity_err(fl, clo, clo_atomic, arg_vids, arg_words);

    fl.builder.switch_to_block(call_blk);
    fl.builder.seal_block(call_blk);
    let (tail_blk, c_blk) = crate::closure_gen::emit_split_closure_dispatch(fl, fn_ptr);
    fl.builder.switch_to_block(tail_blk);
    fl.builder.seal_block(tail_blk);
    let tail_fn = fl.builder.block_params(tail_blk)[0];
    let sig_ref = fl
        .builder
        .import_signature(closure_tail_sig(fl.mctx.clif, arg_vids.len()));
    let mut call_args = Vec::with_capacity(4 + arg_words.len() * 2);
    call_args.extend_from_slice(&[fl.ctx_val, ct, cp, next_clo_owned]);
    for &(at, ap) in arg_words {
        call_args.push(at);
        call_args.push(ap);
    }
    fl.builder
        .ins()
        .return_call_indirect(sig_ref, tail_fn, &call_args);
    fl.builder.switch_to_block(c_blk);
    fl.builder.seal_block(c_blk);
    let c_fn = fl.builder.block_params(c_blk)[0];
    let (crt, crp) = crate::closure_gen::emit_c_abi_closure_call(fl, c_fn, (ct, cp), arg_words);
    emit_conditional_clo_drop(
        fl.mctx,
        &mut fl.builder,
        fl.ctx_val,
        ct,
        cp,
        next_clo_owned,
        clo_atomic,
    );
    fl.builder.ins().return_(&[crt, crp]);
}

fn emit_drop_clo_and_return_atom<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (ct, cp, owned): (Value, Value, Value),
    clo_atomic: bool,
    atom_id: u32,
) {
    emit_conditional_clo_drop(
        fl.mctx,
        &mut fl.builder,
        fl.ctx_val,
        ct,
        cp,
        owned,
        clo_atomic,
    );
    let et = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = fl.builder.ins().iconst(types::I64, i64::from(atom_id));
    fl.builder.ins().return_(&[et, ep]);
}

fn emit_indirect_tail_arity_err<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_vids: &[ValueId],
    arg_words: &[(Value, Value)],
) {
    emit_direct_arg_drops(fl, arg_vids, arg_words);
    emit_drop_clo_and_return_atom(fl, clo, clo_atomic, fl.mctx.atoms.arity_mismatch);
}

fn emit_indirect_tail_bad_callee<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    clo_vid: ValueId,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_vids: &[ValueId],
    arg_words: &[(Value, Value)],
) {
    let (ct, cp, next_clo_owned) = clo;
    emit_direct_arg_drops(fl, arg_vids, arg_words);
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, ct, cp]);
    let atom_id = fl.builder.inst_results(id_call)[0];
    let is_atom = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, atom_id, -1);

    let (atom_blk, tm_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.ins().brif(is_atom, atom_blk, &[], tm_blk, &[]);

    fl.builder.switch_to_block(atom_blk);
    fl.builder.seal_block(atom_blk);
    let (inc_blk, ret_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder
        .ins()
        .brif(next_clo_owned, ret_blk, &[], inc_blk, &[]);
    fl.builder.switch_to_block(inc_blk);
    fl.builder.seal_block(inc_blk);
    let inc_sym = fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, clo_vid);
    let inc_fn = fl.mctx.clif.declare_func_in_func(inc_sym, fl.builder.func);
    fl.builder.ins().call(inc_fn, &[fl.ctx_val, ct, cp]);
    fl.builder.ins().jump(ret_blk, &[]);
    fl.builder.switch_to_block(ret_blk);
    fl.builder.seal_block(ret_blk);
    fl.builder.ins().return_(&[ct, cp]);

    fl.builder.switch_to_block(tm_blk);
    fl.builder.seal_block(tm_blk);
    emit_drop_clo_and_return_atom(fl, clo, clo_atomic, fl.mctx.atoms.type_mismatch);
}
