//! Stack-guard prologue and parameter/capture unpacking for `CallConv::Tail`
//! closure trampolines (`crate::closure_gen`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::ValueId;

use crate::abi_map::unbox_from_word;
use crate::closure_gen::LambdaMeta;
use crate::ssa_ctrl_branch::emit_lambda_param_tag_guard;
use crate::ssa_entry::{expected_word_tag, param_i64_bounds};
use crate::ssa_lower::{FuncValMap, LowerModuleCtx};
use crate::tail_lower::tail_return_indirect::emit_conditional_clo_drop;

/// Drops a slice of direct SSA `(tag, payload)` words without allocating a stack slot.
pub(crate) fn emit_direct_word_drops<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    words: &[(Value, Value)],
    use_atomic: bool,
) {
    if words.is_empty() {
        return;
    }
    let dec_sym = mctx.share.rc_dec_for_flag(&mctx.rt, use_atomic);
    let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
    for &(wt, wp) in words {
        builder.ins().call(dec, &[ctx_val, wt, wp]);
    }
}

pub(crate) fn emit_lambda_stack_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
    args_atomic: bool,
) {
    let (clo_t, clo_p, clo_owned) = clo;
    let enter_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.stack_enter, builder.func);
    let call = builder.ins().call(enter_fn, &[ctx_val]);
    let (st, sp) = {
        let r = builder.inst_results(call);
        (r[0], r[1])
    };
    let ok = builder.ins().icmp_imm_s(IntCC::Equal, st, tag::UNIT as i64);
    let is_cancel = builder.ins().icmp_imm_s(
        IntCC::Equal,
        sp,
        i64::from(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM),
    );
    let ovf_id = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.stack_overflow));
    let ret_p = builder.ins().select(is_cancel, sp, ovf_id);

    let (body_blk, fail_blk) = (builder.create_block(), builder.create_block());
    builder.ins().brif(ok, body_blk, &[], fail_blk, &[]);
    builder.switch_to_block(fail_blk);
    builder.seal_block(fail_blk);
    emit_direct_word_drops(mctx, builder, ctx_val, arg_words, args_atomic);
    emit_conditional_clo_drop(mctx, builder, ctx_val, clo_t, clo_p, clo_owned, clo_atomic);
    builder.ins().return_(&[st, ret_p]);
    builder.switch_to_block(body_blk);
    builder.seal_block(body_blk);
}

#[expect(
    clippy::too_many_arguments,
    reason = "unpacks direct-arg closure parameters with tag validation and captured environment slots into SSA registers"
)]
pub(crate) fn load_lambda_params<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: LambdaMeta,
    region_params: &[ValueId],
    needs_stack_guard: bool,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
) -> FuncValMap {
    let (clo_t, clo_p, _) = clo;
    let param_count = meta.param_count as usize;
    let mut val_map = mctx.take_val_map();
    let par_body = mctx.share.is_region_parallel(meta.body);
    for (idx, &pvid) in region_params.iter().enumerate() {
        let repr = mctx.opt.repr(pvid);
        let (wt, wp) = if idx < param_count {
            let (wt, wp) = arg_words[idx];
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
                    clo,
                    clo_atomic,
                    arg_words,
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
