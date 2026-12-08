//! Inline Cranelift SSA lowering for [`zed_zir::NodeKind::ParBool`]:
//! - **`full_scan == true` (`@cryptosafe`):** Eager branch-free inline lowering.
//! - **`active_fuel.is_some()` (`@fuel`):** Sequential short-circuiting inline
//!   lowering inside the enclosing fueled worker so `Theta` back-edges,
//!   intra-SCC calls, `FrameCallable` stack slots, and Perceus `FuelRcLedger`
//!   early-exit unwinds remain active inside every operand (`R4-R10-U1`).
//! - **Pure unboxed-`Bool` output:** the same sequential short-circuit lowering
//!   for temporal `ParBool` nodes whose branches the taint analysis proved
//!   call-free, loop-free, and atom-free, keeping every operand in registers.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{IdSpan, ParBoolOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

pub(super) fn emit_par_bool_full_scan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: ParBoolOp,
    branches: IdSpan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<Vec<SsaVal>, CodegenError> {
    let br_ids = fl
        .mctx
        .zir
        .par_bool_branches(branches)
        .unwrap_or(&[])
        .to_vec();
    let fwd_vals = fl.vals(inputs);
    fl.rc_ledger.push_scope();
    let mut vals = Vec::with_capacity(br_ids.len());
    for &br in &br_ids {
        bind_region_params(fl, br, &fwd_vals);
        let res = lower_region(fl, br)?;
        let val = res.first().copied().unwrap_or(SsaVal::Unit);
        fl.rc_ledger.track_owned_word(val);
        vals.push(val);
    }
    if out_repr == ValRepr::UnboxedBool
        && vals.iter().all(|v| matches!(v, SsaVal::Bool(_)))
        && let Some(&SsaVal::Bool(first)) = vals.first()
    {
        fl.rc_ledger.pop_scope();
        let mut acc = first;
        for &v in &vals[1..] {
            if let SsaVal::Bool(b) = v {
                acc = match op {
                    ParBoolOp::And => fl.builder.ins().band(acc, b),
                    ParBoolOp::Or => fl.builder.ins().bor(acc, b),
                };
            }
        }
        return Ok(vec![SsaVal::Bool(acc)]);
    }
    let (words_ptr, words_len) = pack_words_to_slot(&mut fl.builder, &vals);
    let op_val = fl.builder.ins().iconst(types::I8, i64::from(op.to_tag()));
    let combine_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.par_bool_combine_full_scan, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(combine_fn, &[fl.ctx_val, op_val, words_ptr, words_len]);
    fl.rc_ledger.pop_scope();
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    Ok(vec![unbox_from_word(&mut fl.builder, out_repr, rt, rp)])
}

/// Lowers `NodeKind::ParBool` (`full_scan == false`) inline inside an active
/// `@fuel` worker (or for a pure unboxed-`Bool` output), short-circuiting
/// left-to-right on the absorbing boolean or any failure atom so zero heap
/// values cross lane boundaries while preserving exact `Theta` / intra-SCC fuel
/// accounting and Perceus unwind cleanup.
pub(super) fn emit_par_bool_fueled_short_circuit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: ParBoolOp,
    branches: IdSpan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<Vec<SsaVal>, CodegenError> {
    let br_ids = fl
        .mctx
        .zir
        .par_bool_branches(branches)
        .unwrap_or(&[])
        .to_vec();
    let (&last_br, init_brs) = crate::need(br_ids.split_last(), "empty par_bool branches")?;
    let fwd_vals = fl.vals(inputs);
    let out_reprs = [out_repr];
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);
    for &br in init_brs {
        bind_region_params(fl, br, &fwd_vals);
        let res = lower_region(fl, br)?;
        let raw_val = res.first().copied().unwrap_or(SsaVal::Unit);
        let next_blk = fl.builder.create_block();
        let keep_going = is_par_bool_non_absorbing(&mut fl.builder, op, raw_val);
        let out_val = convert_repr(&mut fl.builder, raw_val, out_repr);
        let mut raw_args = Vec::with_capacity(2);
        out_val.push_values(&mut raw_args);
        let merge_args: Vec<BlockArg> = raw_args.into_iter().map(BlockArg::Value).collect();
        fl.builder
            .ins()
            .brif(keep_going, next_blk, &[], merge_blk, &merge_args);
        fl.builder.switch_to_block(next_blk);
        fl.builder.seal_block(next_blk);
    }
    bind_region_params(fl, last_br, &fwd_vals);
    let last_res = lower_region(fl, last_br)?;
    let last_val = last_res.first().copied().unwrap_or(SsaVal::Unit);
    jump_with_results(&mut fl.builder, merge_blk, &[last_val], &out_reprs);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

fn is_par_bool_non_absorbing(
    builder: &mut FunctionBuilder<'_>,
    op: ParBoolOp,
    val: SsaVal,
) -> Value {
    match val {
        SsaVal::Bool(b) => match op {
            ParBoolOp::And => builder.ins().icmp_imm_s(IntCC::NotEqual, b, 0),
            ParBoolOp::Or => builder.ins().icmp_imm_s(IntCC::Equal, b, 0),
        },
        other => {
            let (wt, wp) = box_to_word(builder, other);
            let is_bool = builder.ins().icmp_imm_s(IntCC::Equal, wt, tag::BOOL as i64);
            let is_identity = match op {
                ParBoolOp::And => builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0),
                ParBoolOp::Or => builder.ins().icmp_imm_s(IntCC::Equal, wp, 0),
            };
            builder.ins().band(is_bool, is_identity)
        }
    }
}
