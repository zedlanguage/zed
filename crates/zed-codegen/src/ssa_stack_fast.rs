//! Inline fast paths for [`zed_rt::StackGuard`] enter/leave on `*mut RtContext`.
//!
//! `RtContext` is `#[repr(C)]` with `stack: StackGuard` at offset `0`. When no
//! `CancelToken` is installed, `fast_limit == limit`, so `stack_enter` updates
//! `depth` and `peak` in place without a C-ABI call; when a `CancelToken` is
//! installed, `fast_limit == 0`, forcing the cold `zed_rt_stack_enter` path so
//! cooperative cancellation checks remain exact.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{RC_COUNT_MASK, tag};

use crate::ssa_flat_vec::FLAT_RC_OFF;

use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};

/// Byte offset of `StackGuard::depth` (`u32`) inside `RtContext`.
const STACK_DEPTH_OFF: i32 = zed_rt::stack::STACK_DEPTH_OFF as i32;
/// Byte offset of `StackGuard::fast_limit` (`u32`) inside `RtContext`.
const STACK_FAST_LIMIT_OFF: i32 = zed_rt::stack::STACK_FAST_LIMIT_OFF as i32;
/// Byte offset of `StackGuard::peak` (`u32`) inside `RtContext`.
const STACK_PEAK_OFF: i32 = zed_rt::stack::STACK_PEAK_OFF as i32;

/// Emits an inline `stack_enter` fast path (`depth < fast_limit`) with a cold
/// fallback to `zed_rt_stack_enter`. Returns `(body_blk, ovf_blk)` where
/// `ovf_blk` takes two `I64` block parameters `(err_tag, err_payload)`.
pub(crate) fn emit_stack_enter_fast<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
) -> (Block, Block) {
    let mf = MachMemFlags::trusted();
    let depth = builder.ins().load(types::I32, mf, ctx_val, STACK_DEPTH_OFF);
    let fast_lim = builder
        .ins()
        .load(types::I32, mf, ctx_val, STACK_FAST_LIMIT_OFF);
    let fast_ok = builder.ins().icmp(IntCC::UnsignedLessThan, depth, fast_lim);
    let fast_blk = builder.create_block();
    let slow_blk = builder.create_block();
    let body_blk = builder.create_block();
    let ovf_blk = builder.create_block();
    builder.set_cold_block(slow_blk);
    builder.set_cold_block(ovf_blk);
    builder.append_block_param(ovf_blk, types::I64);
    builder.append_block_param(ovf_blk, types::I64);
    builder.ins().brif(fast_ok, fast_blk, &[], slow_blk, &[]);

    builder.switch_to_block(fast_blk);
    builder.seal_block(fast_blk);
    let next = builder.ins().iadd_imm_s(depth, 1);
    builder.ins().store(mf, next, ctx_val, STACK_DEPTH_OFF);
    let peak = builder.ins().load(types::I32, mf, ctx_val, STACK_PEAK_OFF);
    let gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, next, peak);
    let new_peak = builder.ins().select(gt, next, peak);
    builder.ins().store(mf, new_peak, ctx_val, STACK_PEAK_OFF);
    builder.ins().jump(body_blk, &[]);

    builder.switch_to_block(slow_blk);
    builder.seal_block(slow_blk);
    let enter_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.stack_enter, builder.func);
    let call = builder.ins().call(enter_fn, &[ctx_val]);
    let (st, sp) = {
        let r = builder.inst_results(call);
        (r[0], r[1])
    };
    let ok = builder.ins().icmp_imm_s(IntCC::Equal, st, tag::UNIT as i64);
    builder.ins().brif(
        ok,
        body_blk,
        &[],
        ovf_blk,
        &[BlockArg::Value(st), BlockArg::Value(sp)],
    );
    (body_blk, ovf_blk)
}

/// Emits a branchless inline `StackGuard::leave()` (`depth = depth.saturating_sub(1)`).
pub(crate) fn emit_stack_leave_inline(builder: &mut FunctionBuilder<'_>, ctx_val: Value) {
    let mf = MachMemFlags::trusted();
    let depth = builder.ins().load(types::I32, mf, ctx_val, STACK_DEPTH_OFF);
    let nonzero = builder.ins().icmp_imm_s(IntCC::NotEqual, depth, 0);
    let dec = builder.ins().iadd_imm_s(depth, -1);
    let next = builder.ins().select(nonzero, dec, depth);
    builder.ins().store(mf, next, ctx_val, STACK_DEPTH_OFF);
}

/// Emits an inline non-atomic RC increment for a loaded tuple element `(et, ep)`
/// jumping to `merge_blk(et, ep)`, with a cold fallback to `zed_jit_inc_rc`.
pub(crate) fn emit_tuple_elem_inc_rc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mf: MachMemFlags,
    et: Value,
    ep: Value,
    merge_blk: cranelift_codegen::ir::Block,
) {
    let inc_blk = fl.builder.create_block();
    let slow_inc = fl.builder.create_block();
    fl.builder.set_cold_block(slow_inc);
    let e_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, et, tag::HEAP_PTR as i64);
    fl.builder.ins().brif(
        e_heap,
        inc_blk,
        &[],
        merge_blk,
        &[BlockArg::Value(et), BlockArg::Value(ep)],
    );

    fl.builder.switch_to_block(inc_blk);
    fl.builder.seal_block(inc_blk);
    let rc = fl.builder.ins().load(types::I64, mf, ep, FLAT_RC_OFF);
    let shifted = fl.builder.ins().iadd_imm_s(rc, -1);
    let can_fast_inc =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedLessThan, shifted, (RC_COUNT_MASK - 1) as i64);
    let do_inc = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(can_fast_inc, do_inc, &[], slow_inc, &[]);
    fl.builder.switch_to_block(do_inc);
    fl.builder.seal_block(do_inc);
    let rc1 = fl.builder.ins().iadd_imm_s(rc, 1);
    fl.builder.ins().store(mf, rc1, ep, FLAT_RC_OFF);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);

    fl.builder.switch_to_block(slow_inc);
    fl.builder.seal_block(slow_inc);
    let inc_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
    fl.builder.ins().call(inc_fn, &[fl.ctx_val, et, ep]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);
}
