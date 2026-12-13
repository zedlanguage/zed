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

use zed_zir::PrimOp;

use crate::abi_map::SsaVal;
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

/// Emits an inline `tag::INT` fast path for `PrimOp::Add` / `PrimOp::Sub` when
/// at least one operand is a `BoxedWord` (e.g. unbounded `int[0..]`), falling
/// back coldly to `zed_jit_prim_binary` on non-inline tags or `i64` overflow.
pub(crate) fn try_emit_boxed_int_add_sub<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    lhs: SsaVal,
    rhs: SsaVal,
) -> Option<SsaVal> {
    if !matches!(op, PrimOp::Add | PrimOp::Sub) {
        return None;
    }
    let (ta_opt, pa, tb_opt, pb) = match (lhs, rhs) {
        (SsaVal::Word(ta, pa), SsaVal::I64(pb)) => (Some(ta), pa, None, pb),
        (SsaVal::I64(pa), SsaVal::Word(tb, pb)) => (None, pa, Some(tb), pb),
        (SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)) => (Some(ta), pa, Some(tb), pb),
        _ => return None,
    };
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let tag_ok = match (ta_opt, tb_opt) {
        (Some(ta), Some(tb)) => {
            let da = fl.builder.ins().bxor_imm_s(ta, tag::INT as i64);
            let db = fl.builder.ins().bxor_imm_s(tb, tag::INT as i64);
            let both = fl.builder.ins().bor(da, db);
            fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0)
        }
        (Some(t), None) | (None, Some(t)) => {
            fl.builder
                .ins()
                .icmp_imm_s(IntCC::Equal, t, tag::INT as i64)
        }
        (None, None) => return None,
    };
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let (res, of) = match op {
        PrimOp::Add => fl.builder.ins().sadd_overflow(pa, pb),
        _ => fl.builder.ins().ssub_overflow(pa, pb),
    };
    fl.builder.ins().brif(
        of,
        slow_blk,
        &[],
        merge_blk,
        &[BlockArg::Value(int_tag), BlockArg::Value(res)],
    );

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let at = ta_opt.unwrap_or(int_tag);
    let bt = tb_opt.unwrap_or(int_tag);
    let op_v = fl.builder.ins().iconst(types::I32, i64::from(opcode));
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.prim_binary, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, op_v, atoms_ptr, at, pa, bt, pb]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(SsaVal::Word(ps[0], ps[1]))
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
