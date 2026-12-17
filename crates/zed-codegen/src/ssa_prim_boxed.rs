//! Inline `BoxedWord` `tag::INT` arithmetic and comparison fast paths
//! (`Wave O11` + `Wave O17`).
//!
//! When one or both operands of an integer `PrimOp` have `ValRepr::BoxedWord`
//! (e.g. elements loaded from `[int]` or widened loop variables), this module
//! emits branch-predicted inline `tag::INT` fast paths with a cold
//! `zed_jit_prim_binary` fallback on non-`tag::INT` tags (`BigInt`, `Rat`,
//! `Atom`), signed 64-bit overflow, or non-positive divisors.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{PrimOp, ValueId};

use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;

#[derive(Clone, Copy)]
enum BoxedIntArgs {
    LeftWord {
        ta: Value,
        pa: Value,
        pb: Value,
    },
    RightWord {
        pa: Value,
        tb: Value,
        pb: Value,
    },
    BothWords {
        ta: Value,
        pa: Value,
        tb: Value,
        pb: Value,
    },
    BothI64 {
        pa: Value,
        pb: Value,
    },
}

impl BoxedIntArgs {
    fn from_ssa(lhs: SsaVal, rhs: SsaVal) -> Option<Self> {
        match (lhs, rhs) {
            (SsaVal::Word(ta, pa), SsaVal::I64(pb)) => Some(Self::LeftWord { ta, pa, pb }),
            (SsaVal::I64(pa), SsaVal::Word(tb, pb)) => Some(Self::RightWord { pa, tb, pb }),
            (SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)) => {
                Some(Self::BothWords { ta, pa, tb, pb })
            }
            (SsaVal::I64(pa), SsaVal::I64(pb)) => Some(Self::BothI64 { pa, pb }),
            _ => None,
        }
    }

    fn payloads(self) -> (Value, Value) {
        match self {
            Self::LeftWord { pa, pb, .. }
            | Self::RightWord { pa, pb, .. }
            | Self::BothWords { pa, pb, .. }
            | Self::BothI64 { pa, pb } => (pa, pb),
        }
    }

    fn tags_with_default(self, int_tag: Value) -> (Value, Value) {
        match self {
            Self::LeftWord { ta, .. } => (ta, int_tag),
            Self::RightWord { tb, .. } => (int_tag, tb),
            Self::BothWords { ta, tb, .. } => (ta, tb),
            Self::BothI64 { .. } => (int_tag, int_tag),
        }
    }

    fn emit_tag_ok<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> Option<Value> {
        match self {
            Self::BothI64 { .. } => None,
            Self::BothWords { ta, tb, .. } => {
                let da = fl.builder.ins().bxor_imm_s(ta, tag::INT as i64);
                let db = fl.builder.ins().bxor_imm_s(tb, tag::INT as i64);
                let both = fl.builder.ins().bor(da, db);
                Some(fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0))
            }
            Self::LeftWord { ta: t, .. } | Self::RightWord { tb: t, .. } => Some(
                fl.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, t, tag::INT as i64),
            ),
        }
    }
}

/// Emits an inline `tag::INT` fast path for `Add`, `Sub`, `Mul`, `Div`, `Mod`,
/// `Eq`, `Ne`, `Lt`, `Le`, `Gt`, and `Ge` when at least one operand is a
/// `BoxedWord`, falling back coldly to `zed_jit_prim_binary` on non-`tag::INT`
/// tags, signed 64-bit overflow, negative dividends, or non-positive divisors.
const OP_BIT_AND: u32 = 19;
const OP_BIT_OR: u32 = 20;
const OP_BIT_XOR: u32 = 21;
const OP_SHL: u32 = 23;
const OP_SHR: u32 = 24;
const SHIFT_BITS_LIMIT: i64 = 64;

pub(crate) fn try_emit_boxed_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    lhs: SsaVal,
    rhs: SsaVal,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let args = BoxedIntArgs::from_ssa(lhs, rhs)?;
    if !matches!(args, BoxedIntArgs::BothI64 { .. })
        && !crate::ssa_flat_mut::in_hot_loop_or_small_module(fl)
    {
        return None;
    }
    if crate::rt_symbols_slim::is_known_str_concat(fl.mctx.zir, op, inputs) {
        return None;
    }
    let callee =
        crate::rt_symbols_slim::select_binary_prim_callee(&fl.mctx.rt, fl.mctx.zir, op, inputs);
    let arith_op = match op {
        PrimOp::Add => Some(1),
        PrimOp::Sub => Some(2),
        PrimOp::Mul => Some(3),
        _ => None,
    };
    if let Some(opcode) = arith_op {
        return Some(emit_boxed_int_arith(fl, op, opcode, callee, args));
    }
    if matches!(op, PrimOp::Shl | PrimOp::Shr) {
        if crate::ssa_prim_domain::is_cryptosafe_func(fl)
            && inputs
                .get(1)
                .and_then(|&b_vid| crate::ssa_fast_div::resolve_const_i64(fl, b_vid))
                .is_none()
        {
            return None;
        }
        let opcode = if op == PrimOp::Shl { OP_SHL } else { OP_SHR };
        return Some(emit_boxed_int_shift(fl, op, opcode, args));
    }
    let tag_ok = args.emit_tag_ok(fl)?;
    if let Some(opcode) = bitop_opcode(op) {
        return Some(emit_boxed_int_bitop(fl, op, opcode, args, tag_ok));
    }
    if matches!(op, PrimOp::Div | PrimOp::Mod) {
        if !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl) {
            return None;
        }
        let opcode = if op == PrimOp::Div { 4 } else { 5 };
        return Some(emit_boxed_int_div_mod(fl, op, opcode, callee, args, tag_ok));
    }
    let (cc, opcode) = int_cmp_cc(op)?;
    Some(emit_boxed_int_cmp(
        fl, opcode, callee, cc, args, tag_ok, out_repr,
    ))
}

fn bitop_opcode(op: PrimOp) -> Option<u32> {
    Some(match op {
        PrimOp::BitAnd => OP_BIT_AND,
        PrimOp::BitOr => OP_BIT_OR,
        PrimOp::BitXor => OP_BIT_XOR,
        _ => return None,
    })
}

fn int_cmp_cc(op: PrimOp) -> Option<(IntCC, u32)> {
    Some(match op {
        PrimOp::Eq => (IntCC::Equal, 9),
        PrimOp::Ne => (IntCC::NotEqual, 10),
        PrimOp::Lt => (IntCC::SignedLessThan, 11),
        PrimOp::Le => (IntCC::SignedLessThanOrEqual, 12),
        PrimOp::Gt => (IntCC::SignedGreaterThan, 13),
        PrimOp::Ge => (IntCC::SignedGreaterThanOrEqual, 14),
        _ => return None,
    })
}

pub(crate) fn call_prim_binary_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    opcode: u32,
    at: Value,
    ap: Value,
    bt: Value,
    bp: Value,
) -> (Value, Value) {
    call_prim_binary_callee(fl, fl.mctx.rt.prim_binary, opcode, at, ap, bt, bp)
}

pub(crate) fn call_prim_binary_callee<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    callee_id: cranelift_module::FuncId,
    opcode: u32,
    at: Value,
    ap: Value,
    bt: Value,
    bp: Value,
) -> (Value, Value) {
    let op_v = fl.builder.ins().iconst(types::I32, i64::from(opcode));
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(callee_id, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, op_v, atoms_ptr, at, ap, bt, bp]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn emit_boxed_int_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    opcode: u32,
    callee: cranelift_module::FuncId,
    args: BoxedIntArgs,
) -> SsaVal {
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let (pa, pb) = args.payloads();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    if let Some(tag_ok) = args.emit_tag_ok(fl) {
        let fast_blk = fl.builder.create_block();
        fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);
        fl.builder.switch_to_block(fast_blk);
        fl.builder.seal_block(fast_blk);
    }
    let (res, of) = match op {
        PrimOp::Add => fl.builder.ins().sadd_overflow(pa, pb),
        PrimOp::Sub => fl.builder.ins().ssub_overflow(pa, pb),
        _ => {
            let lo = fl.builder.ins().imul(pa, pb);
            let hi = fl.builder.ins().smulhi(pa, pb);
            let sign = fl.builder.ins().sshr_imm_s(lo, 63);
            let ovf = fl.builder.ins().icmp(IntCC::NotEqual, hi, sign);
            (lo, ovf)
        }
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
    let (at, bt) = args.tags_with_default(int_tag);
    let (rt, rp) = call_prim_binary_callee(fl, callee, opcode, at, pa, bt, pb);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    SsaVal::Word(ps[0], ps[1])
}

/// Fast path for `Div`/`Mod` when both operands are `tag::INT` with `pa >= 0`
/// and `pb > 0`, where Euclidean `div`/`mod` equals unsigned `udiv`/`urem`
/// with zero overflow or divide-by-zero risk.
fn emit_boxed_int_div_mod<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    opcode: u32,
    callee: cranelift_module::FuncId,
    args: BoxedIntArgs,
    tag_ok: Value,
) -> SsaVal {
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let (pa, pb) = args.payloads();
    let a_nonneg = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, pa, 0);
    let b_pos = fl.builder.ins().icmp_imm_s(IntCC::SignedGreaterThan, pb, 0);
    let dom_ok = fl.builder.ins().band(a_nonneg, b_pos);
    let ok = fl.builder.ins().band(tag_ok, dom_ok);
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let res = if op == PrimOp::Div {
        fl.builder.ins().udiv(pa, pb)
    } else {
        fl.builder.ins().urem(pa, pb)
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(int_tag), BlockArg::Value(res)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (at, bt) = args.tags_with_default(int_tag);
    let (rt, rp) = call_prim_binary_callee(fl, callee, opcode, at, pa, bt, pb);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    SsaVal::Word(ps[0], ps[1])
}

fn emit_boxed_int_cmp<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    opcode: u32,
    callee: cranelift_module::FuncId,
    cc: IntCC,
    args: BoxedIntArgs,
    tag_ok: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let (pa, pb) = args.payloads();
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let want_bool = out_repr == ValRepr::UnboxedBool;
    if want_bool {
        fl.builder.append_block_param(merge_blk, types::I8);
    } else {
        fl.builder.append_block_param(merge_blk, types::I64);
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let cmp = fl.builder.ins().icmp(cc, pa, pb);
    if want_bool {
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(cmp)]);
    } else {
        let bt = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
        let bp = fl.builder.ins().uextend(types::I64, cmp);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(bt), BlockArg::Value(bp)]);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (at, bt) = args.tags_with_default(int_tag);
    let (rt, rp) = call_prim_binary_callee(fl, callee, opcode, at, pa, bt, pb);
    if want_bool {
        let SsaVal::Bool(bval) = unbox_owned_word(fl, ValRepr::UnboxedBool, rt, rp) else {
            unreachable!("unbox_owned_word(UnboxedBool) always yields SsaVal::Bool");
        };
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(bval)]);
    } else {
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    }

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    if want_bool {
        SsaVal::Bool(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    }
}

/// Inline `tag::INT` fast path for `BitAnd`, `BitOr`, and `BitXor` when at
/// least one operand is a `BoxedWord` (zero overflow risk for two `i64`s).
fn emit_boxed_int_bitop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    opcode: u32,
    args: BoxedIntArgs,
    tag_ok: Value,
) -> SsaVal {
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let (pa, pb) = args.payloads();
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let res = match op {
        PrimOp::BitAnd => fl.builder.ins().band(pa, pb),
        PrimOp::BitOr => fl.builder.ins().bor(pa, pb),
        _ => fl.builder.ins().bxor(pa, pb),
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(int_tag), BlockArg::Value(res)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (at, bt) = args.tags_with_default(int_tag);
    let (rt, rp) = call_prim_binary_raw(fl, opcode, at, pa, bt, pb);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    SsaVal::Word(ps[0], ps[1])
}

/// Inline `tag::INT` fast path for `Shl` and `Shr` when `0 <= pb < 64` (with
/// exact signed roundtrip overflow check `(pa << pb) >> pb == pa` for `Shl`).
fn emit_boxed_int_shift<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    opcode: u32,
    args: BoxedIntArgs,
) -> SsaVal {
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let (pa, pb) = args.payloads();
    let shift_ok = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, pb, SHIFT_BITS_LIMIT);
    let ok = match args.emit_tag_ok(fl) {
        Some(tag_ok) => fl.builder.ins().band(tag_ok, shift_ok),
        None => shift_ok,
    };
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    if op == PrimOp::Shr {
        let res = fl.builder.ins().sshr(pa, pb);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(int_tag), BlockArg::Value(res)]);
    } else {
        let res = fl.builder.ins().ishl(pa, pb);
        let back = fl.builder.ins().sshr(res, pb);
        let ovf = fl.builder.ins().icmp(IntCC::NotEqual, back, pa);
        fl.builder.ins().brif(
            ovf,
            slow_blk,
            &[],
            merge_blk,
            &[BlockArg::Value(int_tag), BlockArg::Value(res)],
        );
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (at, bt) = args.tags_with_default(int_tag);
    let (rt, rp) = call_prim_binary_raw(fl, opcode, at, pa, bt, pb);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    SsaVal::Word(ps[0], ps[1])
}
