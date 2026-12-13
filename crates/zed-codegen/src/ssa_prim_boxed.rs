//! Inline `BoxedWord` `tag::INT` arithmetic and comparison fast paths (`Wave O11`).
//!
//! When one or both operands of an integer `PrimOp` have `ValRepr::BoxedWord`
//! (e.g. unbounded `int` elements loaded from `[int]` or widened loop variables),
//! this module emits a branch-predicted inline `tag::INT` fast path with a cold
//! `zed_jit_prim_binary` fallback on non-inline tags (`BigInt`, `F64`, `Rat`,
//! `Atom`) or signed 64-bit overflow.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::PrimOp;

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
}

impl BoxedIntArgs {
    fn from_ssa(lhs: SsaVal, rhs: SsaVal) -> Option<Self> {
        match (lhs, rhs) {
            (SsaVal::Word(ta, pa), SsaVal::I64(pb)) => Some(Self::LeftWord { ta, pa, pb }),
            (SsaVal::I64(pa), SsaVal::Word(tb, pb)) => Some(Self::RightWord { pa, tb, pb }),
            (SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)) => {
                Some(Self::BothWords { ta, pa, tb, pb })
            }
            _ => None,
        }
    }

    fn payloads(self) -> (Value, Value) {
        match self {
            Self::LeftWord { pa, pb, .. }
            | Self::RightWord { pa, pb, .. }
            | Self::BothWords { pa, pb, .. } => (pa, pb),
        }
    }

    fn tags_with_default(self, int_tag: Value) -> (Value, Value) {
        match self {
            Self::LeftWord { ta, .. } => (ta, int_tag),
            Self::RightWord { tb, .. } => (int_tag, tb),
            Self::BothWords { ta, tb, .. } => (ta, tb),
        }
    }

    fn emit_tag_ok<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> Value {
        match self {
            Self::BothWords { ta, tb, .. } => {
                let da = fl.builder.ins().bxor_imm_s(ta, tag::INT as i64);
                let db = fl.builder.ins().bxor_imm_s(tb, tag::INT as i64);
                let both = fl.builder.ins().bor(da, db);
                fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0)
            }
            Self::LeftWord { ta: t, .. } | Self::RightWord { tb: t, .. } => fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, t, tag::INT as i64),
        }
    }
}

/// Emits an inline `tag::INT` fast path for `Add`, `Sub`, `Mul`, `Eq`, `Ne`,
/// `Lt`, `Le`, `Gt`, and `Ge` when at least one operand is a `BoxedWord`,
/// falling back coldly to `zed_jit_prim_binary` on non-`tag::INT` tags or
/// signed 64-bit arithmetic overflow.
pub(crate) fn try_emit_boxed_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    lhs: SsaVal,
    rhs: SsaVal,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let args = BoxedIntArgs::from_ssa(lhs, rhs)?;
    if matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul) {
        return emit_boxed_int_arith(fl, op, args);
    }
    let cc = int_cmp_cc(op)?;
    emit_boxed_int_cmp(fl, op, cc, args, out_repr)
}

fn int_cmp_cc(op: PrimOp) -> Option<IntCC> {
    Some(match op {
        PrimOp::Eq => IntCC::Equal,
        PrimOp::Ne => IntCC::NotEqual,
        PrimOp::Lt => IntCC::SignedLessThan,
        PrimOp::Le => IntCC::SignedLessThanOrEqual,
        PrimOp::Gt => IntCC::SignedGreaterThan,
        PrimOp::Ge => IntCC::SignedGreaterThanOrEqual,
        _ => return None,
    })
}

fn call_prim_binary_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    opcode: u32,
    args: BoxedIntArgs,
    int_tag: Value,
) -> (Value, Value) {
    let (at, bt) = args.tags_with_default(int_tag);
    let (pa, pb) = args.payloads();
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
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn emit_boxed_int_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    args: BoxedIntArgs,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let tag_ok = args.emit_tag_ok(fl);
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
    let (rt, rp) = call_prim_binary_slow(fl, opcode, args, int_tag);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(SsaVal::Word(ps[0], ps[1]))
}

fn emit_boxed_int_cmp<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    cc: IntCC,
    args: BoxedIntArgs,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let tag_ok = args.emit_tag_ok(fl);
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
    let (rt, rp) = call_prim_binary_slow(fl, opcode, args, int_tag);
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
    Some(if want_bool {
        SsaVal::Bool(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    })
}
