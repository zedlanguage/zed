//! Inline `BoxedWord` `tag::F64` arithmetic and comparison fast paths (`Wave O15`).
//!
//! When one or both operands of a floating-point `PrimOp` have `ValRepr::BoxedWord`
//! (e.g. `f64` values crossing dynamic boundaries or loaded from polymorphic containers),
//! emits a branch-predicted inline `tag::F64` fast path with a cold `zed_jit_prim_binary`
//! fallback on non-`tag::F64` tags (`Atom`, `Int`, `Rat`, `HeapPtr`).

#![forbid(unsafe_code)]

use crate::abi_map::{SsaVal, ValRepr, box_to_word, canonicalize_f64_ssa};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{PrimOp, ValueId, ZirType};
#[derive(Clone, Copy)]
enum BoxedF64Args {
    LeftWord(Value, Value, Value),
    RightWord(Value, Value, Value),
    BothWords(Value, Value, Value, Value),
}

impl BoxedF64Args {
    fn from_ssa<M: Module>(
        fl: &FuncLowerCtx<'_, '_, M>,
        inputs: &[ValueId],
        lhs: SsaVal,
        rhs: SsaVal,
        out_repr: ValRepr,
    ) -> Option<Self> {
        match (lhs, rhs) {
            (SsaVal::Word(ta, pa), SsaVal::F64(fb)) => Some(Self::LeftWord(ta, pa, fb)),
            (SsaVal::F64(fa), SsaVal::Word(tb, pb)) => Some(Self::RightWord(fa, tb, pb)),
            (SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)) => {
                let hinted_f64 = out_repr == ValRepr::UnboxedF64
                    || inputs.iter().any(|&v| {
                        fl.mctx
                            .zir
                            .edge_fact(v)
                            .is_some_and(|f| f.ty == ZirType::F64)
                    });
                hinted_f64.then_some(Self::BothWords(ta, pa, tb, pb))
            }
            _ => None,
        }
    }
    fn emit_tag_ok<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> Value {
        match self {
            Self::BothWords(ta, _, tb, _) => {
                let da = fl.builder.ins().bxor_imm_s(ta, tag::F64 as i64);
                let db = fl.builder.ins().bxor_imm_s(tb, tag::F64 as i64);
                let both = fl.builder.ins().bor(da, db);
                fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0)
            }
            Self::LeftWord(t, _, _) | Self::RightWord(_, t, _) => {
                fl.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, t, tag::F64 as i64)
            }
        }
    }
    fn unbox_fast<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> (Value, Value) {
        let mf = MachMemFlags::new();
        match self {
            Self::LeftWord(_, pa, fb) => {
                let fa = fl.builder.ins().bitcast(types::F64, mf, pa);
                (fa, fb)
            }
            Self::RightWord(fa, _, pb) => {
                let fb = fl.builder.ins().bitcast(types::F64, mf, pb);
                (fa, fb)
            }
            Self::BothWords(_, pa, _, pb) => {
                let fa = fl.builder.ins().bitcast(types::F64, mf, pa);
                let fb = fl.builder.ins().bitcast(types::F64, mf, pb);
                (fa, fb)
            }
        }
    }
    fn raw_words_for_slow<M: Module>(
        self,
        fl: &mut FuncLowerCtx<'_, '_, M>,
        f64_tag: Value,
    ) -> (Value, Value, Value, Value) {
        let mf = MachMemFlags::new();
        match self {
            Self::LeftWord(ta, pa, fb) => {
                let canon = canonicalize_f64_ssa(&mut fl.builder, fb);
                let pb = fl.builder.ins().bitcast(types::I64, mf, canon);
                (ta, pa, f64_tag, pb)
            }
            Self::RightWord(fa, tb, pb) => {
                let canon = canonicalize_f64_ssa(&mut fl.builder, fa);
                let pa = fl.builder.ins().bitcast(types::I64, mf, canon);
                (f64_tag, pa, tb, pb)
            }
            Self::BothWords(ta, pa, tb, pb) => (ta, pa, tb, pb),
        }
    }
}

// Emits an inline `tag::F64` fast path for `Add`, `Sub`, `Mul`, `Div`, `Eq`,
// `Ne`, `Lt`, `Le`, `Gt`, and `Ge` when at least one operand is a `BoxedWord`,
// falling back coldly to `zed_jit_prim_binary` on non-`tag::F64` tags.
pub(crate) fn try_emit_boxed_f64_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    lhs: SsaVal,
    rhs: SsaVal,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let args = BoxedF64Args::from_ssa(fl, inputs, lhs, rhs, out_repr)?;
    if matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div) {
        return emit_boxed_f64_arith(fl, op, args, out_repr);
    }
    let cc = f64_cmp_cc(op)?;
    emit_boxed_f64_cmp(fl, op, cc, args, out_repr)
}

fn f64_cmp_cc(op: PrimOp) -> Option<FloatCC> {
    Some(match op {
        PrimOp::Eq => FloatCC::Equal,
        PrimOp::Ne => FloatCC::NotEqual,
        PrimOp::Lt => FloatCC::LessThan,
        PrimOp::Le => FloatCC::LessThanOrEqual,
        PrimOp::Gt => FloatCC::GreaterThan,
        PrimOp::Ge => FloatCC::GreaterThanOrEqual,
        _ => return None,
    })
}

fn call_prim_binary_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    opcode: u32,
    args: BoxedF64Args,
    f64_tag: Value,
) -> (Value, Value) {
    let (at, pa, bt, pb) = args.raw_words_for_slow(fl, f64_tag);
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

fn emit_boxed_f64_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    args: BoxedF64Args,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let f64_tag = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
    let tag_ok = args.emit_tag_ok(fl);
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let want_f64 = out_repr == ValRepr::UnboxedF64;
    if want_f64 {
        fl.builder.append_block_param(merge_blk, types::F64);
    } else {
        fl.builder.append_block_param(merge_blk, types::I64);
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);
    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let (fa, fb) = args.unbox_fast(fl);
    let res = match op {
        PrimOp::Add => fl.builder.ins().fadd(fa, fb),
        PrimOp::Sub => fl.builder.ins().fsub(fa, fb),
        PrimOp::Mul => fl.builder.ins().fmul(fa, fb),
        _ => fl.builder.ins().fdiv(fa, fb),
    };
    if want_f64 {
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(res)]);
    } else {
        let canon = canonicalize_f64_ssa(&mut fl.builder, res);
        let bits = fl
            .builder
            .ins()
            .bitcast(types::I64, MachMemFlags::new(), canon);
        fl.builder.ins().jump(
            merge_blk,
            &[BlockArg::Value(f64_tag), BlockArg::Value(bits)],
        );
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_prim_binary_slow(fl, opcode, args, f64_tag);
    if want_f64 {
        if let SsaVal::F64(fval) = unbox_owned_word(fl, ValRepr::UnboxedF64, rt, rp) {
            fl.builder.ins().jump(merge_blk, &[BlockArg::Value(fval)]);
        }
    } else {
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    }

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(if want_f64 {
        SsaVal::F64(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    })
}

fn emit_boxed_f64_cmp<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    cc: FloatCC,
    args: BoxedF64Args,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let f64_tag = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
    let tag_ok = args.emit_tag_ok(fl);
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
    let (fa, fb) = args.unbox_fast(fl);
    let cmp = fl.builder.ins().fcmp(cc, fa, fb);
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
    let (rt, rp) = call_prim_binary_slow(fl, opcode, args, f64_tag);
    if want_bool {
        if let SsaVal::Bool(bval) = unbox_owned_word(fl, ValRepr::UnboxedBool, rt, rp) {
            fl.builder.ins().jump(merge_blk, &[BlockArg::Value(bval)]);
        }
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

// Dispatches `(Word, Word)` primitives through inline `SmallString`/`SmallBytes`
// equality, inline `tag::F64`, and inline `tag::INT` fast paths in order.
/// Emits an inline checked `i64` arithmetic fast path (`Add`/`Sub`/`Mul`) when
/// overflow proof did not statically elide overflow checks.
pub(crate) fn try_emit_checked_i64_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    a: Value,
    b: Value,
) -> Option<SsaVal> {
    if !matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul) {
        return None;
    }
    let (res, ovf) = match op {
        PrimOp::Add => fl.builder.ins().sadd_overflow(a, b),
        PrimOp::Sub => fl.builder.ins().ssub_overflow(a, b),
        _ => fl.builder.ins().smul_overflow(a, b),
    };
    let ok_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(ovf, slow_blk, &[], ok_blk, &[]);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(int_tag), BlockArg::Value(res)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (ta, pa) = box_to_word(&mut fl.builder, SsaVal::I64(a));
    let (tb, pb) = box_to_word(&mut fl.builder, SsaVal::I64(b));
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let f64_tag = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
    let (rt, rp) =
        call_prim_binary_slow(fl, opcode, BoxedF64Args::BothWords(ta, pa, tb, pb), f64_tag);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(SsaVal::Word(ps[0], ps[1]))
}

/// Dispatches `[Word, Word]` and mixed `[Word, F64]`/`[F64, Word]` binary ops.
pub(crate) fn try_emit_word_or_f64_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    vals: &[SsaVal],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    match vals {
        [SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)] => {
            crate::ssa_prim_euclid::try_emit_small_word_eq(fl, op, *ta, *pa, *tb, *pb)
                .or_else(|| try_emit_boxed_f64_fast(fl, op, inputs, vals[0], vals[1], out_repr))
                .or_else(|| {
                    crate::ssa_prim_boxed::try_emit_boxed_int_fast(
                        fl, op, vals[0], vals[1], out_repr,
                    )
                })
        }
        [SsaVal::Word(_, _), SsaVal::F64(_)] | [SsaVal::F64(_), SsaVal::Word(_, _)] => {
            try_emit_boxed_f64_fast(fl, op, inputs, vals[0], vals[1], out_repr)
        }
        _ => None,
    }
}

pub(crate) fn try_fast_bool_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
) -> Option<SsaVal> {
    if let Some(v) = crate::ssa_range_opt::try_emit_range_check_fusion(fl, op, inputs) {
        return Some(v);
    }
    let bdr = &mut fl.builder;
    let cc = match op {
        PrimOp::And => return Some(SsaVal::Bool(bdr.ins().band(a, b))),
        PrimOp::Or => return Some(SsaVal::Bool(bdr.ins().bor(a, b))),
        PrimOp::Xor => return Some(SsaVal::Bool(bdr.ins().bxor(a, b))),
        PrimOp::Eq => IntCC::Equal,
        PrimOp::Ne => IntCC::NotEqual,
        PrimOp::Lt => IntCC::UnsignedLessThan,
        PrimOp::Le => IntCC::UnsignedLessThanOrEqual,
        PrimOp::Gt => IntCC::UnsignedGreaterThan,
        PrimOp::Ge => IntCC::UnsignedGreaterThanOrEqual,
        _ => return None,
    };
    Some(SsaVal::Bool(bdr.ins().icmp(cc, a, b)))
}
