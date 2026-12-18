//! Inline `BoxedWord` `tag::F64` arithmetic, comparison, unary, and
//! `CastToF64` fast paths with boundary-only NaN canonicalization and
//! cold runtime fallbacks.
//!
//! When one or both operands of an IEEE-754 `f64` `PrimOp` have
//! `ValRepr::BoxedWord` (e.g. elements loaded from `[f64]`, `f64 | #atom`
//! unions, or loop-carried accumulators), this module emits branch-predicted
//! inline `tag::F64` fast paths with boundary-only canonical NaN preservation
//! and cold runtime fallbacks (`set_cold_block`) on non-`tag::F64` tags.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::tag;
use zed_zir::{PrimOp, ValueId, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, canonicalize_f64_ssa, convert_repr};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_boxed::{call_prim_binary_callee, try_emit_boxed_int_fast};

/// Returns `true` when every numeric value of `ty` is `f64` (including
/// fallible/AD unions such as `f64 | #notDifferentiable` or `f64 | #divByZero`).
pub(crate) fn zir_type_is_f64_only(ty: &ZirType) -> bool {
    match ty {
        ZirType::F64 => true,
        ZirType::Union(arms) => {
            arms.iter().any(|a| matches!(a, ZirType::F64))
                && !arms
                    .iter()
                    .any(|a| matches!(a, ZirType::Int | ZirType::F32 | ZirType::Rat))
        }
        _ => false,
    }
}

#[derive(Clone, Copy)]
enum BoxedF64Args {
    LeftWord {
        ta: Value,
        pa: Value,
        fb: Value,
    },
    RightWord {
        fa: Value,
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

impl BoxedF64Args {
    fn from_ssa(lhs: SsaVal, rhs: SsaVal, prefer_f64: bool) -> Option<Self> {
        match (lhs, rhs) {
            (SsaVal::Word(ta, pa), SsaVal::F64(fb)) => Some(Self::LeftWord { ta, pa, fb }),
            (SsaVal::F64(fa), SsaVal::Word(tb, pb)) => Some(Self::RightWord { fa, tb, pb }),
            (SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)) if prefer_f64 => {
                Some(Self::BothWords { ta, pa, tb, pb })
            }
            _ => None,
        }
    }

    fn emit_tag_ok<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> Value {
        match self {
            Self::BothWords { ta, tb, .. } if ta == tb => {
                fl.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, ta, tag::F64 as i64)
            }
            Self::BothWords { ta, tb, .. } => {
                let da = fl.builder.ins().bxor_imm_s(ta, tag::F64 as i64);
                let db = fl.builder.ins().bxor_imm_s(tb, tag::F64 as i64);
                let both = fl.builder.ins().bor(da, db);
                fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0)
            }
            Self::LeftWord { ta: t, .. } | Self::RightWord { tb: t, .. } => fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, t, tag::F64 as i64),
        }
    }

    fn emit_f64_pair<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> (Value, Value) {
        let mf = MachMemFlags::new();
        match self {
            Self::LeftWord { pa, fb, .. } => (fl.builder.ins().bitcast(types::F64, mf, pa), fb),
            Self::RightWord { fa, pb, .. } => (fa, fl.builder.ins().bitcast(types::F64, mf, pb)),
            Self::BothWords { pa, pb, .. } if pa == pb => {
                let fa = fl.builder.ins().bitcast(types::F64, mf, pa);
                (fa, fa)
            }
            Self::BothWords { pa, pb, .. } => (
                fl.builder.ins().bitcast(types::F64, mf, pa),
                fl.builder.ins().bitcast(types::F64, mf, pb),
            ),
        }
    }

    fn emit_boxed_pair<M: Module>(
        self,
        fl: &mut FuncLowerCtx<'_, '_, M>,
    ) -> (Value, Value, Value, Value) {
        match self {
            Self::LeftWord { ta, pa, fb } => {
                let (bt, bp) = box_to_word(&mut fl.builder, SsaVal::F64(fb));
                (ta, pa, bt, bp)
            }
            Self::RightWord { fa, tb, pb } => {
                let (at, ap) = box_to_word(&mut fl.builder, SsaVal::F64(fa));
                (at, ap, tb, pb)
            }
            Self::BothWords { ta, pa, tb, pb } => (ta, pa, tb, pb),
        }
    }
}

fn float_cmp_cc(op: PrimOp) -> Option<FloatCC> {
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

fn any_input_is_f64<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, inputs: &[ValueId]) -> bool {
    inputs.iter().any(|&v| {
        fl.mctx
            .zir
            .edge_fact(v)
            .is_some_and(|f| zir_type_is_f64_only(&f.ty))
    })
}

fn setup_f64_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    want_f64: bool,
) -> (Block, Block, Block) {
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    if want_f64 {
        fl.builder.append_block_param(merge_blk, types::F64);
    } else {
        fl.builder.append_block_param(merge_blk, types::I64);
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    (fast_blk, slow_blk, merge_blk)
}

fn jump_f64_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    want_f64: bool,
    fv: Value,
    canon_on_box: bool,
) {
    if want_f64 {
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(fv)]);
    } else {
        let out_f = if canon_on_box {
            canonicalize_f64_ssa(&mut fl.builder, fv)
        } else {
            fv
        };
        let ftag = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
        let bits = fl
            .builder
            .ins()
            .bitcast(types::I64, MachMemFlags::new(), out_f);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(ftag), BlockArg::Value(bits)]);
    }
}

fn jump_word_to_f64_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    want_f64: bool,
    rt: Value,
    rp: Value,
) {
    if want_f64 {
        let SsaVal::F64(fv) = unbox_owned_word(fl, ValRepr::UnboxedF64, rt, rp) else {
            unreachable!("unbox_owned_word(UnboxedF64) always yields SsaVal::F64");
        };
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(fv)]);
    } else {
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    }
}

fn finish_f64_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    want_f64: bool,
) -> SsaVal {
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    if want_f64 {
        SsaVal::F64(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    }
}

/// Dispatches a `(BoxedWord, BoxedWord)` binary op to the `tag::F64` fast path
/// (when `f32_flag == 0` and operands/output target `f64`) or the `tag::INT`
/// fast path.
pub(crate) fn try_emit_boxed_word_pair<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    lhs: SsaVal,
    rhs: SsaVal,
    out_repr: ValRepr,
    f32_flag: u32,
) -> Option<SsaVal> {
    if f32_flag != 0 {
        return None;
    }
    if let Some(res) = try_emit_boxed_f64_fast(fl, op, inputs, lhs, rhs, out_repr) {
        return Some(res);
    }
    try_emit_boxed_int_fast(fl, op, inputs, lhs, rhs, out_repr)
}

/// Emits an inline `tag::F64` fast path for `Add`, `Sub`, `Mul`, `Div`, `Eq`,
/// `Ne`, `Lt`, `Le`, `Gt`, and `Ge` when at least one operand is a `BoxedWord`
/// and the op targets IEEE-754 `f64` (never `f32`).
pub(crate) fn try_emit_boxed_f64_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    lhs: SsaVal,
    rhs: SsaVal,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let prefer_f64 = out_repr == ValRepr::UnboxedF64 || any_input_is_f64(fl, inputs);
    let args = BoxedF64Args::from_ssa(lhs, rhs, prefer_f64)?;
    let callee =
        crate::rt_symbols_slim::select_binary_prim_callee(&fl.mctx.rt, fl.mctx.zir, op, inputs);
    if matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div) {
        let needs_canon =
            crate::ssa_prim_boxed_f64::f64_prim_needs_canonical_nan(fl.mctx.zir, op, inputs);
        return emit_boxed_f64_arith(fl, op, callee, args, out_repr, needs_canon);
    }
    let cc = float_cmp_cc(op)?;
    emit_boxed_f64_cmp(fl, op, callee, cc, args, out_repr)
}

fn emit_boxed_f64_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    callee: cranelift_module::FuncId,
    args: BoxedF64Args,
    out_repr: ValRepr,
    needs_canon: bool,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let tag_ok = args.emit_tag_ok(fl);
    let want_f64 = out_repr == ValRepr::UnboxedF64;
    let (fast_blk, slow_blk, merge_blk) = setup_f64_merge(fl, want_f64);
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let (fa, fb) = args.emit_f64_pair(fl);
    let raw = match op {
        PrimOp::Add => fl.builder.ins().fadd(fa, fb),
        PrimOp::Sub => fl.builder.ins().fsub(fa, fb),
        PrimOp::Mul => fl.builder.ins().fmul(fa, fb),
        _ => fl.builder.ins().fdiv(fa, fb),
    };
    jump_f64_val(fl, merge_blk, want_f64, raw, needs_canon);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (at, ap, bt, bp) = args.emit_boxed_pair(fl);
    let (rt, rp) = call_prim_binary_callee(fl, callee, opcode, at, ap, bt, bp);
    jump_word_to_f64_merge(fl, merge_blk, want_f64, rt, rp);
    Some(finish_f64_merge(fl, merge_blk, want_f64))
}

fn emit_boxed_f64_cmp<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    callee: cranelift_module::FuncId,
    cc: FloatCC,
    args: BoxedF64Args,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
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
    let (fa, fb) = args.emit_f64_pair(fl);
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
    let (at, ap, bt, bp) = args.emit_boxed_pair(fl);
    let (rt, rp) = call_prim_binary_callee(fl, callee, opcode, at, ap, bt, bp);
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

/// Emits an inline `tag::F64` fast path for unary `Neg` and `Abs` on a
/// `BoxedWord` operand when the op targets `f64` (including `f64 | #atom` unions).
pub(crate) fn try_emit_boxed_f64_unary_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    val: SsaVal,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let SsaVal::Word(ta, pa) = val else {
        return None;
    };
    if !matches!(op, PrimOp::Neg | PrimOp::Abs)
        || !(out_repr == ValRepr::UnboxedF64 || any_input_is_f64(fl, inputs))
    {
        return None;
    }
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let tag_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ta, tag::F64 as i64);
    let want_f64 = out_repr == ValRepr::UnboxedF64;
    let (fast_blk, slow_blk, merge_blk) = setup_f64_merge(fl, want_f64);
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let fa = fl
        .builder
        .ins()
        .bitcast(types::F64, MachMemFlags::new(), pa);
    let res = if op == PrimOp::Neg {
        fl.builder.ins().fneg(fa)
    } else {
        fl.builder.ins().fabs(fa)
    };
    let needs_canon =
        crate::ssa_prim_boxed_f64::f64_prim_needs_canonical_nan(fl.mctx.zir, op, inputs);
    jump_f64_val(fl, merge_blk, want_f64, res, needs_canon);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let op_v = fl.builder.ins().iconst(types::I32, i64::from(opcode));
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.prim_unary, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, op_v, atoms_ptr, ta, pa]);
    let r = fl.builder.inst_results(call);
    jump_word_to_f64_merge(fl, merge_blk, want_f64, r[0], r[1]);
    Some(finish_f64_merge(fl, merge_blk, want_f64))
}

/// Emits an inline `tag::INT` / `tag::F64` fast path for `CastToF64` on a
/// `BoxedWord`, falling back coldly to `zed_jit_cast_to_f64` for other tags.
pub(crate) fn emit_word_cast_to_f64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    tv: Value,
    pv: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let want_f64 = out_repr == ValRepr::UnboxedF64;
    let (int_blk, slow_blk, merge_blk) = setup_f64_merge(fl, want_f64);
    let chk_f64 = fl.builder.create_block();
    let f64_blk = fl.builder.create_block();
    let is_int = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, tv, tag::INT as i64);
    fl.builder.ins().brif(is_int, int_blk, &[], chk_f64, &[]);

    fl.builder.switch_to_block(int_blk);
    fl.builder.seal_block(int_blk);
    let f_from_int = fl.builder.ins().fcvt_from_sint(types::F64, pv);
    jump_f64_val(fl, merge_blk, want_f64, f_from_int, false);

    fl.builder.switch_to_block(chk_f64);
    fl.builder.seal_block(chk_f64);
    let is_f64 = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, tv, tag::F64 as i64);
    fl.builder.ins().brif(is_f64, f64_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(f64_blk);
    fl.builder.seal_block(f64_blk);
    if want_f64 {
        let fv = fl
            .builder
            .ins()
            .bitcast(types::F64, MachMemFlags::new(), pv);
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(fv)]);
    } else {
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(tv), BlockArg::Value(pv)]);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, tv, pv]);
    let r = fl.builder.inst_results(call);
    jump_word_to_f64_merge(fl, merge_blk, want_f64, r[0], r[1]);
    let res = finish_f64_merge(fl, merge_blk, want_f64);
    convert_repr(&mut fl.builder, res, out_repr)
}
