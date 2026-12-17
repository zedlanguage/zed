//! Inline checked small-integer (`tag::INT`) fast paths for boxed [`SsaVal::Word`]
//! binary primitives (`Add`, `Sub`, `Mul`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`,
//! `Lt`, `Le`, `Gt`, `Ge`, `Eq`, `Ne`) with cold arbitrary-precision fallback.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{PrimOp, ValueId};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim::prim_opcode;

/// Maximum function count for emitting boxed small-int inline fast paths outside loops
/// while preserving the `< 1 MB` stripped standalone AOT ELF budget on large modules.
pub(crate) const SMALL_INT_NONLOOP_MAX_FUNCS: usize = 32;

/// Classifies whether `op` supports inline `tag::INT` fast-path lowering.
#[must_use]
pub(crate) const fn is_small_int_fast_op(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::Eq
            | PrimOp::Ne
    )
}

/// Returns `true` when `(op, f32_flag, in_loop, func_count)` qualifies for inline
/// boxed `Word` small-int lowering.
#[must_use]
pub(crate) const fn small_int_fast_eligible(
    op: PrimOp,
    f32_flag: u32,
    in_loop: bool,
    func_count: usize,
) -> bool {
    f32_flag == 0
        && is_small_int_fast_op(op)
        && (in_loop || func_count <= SMALL_INT_NONLOOP_MAX_FUNCS)
}

/// Emits an inline checked `i64` fast path for boxed `Word` binary integer/comparison ops
/// inside loops (or small modules `<= 32` functions), branching to a cold
/// `zed_jit_prim_binary` block on any non-`tag::INT` operand, shift out-of-range, or
/// signed 64-bit overflow.
#[cfg(test)]
pub(crate) fn try_emit_word_small_int_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    vals: &[SsaVal],
    out_repr: ValRepr,
    f32_flag: u32,
) -> Option<SsaVal> {
    try_emit_word_small_int_binop_with_inputs(fl, op, &[], vals, out_repr, f32_flag)
}

pub(crate) fn try_emit_word_small_int_binop_with_inputs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    vals: &[SsaVal],
    out_repr: ValRepr,
    f32_flag: u32,
) -> Option<SsaVal> {
    if crate::rt_symbols_slim::is_known_str_concat(fl.mctx.zir, op, inputs) {
        return None;
    }
    let in_loop = fl.mctx.ext.theta_depth > 0;
    let func_count = fl.mctx.zir.funcs.len();
    if !small_int_fast_eligible(op, f32_flag, in_loop, func_count)
        || crate::ssa_prim_domain::is_cryptosafe_func(fl)
    {
        return None;
    }
    let (a, b) = match vals {
        [a @ SsaVal::Word(_, _), b @ SsaVal::I64(_)]
        | [a @ SsaVal::I64(_), b @ SsaVal::Word(_, _)]
        | [a @ SsaVal::Word(_, _), b @ SsaVal::Word(_, _)]
        | [a @ SsaVal::I64(_), b @ SsaVal::I64(_)] => (*a, *b),
        _ => return None,
    };
    let raw_op = prim_opcode(op).ok()?;
    let (at, ap) = box_to_word(&mut fl.builder, a);
    let (bt, bp) = box_to_word(&mut fl.builder, b);
    let fast_ok = emit_small_int_tag_guard(fl, a, b)?;

    let slow_blk = fl.builder.create_block();
    let join_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(join_blk, types::I64);
    fl.builder.append_block_param(join_blk, types::I64);

    if let Some(cond) = fast_ok {
        let fast_blk = fl.builder.create_block();
        fl.builder.ins().brif(cond, fast_blk, &[], slow_blk, &[]);
        fl.builder.switch_to_block(fast_blk);
        fl.builder.seal_block(fast_blk);
    }
    emit_fast_body(fl, op, ap, bp, slow_blk, join_blk);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let callee =
        crate::rt_symbols_slim::select_binary_prim_callee(&fl.mctx.rt, fl.mctx.zir, op, inputs);
    let (rt, rp) = emit_slow_prim_binary(fl, callee, raw_op, at, ap, bt, bp);
    fl.builder
        .ins()
        .jump(join_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    let params = fl.builder.block_params(join_blk);
    let (jt, jp) = (params[0], params[1]);
    if matches!(
        op,
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge | PrimOp::Eq | PrimOp::Ne
    ) && out_repr == ValRepr::UnboxedBool
    {
        let is_b = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, jt, tag::BOOL as i64);
        let nz = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, jp, 0);
        let bval = fl.builder.ins().band(is_b, nz);
        return Some(convert_repr(&mut fl.builder, SsaVal::Bool(bval), out_repr));
    }
    Some(unbox_owned_word(fl, out_repr, jt, jp))
}

fn emit_fast_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    ap: Value,
    bp: Value,
    slow_blk: Block,
    join_blk: Block,
) {
    if let Some(cc) = cmp_cc(op) {
        let cmp = fl.builder.ins().icmp(cc, ap, bp);
        let payload = fl.builder.ins().uextend(types::I64, cmp);
        let btag = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
        fl.builder
            .ins()
            .jump(join_blk, &[BlockArg::Value(btag), BlockArg::Value(payload)]);
        return;
    }
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    match op {
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor => {
            let res = match op {
                PrimOp::BitAnd => fl.builder.ins().band(ap, bp),
                PrimOp::BitOr => fl.builder.ins().bor(ap, bp),
                _ => fl.builder.ins().bxor(ap, bp),
            };
            fl.builder
                .ins()
                .jump(join_blk, &[BlockArg::Value(int_tag), BlockArg::Value(res)]);
        }
        PrimOp::Shl => {
            let in_range = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, bp, 64);
            let ok_blk = fl.builder.create_block();
            fl.builder.ins().brif(in_range, ok_blk, &[], slow_blk, &[]);
            fl.builder.switch_to_block(ok_blk);
            fl.builder.seal_block(ok_blk);
            let res = fl.builder.ins().ishl(ap, bp);
            let back = fl.builder.ins().sshr(res, bp);
            let exact = fl.builder.ins().icmp(IntCC::Equal, back, ap);
            fl.builder.ins().brif(
                exact,
                join_blk,
                &[BlockArg::Value(int_tag), BlockArg::Value(res)],
                slow_blk,
                &[],
            );
        }
        PrimOp::Shr => {
            let in_range = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, bp, 64);
            let ok_blk = fl.builder.create_block();
            fl.builder.ins().brif(in_range, ok_blk, &[], slow_blk, &[]);
            fl.builder.switch_to_block(ok_blk);
            fl.builder.seal_block(ok_blk);
            let res = fl.builder.ins().sshr(ap, bp);
            fl.builder
                .ins()
                .jump(join_blk, &[BlockArg::Value(int_tag), BlockArg::Value(res)]);
        }
        _ => {
            let (res, ovf) = match op {
                PrimOp::Add => fl.builder.ins().sadd_overflow(ap, bp),
                PrimOp::Sub => fl.builder.ins().ssub_overflow(ap, bp),
                _ => fl.builder.ins().smul_overflow(ap, bp),
            };
            fl.builder.ins().brif(
                ovf,
                slow_blk,
                &[],
                join_blk,
                &[BlockArg::Value(int_tag), BlockArg::Value(res)],
            );
        }
    }
}

const fn cmp_cc(op: PrimOp) -> Option<IntCC> {
    match op {
        PrimOp::Lt => Some(IntCC::SignedLessThan),
        PrimOp::Le => Some(IntCC::SignedLessThanOrEqual),
        PrimOp::Gt => Some(IntCC::SignedGreaterThan),
        PrimOp::Ge => Some(IntCC::SignedGreaterThanOrEqual),
        PrimOp::Eq => Some(IntCC::Equal),
        PrimOp::Ne => Some(IntCC::NotEqual),
        _ => None,
    }
}

fn emit_small_int_tag_guard<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: SsaVal,
    b: SsaVal,
) -> Option<Option<Value>> {
    let i_tag = tag::INT as i64;
    match (a, b) {
        (SsaVal::I64(_), SsaVal::I64(_)) => Some(None),
        (SsaVal::Word(ta, _), SsaVal::I64(_)) => {
            Some(Some(fl.builder.ins().icmp_imm_s(IntCC::Equal, ta, i_tag)))
        }
        (SsaVal::I64(_), SsaVal::Word(tb, _)) => {
            Some(Some(fl.builder.ins().icmp_imm_s(IntCC::Equal, tb, i_tag)))
        }
        (SsaVal::Word(ta, _), SsaVal::Word(tb, _)) => {
            let da = fl.builder.ins().bxor_imm_u(ta, i_tag);
            let db = fl.builder.ins().bxor_imm_u(tb, i_tag);
            let both = fl.builder.ins().bor(da, db);
            Some(Some(fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0)))
        }
        _ => None,
    }
}

fn emit_slow_prim_binary<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    callee_id: cranelift_module::FuncId,
    raw_op: u32,
    at: Value,
    ap: Value,
    bt: Value,
    bp: Value,
) -> (Value, Value) {
    let atoms_ptr = fl.atoms_ptr_val();
    let opcode = fl.builder.ins().iconst(types::I32, i64::from(raw_op));
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(callee_id, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, opcode, atoms_ptr, at, ap, bt, bp]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_int_fast_op_and_eligibility_matrix() {
        for op in [
            PrimOp::Add,
            PrimOp::Sub,
            PrimOp::Mul,
            PrimOp::BitAnd,
            PrimOp::BitOr,
            PrimOp::BitXor,
            PrimOp::Shl,
            PrimOp::Shr,
            PrimOp::Lt,
            PrimOp::Le,
            PrimOp::Gt,
            PrimOp::Ge,
            PrimOp::Eq,
            PrimOp::Ne,
        ] {
            assert!(is_small_int_fast_op(op));
            assert!(small_int_fast_eligible(op, 0, true, 512));
            assert!(small_int_fast_eligible(
                op,
                0,
                false,
                SMALL_INT_NONLOOP_MAX_FUNCS
            ));
            assert!(!small_int_fast_eligible(
                op,
                0,
                false,
                SMALL_INT_NONLOOP_MAX_FUNCS + 1
            ));
            assert!(!small_int_fast_eligible(op, 1, true, 1));
        }
        for op in [PrimOp::Div, PrimOp::Mod, PrimOp::Pow, PrimOp::Neg] {
            assert!(!is_small_int_fast_op(op));
            assert!(!small_int_fast_eligible(op, 0, true, 1));
        }
        assert_eq!(cmp_cc(PrimOp::Lt), Some(IntCC::SignedLessThan));
        assert_eq!(cmp_cc(PrimOp::Le), Some(IntCC::SignedLessThanOrEqual));
        assert_eq!(cmp_cc(PrimOp::Gt), Some(IntCC::SignedGreaterThan));
        assert_eq!(cmp_cc(PrimOp::Ge), Some(IntCC::SignedGreaterThanOrEqual));
        assert_eq!(cmp_cc(PrimOp::Eq), Some(IntCC::Equal));
        assert_eq!(cmp_cc(PrimOp::Ne), Some(IntCC::NotEqual));
        assert_eq!(cmp_cc(PrimOp::Add), None);
    }
}

/// Inline fast path for `PrimOp::Not` (`tag::BOOL`) and `PrimOp::Neg` (`tag::INT`,
/// non-`i64::MIN`) on `BoxedWord`, falling back coldly to `zed_jit_prim_unary`.
pub(crate) fn try_emit_boxed_unary_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    val: SsaVal,
) -> Option<SsaVal> {
    let SsaVal::Word(ta, pa) = val else {
        return None;
    };
    if !matches!(op, PrimOp::Not | PrimOp::Neg)
        || !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl)
    {
        return None;
    }
    let (want_tag, opcode) = if op == PrimOp::Not {
        (tag::BOOL as i64, 17i64)
    } else {
        (tag::INT as i64, 6i64)
    };
    let tag_ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, ta, want_tag);
    let ok = if op == PrimOp::Neg {
        let not_min = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, pa, i64::MIN);
        fl.builder.ins().band(tag_ok, not_min)
    } else {
        tag_ok
    };
    let (fast_blk, slow_blk, merge_blk) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(ok, fast_blk, &[], slow_blk, &[]);
    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let res = if op == PrimOp::Not {
        fl.builder.ins().bxor_imm_s(pa, 1)
    } else {
        fl.builder.ins().ineg(pa)
    };
    let out_tag = fl.builder.ins().iconst(types::I64, want_tag);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(out_tag), BlockArg::Value(res)]);
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let op_v = fl.builder.ins().iconst(types::I32, opcode);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.prim_unary, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, op_v, atoms_ptr, ta, pa]);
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

#[cfg(test)]
#[path = "ssa_prim_small_int_tests.rs"]
mod boxed_unary_tests;
