//! Inline checked small-integer (`tag::INT`) fast paths for boxed [`SsaVal::Word`]
//! binary primitives (`Add`, `Sub`, `Mul`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`,
//! `Lt`, `Le`, `Gt`, `Ge`, `Eq`, `Ne`) and unary primitives (`Not`, `Neg`, `Abs`,
//! `BitNot`) with cold arbitrary-precision fallback.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_fast_div::resolve_const_i64;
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum JoinShape {
    Bool,
    I64,
    Word,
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
    let &[a, b] = vals else { return None };
    let payload = |v| match v {
        SsaVal::Word(_, p) | SsaVal::I64(p) => Some(p),
        _ => None,
    };
    let (ap, bp) = (payload(a)?, payload(b)?);
    let raw_op = prim_opcode(op).ok()?;
    let ca = inputs.first().and_then(|&v| resolve_const_i64(fl, v));
    let cb = inputs.get(1).and_then(|&v| resolve_const_i64(fl, v));
    let fast_ok = emit_small_int_tag_guard(fl, a, b, ca.is_some(), cb.is_some());

    let shape = if cmp_cc(op).is_some() && out_repr == ValRepr::UnboxedBool {
        JoinShape::Bool
    } else if cmp_cc(op).is_none() && out_repr == ValRepr::UnboxedI64 {
        JoinShape::I64
    } else {
        JoinShape::Word
    };
    let slow_blk = fl.builder.create_block();
    let join_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let ty = if shape == JoinShape::Bool {
        types::I8
    } else {
        types::I64
    };
    fl.builder.append_block_param(join_blk, ty);
    if shape == JoinShape::Word {
        fl.builder.append_block_param(join_blk, types::I64);
    }
    if let Some(cond) = fast_ok {
        let fast_blk = fl.builder.create_block();
        fl.builder.ins().brif(cond, fast_blk, &[], slow_blk, &[]);
        fl.builder.switch_to_block(fast_blk);
        fl.builder.seal_block(fast_blk);
    }
    emit_fast_body(fl, op, ap, bp, cb, shape, slow_blk, join_blk);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (at, ap_s) = box_to_word(&mut fl.builder, a);
    let (bt, bp_s) = box_to_word(&mut fl.builder, b);
    let callee =
        crate::rt_symbols_slim::select_binary_prim_callee(&fl.mctx.rt, fl.mctx.zir, op, inputs);
    let (rt, rp) = emit_slow_prim_binary(fl, callee, raw_op, at, ap_s, bt, bp_s);
    jump_slow_join(fl, shape, join_blk, rt, rp);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    let ps = fl.builder.block_params(join_blk);
    Some(match shape {
        JoinShape::Bool => SsaVal::Bool(ps[0]),
        JoinShape::I64 => SsaVal::I64(ps[0]),
        JoinShape::Word => unbox_owned_word(fl, out_repr, ps[0], ps[1]),
    })
}

fn jump_slow_join<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    shape: JoinShape,
    join_blk: Block,
    rt: Value,
    rp: Value,
) {
    match shape {
        JoinShape::Bool => {
            let SsaVal::Bool(bv) = unbox_owned_word(fl, ValRepr::UnboxedBool, rt, rp) else {
                unreachable!("unbox_owned_word(UnboxedBool) always yields SsaVal::Bool");
            };
            fl.builder.ins().jump(join_blk, &[BlockArg::Value(bv)]);
        }
        JoinShape::I64 => {
            let SsaVal::I64(iv) = unbox_owned_word(fl, ValRepr::UnboxedI64, rt, rp) else {
                unreachable!("unbox_owned_word(UnboxedI64) always yields SsaVal::I64");
            };
            fl.builder.ins().jump(join_blk, &[BlockArg::Value(iv)]);
        }
        JoinShape::Word => {
            fl.builder
                .ins()
                .jump(join_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
        }
    }
}
fn jump_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    shape: JoinShape,
    join_blk: Block,
    res: Value,
) {
    if shape == JoinShape::I64 {
        fl.builder.ins().jump(join_blk, &[BlockArg::Value(res)]);
    } else {
        let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
        fl.builder
            .ins()
            .jump(join_blk, &[BlockArg::Value(int_tag), BlockArg::Value(res)]);
    }
}
fn brif_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    shape: JoinShape,
    cond_slow: Value,
    slow_blk: Block,
    join_blk: Block,
    res: Value,
) {
    if shape == JoinShape::I64 {
        fl.builder
            .ins()
            .brif(cond_slow, slow_blk, &[], join_blk, &[BlockArg::Value(res)]);
    } else {
        let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
        fl.builder.ins().brif(
            cond_slow,
            slow_blk,
            &[],
            join_blk,
            &[BlockArg::Value(int_tag), BlockArg::Value(res)],
        );
    }
}

#[expect(clippy::too_many_arguments, reason = "Internal SSA lowering helper")]
fn emit_fast_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    ap: Value,
    bp: Value,
    cb: Option<i64>,
    shape: JoinShape,
    slow_blk: Block,
    join_blk: Block,
) {
    if let Some(cc) = cmp_cc(op) {
        let cmp = if let Some(c) = cb {
            fl.builder.ins().icmp_imm_s(cc, ap, c)
        } else {
            fl.builder.ins().icmp(cc, ap, bp)
        };
        if shape == JoinShape::Bool {
            fl.builder.ins().jump(join_blk, &[BlockArg::Value(cmp)]);
        } else {
            let p = fl.builder.ins().uextend(types::I64, cmp);
            let t = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
            fl.builder
                .ins()
                .jump(join_blk, &[BlockArg::Value(t), BlockArg::Value(p)]);
        }
        return;
    }
    match op {
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor => {
            let res = match op {
                PrimOp::BitAnd => fl.builder.ins().band(ap, bp),
                PrimOp::BitOr => fl.builder.ins().bor(ap, bp),
                _ => fl.builder.ins().bxor(ap, bp),
            };
            jump_int_fast(fl, shape, join_blk, res);
        }
        PrimOp::Shl => {
            let (res, back) = if let Some(k) = cb.filter(|k| (0..64).contains(k)) {
                let r = fl.builder.ins().ishl_imm_u(ap, k);
                (r, fl.builder.ins().sshr_imm_s(r, k))
            } else {
                let in_range = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, bp, 64);
                let ok_blk = fl.builder.create_block();
                fl.builder.ins().brif(in_range, ok_blk, &[], slow_blk, &[]);
                fl.builder.switch_to_block(ok_blk);
                fl.builder.seal_block(ok_blk);
                let r = fl.builder.ins().ishl(ap, bp);
                (r, fl.builder.ins().sshr(r, bp))
            };
            let ovf = fl.builder.ins().icmp(IntCC::NotEqual, back, ap);
            brif_int_fast(fl, shape, ovf, slow_blk, join_blk, res);
        }
        PrimOp::Shr => {
            let res = if let Some(k) = cb.filter(|k| (0..64).contains(k)) {
                fl.builder.ins().sshr_imm_s(ap, k)
            } else {
                let in_range = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, bp, 64);
                let ok_blk = fl.builder.create_block();
                fl.builder.ins().brif(in_range, ok_blk, &[], slow_blk, &[]);
                fl.builder.switch_to_block(ok_blk);
                fl.builder.seal_block(ok_blk);
                fl.builder.ins().sshr(ap, bp)
            };
            jump_int_fast(fl, shape, join_blk, res);
        }
        _ => {
            let (res, ovf) = match op {
                PrimOp::Add => fl.builder.ins().sadd_overflow(ap, bp),
                PrimOp::Sub => fl.builder.ins().ssub_overflow(ap, bp),
                _ => fl.builder.ins().smul_overflow(ap, bp),
            };
            brif_int_fast(fl, shape, ovf, slow_blk, join_blk, res);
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
    a_const_int: bool,
    b_const_int: bool,
) -> Option<Value> {
    let i_tag = tag::INT as i64;
    let tag_of = |v, is_const| match v {
        SsaVal::Word(t, _) if !is_const => Some(t),
        _ => None,
    };
    let (ta, tb) = (tag_of(a, a_const_int), tag_of(b, b_const_int));
    match (ta, tb) {
        (None, None) => None,
        (Some(t), None) | (None, Some(t)) => {
            Some(fl.builder.ins().icmp_imm_s(IntCC::Equal, t, i_tag))
        }
        (Some(ta), Some(tb)) => {
            let da = fl.builder.ins().bxor_imm_u(ta, i_tag);
            let db = fl.builder.ins().bxor_imm_u(tb, i_tag);
            let both = fl.builder.ins().bor(da, db);
            Some(fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0))
        }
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

/// Inline fast path for `Not` (`tag::BOOL`), `Neg`/`Abs` (`tag::INT`, non-`i64::MIN`),
/// and `BitNot` (`tag::INT`) on `BoxedWord`, falling back coldly to `zed_jit_prim_unary`.
pub(crate) fn try_emit_boxed_unary_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    val: SsaVal,
) -> Option<SsaVal> {
    let SsaVal::Word(ta, pa) = val else {
        return None;
    };
    let (want_tag, opcode, check_min) = match op {
        PrimOp::Not => (tag::BOOL as i64, 17i64, false),
        PrimOp::Neg => (tag::INT as i64, 6i64, true),
        PrimOp::Abs => (tag::INT as i64, 7i64, true),
        PrimOp::BitNot => (tag::INT as i64, 22i64, false),
        _ => return None,
    };
    if !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl)
        || crate::ssa_prim_domain::is_cryptosafe_func(fl)
    {
        return None;
    }
    let tag_ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, ta, want_tag);
    let ok = if check_min {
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
    let res = match op {
        PrimOp::Not => fl.builder.ins().bxor_imm_s(pa, 1),
        PrimOp::Neg => fl.builder.ins().ineg(pa),
        PrimOp::Abs => fl.builder.ins().iabs(pa),
        _ => fl.builder.ins().bnot(pa),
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

fn prim_inputs<'a, M: Module>(
    fl: &'a FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<(PrimOp, &'a [ValueId])> {
    let ValueOrigin::NodeOutput { node, .. } = fl.mctx.zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = fl.mctx.zir.nodes.get(node)?.kind else {
        return None;
    };
    Some((op, fl.mctx.zir.node_inputs(node)?))
}

fn neg_operand<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> Option<ValueId> {
    match prim_inputs(fl, vid)? {
        (PrimOp::Neg, &[s]) => Some(s),
        (PrimOp::Sub, &[z, s]) if resolve_const_i64(fl, z) == Some(0) => Some(s),
        _ => None,
    }
}

/// Applies branch-free `bv_peephole` binary identities on unboxed `i64`:
/// `x ^ (x & -x)` -> `x & (x - 1)`, and `a +/- (-b)` -> `a -/+ b` (`elide_overflow`).
pub(crate) fn try_emit_bv_peephole_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    let &[lhs, rhs] = inputs else { return None };
    if op == PrimOp::BitXor {
        for (xv, av) in [(lhs, rhs), (rhs, lhs)] {
            if let Some((PrimOp::BitAnd, &[b0, b1])) = prim_inputs(fl, av)
                && ((b0 == xv && neg_operand(fl, b1) == Some(xv))
                    || (b1 == xv && neg_operand(fl, b0) == Some(xv)))
                && let SsaVal::I64(xval) = fl.val(xv)
            {
                let xm1 = fl.builder.ins().iadd_imm_s(xval, -1);
                return Some(SsaVal::I64(fl.builder.ins().band(xval, xm1)));
            }
        }
        return None;
    }
    if elide_overflow
        && matches!(op, PrimOp::Add | PrimOp::Sub)
        && let Some(src) = neg_operand(fl, rhs)
        && let SsaVal::I64(b_src) = fl.val(src)
    {
        let ins = fl.builder.ins();
        return Some(SsaVal::I64(if op == PrimOp::Add {
            ins.isub(a, b_src)
        } else {
            ins.iadd(a, b_src)
        }));
    }
    None
}

#[cfg(test)]
#[path = "ssa_prim_small_int_tests.rs"]
mod boxed_unary_tests;
