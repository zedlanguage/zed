//! Inline Euclidean `div`/`mod` SSA lowering, inline `SmallString`/`SmallBytes`
//! constant & equality fast paths, and heap-guarded RC emission (`W8` C-parity).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::{Word, tag};
use zed_zir::{ConstVal, PrimOp};

use crate::abi_map::SsaVal;
use crate::ssa_lower::FuncLowerCtx;

/// Emits an RC call (`inc_rc` / `dec_rc`) guarded by an inline `wt == tag::HEAP_PTR`
/// check so inline scalars (`SmallString`, `SmallBytes`, `Int`, etc.) execute zero
/// Perceus RC C-ABI calls (and Cranelift folds constant scalar tags away completely).
pub(crate) fn emit_heap_guarded_rc_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    wt: Value,
    wp: Value,
) {
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let call_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_heap, call_blk, &[], done_blk, &[]);
    fl.builder.switch_to_block(call_blk);
    fl.builder.seal_block(call_blk);
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
    fl.builder.ins().jump(done_blk, &[]);
    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
}

/// Emits a zero-call, zero-allocation inline `Word` constant for short UTF-8 strings
/// (`<= 14` bytes) and short byte literals (`<= 14` bytes).
pub(crate) fn try_emit_small_const<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cv: &ConstVal,
) -> Option<SsaVal> {
    let word = match cv {
        ConstVal::Str(s) => Word::small_str(s)?,
        ConstVal::Bytes(b) => Word::small_bytes(b)?,
        _ => return None,
    };
    let wt = fl.builder.ins().iconst(types::I64, word.tag() as i64);
    let wp = fl
        .builder
        .ins()
        .iconst(types::I64, word.payload_bits() as i64);
    Some(SsaVal::Word(wt, wp))
}

/// Emits branchless inline Euclidean `i64` division (`a div b`) when `b != 0` and
/// `(a, b) != (i64::MIN, -1)` are already established (`0 <= a - q*b < |b|`).
pub(crate) fn emit_inline_euclid_div<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    b: Value,
) -> Value {
    let q = fl.builder.ins().sdiv(a, b);
    let qb = fl.builder.ins().imul(q, b);
    let r = fl.builder.ins().isub(a, qb);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let r_neg = fl.builder.ins().icmp(IntCC::SignedLessThan, r, zero);
    let b_pos = fl.builder.ins().icmp(IntCC::SignedGreaterThan, b, zero);
    let neg_one = fl.builder.ins().iconst(types::I64, -1);
    let pos_one = fl.builder.ins().iconst(types::I64, 1);
    let delta = fl.builder.ins().select(b_pos, neg_one, pos_one);
    let adj = fl.builder.ins().select(r_neg, delta, zero);
    fl.builder.ins().iadd(q, adj)
}

/// Emits inline guarded Euclidean `i64` division: returns `#divByZero` inline when
/// `b == 0`, falls back to `zed_jit_prim_binary` for exact `BigInt(2^63)` on
/// `(i64::MIN, -1)`, and runs straight-line inline `sdiv`/`srem` + adjustment otherwise.
pub(crate) fn emit_guarded_euclid_div<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    b: Value,
    elide_div_zero: bool,
    elide_overflow: bool,
) -> SsaVal {
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    let ok_blk = fl.builder.create_block();

    if !elide_div_zero {
        let err_blk = fl.builder.create_block();
        let next_blk = if elide_overflow {
            ok_blk
        } else {
            fl.builder.create_block()
        };
        let is_zero = fl.builder.ins().icmp_imm_s(IntCC::Equal, b, 0);
        fl.builder.ins().brif(is_zero, err_blk, &[], next_blk, &[]);
        fl.builder.switch_to_block(err_blk);
        fl.builder.seal_block(err_blk);
        let et = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
        let ep = fl
            .builder
            .ins()
            .iconst(types::I64, i64::from(fl.mctx.atoms.div_by_zero));
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);
        if !elide_overflow {
            fl.builder.switch_to_block(next_blk);
            fl.builder.seal_block(next_blk);
        }
    }

    if !elide_overflow {
        let ovf_blk = fl.builder.create_block();
        let is_min = fl.builder.ins().icmp_imm_s(IntCC::Equal, a, i64::MIN);
        let is_neg1 = fl.builder.ins().icmp_imm_s(IntCC::Equal, b, -1);
        let is_ovf = fl.builder.ins().band(is_min, is_neg1);
        fl.builder.ins().brif(is_ovf, ovf_blk, &[], ok_blk, &[]);
        fl.builder.switch_to_block(ovf_blk);
        fl.builder.seal_block(ovf_blk);
        let op = fl.builder.ins().iconst(types::I32, 4);
        let atoms_ptr = fl.atoms_ptr_val();
        let int_t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.prim_binary, fl.builder.func);
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, op, atoms_ptr, int_t, a, int_t, b]);
        let r = fl.builder.inst_results(call);
        let (rt, rp) = (r[0], r[1]);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    }

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let q = emit_inline_euclid_div(fl, a, b);
    let it = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(it), BlockArg::Value(q)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let params = fl.builder.block_params(merge_blk);
    SsaVal::Word(params[0], params[1])
}

/// Emits branchless inline positive Euclidean modulo (`a mod b`) when `b >= 1`
/// is already established (`0 <= r < b`).
pub(crate) fn emit_inline_euclid_mod_pos<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    b: Value,
) -> Value {
    let r = fl.builder.ins().srem(a, b);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let r_neg = fl.builder.ins().icmp(IntCC::SignedLessThan, r, zero);
    let r_plus_b = fl.builder.ins().iadd(r, b);
    fl.builder.ins().select(r_neg, r_plus_b, r)
}

/// Emits inline guarded Euclidean `i64` modulo (`a mod b`): returns `#divByZero`
/// inline when `b <= 0` (matching `zed_num::Int::rem_positive` and `zed-kernel`),
/// and runs inline `srem` + positive adjustment otherwise with zero C-ABI calls.
pub(crate) fn emit_guarded_euclid_mod<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    b: Value,
) -> SsaVal {
    let err_blk = fl.builder.create_block();
    let ok_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);

    let zero = fl.builder.ins().iconst(types::I64, 0);
    let nonpos = fl.builder.ins().icmp(IntCC::SignedLessThanOrEqual, b, zero);
    fl.builder.ins().brif(nonpos, err_blk, &[], ok_blk, &[]);

    fl.builder.switch_to_block(err_blk);
    fl.builder.seal_block(err_blk);
    let et = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.div_by_zero));
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let r = emit_inline_euclid_mod_pos(fl, a, b);
    let it = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(it), BlockArg::Value(r)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let params = fl.builder.block_params(merge_blk);
    SsaVal::Word(params[0], params[1])
}

/// Lowers `PrimOp::Div` or `PrimOp::Mod` on unboxed `i64` registers using inline
/// branchless Euclidean ops when proved safe, or inline fast zero/overflow guards otherwise.
pub(crate) fn emit_i64_div_or_mod<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    a: Value,
    b: Value,
    elide_div_zero: bool,
    elide_overflow: bool,
) -> Option<SsaVal> {
    match op {
        PrimOp::Div if elide_div_zero && elide_overflow => {
            Some(SsaVal::I64(emit_inline_euclid_div(fl, a, b)))
        }
        PrimOp::Div => Some(emit_guarded_euclid_div(
            fl,
            a,
            b,
            elide_div_zero,
            elide_overflow,
        )),
        PrimOp::Mod if elide_div_zero => Some(SsaVal::I64(emit_inline_euclid_mod_pos(fl, a, b))),
        PrimOp::Mod => Some(emit_guarded_euclid_mod(fl, a, b)),
        _ => None,
    }
}

/// Emits an inline fast path for `Eq` / `Ne` on two `BoxedWord`s: compares
/// `SmallString == SmallString` and `SmallBytes == SmallBytes` directly in registers
/// with zero C-ABI calls, falling back to `zed_jit_prim_binary` for heap or mixed words.
pub(crate) fn try_emit_small_word_eq<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    ta: Value,
    pa: Value,
    tb: Value,
    pb: Value,
) -> Option<SsaVal> {
    let opcode_num: i64 = match op {
        PrimOp::Eq => 9,
        PrimOp::Ne => 10,
        _ => return None,
    };
    let ka = fl.builder.ins().band_imm_u(ta, 0xFF);
    let kb = fl.builder.ins().band_imm_u(tb, 0xFF);
    let a_str = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ka, tag::SMALL_STR as i64);
    let b_str = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, kb, tag::SMALL_STR as i64);
    let both_str = fl.builder.ins().band(a_str, b_str);
    let a_bytes = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ka, tag::SMALL_BYTES as i64);
    let b_bytes = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, kb, tag::SMALL_BYTES as i64);
    let both_bytes = fl.builder.ins().band(a_bytes, b_bytes);
    let fast = fl.builder.ins().bor(both_str, both_bytes);

    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I8);
    fl.builder.ins().brif(fast, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let eq_t = fl.builder.ins().icmp(IntCC::Equal, ta, tb);
    let eq_p = fl.builder.ins().icmp(IntCC::Equal, pa, pb);
    let eq_both = fl.builder.ins().band(eq_t, eq_p);
    let fast_res = if op == PrimOp::Ne {
        fl.builder.ins().bxor_imm_u(eq_both, 1)
    } else {
        eq_both
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(fast_res)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let opcode = fl.builder.ins().iconst(types::I32, opcode_num);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.prim_binary, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, opcode, atoms_ptr, ta, pa, tb, pb]);
    let rp = fl.builder.inst_results(call)[1];
    let slow_res = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, rp, 0);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(slow_res)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    Some(SsaVal::Bool(fl.builder.block_params(merge_blk)[0]))
}
