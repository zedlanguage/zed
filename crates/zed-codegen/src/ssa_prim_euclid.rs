//! Inline Euclidean `div`/`mod` SSA lowering, inline `SmallString`/`SmallBytes`
//! constant & equality fast paths, and heap-guarded RC emission (`W8` C-parity).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::{ObjTag, Word, tag};
use zed_zir::{ConstVal, PrimOp, ValueId};

use crate::abi_map::SsaVal;
use crate::proof_opts::NodeOptInfo;
use crate::ssa_fast_div::{
    emit_const_euclid_div, emit_const_euclid_mod_pos, try_emit_bounded_const_div_mod,
};
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF};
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
    if !crate::ssa_flat_mut::in_hot_loop_or_small_module(fl) {
        let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
        return;
    }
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
    // Branchless Euclidean adjustment without compares/cmovs:
    // r_mask = -1 iff r < 0 else 0; b_sign = -1 iff b < 0 else 0.
    // (r_mask ^ b_sign) - b_sign == -1 (r<0,b>0), +1 (r<0,b<0), 0 (r>=0).
    let r_mask = fl.builder.ins().sshr_imm_s(r, 63);
    let b_sign = fl.builder.ins().sshr_imm_s(b, 63);
    let x = fl.builder.ins().bxor(r_mask, b_sign);
    let adj = fl.builder.ins().isub(x, b_sign);
    fl.builder.ins().iadd(q, adj)
}

fn emit_euclid_div_min_ovf<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    b: Value,
    ok_blk: cranelift_codegen::ir::Block,
    merge_blk: cranelift_codegen::ir::Block,
) {
    let ovf_blk = fl.builder.create_block();
    fl.builder.set_cold_block(ovf_blk);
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
        .declare_func_in_func(fl.mctx.rt.slim_prim.int_divmod, fl.builder.func);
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

/// Emits inline guarded Euclidean `i64` division: returns `#divByZero` inline when
/// `b == 0`, falls back to `zed_jit_prim_binary` for exact `BigInt(2^63)` on
/// `(i64::MIN, -1)`, and runs straight-line inline `sdiv`/`srem` + adjustment otherwise.
pub(crate) fn emit_guarded_euclid_div<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    b: Value,
    const_b: Option<i64>,
    a_nonneg: bool,
    elide_div_zero: bool,
    elide_overflow: bool,
) -> SsaVal {
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    let ok_blk = fl.builder.create_block();

    if !elide_div_zero {
        let err_blk = fl.builder.create_block();
        fl.builder.set_cold_block(err_blk);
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
        emit_euclid_div_min_ovf(fl, a, b, ok_blk, merge_blk);
    }

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let q = const_b
        .and_then(|d| emit_const_euclid_div(fl, a, d, a_nonneg))
        .unwrap_or_else(|| emit_inline_euclid_div(fl, a, b));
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
    // Branchless positive adjustment: r + ((r >> 63) & b).
    let r_mask = fl.builder.ins().sshr_imm_s(r, 63);
    let adj = fl.builder.ins().band(r_mask, b);
    fl.builder.ins().iadd(r, adj)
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
    fl.builder.set_cold_block(err_blk);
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

/// Lowers `PrimOp::Div` or `PrimOp::Mod` on unboxed `i64` registers using single-op
/// shift/mask strength reduction for positive power-of-two constant divisors (exact for
/// all `i64` dividends including negatives and `i64::MIN`), inline branchless Euclidean
/// ops when proved safe, or inline fast zero/overflow guards otherwise.
pub(crate) fn emit_i64_div_or_mod<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    (a, b): (Value, Value),
    const_b: Option<i64>,
    a_nonneg: bool,
    opt: NodeOptInfo,
) -> Option<SsaVal> {
    if let Some(res) = crate::ssa_prim_domain::try_emit_domain_div_mod(fl, op, inputs, a, b, true) {
        return Some(res);
    }
    if const_b.is_none_or(|d| d <= 0)
        && let Some(res) =
            crate::ssa_prim_domain::try_emit_domain_div_mod(fl, op, inputs, a, b, false)
    {
        return Some(res);
    }
    if const_b.is_none() && !crate::ssa_flat_mut::in_hot_loop_or_small_module(fl) {
        return None;
    }
    match op {
        PrimOp::Div => {
            if let Some(d) = const_b {
                if let Some(q) = try_emit_bounded_const_div_mod(fl, op, inputs, a, d) {
                    return Some(SsaVal::I64(q));
                }
                if (d > 0 || d <= -2)
                    && let Some(q) = emit_const_euclid_div(fl, a, d, a_nonneg)
                {
                    return Some(SsaVal::I64(q));
                }
                if d == -1 {
                    if opt.elide_overflow {
                        return Some(SsaVal::I64(fl.builder.ins().ineg(a)));
                    }
                    return Some(emit_guarded_euclid_div(
                        fl,
                        a,
                        b,
                        Some(-1),
                        a_nonneg,
                        true,
                        false,
                    ));
                }
            }
            if opt.elide_div_zero && opt.elide_overflow {
                Some(SsaVal::I64(emit_inline_euclid_div(fl, a, b)))
            } else {
                Some(emit_guarded_euclid_div(
                    fl,
                    a,
                    b,
                    const_b,
                    a_nonneg,
                    opt.elide_div_zero,
                    opt.elide_overflow,
                ))
            }
        }
        PrimOp::Mod => {
            if let Some(d) = const_b
                && d > 0
                && let Some(r) = try_emit_bounded_const_div_mod(fl, op, inputs, a, d)
                    .or_else(|| emit_const_euclid_mod_pos(fl, a, d, a_nonneg))
            {
                return Some(SsaVal::I64(r));
            }
            if opt.elide_div_zero {
                Some(SsaVal::I64(emit_inline_euclid_mod_pos(fl, a, b)))
            } else {
                Some(emit_guarded_euclid_mod(fl, a, b))
            }
        }
        _ => None,
    }
}

fn emit_small_word_fast_mask<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ta: Value,
    tb: Value,
) -> Value {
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
    let a_int = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ta, tag::INT as i64);
    let b_int = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, tb, tag::INT as i64);
    let both_int = fl.builder.ins().band(a_int, b_int);
    let fast_sb = fl.builder.ins().bor(both_str, both_bytes);
    fl.builder.ins().bor(fast_sb, both_int)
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
    if !crate::ssa_flat_mut::in_hot_loop_or_small_module(fl) {
        return None;
    }
    let opcode_num: i64 = match op {
        PrimOp::Eq => 9,
        PrimOp::Ne => 10,
        _ => return None,
    };
    let fast = emit_small_word_fast_mask(fl, ta, tb);

    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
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
        .declare_func_in_func(fl.mctx.rt.slim_prim.eq, fl.builder.func);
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

/// Inline zero-call `AtomIs` check for bare and `AtomPayload` words.
pub(crate) fn emit_atom_is_inline_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    atom_id: u32,
) -> Value {
    let bare_blk = fl.builder.create_block();
    let not_bare_blk = fl.builder.create_block();
    let heap_blk = fl.builder.create_block();
    let ap_blk = fl.builder.create_block();
    let false_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I8);

    let is_bare = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::ATOM as i64);
    fl.builder
        .ins()
        .brif(is_bare, bare_blk, &[], not_bare_blk, &[]);

    fl.builder.switch_to_block(bare_blk);
    fl.builder.seal_block(bare_blk);
    let eq_bare = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wp, i64::from(atom_id));
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(eq_bare)]);

    fl.builder.switch_to_block(not_bare_blk);
    fl.builder.seal_block(not_bare_blk);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    let can_load = fl.builder.ins().band(is_heap, non_null);
    fl.builder
        .ins()
        .brif(can_load, heap_blk, &[], false_blk, &[]);

    fl.builder.switch_to_block(heap_blk);
    fl.builder.seal_block(heap_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, wp, FLAT_TAG_OFF);
    let is_ap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::AtomPayload as i64);
    fl.builder.ins().brif(is_ap, ap_blk, &[], false_blk, &[]);

    fl.builder.switch_to_block(ap_blk);
    fl.builder.seal_block(ap_blk);
    let aid = fl.builder.ins().uload32(mf, wp, FLAT_LEN_OFF);
    let eq_ap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, aid, i64::from(atom_id));
    fl.builder.ins().jump(merge_blk, &[BlockArg::Value(eq_ap)]);

    fl.builder.switch_to_block(false_blk);
    fl.builder.seal_block(false_blk);
    let zero = fl.builder.ins().iconst(types::I8, 0);
    fl.builder.ins().jump(merge_blk, &[BlockArg::Value(zero)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    fl.builder.block_params(merge_blk)[0]
}
