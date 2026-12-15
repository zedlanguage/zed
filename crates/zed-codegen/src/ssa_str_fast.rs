//! Inline Cranelift SSA fast paths for `Utf8String` byte inspection (`StrByteLen`,

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::FuncLowerCtx;

/// Preheader `Utf8String` `(data_ptr, byte_len)` view hoisting out of `Theta` loops.
#[path = "ssa_str_licm.rs"]
pub(crate) mod ssa_str_licm;

const _: () = {
    assert!(ObjTag::RopeLeaf as u64 == 2);
    assert!(tag::SMALL_STR == 6);
    assert!(SMALL_INLINE_CAP == 14);
};

/// Emits `PrimOp::StrByteLen` with inline zero-call fast paths for `SmallString`
/// (`0..=14` inline bytes) and `ObjTag::RopeLeaf`, falling back to `zed_jit_str_byte_len`.
pub(crate) fn emit_str_byte_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (st, sp) = box_to_word(&mut fl.builder, val);
    let (slow_blk, merge_blk) = create_word_slow_merge(fl);
    let leaf_blk = fl.builder.create_block();

    // Fast path 1: inline SmallString ((st & 0xFF) == SMALL_STR && ((st >> 8) & 0xFF) <= 14).
    let low = fl.builder.ins().band_imm_u(st, 0xFF);
    let is_small = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, low, tag::SMALL_STR as i64);
    let small_chk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_small, small_chk, &[], leaf_blk, &[]);

    fl.builder.switch_to_block(small_chk);
    fl.builder.seal_block(small_chk);
    let shifted = fl.builder.ins().ushr_imm_u(st, 8);
    let slen = fl.builder.ins().band_imm_u(shifted, 0xFF);
    let len_ok = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(&mut fl.builder, len_ok, slow_blk);
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder.ins().jump(
        merge_blk,
        &[BlockArg::Value(int_tag), BlockArg::Value(slen)],
    );

    // Fast path 2: heap ObjTag::RopeLeaf (len at +12).
    fl.builder.switch_to_block(leaf_blk);
    fl.builder.seal_block(leaf_blk);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let mf = MachMemFlags::trusted();
    let otag = fl.builder.ins().uload8(types::I64, mf, sp, FLAT_TAG_OFF);
    let is_leaf = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeLeaf as i64);
    guard_step(&mut fl.builder, is_leaf, slow_blk);
    let rlen = fl.builder.ins().uload32(mf, sp, FLAT_LEN_OFF);
    let it2 = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(it2), BlockArg::Value(rlen)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.str_ops.byte_len, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, st, sp]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    finish_word_merge_owned(fl, merge_blk, out_repr)
}

/// Emits `PrimOp::StrByteAt` with inline zero-call fast paths for `SmallString`
/// (branchless register shift) and `ObjTag::RopeLeaf` (direct byte load), falling back
/// to `zed_jit_str_byte_at` for `RopeConcat` or `#outOfBounds`.
pub(crate) fn emit_str_byte_at_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let sval = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let ival = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (st, sp) = box_to_word(&mut fl.builder, sval);
    let (it, ip) = box_to_word(&mut fl.builder, ival);
    let (slow_blk, merge_blk) = create_word_slow_merge(fl);

    if let SsaVal::Word(tag_v, _) = ival {
        let idx_int = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, tag_v, tag::INT as i64);
        guard_step(&mut fl.builder, idx_int, slow_blk);
    } else if !matches!(ival, SsaVal::I64(_)) {
        fl.builder.ins().jump(slow_blk, &[]);
        return finish_str_byte_at_slow(fl, st, sp, it, ip, slow_blk, merge_blk, out_repr);
    }
    if let Some(view) = fl.mctx.ext.hoisted_strs.get((st, sp)) {
        let byte = ssa_str_licm::emit_str_view_load(&mut fl.builder, view, ip, slow_blk);
        let it0 = fl.builder.ins().iconst(types::I64, tag::INT as i64);
        let args = [BlockArg::Value(it0), BlockArg::Value(byte)];
        fl.builder.ins().jump(merge_blk, &args);
        return finish_str_byte_at_slow(fl, st, sp, it, ip, slow_blk, merge_blk, out_repr);
    }

    let leaf_blk = fl.builder.create_block();
    let small_chk = fl.builder.create_block();
    let low = fl.builder.ins().band_imm_u(st, 0xFF);
    let is_small = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, low, tag::SMALL_STR as i64);
    fl.builder
        .ins()
        .brif(is_small, small_chk, &[], leaf_blk, &[]);

    fl.builder.switch_to_block(small_chk);
    fl.builder.seal_block(small_chk);
    emit_small_str_byte_at(fl, st, sp, ip, slow_blk, merge_blk);

    // Fast path 2: ObjTag::RopeLeaf direct byte load at sp + ip + 24.
    fl.builder.switch_to_block(leaf_blk);
    fl.builder.seal_block(leaf_blk);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let mf = MachMemFlags::trusted();
    let otag = fl.builder.ins().uload8(types::I64, mf, sp, FLAT_TAG_OFF);
    let is_leaf = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeLeaf as i64);
    guard_step(&mut fl.builder, is_leaf, slow_blk);
    let rlen = fl.builder.ins().uload32(mf, sp, FLAT_LEN_OFF);
    let r_in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, ip, rlen);
    guard_step(&mut fl.builder, r_in_b, slow_blk);
    let bptr = fl.builder.ins().iadd(sp, ip);
    let rbyte = fl.builder.ins().uload8(types::I64, mf, bptr, FLAT_DATA_OFF);
    let it2 = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(it2), BlockArg::Value(rbyte)]);

    finish_str_byte_at_slow(fl, st, sp, it, ip, slow_blk, merge_blk, out_repr)
}

#[expect(clippy::too_many_arguments, reason = "internal slow-block helper")]
fn finish_str_byte_at_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    st: Value,
    sp: Value,
    it: Value,
    ip: Value,
    slow_blk: Block,
    merge_blk: Block,
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.str_ops.byte_at, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, st, sp, it, ip]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    finish_word_merge_owned(fl, merge_blk, out_repr)
}

fn create_word_slow_merge<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) -> (Block, Block) {
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    (slow_blk, merge_blk)
}

fn finish_word_merge_owned<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (mt, mp) = (ps[0], ps[1]);
    unbox_owned_word(fl, out_repr, mt, mp)
}

fn emit_small_str_byte_at<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    st: Value,
    sp: Value,
    ip: Value,
    slow_blk: Block,
    merge_blk: Block,
) {
    let sh8 = fl.builder.ins().ushr_imm_u(st, 8);
    let slen = fl.builder.ins().band_imm_u(sh8, 0xFF);
    let cap_ok = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(&mut fl.builder, cap_ok, slow_blk);
    let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, ip, slen);
    guard_step(&mut fl.builder, in_b, slow_blk);
    let in_tag = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, ip, 6);
    let word = fl.builder.ins().select(in_tag, st, sp);
    let off_hi = fl.builder.ins().iadd_imm_s(ip, 2);
    let off_lo = fl.builder.ins().iadd_imm_s(ip, -6);
    let byte_pos = fl.builder.ins().select(in_tag, off_hi, off_lo);
    let bit_sh = fl.builder.ins().ishl_imm_u(byte_pos, 3);
    let shifted = fl.builder.ins().ushr(word, bit_sh);
    let sbyte = fl.builder.ins().band_imm_u(shifted, 0xFF);
    let it1 = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(it1), BlockArg::Value(sbyte)]);
}
