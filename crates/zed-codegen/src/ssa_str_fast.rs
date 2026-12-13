//! Inline Cranelift SSA fast paths for `Utf8String` byte inspection (`StrByteLen`,
//! `StrByteAt`), `AtomIs`, and flat `ObjTag::Record` 2-slot field reads (`Wave O6`).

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
use crate::ssa_prim_small_int::SMALL_INT_NONLOOP_MAX_FUNCS;

const RECORD_SLOT_BYTES: i32 = 24;
const RECORD_VAL_TAG_OFF: i32 = 8;
const RECORD_VAL_PAY_OFF: i32 = 16;

const _: () = {
    assert!(ObjTag::RopeLeaf as u64 == 2);
    assert!(ObjTag::Record as u64 == 8);
    assert!(tag::SMALL_STR == 6);
    assert!(SMALL_INLINE_CAP == 14);
    assert!(std::mem::size_of::<zed_rt::RecordField>() == RECORD_SLOT_BYTES as usize);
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

/// Returns `true` when `(in_loop, func_count, dismantle_take)` qualifies for inline
/// 2-slot `ObjTag::Record` field-load lowering.
#[must_use]
pub(crate) const fn record_get_fast_eligible(
    in_loop: bool,
    func_count: usize,
    dismantle_take: bool,
) -> bool {
    !dismantle_take && (in_loop || func_count <= SMALL_INT_NONLOOP_MAX_FUNCS)
}

/// Emits an inline 2-slot `ObjTag::Record` field read fast path when inside a loop
/// (or in small modules `<= 32` functions), falling back to `zed_jit_record_get`.
pub(crate) fn try_emit_record_get_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rt: Value,
    rp: Value,
    field_id: u32,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> Option<SsaVal> {
    let in_loop = fl.mctx.ext.theta_depth > 0;
    if !record_get_fast_eligible(in_loop, fl.mctx.zir.funcs.len(), dismantle_take) {
        return None;
    }
    let (slow_blk, merge_blk) = create_word_slow_merge(fl);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, rt, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let mf = MachMemFlags::trusted();
    let otag = fl.builder.ins().uload8(types::I64, mf, rp, FLAT_TAG_OFF);
    let is_rec = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::Record as i64);
    guard_step(&mut fl.builder, is_rec, slow_blk);
    let rlen = fl.builder.ins().uload32(mf, rp, FLAT_LEN_OFF);

    // Probe sorted slot 0 and slot 1 (covers 1-2 field structs like ByteSpan/HttpHeaderSpan).
    let slot0_ok = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThan, rlen, 0);
    guard_step(&mut fl.builder, slot0_ok, slow_blk);
    let k0 = fl.builder.ins().uload32(mf, rp, FLAT_DATA_OFF);
    let hit0 = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, k0, i64::from(field_id));
    let hit0_blk = fl.builder.create_block();
    let try1_blk = fl.builder.create_block();
    fl.builder.ins().brif(hit0, hit0_blk, &[], try1_blk, &[]);

    fl.builder.switch_to_block(hit0_blk);
    fl.builder.seal_block(hit0_blk);
    emit_record_slot_load(fl, mf, rp, FLAT_DATA_OFF, merge_blk);

    fl.builder.switch_to_block(try1_blk);
    fl.builder.seal_block(try1_blk);
    let slot1_ok = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThan, rlen, 1);
    guard_step(&mut fl.builder, slot1_ok, slow_blk);
    let k1 = fl
        .builder
        .ins()
        .uload32(mf, rp, FLAT_DATA_OFF + RECORD_SLOT_BYTES);
    let hit1 = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, k1, i64::from(field_id));
    guard_step(&mut fl.builder, hit1, slow_blk);
    emit_record_slot_load(fl, mf, rp, FLAT_DATA_OFF + RECORD_SLOT_BYTES, merge_blk);

    emit_record_get_slow(fl, rt, rp, field_id, slow_blk, merge_blk);
    Some(finish_word_merge_owned(fl, merge_blk, out_repr))
}

fn emit_record_slot_load<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mf: MachMemFlags,
    rp: Value,
    slot_off: i32,
    merge_blk: Block,
) {
    let et = fl
        .builder
        .ins()
        .load(types::I64, mf, rp, slot_off + RECORD_VAL_TAG_OFF);
    let ep = fl
        .builder
        .ins()
        .load(types::I64, mf, rp, slot_off + RECORD_VAL_PAY_OFF);
    crate::ssa_stack_fast::emit_tuple_elem_inc_rc(fl, mf, et, ep, merge_blk);
}

fn emit_record_get_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rt: Value,
    rp: Value,
    field_id: u32,
    slow_blk: Block,
    merge_blk: Block,
) {
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let fid = fl.builder.ins().iconst(types::I32, i64::from(field_id));
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.record_get, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, rt, rp, fid]);
    let (ot, op) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(ot), BlockArg::Value(op)]);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn record_get_eligibility_matches_loop_and_size_budget() {
        assert!(record_get_fast_eligible(true, 1000, false));
        assert!(record_get_fast_eligible(false, 1, false));
        assert!(record_get_fast_eligible(
            false,
            SMALL_INT_NONLOOP_MAX_FUNCS,
            false
        ));
        assert!(!record_get_fast_eligible(
            false,
            SMALL_INT_NONLOOP_MAX_FUNCS + 1,
            false
        ));
        assert!(!record_get_fast_eligible(true, 1, true));
        assert!(!record_get_fast_eligible(false, 1, true));
    }
}
