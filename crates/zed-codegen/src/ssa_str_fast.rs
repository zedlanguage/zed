//! Inline Cranelift SSA fast paths for `Utf8String` byte inspection (`StrByteLen`,
//! `StrByteAt`) and zero-allocation stack-slot `RopeConcat` flattening.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, StackSlot, StackSlotData, StackSlotKind, Value,
    types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{ObjTag, RopeConcatBody, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::FuncLowerCtx;

/// Preheader `Utf8String` `(data_ptr, byte_len)` view hoisting out of `Theta` loops.
#[path = "ssa_str_licm.rs"]
pub(crate) mod ssa_str_licm;

/// Stack-buffer capacity (bytes) for zero-allocation preheader `RopeConcat` flattening.
pub(crate) const ROPE_FLAT_STACK_CAP: u32 = 512;

/// Maximum explicit DFS stack depth (in `Word` entries) during `RopeConcat` flattening.
pub(crate) const ROPE_DFS_STACK_CAP: i64 = 32;

const ROPE_DFS_STACK_BYTES: u32 = (ROPE_DFS_STACK_CAP as u32) * 16;
const ROPE_LEFT_TAG_OFF: i32 = FLAT_DATA_OFF;
const ROPE_LEFT_PTR_OFF: i32 = FLAT_DATA_OFF + 8;
const ROPE_RIGHT_TAG_OFF: i32 = FLAT_DATA_OFF + 16;
const ROPE_RIGHT_PTR_OFF: i32 = FLAT_DATA_OFF + 24;
pub(crate) const ROPE_TOTAL_BYTES_OFF: i32 = FLAT_DATA_OFF + 40;

const _: () = {
    assert!(ObjTag::RopeLeaf as u64 == 2);
    assert!(ObjTag::RopeConcat as u64 == 3);
    assert!(tag::SMALL_STR == 6);
    assert!(SMALL_INLINE_CAP == 14);
    assert!(std::mem::offset_of!(RopeConcatBody, left) == 0);
    assert!(std::mem::offset_of!(RopeConcatBody, right) == 16);
    assert!(std::mem::offset_of!(RopeConcatBody, total_bytes) == 40);
};

fn emit_str_byte_len_heap<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    st: Value,
    sp: Value,
    slow_blk: Block,
    merge_blk: Block,
) {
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
    let (leaf_ok, concat_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder
        .ins()
        .brif(is_leaf, leaf_ok, &[], concat_blk, &[]);

    fl.builder.switch_to_block(leaf_ok);
    fl.builder.seal_block(leaf_ok);
    let rlen = fl.builder.ins().uload32(mf, sp, FLAT_LEN_OFF);
    let it2 = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(it2), BlockArg::Value(rlen)]);

    fl.builder.switch_to_block(concat_blk);
    fl.builder.seal_block(concat_blk);
    let is_concat = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeConcat as i64);
    guard_step(&mut fl.builder, is_concat, slow_blk);
    let clen = fl
        .builder
        .ins()
        .load(types::I64, mf, sp, ROPE_TOTAL_BYTES_OFF);
    let it3 = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(it3), BlockArg::Value(clen)]);
}

/// Emits `PrimOp::StrByteLen` with inline zero-call fast paths for `SmallString`
/// (`0..=14` inline bytes), `ObjTag::RopeLeaf`, and `ObjTag::RopeConcat`, falling back
/// to `zed_jit_str_byte_len`.
pub(crate) fn emit_str_byte_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (st, sp) = box_to_word(&mut fl.builder, val);
    let (slow_blk, merge_blk) = create_word_slow_merge(fl);
    let (small_chk, leaf_blk) = (fl.builder.create_block(), fl.builder.create_block());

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

    fl.builder.switch_to_block(leaf_blk);
    fl.builder.seal_block(leaf_blk);
    emit_str_byte_len_heap(fl, st, sp, slow_blk, merge_blk);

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

    let (leaf_blk, small_chk) = (fl.builder.create_block(), fl.builder.create_block());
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

#[derive(Clone, Copy)]
struct FlattenSlots {
    buf_base: Value,
    dfs_base: Value,
    tmp_slot: StackSlot,
    tmp_base: Value,
    hdr: Block,
    none: Block,
}

fn emit_flatten_step(
    b: &mut FunctionBuilder<'_>,
    fs: FlattenSlots,
    (nt, np): (Value, Value),
    (sp_next, dst): (Value, Value),
) {
    let mf = MachMemFlags::trusted();
    let (sm_blk, hp_blk) = (b.create_block(), b.create_block());
    let (lf_blk, cc_blk) = (b.create_block(), b.create_block());
    for blk in [sm_blk, hp_blk, lf_blk, cc_blk] {
        b.set_cold_block(blk);
    }
    let nlow = b.ins().band_imm_u(nt, 0xFF);
    let is_sm = b
        .ins()
        .icmp_imm_s(IntCC::Equal, nlow, tag::SMALL_STR as i64);
    b.ins().brif(is_sm, sm_blk, &[], hp_blk, &[]);

    b.switch_to_block(sm_blk);
    b.seal_block(sm_blk);
    let sh8 = b.ins().ushr_imm_u(nt, 8);
    let slen = b.ins().band_imm_u(sh8, 0xFF);
    let cap_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(b, cap_ok, fs.none);
    let sm_dst = b.ins().iadd(dst, slen);
    let sm_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        sm_dst,
        i64::from(ROPE_FLAT_STACK_CAP),
    );
    guard_step(b, sm_ok, fs.none);
    b.ins().stack_store(types::I64, nt, fs.tmp_slot, 0);
    b.ins().stack_store(types::I64, np, fs.tmp_slot, 8);
    let dst_ptr = b.ins().iadd(fs.buf_base, dst);
    ssa_str_licm::emit_copy_bytes(b, fs.tmp_base, dst_ptr, slen);
    b.ins().jump(fs.hdr, &[sp_next.into(), sm_dst.into()]);

    b.switch_to_block(hp_blk);
    b.seal_block(hp_blk);
    let is_hp = b.ins().icmp_imm_s(IntCC::Equal, nt, tag::HEAP_PTR as i64);
    guard_step(b, is_hp, fs.none);
    let ctag = b.ins().uload8(types::I64, mf, np, FLAT_TAG_OFF);
    let is_lf = b
        .ins()
        .icmp_imm_s(IntCC::Equal, ctag, ObjTag::RopeLeaf as i64);
    b.ins().brif(is_lf, lf_blk, &[], cc_blk, &[]);

    b.switch_to_block(lf_blk);
    b.seal_block(lf_blk);
    let rlen = b.ins().uload32(mf, np, FLAT_LEN_OFF);
    let lf_dst = b.ins().iadd(dst, rlen);
    let lf_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        lf_dst,
        i64::from(ROPE_FLAT_STACK_CAP),
    );
    guard_step(b, lf_ok, fs.none);
    let src_ptr = b.ins().iadd_imm_s(np, i64::from(FLAT_DATA_OFF));
    let dst_ptr2 = b.ins().iadd(fs.buf_base, dst);
    ssa_str_licm::emit_copy_bytes(b, src_ptr, dst_ptr2, rlen);
    b.ins().jump(fs.hdr, &[sp_next.into(), lf_dst.into()]);

    b.switch_to_block(cc_blk);
    b.seal_block(cc_blk);
    emit_flatten_push_concat(b, fs, (np, ctag), (sp_next, dst));
}

fn emit_flatten_push_concat(
    b: &mut FunctionBuilder<'_>,
    fs: FlattenSlots,
    (np, ctag): (Value, Value),
    (sp_next, dst): (Value, Value),
) {
    let mf = MachMemFlags::trusted();
    let is_cc = b
        .ins()
        .icmp_imm_s(IntCC::Equal, ctag, ObjTag::RopeConcat as i64);
    guard_step(b, is_cc, fs.none);
    let sp_push = b.ins().iadd_imm_s(sp_next, 2);
    let stk_ok = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, sp_push, ROPE_DFS_STACK_CAP);
    guard_step(b, stk_ok, fs.none);
    let p_off = b.ins().ishl_imm_u(sp_next, 4);
    let p_addr = b.ins().iadd(fs.dfs_base, p_off);
    for (src_off, dst_off) in [
        (ROPE_RIGHT_TAG_OFF, 0),
        (ROPE_RIGHT_PTR_OFF, 8),
        (ROPE_LEFT_TAG_OFF, 16),
        (ROPE_LEFT_PTR_OFF, 24),
    ] {
        let v = b.ins().load(types::I64, mf, np, src_off);
        b.ins().store(mf, v, p_addr, dst_off);
    }
    b.ins().jump(fs.hdr, &[sp_push.into(), dst.into()]);
}

/// Iteratively DFS-flattens an `ObjTag::RopeConcat` (`<= ROPE_FLAT_STACK_CAP` bytes)
/// into a stack buffer, jumping to `done(buf_ptr, byte_len)` or `none` on overflow.
pub(crate) fn emit_rope_concat_flatten(
    b: &mut FunctionBuilder<'_>,
    st: Value,
    sp: Value,
    tmp_slot: StackSlot,
    done: Block,
    none: Block,
) {
    let mf = MachMemFlags::trusted();
    let total = b.ins().load(types::I64, mf, sp, ROPE_TOTAL_BYTES_OFF);
    let fits = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        total,
        i64::from(ROPE_FLAT_STACK_CAP),
    );
    guard_step(b, fits, none);
    let flat_slot = b.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        ROPE_FLAT_STACK_CAP,
        3,
    ));
    let dfs_slot = b.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        ROPE_DFS_STACK_BYTES,
        3,
    ));
    let buf_base = b.ins().stack_addr(types::I64, flat_slot, 0);
    let dfs_base = b.ins().stack_addr(types::I64, dfs_slot, 0);
    let tmp_base = b
        .ins()
        .stack_addr(types::I64, tmp_slot, ssa_str_licm::SMALL_STR_DATA_OFF);
    b.ins().stack_store(types::I64, st, dfs_slot, 0);
    b.ins().stack_store(types::I64, sp, dfs_slot, 8);

    let (hdr, pop_blk, fin_blk) = (b.create_block(), b.create_block(), b.create_block());
    for blk in [hdr, pop_blk, fin_blk] {
        b.set_cold_block(blk);
    }
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::I64);
    let (one, zero) = (b.ins().iconst(types::I64, 1), b.ins().iconst(types::I64, 0));
    b.ins().jump(hdr, &[one.into(), zero.into()]);

    b.switch_to_block(hdr);
    let (sp_idx, dst) = (b.block_params(hdr)[0], b.block_params(hdr)[1]);
    let has_more = b.ins().icmp_imm_u(IntCC::NotEqual, sp_idx, 0);
    b.ins().brif(has_more, pop_blk, &[], fin_blk, &[]);

    b.switch_to_block(fin_blk);
    b.seal_block(fin_blk);
    b.ins().jump(done, &[buf_base.into(), dst.into()]);

    b.switch_to_block(pop_blk);
    b.seal_block(pop_blk);
    let sp_next = b.ins().iadd_imm_s(sp_idx, -1);
    let e_off = b.ins().ishl_imm_u(sp_next, 4);
    let entry = b.ins().iadd(dfs_base, e_off);
    let nt = b.ins().load(types::I64, mf, entry, 0);
    let np = b.ins().load(types::I64, mf, entry, 8);
    let fs = FlattenSlots {
        buf_base,
        dfs_base,
        tmp_slot,
        tmp_base,
        hdr,
        none,
    };
    emit_flatten_step(b, fs, (nt, np), (sp_next, dst));
    b.seal_block(hdr);
}
