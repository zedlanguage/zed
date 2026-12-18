//! Inline Cranelift SSA fast paths for `Utf8String` byte inspection (`StrByteLen`,
//! `StrByteAt`) and zero-allocation stack-slot `RopeConcat` flattening.
//!
//! All fast paths fail closed to the C-ABI runtime slow path inside `@cryptosafe`
//! functions to prevent secret-dependent control flow.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, InstBuilder, MachMemFlags, StackSlot, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{ObjTag, RopeConcatBody, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step, jump_ssa};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_domain::is_cryptosafe_func;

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

fn wrap_int_out(b: &mut FunctionBuilder<'_>, val: Value, out_repr: ValRepr) -> SsaVal {
    if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(val)
    } else {
        let int_tag = b.ins().iconst(types::I64, tag::INT as i64);
        SsaVal::Word(int_tag, val)
    }
}

fn create_int_slow_merge(b: &mut FunctionBuilder<'_>, out_repr: ValRepr) -> (Block, Block) {
    let (slow_blk, merge_blk) = (b.create_block(), b.create_block());
    b.set_cold_block(slow_blk);
    let mut tys = Vec::with_capacity(2);
    out_repr.push_block_types(&mut tys);
    for ty in tys {
        b.append_block_param(merge_blk, ty);
    }
    (slow_blk, merge_blk)
}

fn finish_int_merge(b: &mut FunctionBuilder<'_>, merge_blk: Block, out_repr: ValRepr) -> SsaVal {
    b.switch_to_block(merge_blk);
    b.seal_block(merge_blk);
    let ps = b.block_params(merge_blk);
    if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    }
}

fn call_str_byte_len_rt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    st: Value,
    sp: Value,
) -> (Value, Value) {
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.str_ops.byte_len, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, st, sp]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn emit_str_byte_len_unhoisted(
    b: &mut FunctionBuilder<'_>,
    (st, sp): (Value, Value),
    out_repr: ValRepr,
    slow_blk: Block,
    merge_blk: Block,
) {
    let (small_chk, heap_blk) = (b.create_block(), b.create_block());
    let low = b.ins().band_imm_u(st, 0xFF);
    let is_small = b.ins().icmp_imm_s(IntCC::Equal, low, tag::SMALL_STR as i64);
    b.ins().brif(is_small, small_chk, &[], heap_blk, &[]);

    b.switch_to_block(small_chk);
    b.seal_block(small_chk);
    let shifted = b.ins().ushr_imm_u(st, 8);
    let slen = b.ins().band_imm_u(shifted, 0xFF);
    let len_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(b, len_ok, slow_blk);
    let sm_out = wrap_int_out(b, slen, out_repr);
    jump_ssa(b, merge_blk, sm_out);

    b.switch_to_block(heap_blk);
    b.seal_block(heap_blk);
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, slow_blk);
    let mf = MachMemFlags::trusted();
    let otag = b.ins().uload8(types::I64, mf, sp, FLAT_TAG_OFF);
    let is_leaf = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeLeaf as i64);
    let (leaf_ok, concat_blk) = (b.create_block(), b.create_block());
    b.ins().brif(is_leaf, leaf_ok, &[], concat_blk, &[]);

    b.switch_to_block(leaf_ok);
    b.seal_block(leaf_ok);
    let rlen = b.ins().uload32(mf, sp, FLAT_LEN_OFF);
    let lf_out = wrap_int_out(b, rlen, out_repr);
    jump_ssa(b, merge_blk, lf_out);

    b.switch_to_block(concat_blk);
    b.seal_block(concat_blk);
    let is_concat = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeConcat as i64);
    guard_step(b, is_concat, slow_blk);
    let clen = b.ins().load(types::I64, mf, sp, ROPE_TOTAL_BYTES_OFF);
    let cc_out = wrap_int_out(b, clen, out_repr);
    jump_ssa(b, merge_blk, cc_out);
}

/// Emits `PrimOp::StrByteLen` with hoisted-view O(1) register fast path and inline
/// zero-call paths for `SmallString`, `ObjTag::RopeLeaf`, and `ObjTag::RopeConcat`.
pub(crate) fn emit_str_byte_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (st, sp) = box_to_word(&mut fl.builder, val);
    if is_cryptosafe_func(fl) || !matches!(out_repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord) {
        let (rt, rp) = call_str_byte_len_rt(fl, st, sp);
        return unbox_owned_word(fl, out_repr, rt, rp);
    }
    let (slow_blk, merge_blk) = create_int_slow_merge(&mut fl.builder, out_repr);
    if let Some(view) = fl.mctx.ext.hoisted_strs.get((st, sp)) {
        let b = &mut fl.builder;
        let valid = b.ins().icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
        guard_step(b, valid, slow_blk);
        let hv_out = wrap_int_out(b, view.byte_len, out_repr);
        jump_ssa(b, merge_blk, hv_out);
    } else {
        emit_str_byte_len_unhoisted(&mut fl.builder, (st, sp), out_repr, slow_blk, merge_blk);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_str_byte_len_rt(fl, st, sp);
    let slow_val = unbox_owned_word(fl, out_repr, rt, rp);
    jump_ssa(&mut fl.builder, merge_blk, slow_val);
    finish_int_merge(&mut fl.builder, merge_blk, out_repr)
}

/// Branchless register extraction of byte `ip` from a `SmallString` `(st, sp)`.
pub(crate) fn emit_small_str_byte_val(
    b: &mut FunctionBuilder<'_>,
    st: Value,
    sp: Value,
    ip: Value,
    slow_blk: Block,
) -> Value {
    let sh8 = b.ins().ushr_imm_u(st, 8);
    let slen = b.ins().band_imm_u(sh8, 0xFF);
    let cap_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(b, cap_ok, slow_blk);
    let in_b = b.ins().icmp(IntCC::UnsignedLessThan, ip, slen);
    guard_step(b, in_b, slow_blk);
    let in_tag = b.ins().icmp_imm_u(IntCC::UnsignedLessThan, ip, 6);
    let word = b.ins().select(in_tag, st, sp);
    let off_hi = b.ins().iadd_imm_s(ip, 2);
    let off_lo = b.ins().iadd_imm_s(ip, -6);
    let byte_pos = b.ins().select(in_tag, off_hi, off_lo);
    let bit_sh = b.ins().ishl_imm_u(byte_pos, 3);
    let shifted = b.ins().ushr(word, bit_sh);
    b.ins().band_imm_u(shifted, 0xFF)
}

/// Inline `HEAP_PTR -> ObjTag::RopeLeaf` bounds-checked `uload8` byte load.
pub(crate) fn emit_leaf_str_byte_val(
    b: &mut FunctionBuilder<'_>,
    st: Value,
    sp: Value,
    ip: Value,
    slow_blk: Block,
) -> Value {
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, slow_blk);
    let mf = MachMemFlags::trusted();
    let otag = b.ins().uload8(types::I64, mf, sp, FLAT_TAG_OFF);
    let is_leaf = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeLeaf as i64);
    guard_step(b, is_leaf, slow_blk);
    let rlen = b.ins().uload32(mf, sp, FLAT_LEN_OFF);
    let r_in_b = b.ins().icmp(IntCC::UnsignedLessThan, ip, rlen);
    guard_step(b, r_in_b, slow_blk);
    let bptr = b.ins().iadd(sp, ip);
    b.ins().uload8(types::I64, mf, bptr, FLAT_DATA_OFF)
}

/// Emits `PrimOp::StrByteAt` with inline zero-call fast paths for hoisted views,
/// `SmallString` (branchless register shift), and `ObjTag::RopeLeaf` (direct load).
pub(crate) fn emit_str_byte_at_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let sval = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let ival = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (st, sp) = box_to_word(&mut fl.builder, sval);
    let (it, ip) = box_to_word(&mut fl.builder, ival);
    if is_cryptosafe_func(fl) || !matches!(out_repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord) {
        let (rt, rp) = ssa_str_licm::call_str_byte_at_rt(fl, st, sp, it, ip);
        return unbox_owned_word(fl, out_repr, rt, rp);
    }
    let hoisted = fl.mctx.ext.hoisted_strs.get((st, sp));
    let (slow_blk, merge_blk) = create_int_slow_merge(&mut fl.builder, out_repr);
    let b = &mut fl.builder;

    if let SsaVal::Word(tag_v, _) = ival {
        let idx_int = b.ins().icmp_imm_s(IntCC::Equal, tag_v, tag::INT as i64);
        guard_step(b, idx_int, slow_blk);
    } else if !matches!(ival, SsaVal::I64(_)) {
        b.ins().jump(slow_blk, &[]);
        return finish_str_byte_at_slow(fl, st, sp, it, ip, slow_blk, merge_blk, out_repr);
    }
    if let Some(view) = hoisted {
        let byte = ssa_str_licm::emit_str_view_load(b, view, ip, slow_blk);
        let hv_out = wrap_int_out(b, byte, out_repr);
        jump_ssa(b, merge_blk, hv_out);
        return finish_str_byte_at_slow(fl, st, sp, it, ip, slow_blk, merge_blk, out_repr);
    }

    let (leaf_blk, small_chk) = (b.create_block(), b.create_block());
    let low = b.ins().band_imm_u(st, 0xFF);
    let is_small = b.ins().icmp_imm_s(IntCC::Equal, low, tag::SMALL_STR as i64);
    b.ins().brif(is_small, small_chk, &[], leaf_blk, &[]);

    b.switch_to_block(small_chk);
    b.seal_block(small_chk);
    let sbyte = emit_small_str_byte_val(b, st, sp, ip, slow_blk);
    let sm_out = wrap_int_out(b, sbyte, out_repr);
    jump_ssa(b, merge_blk, sm_out);

    b.switch_to_block(leaf_blk);
    b.seal_block(leaf_blk);
    let rbyte = emit_leaf_str_byte_val(b, st, sp, ip, slow_blk);
    let lf_out = wrap_int_out(b, rbyte, out_repr);
    jump_ssa(b, merge_blk, lf_out);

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
    let (rt, rp) = ssa_str_licm::call_str_byte_at_rt(fl, st, sp, it, ip);
    let slow_val = unbox_owned_word(fl, out_repr, rt, rp);
    jump_ssa(&mut fl.builder, merge_blk, slow_val);
    finish_int_merge(&mut fl.builder, merge_blk, out_repr)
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
