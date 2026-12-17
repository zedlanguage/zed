//! Inline Cranelift SSA fast paths for immutable `Bytes` (`SmallBytes` register
//! extraction + `ObjTag::BytesSlice` / `ObjTag::BytesBuf` `uload8`) and length reads.
//!
//! Layout invariants (verified against [`zed_rt::RcHeader`] and
//! [`zed_rt::heap_coll::BytesSliceBody`]):
//! - `BytesSlice`: `+8` = `u8` tag (`15`), `+24` = `buf.tag`, `+32` = `buf.payload`,
//!   `+40` = `offset: u64`, `+48` = `len: u64`.
//! - `BytesBuf`: `+24` = inline `[u8; len]`.
//! - `SmallBytes`: `Word.tag & 0xff == 7`, `(Word.tag >> 8) & 0xff == len (0..=14)`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::{emit_unary_rt_word, unbox_owned_word};
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, classify_index, guard_heap_pre, guard_step, jump_ssa,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_str_fast::ssa_str_licm::{HoistedStrView, SMALL_STR_DATA_OFF, emit_str_view_load};

const BYTES_SLICE_BUF_TAG_OFF: i32 = FLAT_DATA_OFF;
const BYTES_SLICE_BUF_PTR_OFF: i32 = FLAT_DATA_OFF + 8;
const BYTES_SLICE_OFFSET_OFF: i32 = FLAT_DATA_OFF + 16;
const BYTES_SLICE_LEN_OFF: i32 = FLAT_DATA_OFF + 24;

const _: () = {
    assert!(ObjTag::BytesSlice as u8 == 15);
    assert!(ObjTag::BytesBuf as u8 == 14);
    assert!(BYTES_SLICE_BUF_TAG_OFF == 24);
    assert!(BYTES_SLICE_BUF_PTR_OFF == 32);
    assert!(BYTES_SLICE_OFFSET_OFF == 40);
    assert!(BYTES_SLICE_LEN_OFF == 48);
    assert!(tag::SMALL_BYTES == 7);
    assert!(SMALL_INLINE_CAP == 14);
};

fn emit_bytes_get_slow_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: Value,
    cp: Value,
    idx_v: SsaVal,
) -> (Value, Value) {
    let (it, ip) = box_to_word(&mut fl.builder, idx_v);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.coll.bytes_get, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, ct, cp, it, ip]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn wrap_byte_out<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    byte: Value,
    out_repr: ValRepr,
) -> SsaVal {
    if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(byte)
    } else {
        let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
        SsaVal::Word(int_tag, byte)
    }
}

fn emit_small_bytes_extract<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (ct, cp): (Value, Value),
    idx_reg: Value,
    out_repr: ValRepr,
    elide_bounds: bool,
    slow_blk: Block,
) -> SsaVal {
    let sh8 = fl.builder.ins().ushr_imm_u(ct, 8);
    let slen = fl.builder.ins().band_imm_u(sh8, 0xFF);
    let cap_ok = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(&mut fl.builder, cap_ok, slow_blk);
    if !elide_bounds {
        let in_b = fl
            .builder
            .ins()
            .icmp(IntCC::UnsignedLessThan, idx_reg, slen);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
    let in_tag = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, idx_reg, 6);
    let word = fl.builder.ins().select(in_tag, ct, cp);
    let off_hi = fl.builder.ins().iadd_imm_s(idx_reg, 2);
    let off_lo = fl.builder.ins().iadd_imm_s(idx_reg, -6);
    let byte_pos = fl.builder.ins().select(in_tag, off_hi, off_lo);
    let bit_sh = fl.builder.ins().ishl_imm_u(byte_pos, 3);
    let shifted = fl.builder.ins().ushr(word, bit_sh);
    let byte = fl.builder.ins().band_imm_u(shifted, 0xFF);
    wrap_byte_out(fl, byte, out_repr)
}

fn emit_heap_bytes_view(b: &mut FunctionBuilder<'_>, cp: Value, fail_blk: Block) -> (Value, Value) {
    let mf = MachMemFlags::trusted();
    let otag = b.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_buf = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::BytesBuf as i64);
    let (buf_blk, slice_blk, done_blk) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(done_blk, types::I64);
    b.append_block_param(done_blk, types::I64);
    b.ins().brif(is_buf, buf_blk, &[], slice_blk, &[]);

    b.switch_to_block(buf_blk);
    b.seal_block(buf_blk);
    let blen = b.ins().uload32(mf, cp, FLAT_LEN_OFF);
    let bptr = b.ins().iadd_imm_s(cp, i64::from(FLAT_DATA_OFF));
    b.ins().jump(done_blk, &[bptr.into(), blen.into()]);

    b.switch_to_block(slice_blk);
    b.seal_block(slice_blk);
    let is_slice = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::BytesSlice as i64);
    guard_step(b, is_slice, fail_blk);
    let buf_tag = b.ins().load(types::I64, mf, cp, BYTES_SLICE_BUF_TAG_OFF);
    let buf_heap = b
        .ins()
        .icmp_imm_s(IntCC::Equal, buf_tag, tag::HEAP_PTR as i64);
    guard_step(b, buf_heap, fail_blk);
    let buf_ptr = b.ins().load(types::I64, mf, cp, BYTES_SLICE_BUF_PTR_OFF);
    let slice_off = b.ins().load(types::I64, mf, cp, BYTES_SLICE_OFFSET_OFF);
    let slice_len = b.ins().load(types::I64, mf, cp, BYTES_SLICE_LEN_OFF);
    let base = b.ins().iadd(buf_ptr, slice_off);
    let dptr = b.ins().iadd_imm_s(base, i64::from(FLAT_DATA_OFF));
    b.ins().jump(done_blk, &[dptr.into(), slice_len.into()]);

    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
    let ps = b.block_params(done_blk);
    (ps[0], ps[1])
}

fn emit_heap_bytes_len(b: &mut FunctionBuilder<'_>, cp: Value, fail_blk: Block) -> Value {
    let mf = MachMemFlags::trusted();
    let otag = b.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_buf = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::BytesBuf as i64);
    let (buf_blk, slice_blk, done_blk) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(done_blk, types::I64);
    b.ins().brif(is_buf, buf_blk, &[], slice_blk, &[]);

    b.switch_to_block(buf_blk);
    b.seal_block(buf_blk);
    let blen = b.ins().uload32(mf, cp, FLAT_LEN_OFF);
    b.ins().jump(done_blk, &[blen.into()]);

    b.switch_to_block(slice_blk);
    b.seal_block(slice_blk);
    let is_slice = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::BytesSlice as i64);
    guard_step(b, is_slice, fail_blk);
    let slen = b.ins().load(types::I64, mf, cp, BYTES_SLICE_LEN_OFF);
    b.ins().jump(done_blk, &[slen.into()]);

    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
    b.block_params(done_blk)[0]
}

fn emit_bytes_slice_uload8<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (ct, cp): (Value, Value),
    idx_reg: Value,
    out_repr: ValRepr,
    elide_bounds: bool,
    slow_blk: Block,
) -> SsaVal {
    guard_heap_pre(&mut fl.builder, ct, None, slow_blk);
    let (data_ptr, len) = emit_heap_bytes_view(&mut fl.builder, cp, slow_blk);
    if !elide_bounds {
        let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
    let byte_ptr = fl.builder.ins().iadd(data_ptr, idx_reg);
    let byte = fl
        .builder
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), byte_ptr, 0);
    wrap_byte_out(fl, byte, out_repr)
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared fast-path dispatch helper"
)]
fn emit_bytes_get_inline<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (ct, cp): (Value, Value),
    idx_ok: Option<Value>,
    idx_reg: Value,
    out_repr: ValRepr,
    elide_bounds: bool,
    slow_blk: Block,
    merge_blk: Block,
) {
    if let Some(ok) = idx_ok {
        guard_step(&mut fl.builder, ok, slow_blk);
    }
    if let Some(view) = fl.mctx.ext.hoisted_strs.get((ct, cp)) {
        let byte = emit_str_view_load(&mut fl.builder, view, idx_reg, slow_blk);
        let fast = wrap_byte_out(fl, byte, out_repr);
        jump_ssa(&mut fl.builder, merge_blk, fast);
        return;
    }
    let (small_blk, heap_blk) = (fl.builder.create_block(), fl.builder.create_block());
    let low = fl.builder.ins().band_imm_u(ct, 0xFF);
    let is_small = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, low, tag::SMALL_BYTES as i64);
    fl.builder
        .ins()
        .brif(is_small, small_blk, &[], heap_blk, &[]);

    fl.builder.switch_to_block(small_blk);
    fl.builder.seal_block(small_blk);
    let sm_val = emit_small_bytes_extract(fl, (ct, cp), idx_reg, out_repr, elide_bounds, slow_blk);
    jump_ssa(&mut fl.builder, merge_blk, sm_val);

    fl.builder.switch_to_block(heap_blk);
    fl.builder.seal_block(heap_blk);
    let sl_val = emit_bytes_slice_uload8(fl, (ct, cp), idx_reg, out_repr, elide_bounds, slow_blk);
    jump_ssa(&mut fl.builder, merge_blk, sl_val);
}

/// Emits `PrimOp::BytesGet` with inline `SmallBytes` register extraction and
/// `BytesSlice` -> `uload8` fast paths, plus cold C-ABI fallback.
pub(crate) fn emit_bytes_get_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    elide_bounds: bool,
) -> SsaVal {
    let bs_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (ct, cp) = box_to_word(&mut fl.builder, bs_v);
    let idx_fast = classify_index(&mut fl.builder, idx_v, elide_bounds);
    let Some((idx_ok, idx_reg, elide)) =
        idx_fast.filter(|_| matches!(out_repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord))
    else {
        let (rt, rp) = emit_bytes_get_slow_word(fl, ct, cp, idx_v);
        return unbox_owned_word(fl, out_repr, rt, rp);
    };
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let mut tys = Vec::with_capacity(2);
    out_repr.push_block_types(&mut tys);
    for ty in tys {
        fl.builder.append_block_param(merge_blk, ty);
    }

    emit_bytes_get_inline(
        fl,
        (ct, cp),
        idx_ok,
        idx_reg,
        out_repr,
        elide,
        slow_blk,
        merge_blk,
    );

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = emit_bytes_get_slow_word(fl, ct, cp, idx_v);
    let slow_val = unbox_owned_word(fl, out_repr, rt, rp);
    jump_ssa(&mut fl.builder, merge_blk, slow_val);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    }
}

/// Emits fused `ElseHandle(BytesGet)` jumping directly to `merge_blk` on both
/// `SmallBytes` and `BytesSlice` fast paths with zero runtime call or atom-dispatch check.
pub(crate) fn emit_fused_bytes_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    out_reprs: &[ValRepr],
    elide_bounds: bool,
) -> (Block, Value, Value) {
    let bs_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (idx_ok, idx_reg, elide) = match idx_v {
        SsaVal::I64(i) => (None, i, elide_bounds),
        _ => {
            let (it, ip) = box_to_word(&mut fl.builder, idx_v);
            (
                Some(
                    fl.builder
                        .ins()
                        .icmp_imm_s(IntCC::Equal, it, tag::INT as i64),
                ),
                ip,
                false,
            )
        }
    };
    let (ct, cp) = box_to_word(&mut fl.builder, bs_v);
    let merge_blk = fl.builder.create_block();
    let mut tys = Vec::with_capacity(out_reprs.len() * 2);
    for &r in out_reprs {
        r.push_block_types(&mut tys);
    }
    for ty in tys {
        fl.builder.append_block_param(merge_blk, ty);
    }
    let slow_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);

    emit_bytes_get_inline(
        fl,
        (ct, cp),
        idx_ok,
        idx_reg,
        out_repr,
        elide,
        slow_blk,
        merge_blk,
    );

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (bt, bp) = emit_bytes_get_slow_word(fl, ct, cp, idx_v);
    (merge_blk, bt, bp)
}

/// Emits `PrimOp::BytesLen` with inline `SmallBytes` and `BytesSlice` length loads
/// and cold fallback to `zed_jit_len`.
pub(crate) fn emit_bytes_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    if !matches!(out_repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord) {
        return emit_unary_rt_word(fl, inputs, fl.mctx.rt.len, out_repr);
    }
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (ct, cp) = box_to_word(&mut fl.builder, val);
    let (small_blk, heap_blk) = (fl.builder.create_block(), fl.builder.create_block());
    let (slow_blk, merge_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.set_cold_block(slow_blk);
    let mut tys = Vec::with_capacity(2);
    out_repr.push_block_types(&mut tys);
    for ty in tys {
        fl.builder.append_block_param(merge_blk, ty);
    }

    let low_byte = fl.builder.ins().band_imm_u(ct, 0xff);
    let is_small = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, low_byte, tag::SMALL_BYTES as i64);
    fl.builder
        .ins()
        .brif(is_small, small_blk, &[], heap_blk, &[]);

    fl.builder.switch_to_block(small_blk);
    fl.builder.seal_block(small_blk);
    let shifted = fl.builder.ins().ushr_imm_u(ct, 8);
    let sm_len = fl.builder.ins().band_imm_u(shifted, 0xff);
    let sm_val = wrap_byte_out(fl, sm_len, out_repr);
    jump_ssa(&mut fl.builder, merge_blk, sm_val);

    fl.builder.switch_to_block(heap_blk);
    fl.builder.seal_block(heap_blk);
    guard_heap_pre(&mut fl.builder, ct, None, slow_blk);
    let len = emit_heap_bytes_len(&mut fl.builder, cp, slow_blk);
    let fast_val = wrap_byte_out(fl, len, out_repr);
    jump_ssa(&mut fl.builder, merge_blk, fast_val);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.len, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, ct, cp]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let slow_val = unbox_owned_word(fl, out_repr, rt, rp);
    jump_ssa(&mut fl.builder, merge_blk, slow_val);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    }
}

/// Emits the `(data_ptr, byte_len)` contiguous view of a `Bytes` `Word` `(ct, cp)`.
///
/// Handles both `SmallBytes` (`<= 14` inline bytes spilled to a 16-byte stack slot)
/// and `ObjTag::BytesSlice` (`buf_ptr + slice_off + FLAT_DATA_OFF`).
pub(crate) fn emit_bytes_view(b: &mut FunctionBuilder<'_>, ct: Value, cp: Value) -> HoistedStrView {
    let done = b.create_block();
    b.append_block_param(done, types::I64);
    b.append_block_param(done, types::I64);
    let none = b.create_block();
    b.set_cold_block(none);
    let (small, heap) = (b.create_block(), b.create_block());
    let slot = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
    let low = b.ins().band_imm_u(ct, 0xFF);
    let is_small = b
        .ins()
        .icmp_imm_s(IntCC::Equal, low, tag::SMALL_BYTES as i64);
    b.ins().brif(is_small, small, &[], heap, &[]);

    b.switch_to_block(small);
    b.seal_block(small);
    let sh8 = b.ins().ushr_imm_u(ct, 8);
    let slen = b.ins().band_imm_u(sh8, 0xFF);
    let cap_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(b, cap_ok, none);
    b.ins().stack_store(types::I64, ct, slot, 0);
    b.ins().stack_store(types::I64, cp, slot, 8);
    let sptr = b.ins().stack_addr(types::I64, slot, SMALL_STR_DATA_OFF);
    b.ins().jump(done, &[sptr.into(), slen.into()]);

    b.switch_to_block(heap);
    b.seal_block(heap);
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, none);
    let (dptr, blen) = emit_heap_bytes_view(b, cp, none);
    b.ins().jump(done, &[dptr.into(), blen.into()]);

    b.switch_to_block(none);
    b.seal_block(none);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(done, &[zero.into(), zero.into()]);

    b.switch_to_block(done);
    b.seal_block(done);
    let ps = b.block_params(done);
    HoistedStrView {
        data_ptr: ps[0],
        byte_len: ps[1],
    }
}
