//! Inline Cranelift SSA fast paths for immutable `Bytes` (`ObjTag::BytesSlice` /
//! `ObjTag::BytesBuf` + inline `SmallBytes`) indexing (`uload8`) and length reads.
//!
//! Layout invariants (verified against [`zed_rt::RcHeader`] and
//! [`zed_rt::heap_coll::BytesSliceBody`]):
//! - `BytesSlice`: `+8` = `u8` tag (`15`), `+24` = `buf.tag`, `+32` = `buf.payload`,
//!   `+40` = `offset: u64`, `+48` = `len: u64`.
//! - `BytesBuf`: `+24` = inline `[u8; len]`.
//! - `SmallBytes`: `Word.tag & 0xff == 7`, `(Word.tag >> 8) & 0xff == len (0..=14)`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::{emit_unary_rt_word, unbox_owned_word};
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_TAG_OFF, classify_index, guard_heap_pre, guard_step, jump_ssa,
};
use crate::ssa_lower::FuncLowerCtx;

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

fn emit_bytes_slice_uload8<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (ct, cp): (Value, Value),
    idx_ok: Option<Value>,
    idx_reg: Value,
    out_repr: ValRepr,
    elide_bounds: bool,
    slow_blk: Block,
) -> SsaVal {
    guard_heap_pre(&mut fl.builder, ct, idx_ok, slow_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_slice = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::BytesSlice as i64);
    guard_step(&mut fl.builder, is_slice, slow_blk);
    if !elide_bounds {
        let len = fl
            .builder
            .ins()
            .load(types::I64, mf, cp, BYTES_SLICE_LEN_OFF);
        let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
    let buf_tag = fl
        .builder
        .ins()
        .load(types::I64, mf, cp, BYTES_SLICE_BUF_TAG_OFF);
    let buf_is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, buf_tag, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, buf_is_heap, slow_blk);
    let buf_ptr = fl
        .builder
        .ins()
        .load(types::I64, mf, cp, BYTES_SLICE_BUF_PTR_OFF);
    let slice_off = fl
        .builder
        .ins()
        .load(types::I64, mf, cp, BYTES_SLICE_OFFSET_OFF);
    let pos = fl.builder.ins().iadd(slice_off, idx_reg);
    let byte_ptr = fl.builder.ins().iadd(buf_ptr, pos);
    let byte = fl
        .builder
        .ins()
        .uload8(types::I64, mf, byte_ptr, FLAT_DATA_OFF);
    if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(byte)
    } else {
        let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
        SsaVal::Word(int_tag, byte)
    }
}

/// Emits `PrimOp::BytesGet` with an inline `BytesSlice` -> `uload8` fast path
/// (eliding bounds check when `elide_bounds == true`) and cold C-ABI fallback.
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

    let fast_val =
        emit_bytes_slice_uload8(fl, (ct, cp), idx_ok, idx_reg, out_repr, elide, slow_blk);
    jump_ssa(&mut fl.builder, merge_blk, fast_val);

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

/// Emits fused `ElseHandle(BytesGet)` jumping directly to `merge_blk` on the
/// `BytesSlice` `uload8` fast path with zero runtime call or atom-dispatch check.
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

    let fast_val =
        emit_bytes_slice_uload8(fl, (ct, cp), idx_ok, idx_reg, out_repr, elide, slow_blk);
    jump_ssa(&mut fl.builder, merge_blk, fast_val);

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
    let heap_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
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
    let small_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_small, small_blk, &[], heap_blk, &[]);

    fl.builder.switch_to_block(small_blk);
    fl.builder.seal_block(small_blk);
    let shifted = fl.builder.ins().ushr_imm_u(ct, 8);
    let sm_len = fl.builder.ins().band_imm_u(shifted, 0xff);
    let sm_val = if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(sm_len)
    } else {
        SsaVal::Word(fl.builder.ins().iconst(types::I64, tag::INT as i64), sm_len)
    };
    jump_ssa(&mut fl.builder, merge_blk, sm_val);

    fl.builder.switch_to_block(heap_blk);
    fl.builder.seal_block(heap_blk);
    guard_heap_pre(&mut fl.builder, ct, None, slow_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_slice = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::BytesSlice as i64);
    guard_step(&mut fl.builder, is_slice, slow_blk);
    let len = fl
        .builder
        .ins()
        .load(types::I64, mf, cp, BYTES_SLICE_LEN_OFF);
    let fast_val = if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(len)
    } else {
        SsaVal::Word(fl.builder.ins().iconst(types::I64, tag::INT as i64), len)
    };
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
