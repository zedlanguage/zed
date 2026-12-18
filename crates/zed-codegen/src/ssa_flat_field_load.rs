//! Inline unboxed flat-array & byte-buffer element loads for `ArrayGet` on
//! record-field (`w.qs[idx]`, `x.qs[idx]`), tuple-field, nested-array (`[[f64]]`),
//! and `FusedElse` `BoxedWord` collections (`Wave O18`).
//!
//! Layout invariants (verified against [`zed_rt::RcHeader`] and
//! [`zed_rt::heap_coll::BytesSliceBody`]):
//! - `FlatI64` (`ObjTag = 20`) / `FlatF64` (`ObjTag = 21`): `+12` = `u32` len,
//!   `+24` = inline 8-byte-aligned `[i64; cap]` / `[f64; cap]`.
//! - `BytesBuf` (`ObjTag = 14`): `+12` = `u32` len, `+24` = inline `[u8; len]`.
//! - `BytesSlice` (`ObjTag = 15`): `+24` = `buf.tag`, `+32` = `buf.ptr`,
//!   `+40` = `offset: u64`, `+48` = `len: u64`.
//! - `SmallBytes` (`tag & 0xff == 7`): `(tag >> 8) & 0xff == len (0..=14)`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::{NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::emit_array_get_slow;
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, classify_index, create_slow_merge,
    emit_flat_get_load, emit_flat_get_tag_ok, guard_heap_pre, guard_step, jump_ssa,
};
use crate::ssa_lower::FuncLowerCtx;

const BYTES_SLICE_BUF_TAG_OFF: i32 = FLAT_DATA_OFF;
const BYTES_SLICE_BUF_PTR_OFF: i32 = FLAT_DATA_OFF + 8;
const BYTES_SLICE_OFFSET_OFF: i32 = FLAT_DATA_OFF + 16;
const BYTES_SLICE_LEN_OFF: i32 = FLAT_DATA_OFF + 24;

const _: () = {
    assert!(ObjTag::BytesBuf as u8 == 14);
    assert!(ObjTag::BytesSlice as u8 == 15);
    assert!(ObjTag::FlatI64 as u8 == 20);
    assert!(ObjTag::FlatF64 as u8 == 21);
    assert!(tag::SMALL_BYTES == 7);
    assert!(SMALL_INLINE_CAP == 14);
};

/// Returns `true` when `vid` originates (within a bounded `O(1)` alias chain)
/// from `RecordGet`, `TupleGet`, or nested `ArrayGet` — the record-field and
/// nested-array patterns whose runtime layout is commonly `FlatI64`, `FlatF64`,
/// `BytesBuf`, or `BytesSlice`.
pub(crate) fn is_flat_field_or_nested_source(zir: &ZirModule, mut vid: ValueId) -> bool {
    for _ in 0..8 {
        let Some(def) = zir.values.get(vid) else {
            return false;
        };
        match def.origin {
            ValueOrigin::NodeOutput { node, .. } => {
                let Some(nk) = zir.nodes.get(node).map(|n| n.kind) else {
                    return false;
                };
                match nk {
                    NodeKind::Prim(
                        PrimOp::RecordGet(_) | PrimOp::TupleGet(_) | PrimOp::ArrayGet,
                    ) => {
                        return true;
                    }
                    NodeKind::LoadParam { index } => {
                        let Some(reg) = zir.regions.get(def.region) else {
                            return false;
                        };
                        let Some(&pvid) = reg.params.get(index as usize) else {
                            return false;
                        };
                        vid = pvid;
                    }
                    _ => return false,
                }
            }
            ValueOrigin::RegionParam { .. } => return false,
        }
    }
    false
}

/// Classifies whether `ty` may evaluate to a flat array (`FlatI64`/`FlatF64`)
/// and/or a byte sequence (`SmallBytes`/`BytesBuf`/`BytesSlice`) at runtime.
pub(crate) fn coll_may_be_array_or_bytes(ty: &ZirType) -> (bool, bool) {
    match ty {
        ZirType::Array(_) => (true, false),
        ZirType::Bytes => (false, true),
        ZirType::Unknown => (true, true),
        ZirType::Union(members) => {
            let (mut arr, mut bytes) = (false, false);
            for m in members {
                let (a, b) = coll_may_be_array_or_bytes(m);
                arr |= a;
                bytes |= b;
            }
            (arr, bytes)
        }
        _ => (false, false),
    }
}

/// Returns `true` when [`emit_flat_field_array_get`] should handle an `ArrayGet`
/// site (record-field/nested array source, `UnboxedF32` element, or `Bytes` edge).
pub(crate) fn should_use_flat_field_load(
    zir: &ZirModule,
    arr_vid: ValueId,
    out_repr: ValRepr,
) -> bool {
    out_repr == ValRepr::UnboxedF32
        || is_flat_field_or_nested_source(zir, arr_vid)
        || zir
            .edge_fact(arr_vid)
            .is_some_and(|f| matches!(f.ty, ZirType::Bytes))
}

fn wrap_byte_ssa<M: Module>(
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

fn emit_small_bytes_load<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (ct, cp): (Value, Value),
    idx_reg: Value,
    out_repr: ValRepr,
    elide_bounds: bool,
    slow_blk: Block,
    merge_blk: Block,
) {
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
    let val = wrap_byte_ssa(fl, byte, out_repr);
    jump_ssa(&mut fl.builder, merge_blk, val);
}

fn emit_bytes_buf_load<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cp: Value,
    idx_reg: Value,
    out_repr: ValRepr,
    elide_bounds: bool,
    slow_blk: Block,
    merge_blk: Block,
) {
    let mf = MachMemFlags::trusted();
    if !elide_bounds {
        let len = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
        let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
    let ptr = fl.builder.ins().iadd(cp, idx_reg);
    let byte = fl.builder.ins().uload8(types::I64, mf, ptr, FLAT_DATA_OFF);
    let val = wrap_byte_ssa(fl, byte, out_repr);
    jump_ssa(&mut fl.builder, merge_blk, val);
}

fn emit_bytes_slice_load<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cp: Value,
    idx_reg: Value,
    out_repr: ValRepr,
    elide_bounds: bool,
    slow_blk: Block,
    merge_blk: Block,
) {
    let mf = MachMemFlags::trusted();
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
    let buf_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, buf_tag, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, buf_heap, slow_blk);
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
    let val = wrap_byte_ssa(fl, byte, out_repr);
    jump_ssa(&mut fl.builder, merge_blk, val);
}

fn emit_flat_f32_load<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cp: Value,
    idx_reg: Value,
    obj_tag: Value,
    elide_bounds: bool,
    slow_blk: Block,
    merge_blk: Block,
) {
    let is_f64 = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatF64 as i64);
    guard_step(&mut fl.builder, is_f64, slow_blk);
    let mf = MachMemFlags::trusted();
    if !elide_bounds {
        let len = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
        let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
    let off = fl.builder.ins().ishl_imm_s(idx_reg, 3);
    let ptr = fl.builder.ins().iadd(cp, off);
    let v64 = fl.builder.ins().load(types::F64, mf, ptr, FLAT_DATA_OFF);
    let v32 = fl.builder.ins().fdemote(types::F32, v64);
    jump_ssa(&mut fl.builder, merge_blk, SsaVal::F32(v32));
}

fn emit_bytes_tag_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (cp, idx_reg, obj_tag): (Value, Value, Value),
    out_repr: ValRepr,
    elide: bool,
    (slow_blk, merge_blk): (Block, Block),
) {
    let is_buf = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::BytesBuf as i64);
    let buf_blk = fl.builder.create_block();
    let slice_check_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_buf, buf_blk, &[], slice_check_blk, &[]);

    fl.builder.switch_to_block(buf_blk);
    fl.builder.seal_block(buf_blk);
    emit_bytes_buf_load(fl, cp, idx_reg, out_repr, elide, slow_blk, merge_blk);

    fl.builder.switch_to_block(slice_check_blk);
    fl.builder.seal_block(slice_check_blk);
    let is_slice = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::BytesSlice as i64);
    guard_step(&mut fl.builder, is_slice, slow_blk);
    emit_bytes_slice_load(fl, cp, idx_reg, out_repr, elide, slow_blk, merge_blk);
}

fn finish_field_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    match out_repr {
        ValRepr::UnboxedI64 => SsaVal::I64(ps[0]),
        ValRepr::UnboxedF64 => SsaVal::F64(ps[0]),
        ValRepr::UnboxedF32 => SsaVal::F32(ps[0]),
        _ => SsaVal::Word(ps[0], ps[1]),
    }
}

/// Emits inline `SmallBytes`/`BytesBuf`/`BytesSlice`/`FlatI64`/`FlatF64`/`UnboxedF32`
/// dispatch jumping directly to `merge_blk` on fast hit or `slow_blk` on miss.
/// Shared by [`emit_flat_field_array_get`] and fused `ElseHandle(ArrayGet)`.
pub(crate) fn emit_fused_flat_or_bytes_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (ct, cp): (Value, Value),
    (idx_ok, idx_reg, elide): (Option<Value>, Value, bool),
    (may_arr, want_bytes): (bool, bool),
    out_repr: ValRepr,
    (slow_blk, merge_blk): (Block, Block),
) {
    if let Some(ok) = idx_ok {
        guard_step(&mut fl.builder, ok, slow_blk);
    }
    if want_bytes {
        let low = fl.builder.ins().band_imm_u(ct, 0xFF);
        let is_small = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, low, tag::SMALL_BYTES as i64);
        let small_blk = fl.builder.create_block();
        let heap_blk = fl.builder.create_block();
        fl.builder
            .ins()
            .brif(is_small, small_blk, &[], heap_blk, &[]);
        fl.builder.switch_to_block(small_blk);
        fl.builder.seal_block(small_blk);
        emit_small_bytes_load(fl, (ct, cp), idx_reg, out_repr, elide, slow_blk, merge_blk);
        fl.builder.switch_to_block(heap_blk);
        fl.builder.seal_block(heap_blk);
    }
    guard_heap_pre(&mut fl.builder, ct, None, slow_blk);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, cp, 0);
    guard_step(&mut fl.builder, non_null, slow_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);

    if out_repr == ValRepr::UnboxedF32 {
        emit_flat_f32_load(fl, cp, idx_reg, obj_tag, elide, slow_blk, merge_blk);
    } else if may_arr {
        let flat_ok = emit_flat_get_tag_ok(&mut fl.builder, obj_tag, out_repr);
        let flat_blk = fl.builder.create_block();
        let miss_blk = if want_bytes {
            fl.builder.create_block()
        } else {
            slow_blk
        };
        fl.builder.ins().brif(flat_ok, flat_blk, &[], miss_blk, &[]);

        fl.builder.switch_to_block(flat_blk);
        fl.builder.seal_block(flat_blk);
        if !elide {
            let len = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
            let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
            guard_step(&mut fl.builder, in_b, slow_blk);
        }
        let val = emit_flat_get_load(&mut fl.builder, cp, idx_reg, obj_tag, out_repr);
        jump_ssa(&mut fl.builder, merge_blk, val);

        if want_bytes {
            fl.builder.switch_to_block(miss_blk);
            fl.builder.seal_block(miss_blk);
            emit_bytes_tag_dispatch(
                fl,
                (cp, idx_reg, obj_tag),
                out_repr,
                elide,
                (slow_blk, merge_blk),
            );
        }
    } else {
        emit_bytes_tag_dispatch(
            fl,
            (cp, idx_reg, obj_tag),
            out_repr,
            elide,
            (slow_blk, merge_blk),
        );
    }
}

/// Emits an inline tag+bounds check + direct indexed `FlatI64`/`FlatF64`/`SmallBytes`/`BytesBuf`/
/// `BytesSlice` load (`load.i64`/`load.f64`/`uload8`) with a cold `zed_jit_array_get_owned`
/// fallback.
///
/// Sound on every runtime value: non-heap values, null pointers, non-flat polymorphic
/// arrays (`ObjTag::Array`/`ObjTag::PVec`), and out-of-bounds indices all branch cleanly
/// to `slow_blk`.
pub(crate) fn emit_flat_field_array_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    elide_bounds: bool,
) -> SsaVal {
    let coll_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (ct, cp) = box_to_word(&mut fl.builder, coll_v);
    let (may_arr, may_bytes) = inputs
        .first()
        .and_then(|&v| fl.mctx.zir.edge_fact(v))
        .map_or((true, true), |f| coll_may_be_array_or_bytes(&f.ty));
    let want_bytes = may_bytes && matches!(out_repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord);
    let supports_repr = matches!(
        out_repr,
        ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::UnboxedF32 | ValRepr::BoxedWord
    ) && (out_repr == ValRepr::UnboxedF32 || may_arr || want_bytes);
    let Some((idx_ok, idx_reg, elide)) =
        classify_index(&mut fl.builder, idx_v, elide_bounds).filter(|_| supports_repr)
    else {
        return emit_array_get_slow(fl, ct, cp, idx_v, out_repr, elide_bounds);
    };

    let (slow_blk, merge_blk) = create_slow_merge(fl, out_repr);
    emit_fused_flat_or_bytes_get(
        fl,
        (ct, cp),
        (idx_ok, idx_reg, elide),
        (may_arr, want_bytes),
        out_repr,
        (slow_blk, merge_blk),
    );

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_val = emit_array_get_slow(fl, ct, cp, idx_v, out_repr, elide);
    jump_ssa(&mut fl.builder, merge_blk, slow_val);
    finish_field_merge(fl, merge_blk, out_repr)
}

/// Dispatches to [`emit_flat_field_array_get`] when `inputs[0]` is a record-field,
/// tuple-field, nested-array, `Bytes`, or `UnboxedF32` element load.
pub(crate) fn try_emit_flat_field_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    elide_bounds: bool,
) -> Option<SsaVal> {
    if !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl) {
        return None;
    }
    let arr_vid = *inputs.first()?;
    if !should_use_flat_field_load(fl.mctx.zir, arr_vid, out_repr) {
        return None;
    }
    Some(emit_flat_field_array_get(
        fl,
        inputs,
        out_repr,
        elide_bounds,
    ))
}

#[cfg(test)]
#[path = "ssa_flat_field_load_tests.rs"]
mod tests;
