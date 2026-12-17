//! Inline Cranelift fast paths for `PVecRoot` single-tail indexing (`len <= 32`)
//! and polymorphic `Len`/`ArrayLen` header dispatch (`Wave O32c`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::ObjTag;
use zed_zir::{ValueId, ZirType};

use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_coll::emit_array_get_slow;
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, classify_index, create_slow_merge, guard_heap_pre,
    guard_step, jump_ssa,
};
use crate::ssa_lower::FuncLowerCtx;

const BYTES_SLICE_LEN_OFF: i32 = FLAT_DATA_OFF + 24;
const PVEC_LEN_OFF: i32 = FLAT_DATA_OFF;
const PVEC_TAIL_PTR_OFF: i32 = FLAT_DATA_OFF + 32;
const PVEC_SHIFT_PAD_OFF: i32 = FLAT_DATA_OFF + 40;
const PVEC_SINGLE_TAIL_MAX: i64 = 32;
const LEN_AT_HDR_MASK: i64 = (1i64 << (ObjTag::Tuple as u8))
    | (1i64 << (ObjTag::Array as u8))
    | (1i64 << (ObjTag::Record as u8))
    | (1i64 << (ObjTag::BytesBuf as u8))
    | (1i64 << (ObjTag::FlatI64 as u8))
    | (1i64 << (ObjTag::FlatF64 as u8));

const _: () = {
    assert!(ObjTag::PVecRoot as u8 == 9);
    assert!(std::mem::offset_of!(zed_rt::PVecRootBody, len) == 0);
    assert!(std::mem::offset_of!(zed_rt::PVecRootBody, tail) == 24);
    assert!(std::mem::offset_of!(zed_rt::PVecRootBody, shift) == 40);
    assert!(std::mem::offset_of!(zed_rt::PVecRootBody, pad) == 44);
};

/// Inline tag-dispatched length load for `FlatI64`/`FlatF64`/`BytesBuf`/`Array`/`Tuple`/`Record`
/// (`hdr.len` at `+12`), `PVecRoot` (`body.len` at `+24`), and `BytesSlice` (`slice.len` at `+48`).
pub(crate) fn emit_inline_len_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mf: MachMemFlags,
    cp: Value,
    obj_tag: Value,
    slow_blk: Block,
) -> Value {
    let one = fl.builder.ins().iconst(types::I64, 1);
    let bit = fl.builder.ins().ishl(one, obj_tag);
    let hit = fl.builder.ins().band_imm_u(bit, LEN_AT_HDR_MASK);
    let is_hdr_len = fl.builder.ins().icmp_imm_u(IntCC::NotEqual, hit, 0);
    let hdr_blk = fl.builder.create_block();
    let other_blk = fl.builder.create_block();
    let join_blk = fl.builder.create_block();
    fl.builder.append_block_param(join_blk, types::I64);
    fl.builder
        .ins()
        .brif(is_hdr_len, hdr_blk, &[], other_blk, &[]);

    fl.builder.switch_to_block(hdr_blk);
    fl.builder.seal_block(hdr_blk);
    let hlen = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
    fl.builder.ins().jump(join_blk, &[BlockArg::Value(hlen)]);

    fl.builder.switch_to_block(other_blk);
    fl.builder.seal_block(other_blk);
    let is_pvec = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::Equal, obj_tag, ObjTag::PVecRoot as i64);
    let pvec_blk = fl.builder.create_block();
    let bslice_chk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_pvec, pvec_blk, &[], bslice_chk, &[]);

    fl.builder.switch_to_block(pvec_blk);
    fl.builder.seal_block(pvec_blk);
    let plen = fl.builder.ins().load(types::I64, mf, cp, PVEC_LEN_OFF);
    fl.builder.ins().jump(join_blk, &[BlockArg::Value(plen)]);

    fl.builder.switch_to_block(bslice_chk);
    fl.builder.seal_block(bslice_chk);
    let is_bs = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::Equal, obj_tag, ObjTag::BytesSlice as i64);
    guard_step(&mut fl.builder, is_bs, slow_blk);
    let slen = fl
        .builder
        .ins()
        .load(types::I64, mf, cp, BYTES_SLICE_LEN_OFF);
    fl.builder.ins().jump(join_blk, &[BlockArg::Value(slen)]);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    fl.builder.block_params(join_blk)[0]
}

fn is_non_numeric_array_type(ty: &ZirType) -> bool {
    match ty {
        ZirType::Array(elem) => !matches!(
            elem.as_ref(),
            ZirType::Int | ZirType::F64 | ZirType::F32 | ZirType::Unknown
        ),
        _ => false,
    }
}

/// Emits an inline fast path for `PrimOp::ArrayGet` on single-tail `PVecRoot`
/// (`len <= 32`, `shift == 0`, `pad == 0`) for non-numeric `Array(T)` in hot loops,
/// avoiding the dead `FlatI64`/`FlatF64` guard and C-ABI `zed_jit_array_get_owned` call.
pub(crate) fn try_emit_pvec_single_tail_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    coll: (Value, Value),
    idx_v: SsaVal,
    elide_bounds: bool,
) -> Option<SsaVal> {
    let c_vid = *inputs.first()?;
    let c_ty = fl.mctx.zir.edge_fact(c_vid).map(|f| &f.ty)?;
    if !is_non_numeric_array_type(c_ty) {
        return None;
    }
    let (idx_ok, idx_reg, _) = classify_index(&mut fl.builder, idx_v, elide_bounds)?;
    let (ct, cp) = coll;
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    guard_heap_pre(&mut fl.builder, ct, idx_ok, slow_blk);
    let mf = MachMemFlags::trusted();
    let tag_v = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_pvec = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::Equal, tag_v, ObjTag::PVecRoot as i64);
    guard_step(&mut fl.builder, is_pvec, slow_blk);
    let sp = fl
        .builder
        .ins()
        .load(types::I64, mf, cp, PVEC_SHIFT_PAD_OFF);
    let sp_zero = fl.builder.ins().icmp_imm_u(IntCC::Equal, sp, 0);
    guard_step(&mut fl.builder, sp_zero, slow_blk);
    let len = fl.builder.ins().load(types::I64, mf, cp, PVEC_LEN_OFF);
    let small =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, PVEC_SINGLE_TAIL_MAX);
    guard_step(&mut fl.builder, small, slow_blk);
    let in_bounds = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
    guard_step(&mut fl.builder, in_bounds, slow_blk);
    let tail_ptr = fl.builder.ins().load(types::I64, mf, cp, PVEC_TAIL_PTR_OFF);
    let elem_off = fl.builder.ins().ishl_imm_u(idx_reg, 4);
    let elem_ptr = fl.builder.ins().iadd(tail_ptr, elem_off);
    let et = fl
        .builder
        .ins()
        .load(types::I64, mf, elem_ptr, FLAT_DATA_OFF);
    let ep = fl
        .builder
        .ins()
        .load(types::I64, mf, elem_ptr, FLAT_DATA_OFF + 8);
    crate::ssa_stack_fast::emit_tuple_elem_inc_rc(fl, mf, et, ep, merge_blk);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let sv = emit_array_get_slow(fl, ct, cp, idx_v, ValRepr::BoxedWord, elide_bounds);
    jump_ssa(&mut fl.builder, merge_blk, sv);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let p = fl.builder.block_params(merge_blk);
    Some(SsaVal::Word(p[0], p[1]))
}
