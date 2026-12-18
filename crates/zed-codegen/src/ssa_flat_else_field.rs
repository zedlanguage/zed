//! Zero-RC borrowed inline `RecordGet` and `TupleGet` lowering for guarded `FusedElse` prefixes.
//!
//! All failure paths (non-heap, null, tag mismatch, missing field, out-of-bounds tuple index,
//! scalar tag mismatch) branch to the caller's cold `slow_blk`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::{ConstId, ConstVal, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ConstScalar;
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim::{emit_const, emit_const_scalar};

const REC_PAYLOAD_OFF: i32 = 24;
const REC_FIELD_STRIDE: i64 = 24;
const REC_VAL_TAG_OFF: i32 = 32;
const REC_VAL_PAY_OFF: i32 = 40;
const TUP_DATA_OFF: i32 = 24;
const TUP_ELEM_STRIDE: i32 = 16;

pub(crate) fn emit_guarded_field_unbox(
    b: &mut FunctionBuilder<'_>,
    vt: Value,
    vp: Value,
    out_repr: ValRepr,
    slow_blk: Block,
) -> SsaVal {
    match out_repr {
        ValRepr::UnboxedI64 => {
            let ok = b.ins().icmp_imm_s(IntCC::Equal, vt, tag::INT as i64);
            guard_step(b, ok, slow_blk);
            SsaVal::I64(vp)
        }
        ValRepr::UnboxedF64 => {
            let ok = b.ins().icmp_imm_s(IntCC::Equal, vt, tag::F64 as i64);
            guard_step(b, ok, slow_blk);
            SsaVal::F64(b.ins().bitcast(types::F64, MachMemFlags::new(), vp))
        }
        ValRepr::UnboxedBool => {
            let ok = b.ins().icmp_imm_s(IntCC::Equal, vt, tag::BOOL as i64);
            guard_step(b, ok, slow_blk);
            SsaVal::Bool(b.ins().ireduce(types::I8, vp))
        }
        _ => SsaVal::Word(vt, vp),
    }
}

fn guard_heap_obj_len(
    b: &mut FunctionBuilder<'_>,
    sv: SsaVal,
    want_tag: ObjTag,
    slow_blk: Block,
) -> (Value, Value) {
    let (wt, wp) = box_to_word(b, sv);
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, slow_blk);
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    guard_step(b, non_null, slow_blk);
    let mf = MachMemFlags::trusted();
    let otag = b.ins().uload8(types::I64, mf, wp, FLAT_TAG_OFF);
    let tag_ok = b.ins().icmp_imm_s(IntCC::Equal, otag, want_tag as i64);
    guard_step(b, tag_ok, slow_blk);
    let len = b.ins().uload32(mf, wp, FLAT_LEN_OFF);
    (wp, len)
}

/// Emits a zero-RC borrowed `RecordGet(field_id)` directly into Cranelift SSA registers.
pub(crate) fn emit_guarded_record_get(
    b: &mut FunctionBuilder<'_>,
    rec_sv: SsaVal,
    field_id: u32,
    out_repr: ValRepr,
    slow_blk: Block,
) -> SsaVal {
    let (rp, len) = guard_heap_obj_len(b, rec_sv, ObjTag::Record, slow_blk);
    let mf = MachMemFlags::trusted();
    let (loop_blk, step_blk) = (b.create_block(), b.create_block());
    let (miss_blk, found_blk) = (b.create_block(), b.create_block());
    b.append_block_param(loop_blk, types::I64);
    b.append_block_param(loop_blk, types::I64);
    b.append_block_param(found_blk, types::I64);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins()
        .jump(loop_blk, &[BlockArg::Value(zero), BlockArg::Value(len)]);

    b.switch_to_block(loop_blk);
    let (lo, hi) = {
        let ps = b.block_params(loop_blk);
        (ps[0], ps[1])
    };
    let has_more = b.ins().icmp(IntCC::UnsignedLessThan, lo, hi);
    b.ins().brif(has_more, step_blk, &[], slow_blk, &[]);

    b.switch_to_block(step_blk);
    b.seal_block(step_blk);
    let sum = b.ins().iadd(lo, hi);
    let mid = b.ins().ushr_imm_s(sum, 1);
    let off = b.ins().imul_imm_s(mid, REC_FIELD_STRIDE);
    let entry_ptr = b.ins().iadd(rp, off);
    let key = b.ins().uload32(mf, entry_ptr, REC_PAYLOAD_OFF);
    let is_eq = b.ins().icmp_imm_s(IntCC::Equal, key, i64::from(field_id));
    b.ins().brif(
        is_eq,
        found_blk,
        &[BlockArg::Value(entry_ptr)],
        miss_blk,
        &[],
    );

    b.switch_to_block(miss_blk);
    b.seal_block(miss_blk);
    let is_lt = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, key, i64::from(field_id));
    let mid_p1 = b.ins().iadd_imm_s(mid, 1);
    let next_lo = b.ins().select(is_lt, mid_p1, lo);
    let next_hi = b.ins().select(is_lt, hi, mid);
    b.ins().jump(
        loop_blk,
        &[BlockArg::Value(next_lo), BlockArg::Value(next_hi)],
    );
    b.seal_block(loop_blk);

    b.switch_to_block(found_blk);
    b.seal_block(found_blk);
    let ep = b.block_params(found_blk)[0];
    let vt = b.ins().load(types::I64, mf, ep, REC_VAL_TAG_OFF);
    let vp = b.ins().load(types::I64, mf, ep, REC_VAL_PAY_OFF);
    emit_guarded_field_unbox(b, vt, vp, out_repr, slow_blk)
}

/// Emits a zero-RC borrowed `TupleGet(idx)` directly into Cranelift SSA registers.
pub(crate) fn emit_guarded_tuple_get(
    b: &mut FunctionBuilder<'_>,
    tup_sv: SsaVal,
    idx: u32,
    out_repr: ValRepr,
    slow_blk: Block,
) -> Option<SsaVal> {
    let elem_off = i32::try_from(idx)
        .ok()?
        .checked_mul(TUP_ELEM_STRIDE)?
        .checked_add(TUP_DATA_OFF)?;
    let pay_off = elem_off.checked_add(8)?;
    let (tp, len) = guard_heap_obj_len(b, tup_sv, ObjTag::Tuple, slow_blk);
    let in_b = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThan, len, i64::from(idx));
    guard_step(b, in_b, slow_blk);
    let mf = MachMemFlags::trusted();
    let vt = b.ins().load(types::I64, mf, tp, elem_off);
    let vp = b.ins().load(types::I64, mf, tp, pay_off);
    Some(emit_guarded_field_unbox(b, vt, vp, out_repr, slow_blk))
}

/// Returns `true` when a `TupleGet(idx)` byte offset fits in signed 32-bit displacement.
pub(crate) fn tuple_get_offset_ok(idx: u32) -> bool {
    i32::try_from(idx)
        .ok()
        .and_then(|i| i.checked_mul(TUP_ELEM_STRIDE))
        .and_then(|o| o.checked_add(TUP_DATA_OFF))
        .and_then(|o| o.checked_add(8))
        .is_some()
}

/// Preserves an unboxed scalar SSA register across `BoxedWord` slots on guarded fast paths.
pub(crate) fn preserve_unboxed_scalar(
    b: &mut FunctionBuilder<'_>,
    val: SsaVal,
    repr: ValRepr,
    guarded: bool,
) -> SsaVal {
    if guarded
        && repr == ValRepr::BoxedWord
        && matches!(
            val,
            SsaVal::I64(_) | SsaVal::F64(_) | SsaVal::F32(_) | SsaVal::Bool(_)
        )
    {
        return val;
    }
    convert_repr(b, val, repr)
}

/// Emits a prefix `Const` node, keeping i64-fitting scalars unboxed on guarded fast paths.
pub(crate) fn emit_guarded_prefix_const<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cid: ConstId,
    ovid: ValueId,
    repr: ValRepr,
    guarded: bool,
) -> Result<SsaVal, CodegenError> {
    if guarded
        && repr == ValRepr::BoxedWord
        && let Some(cv) = fl.mctx.zir.const_val(cid)
    {
        match cv {
            ConstVal::Int(k) => {
                if let Some(v) = k.to_i64() {
                    return Ok(SsaVal::I64(fl.builder.ins().iconst(types::I64, v)));
                }
            }
            ConstVal::F64(f) => {
                return Ok(SsaVal::F64(fl.builder.ins().f64const(f.get())));
            }
            ConstVal::Bool(v) => {
                return Ok(SsaVal::Bool(
                    fl.builder.ins().iconst(types::I8, i64::from(*v)),
                ));
            }
            _ => {}
        }
    }
    emit_const(fl, cid, Some(ovid), repr)
}

/// Materializes a scalar `ConstScalar` as an unboxed SSA value for guarded fast paths.
pub(crate) fn guarded_const_scalar_val(
    b: &mut FunctionBuilder<'_>,
    cs: ConstScalar,
) -> Option<SsaVal> {
    match cs {
        ConstScalar::Int(k) => Some(SsaVal::I64(b.ins().iconst(types::I64, k))),
        ConstScalar::F64Bits(bits) => Some(SsaVal::F64(b.ins().f64const(f64::from_bits(bits)))),
        ConstScalar::F32Bits(bits) => Some(SsaVal::F32(b.ins().f32const(f32::from_bits(bits)))),
        ConstScalar::Bool(v) => Some(SsaVal::Bool(b.ins().iconst(types::I8, i64::from(v)))),
        _ => None,
    }
}

/// Emits a constant-folded scalar, keeping it unboxed on guarded fast paths.
pub(crate) fn emit_guarded_const_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cs: ConstScalar,
    repr: ValRepr,
    guarded: bool,
) -> SsaVal {
    if guarded
        && repr == ValRepr::BoxedWord
        && let Some(sv) = guarded_const_scalar_val(&mut fl.builder, cs)
    {
        return sv;
    }
    emit_const_scalar(fl, cs, repr)
}
