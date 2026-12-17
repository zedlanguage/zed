//! Direct-to-Cranelift SSA lowering for constant `ZUG1` `StructBinary` `GrammarSerialize`.
//!
//! Validates the input `Record` layout inline in `O(F)` constant-offset loads, checks
//! exact integer/bool/float bounds, packs bytes in big/little-endian order directly into
//! an inline `SmallBytes` 16-byte `Word` (zero heap allocations when `total_bytes <= 14`)
//! or a single `zed_jit_const_bytes` call (`total_bytes > 14`), and falls back cleanly
//! to `zed_rt_user_grammar_serialize` on any type or range mismatch.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtEndian, RtGrammarProgram, RtScalarType};
use zed_rt::{CANON_NAN_BITS, ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use super::emit_grammar_call;
use super::plan::{BinStep, BinaryStructPlan, plan_binary_struct};
use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF, create_slow_merge, guard_step};
use crate::ssa_lower::FuncLowerCtx;

const REC_KEY_BASE: i32 = 24;
const REC_VAL_TAG_BASE: i32 = 32;
const REC_VAL_PAY_BASE: i32 = 40;
const REC_FIELD_STRIDE: i32 = 24;
const F32_CANON_NAN: i64 = 0x7fc0_0000;

/// Emits specialized inline Cranelift SSA for constant binary `GrammarSerialize`,
/// returning `None` if the rule is not a fixed-width `StructBinary`.
pub(super) fn try_emit_binary_serialize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    prog: &RtGrammarProgram,
    rule_idx: u32,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if inputs.len() != 3 {
        return None;
    }
    let plan = plan_binary_struct(prog, rule_idx)?;
    // Only specialize when every captured step is a Scalar (captured BytesLit falls back).
    if plan.steps.iter().any(|s| {
        matches!(
            s,
            BinStep::BytesLit {
                capture_sym: Some(_),
                ..
            }
        )
    }) {
        return None;
    }
    Some(emit_binary_serialize_plan(fl, &plan, inputs, out_repr))
}

fn emit_binary_serialize_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = fl.val(inputs[2]);
    let (rt, rp) = box_to_word(&mut fl.builder, val);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);

    let field_words = emit_validate_and_load_record(fl, rt, rp, &plan.sorted_fields, slow_blk);

    let mut by_step: Vec<Option<(Value, Value)>> = vec![None; plan.steps.len()];
    for (idx, &(_, step_idx)) in plan.sorted_fields.iter().enumerate() {
        by_step[step_idx] = Some(field_words[idx]);
    }

    let is_inline = plan.total_bytes <= SMALL_INLINE_CAP;
    let slot_bytes = if is_inline {
        16
    } else {
        plan.total_bytes.max(8) as u32
    };
    let slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        slot_bytes,
        3,
    ));
    if is_inline {
        let hdr = (tag::SMALL_BYTES as i64) | ((plan.total_bytes as i64) << 8);
        let hdr_v = fl.builder.ins().iconst(types::I64, hdr);
        let zero = fl.builder.ins().iconst(types::I64, 0);
        fl.builder.ins().stack_store(types::I64, hdr_v, slot, 0);
        fl.builder.ins().stack_store(types::I64, zero, slot, 8);
    }
    let base_off = if is_inline { 2 } else { 0 };
    let base_ptr = fl.builder.ins().stack_addr(types::I64, slot, base_off);

    for (i, step) in plan.steps.iter().enumerate() {
        match step {
            BinStep::BytesLit { offset, bytes, .. } => {
                let mf = MachMemFlags::trusted();
                for (j, &b) in bytes.iter().enumerate() {
                    let bv = fl.builder.ins().iconst(types::I8, i64::from(b));
                    fl.builder
                        .ins()
                        .store(mf, bv, base_ptr, (*offset + j) as i32);
                }
            }
            BinStep::Scalar {
                offset,
                scalar,
                endian,
                ..
            } => {
                let Some((vt, vp)) = by_step[i] else {
                    fl.builder.ins().jump(slow_blk, &[]);
                    break;
                };
                emit_encode_scalar(fl, base_ptr, *offset, *scalar, *endian, (vt, vp), slow_blk);
            }
        }
    }

    let (out_t, out_p) = if is_inline {
        let mf = MachMemFlags::trusted();
        let slot_ptr = fl.builder.ins().stack_addr(types::I64, slot, 0);
        let t = fl.builder.ins().load(types::I64, mf, slot_ptr, 0);
        let p = fl.builder.ins().load(types::I64, mf, slot_ptr, 8);
        (t, p)
    } else {
        let len_v = fl.builder.ins().iconst(types::I64, plan.total_bytes as i64);
        let atoms = fl.atoms_ptr_val();
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.const_bytes, fl.builder.func);
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms, base_ptr, len_v]);
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(out_t), BlockArg::Value(out_p)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_res = emit_grammar_call(
        fl,
        fl.mctx.rt.r7.user_grammar.serialize,
        inputs,
        ValRepr::BoxedWord,
    );
    let (st, sp) = box_to_word(&mut fl.builder, slow_res);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let (mt, mp) = {
        let ps = fl.builder.block_params(merge_blk);
        (ps[0], ps[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, mt, mp)
}

fn emit_validate_and_load_record<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rt: Value,
    rp: Value,
    sorted_fields: &[(u32, usize)],
    slow_blk: Block,
) -> Vec<(Value, Value)> {
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, rt, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, rp, 0);
    guard_step(&mut fl.builder, non_null, slow_blk);
    let mf = MachMemFlags::trusted();
    let otag = fl.builder.ins().uload8(types::I64, mf, rp, FLAT_TAG_OFF);
    let is_rec = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::Record as i64);
    guard_step(&mut fl.builder, is_rec, slow_blk);
    let rlen = fl.builder.ins().uload32(mf, rp, FLAT_LEN_OFF);
    let len_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, rlen, sorted_fields.len() as i64);
    guard_step(&mut fl.builder, len_ok, slow_blk);

    let mut out = Vec::with_capacity(sorted_fields.len());
    for (i, &(sym, _)) in sorted_fields.iter().enumerate() {
        let stride = (i as i32) * REC_FIELD_STRIDE;
        let k = fl.builder.ins().uload32(mf, rp, REC_KEY_BASE + stride);
        let k_ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, k, i64::from(sym));
        guard_step(&mut fl.builder, k_ok, slow_blk);
        let vt = fl
            .builder
            .ins()
            .load(types::I64, mf, rp, REC_VAL_TAG_BASE + stride);
        let vp = fl
            .builder
            .ins()
            .load(types::I64, mf, rp, REC_VAL_PAY_BASE + stride);
        out.push((vt, vp));
    }
    out
}

fn emit_encode_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    base_ptr: Value,
    offset: usize,
    sc: RtScalarType,
    endian: RtEndian,
    (vt, vp): (Value, Value),
    slow_blk: Block,
) {
    let mf = MachMemFlags::trusted();
    let off = offset as i32;
    let swap = (endian != RtEndian::Little) == cfg!(target_endian = "little");
    match sc {
        RtScalarType::Bool => {
            let is_b = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, vt, tag::BOOL as i64);
            guard_step(&mut fl.builder, is_b, slow_blk);
            let ok = fl
                .builder
                .ins()
                .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, vp, 1);
            guard_step(&mut fl.builder, ok, slow_blk);
            let b = fl.builder.ins().ireduce(types::I8, vp);
            fl.builder.ins().store(mf, b, base_ptr, off);
        }
        RtScalarType::F32 | RtScalarType::F64 => {
            let is_f = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, vt, tag::F64 as i64);
            guard_step(&mut fl.builder, is_f, slow_blk);
            emit_encode_float(fl, base_ptr, off, sc, swap, vp);
        }
        _ => {
            let is_i = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, vt, tag::INT as i64);
            guard_step(&mut fl.builder, is_i, slow_blk);
            emit_encode_int(fl, base_ptr, off, sc, swap, vp, slow_blk);
        }
    }
}

fn emit_encode_int<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    base_ptr: Value,
    off: i32,
    sc: RtScalarType,
    swap: bool,
    vp: Value,
    slow_blk: Block,
) {
    let mf = MachMemFlags::trusted();
    match sc {
        RtScalarType::U8 => {
            let ok = fl
                .builder
                .ins()
                .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, vp, 0xFF);
            guard_step(&mut fl.builder, ok, slow_blk);
            let b = fl.builder.ins().ireduce(types::I8, vp);
            fl.builder.ins().store(mf, b, base_ptr, off);
        }
        RtScalarType::I8 => {
            let shifted = fl.builder.ins().iadd_imm_s(vp, 128);
            let ok = fl
                .builder
                .ins()
                .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, shifted, 0xFF);
            guard_step(&mut fl.builder, ok, slow_blk);
            let b = fl.builder.ins().ireduce(types::I8, vp);
            fl.builder.ins().store(mf, b, base_ptr, off);
        }
        RtScalarType::U16 => {
            let ok = fl
                .builder
                .ins()
                .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, vp, 0xFFFF);
            guard_step(&mut fl.builder, ok, slow_blk);
            let raw = fl.builder.ins().ireduce(types::I16, vp);
            let ord = if swap {
                fl.builder.ins().bswap(raw)
            } else {
                raw
            };
            fl.builder.ins().store(mf, ord, base_ptr, off);
        }
        RtScalarType::I16 => {
            let shifted = fl.builder.ins().iadd_imm_s(vp, 32768);
            let ok = fl
                .builder
                .ins()
                .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, shifted, 0xFFFF);
            guard_step(&mut fl.builder, ok, slow_blk);
            let raw = fl.builder.ins().ireduce(types::I16, vp);
            let ord = if swap {
                fl.builder.ins().bswap(raw)
            } else {
                raw
            };
            fl.builder.ins().store(mf, ord, base_ptr, off);
        }
        RtScalarType::U32 => {
            let ok = fl.builder.ins().icmp_imm_u(
                IntCC::UnsignedLessThanOrEqual,
                vp,
                i64::from(u32::MAX),
            );
            guard_step(&mut fl.builder, ok, slow_blk);
            let raw = fl.builder.ins().ireduce(types::I32, vp);
            let ord = if swap {
                fl.builder.ins().bswap(raw)
            } else {
                raw
            };
            fl.builder.ins().store(mf, ord, base_ptr, off);
        }
        RtScalarType::I32 => {
            let shifted = fl.builder.ins().iadd_imm_s(vp, 0x8000_0000i64);
            let ok = fl.builder.ins().icmp_imm_u(
                IntCC::UnsignedLessThanOrEqual,
                shifted,
                i64::from(u32::MAX),
            );
            guard_step(&mut fl.builder, ok, slow_blk);
            let raw = fl.builder.ins().ireduce(types::I32, vp);
            let ord = if swap {
                fl.builder.ins().bswap(raw)
            } else {
                raw
            };
            fl.builder.ins().store(mf, ord, base_ptr, off);
        }
        _ => {
            let ord = if swap { fl.builder.ins().bswap(vp) } else { vp };
            fl.builder.ins().store(mf, ord, base_ptr, off);
        }
    }
}

fn emit_encode_float<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    base_ptr: Value,
    off: i32,
    sc: RtScalarType,
    swap: bool,
    vp: Value,
) {
    let mf = MachMemFlags::trusted();
    let f64_v = fl
        .builder
        .ins()
        .bitcast(types::F64, MachMemFlags::new(), vp);
    let is_nan = fl.builder.ins().fcmp(FloatCC::Unordered, f64_v, f64_v);
    if sc == RtScalarType::F32 {
        let f32_v = fl.builder.ins().fdemote(types::F32, f64_v);
        let raw = fl
            .builder
            .ins()
            .bitcast(types::I32, MachMemFlags::new(), f32_v);
        let nan_bits = fl.builder.ins().iconst(types::I32, F32_CANON_NAN);
        let bits = fl.builder.ins().select(is_nan, nan_bits, raw);
        let ord = if swap {
            fl.builder.ins().bswap(bits)
        } else {
            bits
        };
        fl.builder.ins().store(mf, ord, base_ptr, off);
    } else {
        let nan_bits = fl.builder.ins().iconst(types::I64, CANON_NAN_BITS as i64);
        let bits = fl.builder.ins().select(is_nan, nan_bits, vp);
        let ord = if swap {
            fl.builder.ins().bswap(bits)
        } else {
            bits
        };
        fl.builder.ins().store(mf, ord, base_ptr, off);
    }
}
