//! Direct-to-Cranelift SSA lowering for constant `ZUG1` `StructBinary` `GrammarSerialize`.
//!
//! Bypasses heap record loads when `inputs[2]` originates from an in-region `RecordMake`,
//! packs bytes in big/little-endian order directly into two `I64` registers as an inline
//! `SmallBytes` `Word` (zero stack slots / zero heap when `total_bytes <= 14`) or a stack
//! buffer + `zed_jit_const_bytes` (`total_bytes > 14`), with cold C-ABI fallback on error.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtEndian, RtGrammarProgram, RtScalarType};
use zed_rt::{CANON_NAN_BITS, ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin};

use super::plan::{BinStep, BinaryStructPlan, plan_binary_struct, scalar_byte_len};
use super::{emit_grammar_call, resolve_const_val};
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
    let has_cap_lit = plan.steps.iter().any(|s| {
        matches!(
            s,
            BinStep::BytesLit {
                capture_sym: Some(_),
                ..
            }
        )
    });
    if has_cap_lit {
        return None;
    }
    Some(emit_binary_serialize_plan(fl, &plan, inputs, out_repr))
}

fn try_resolve_record_make_fields<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rec_vid: ValueId,
    sorted_fields: &[(u32, usize)],
) -> Option<Vec<SsaVal>> {
    let zir = fl.mctx.zir;
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(rec_vid)?.origin else {
        return None;
    };
    if !matches!(
        zir.nodes.get(node)?.kind,
        NodeKind::Prim(PrimOp::RecordMake)
    ) {
        return None;
    }
    let rec_ins = zir.node_inputs(node)?;
    if rec_ins.len() != sorted_fields.len() * 2 {
        return None;
    }
    let mut pairs: Vec<(u32, SsaVal)> = Vec::with_capacity(sorted_fields.len());
    for pair in rec_ins.as_chunks::<2>().0 {
        let ConstVal::Atom(sym) = resolve_const_val(zir, pair[0])? else {
            return None;
        };
        pairs.push((sym.0, *fl.val_map.get(pair[1])?));
    }
    pairs.sort_by_key(|&(sym, _)| sym);
    if pairs
        .iter()
        .zip(sorted_fields)
        .any(|(&(g, _), &(w, _))| g != w)
    {
        return None;
    }
    Some(pairs.into_iter().map(|(_, v)| v).collect())
}

fn emit_binary_serialize_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let field_vals =
        if let Some(direct) = try_resolve_record_make_fields(fl, inputs[2], &plan.sorted_fields) {
            direct
        } else {
            let val = fl.val(inputs[2]);
            let (rt, rp) = box_to_word(&mut fl.builder, val);
            emit_validate_and_load_record(fl, rt, rp, &plan.sorted_fields, slow_blk)
                .into_iter()
                .map(|(vt, vp)| SsaVal::Word(vt, vp))
                .collect()
        };

    let mut by_step: Vec<Option<SsaVal>> = vec![None; plan.steps.len()];
    for (idx, &(_, step_idx)) in plan.sorted_fields.iter().enumerate() {
        by_step[step_idx] = Some(field_vals[idx]);
    }

    let (out_t, out_p) = if plan.total_bytes <= SMALL_INLINE_CAP && cfg!(target_endian = "little") {
        emit_pack_small_bytes_regs(fl, plan, &by_step, slow_blk)
    } else {
        emit_pack_stack_bytes(fl, plan, &by_step, slow_blk)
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

fn emit_pack_small_bytes_regs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    by_step: &[Option<SsaVal>],
    slow_blk: Block,
) -> (Value, Value) {
    let hdr = (tag::SMALL_BYTES as i64) | ((plan.total_bytes as i64) << 8);
    let mut wt = fl.builder.ins().iconst(types::I64, hdr);
    let mut wp = fl.builder.ins().iconst(types::I64, 0);
    for (i, step) in plan.steps.iter().enumerate() {
        match step {
            BinStep::BytesLit { offset, bytes, .. } => {
                for (j, &b) in bytes.iter().enumerate() {
                    let bv = fl.builder.ins().iconst(types::I64, i64::from(b));
                    pack_into_word_pair(fl, &mut wt, &mut wp, 2 + *offset + j, 1, bv);
                }
            }
            BinStep::Scalar {
                offset,
                scalar,
                endian,
                ..
            } => {
                let Some(sv) = by_step[i] else { continue };
                let ord64 = emit_encode_scalar_u64(fl, *scalar, *endian, sv, slow_blk);
                let w = scalar_byte_len(*scalar);
                pack_into_word_pair(fl, &mut wt, &mut wp, 2 + *offset, w, ord64);
            }
        }
    }
    (wt, wp)
}

fn pack_into_word_pair<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: &mut Value,
    wp: &mut Value,
    pos: usize,
    width: usize,
    ord64: Value,
) {
    if pos + width <= 8 {
        let s = fl.builder.ins().ishl_imm_u(ord64, (pos * 8) as i64);
        *wt = fl.builder.ins().bor(*wt, s);
    } else if pos >= 8 {
        let sh = ((pos - 8) * 8) as i64;
        let s = if sh == 0 {
            ord64
        } else {
            fl.builder.ins().ishl_imm_u(ord64, sh)
        };
        *wp = fl.builder.ins().bor(*wp, s);
    } else {
        let lo = fl.builder.ins().ishl_imm_u(ord64, (pos * 8) as i64);
        let hi = fl.builder.ins().ushr_imm_u(ord64, ((8 - pos) * 8) as i64);
        *wt = fl.builder.ins().bor(*wt, lo);
        *wp = fl.builder.ins().bor(*wp, hi);
    }
}

fn emit_pack_stack_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    by_step: &[Option<SsaVal>],
    slow_blk: Block,
) -> (Value, Value) {
    let slot_bytes = plan.total_bytes.max(8) as u32;
    let slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        slot_bytes,
        3,
    ));
    let base_ptr = fl.builder.ins().stack_addr(types::I64, slot, 0);
    let mf = MachMemFlags::trusted();
    for (i, step) in plan.steps.iter().enumerate() {
        match step {
            BinStep::BytesLit { offset, bytes, .. } => {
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
                let Some(sv) = by_step[i] else { continue };
                let ord64 = emit_encode_scalar_u64(fl, *scalar, *endian, sv, slow_blk);
                let w = scalar_byte_len(*scalar);
                store_scalar_width(fl, base_ptr, *offset as i32, w, ord64);
            }
        }
    }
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
}

fn store_scalar_width<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    base_ptr: Value,
    off: i32,
    width: usize,
    ord64: Value,
) {
    let val = match width {
        1 => fl.builder.ins().ireduce(types::I8, ord64),
        2 => fl.builder.ins().ireduce(types::I16, ord64),
        4 => fl.builder.ins().ireduce(types::I32, ord64),
        _ => ord64,
    };
    fl.builder
        .ins()
        .store(MachMemFlags::trusted(), val, base_ptr, off);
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

fn bswap_if<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, val: Value, swap: bool) -> Value {
    if swap {
        fl.builder.ins().bswap(val)
    } else {
        val
    }
}

fn guard_int_range<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vp: Value,
    bias: i64,
    max_u: i64,
    slow_blk: Block,
) {
    let chk = if bias == 0 {
        vp
    } else {
        fl.builder.ins().iadd_imm_s(vp, bias)
    };
    let ok = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, chk, max_u);
    guard_step(&mut fl.builder, ok, slow_blk);
}

fn unbox_checked_tag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sv: SsaVal,
    want_tag: u64,
    slow_blk: Block,
) -> Value {
    let (vt, vp) = box_to_word(&mut fl.builder, sv);
    let ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, vt, want_tag as i64);
    guard_step(&mut fl.builder, ok, slow_blk);
    vp
}

fn emit_encode_scalar_u64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    endian: RtEndian,
    sv: SsaVal,
    slow_blk: Block,
) -> Value {
    let swap = (endian != RtEndian::Little) == cfg!(target_endian = "little");
    match sc {
        RtScalarType::Bool => {
            let vp = match sv {
                SsaVal::Bool(b) => fl.builder.ins().uextend(types::I64, b),
                other => {
                    let vp = unbox_checked_tag(fl, other, tag::BOOL, slow_blk);
                    guard_int_range(fl, vp, 0, 1, slow_blk);
                    vp
                }
            };
            fl.builder.ins().band_imm_u(vp, 1)
        }
        RtScalarType::F32 | RtScalarType::F64 => {
            let vp = match sv {
                SsaVal::F64(f) => fl.builder.ins().bitcast(types::I64, MachMemFlags::new(), f),
                other => unbox_checked_tag(fl, other, tag::F64, slow_blk),
            };
            emit_encode_float_u64(fl, sc, swap, vp)
        }
        _ => {
            let vp = match sv {
                SsaVal::I64(i) => i,
                other => unbox_checked_tag(fl, other, tag::INT, slow_blk),
            };
            emit_encode_int_u64(fl, sc, swap, vp, slow_blk)
        }
    }
}

fn emit_encode_int_u64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    swap: bool,
    vp: Value,
    slow_blk: Block,
) -> Value {
    match sc {
        RtScalarType::U8 | RtScalarType::I8 => {
            guard_int_range(
                fl,
                vp,
                if sc == RtScalarType::I8 { 128 } else { 0 },
                0xFF,
                slow_blk,
            );
            fl.builder.ins().band_imm_u(vp, 0xFF)
        }
        RtScalarType::U16 | RtScalarType::I16 => {
            guard_int_range(
                fl,
                vp,
                if sc == RtScalarType::I16 { 32768 } else { 0 },
                0xFFFF,
                slow_blk,
            );
            let raw = fl.builder.ins().ireduce(types::I16, vp);
            let ord = bswap_if(fl, raw, swap);
            fl.builder.ins().uextend(types::I64, ord)
        }
        RtScalarType::U32 | RtScalarType::I32 => {
            guard_int_range(
                fl,
                vp,
                if sc == RtScalarType::I32 {
                    0x8000_0000
                } else {
                    0
                },
                i64::from(u32::MAX),
                slow_blk,
            );
            let raw = fl.builder.ins().ireduce(types::I32, vp);
            let ord = bswap_if(fl, raw, swap);
            fl.builder.ins().uextend(types::I64, ord)
        }
        RtScalarType::U64 => {
            let ok = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, vp, 0);
            guard_step(&mut fl.builder, ok, slow_blk);
            bswap_if(fl, vp, swap)
        }
        _ => bswap_if(fl, vp, swap),
    }
}

fn emit_encode_float_u64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    swap: bool,
    vp: Value,
) -> Value {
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
        let ord = bswap_if(fl, bits, swap);
        fl.builder.ins().uextend(types::I64, ord)
    } else {
        let nan_bits = fl.builder.ins().iconst(types::I64, CANON_NAN_BITS as i64);
        let bits = fl.builder.ins().select(is_nan, nan_bits, vp);
        bswap_if(fl, bits, swap)
    }
}
