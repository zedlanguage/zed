//! Direct-to-Cranelift SSA lowering for constant `ZUG1` `StructBinary` `GrammarParse`.
//!
//! For inline `SmallBytes` (`total_bytes <= 14` on little-endian hosts), unpacks all
//! fixed-width scalars and byte literals directly from the `(tag, payload)` register
//! pair with zero stack spills; falls back to `emit_bytes_view` for heap `BytesSlice`
//! and to `zed_rt_user_grammar_parse` on any mismatch or error for bit-exact `#syntaxError`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtEndian, RtGrammarProgram, RtScalarType};
use zed_rt::{CANON_NAN_BITS, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use super::emit_grammar_call;
use super::plan::{BinStep, BinaryStructPlan, plan_binary_struct, scalar_byte_len};
use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_bytes_fast::emit_bytes_view;
use crate::ssa_flat_vec::{create_slow_merge, guard_step};
use crate::ssa_lower::FuncLowerCtx;

/// Emits specialized inline Cranelift SSA for constant binary `GrammarParse`,
/// returning `None` if the rule is not a fixed-width `StructBinary`.
pub(super) fn try_emit_binary_parse<M: Module>(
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
    Some(emit_binary_parse_plan(fl, &plan, inputs, out_repr))
}

fn emit_binary_parse_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let input_val = fl.val(inputs[2]);
    let (ct, cp) = box_to_word(&mut fl.builder, input_val);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);

    let can_reg_small = plan.total_bytes <= SMALL_INLINE_CAP
        && cfg!(target_endian = "little")
        && !plan.steps.iter().any(|s| {
            matches!(
                s,
                BinStep::BytesLit {
                    capture_sym: Some(_),
                    ..
                }
            )
        });

    if can_reg_small {
        emit_reg_small_parse(fl, plan, ct, cp, slow_blk, merge_blk);
    }

    let view = emit_bytes_view(&mut fl.builder, ct, cp);
    let has_ptr = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
    guard_step(&mut fl.builder, has_ptr, slow_blk);
    let len_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, view.byte_len, plan.total_bytes as i64);
    guard_step(&mut fl.builder, len_ok, slow_blk);

    let decoded = emit_decode_steps_from_ptr(fl, plan, view.data_ptr, slow_blk);
    let (rt, rp) = emit_sorted_record(fl, plan, &decoded);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_res = emit_grammar_call(
        fl,
        fl.mctx.rt.r7.user_grammar.parse,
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

fn emit_reg_small_parse<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    ct: Value,
    cp: Value,
    slow_blk: Block,
    merge_blk: Block,
) {
    let small_blk = fl.builder.create_block();
    let mem_blk = fl.builder.create_block();
    let hdr_mask = fl.builder.ins().band_imm_u(ct, 0xFFFF);
    let want_hdr = (tag::SMALL_BYTES as i64) | ((plan.total_bytes as i64) << 8);
    let is_small = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, hdr_mask, want_hdr);
    fl.builder
        .ins()
        .brif(is_small, small_blk, &[], mem_blk, &[]);
    fl.builder.switch_to_block(small_blk);
    fl.builder.seal_block(small_blk);
    let decoded = emit_decode_steps_from_regs(fl, plan, ct, cp, slow_blk);
    let (rt, rp) = emit_sorted_record(fl, plan, &decoded);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    fl.builder.switch_to_block(mem_blk);
    fl.builder.seal_block(mem_blk);
}

fn emit_decode_steps_from_regs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    ct: Value,
    cp: Value,
    slow_blk: Block,
) -> Vec<Option<(Value, Value)>> {
    let mut decoded = Vec::with_capacity(plan.steps.len());
    for step in &plan.steps {
        match step {
            BinStep::BytesLit { offset, bytes, .. } => {
                for (i, &want) in bytes.iter().enumerate() {
                    let raw = extract_from_word_pair(fl, ct, cp, 2 + *offset + i, 1);
                    let b = fl.builder.ins().band_imm_u(raw, 0xFF);
                    let eq = fl
                        .builder
                        .ins()
                        .icmp_imm_s(IntCC::Equal, b, i64::from(want));
                    guard_step(&mut fl.builder, eq, slow_blk);
                }
                decoded.push(None);
            }
            BinStep::Scalar {
                offset,
                scalar,
                endian,
                capture_sym,
            } => {
                let raw64 =
                    extract_from_word_pair(fl, ct, cp, 2 + *offset, scalar_byte_len(*scalar));
                let w = emit_decode_scalar_from_raw(fl, raw64, *scalar, *endian, slow_blk);
                decoded.push(capture_sym.map(|_| w));
            }
        }
    }
    decoded
}

fn extract_from_word_pair<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: Value,
    cp: Value,
    pos: usize,
    width: usize,
) -> Value {
    if pos + width <= 8 {
        fl.builder.ins().ushr_imm_u(ct, (pos * 8) as i64)
    } else if pos >= 8 {
        let sh = ((pos - 8) * 8) as i64;
        if sh == 0 {
            cp
        } else {
            fl.builder.ins().ushr_imm_u(cp, sh)
        }
    } else {
        let lo = fl.builder.ins().ushr_imm_u(ct, (pos * 8) as i64);
        let hi = fl.builder.ins().ishl_imm_u(cp, ((8 - pos) * 8) as i64);
        fl.builder.ins().bor(lo, hi)
    }
}

fn emit_decode_steps_from_ptr<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    data_ptr: Value,
    slow_blk: Block,
) -> Vec<Option<(Value, Value)>> {
    let mut decoded = Vec::with_capacity(plan.steps.len());
    for step in &plan.steps {
        match step {
            BinStep::BytesLit {
                offset,
                bytes,
                capture_sym,
            } => {
                emit_bytes_lit_check(fl, data_ptr, *offset, bytes, slow_blk);
                if capture_sym.is_some() {
                    let w = emit_const_bytes_from_ptr(fl, data_ptr, *offset, bytes.len());
                    decoded.push(Some(w));
                } else {
                    decoded.push(None);
                }
            }
            BinStep::Scalar {
                offset,
                scalar,
                endian,
                capture_sym,
            } => {
                let w = emit_decode_scalar(fl, data_ptr, *offset, *scalar, *endian, slow_blk);
                decoded.push(capture_sym.map(|_| w));
            }
        }
    }
    decoded
}

fn emit_bytes_lit_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    offset: usize,
    expected: &[u8],
    slow_blk: Block,
) {
    let mf = MachMemFlags::trusted();
    for (i, &want) in expected.iter().enumerate() {
        let off = (offset + i) as i32;
        let b = fl.builder.ins().uload8(types::I64, mf, data_ptr, off);
        let eq = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, b, i64::from(want));
        guard_step(&mut fl.builder, eq, slow_blk);
    }
}

fn emit_const_bytes_from_ptr<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    offset: usize,
    len: usize,
) -> (Value, Value) {
    let ptr = if offset == 0 {
        data_ptr
    } else {
        fl.builder.ins().iadd_imm_s(data_ptr, offset as i64)
    };
    let len_v = fl.builder.ins().iconst(types::I64, len as i64);
    let atoms = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.const_bytes, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms, ptr, len_v]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn emit_decode_scalar_from_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    raw64: Value,
    sc: RtScalarType,
    endian: RtEndian,
    slow_blk: Block,
) -> (Value, Value) {
    let swap = (endian != RtEndian::Little) == cfg!(target_endian = "little");
    match sc {
        RtScalarType::U8 => {
            let v = fl.builder.ins().band_imm_u(raw64, 0xFF);
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        RtScalarType::I8 => {
            let b = fl.builder.ins().ireduce(types::I8, raw64);
            let v = fl.builder.ins().sextend(types::I64, b);
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        RtScalarType::Bool => {
            let v = fl.builder.ins().band_imm_u(raw64, 0xFF);
            let ok = fl
                .builder
                .ins()
                .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, v, 1);
            guard_step(&mut fl.builder, ok, slow_blk);
            let t = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
            (t, v)
        }
        RtScalarType::U16 | RtScalarType::I16 => {
            let raw = fl.builder.ins().ireduce(types::I16, raw64);
            let ord = bswap_if(fl, raw, swap);
            let v = if sc == RtScalarType::U16 {
                fl.builder.ins().uextend(types::I64, ord)
            } else {
                fl.builder.ins().sextend(types::I64, ord)
            };
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        RtScalarType::U32 | RtScalarType::I32 | RtScalarType::F32 => {
            let raw = fl.builder.ins().ireduce(types::I32, raw64);
            let ord = bswap_if(fl, raw, swap);
            emit_decode_32(fl, sc, ord)
        }
        RtScalarType::Int | RtScalarType::U64 | RtScalarType::I64 | RtScalarType::F64 => {
            let ord = if swap {
                fl.builder.ins().bswap(raw64)
            } else {
                raw64
            };
            emit_decode_64(fl, sc, ord, slow_blk)
        }
    }
}

fn emit_decode_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    offset: usize,
    sc: RtScalarType,
    endian: RtEndian,
    slow_blk: Block,
) -> (Value, Value) {
    let mf = MachMemFlags::trusted();
    let off = offset as i32;
    let swap = (endian != RtEndian::Little) == cfg!(target_endian = "little");
    match sc {
        RtScalarType::U8 => {
            let v = fl.builder.ins().uload8(types::I64, mf, data_ptr, off);
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        RtScalarType::I8 => {
            let v = fl.builder.ins().sload8(types::I64, mf, data_ptr, off);
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        RtScalarType::Bool => {
            let v = fl.builder.ins().uload8(types::I64, mf, data_ptr, off);
            let ok = fl
                .builder
                .ins()
                .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, v, 1);
            guard_step(&mut fl.builder, ok, slow_blk);
            let t = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
            (t, v)
        }
        RtScalarType::U16 | RtScalarType::I16 => {
            let raw = fl.builder.ins().load(types::I16, mf, data_ptr, off);
            let ord = bswap_if(fl, raw, swap);
            let v = if sc == RtScalarType::U16 {
                fl.builder.ins().uextend(types::I64, ord)
            } else {
                fl.builder.ins().sextend(types::I64, ord)
            };
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        RtScalarType::U32 | RtScalarType::I32 | RtScalarType::F32 => {
            let raw = fl.builder.ins().load(types::I32, mf, data_ptr, off);
            let ord = bswap_if(fl, raw, swap);
            emit_decode_32(fl, sc, ord)
        }
        RtScalarType::Int | RtScalarType::U64 | RtScalarType::I64 | RtScalarType::F64 => {
            let raw = fl.builder.ins().load(types::I64, mf, data_ptr, off);
            let ord = bswap_if(fl, raw, swap);
            emit_decode_64(fl, sc, ord, slow_blk)
        }
    }
}

fn emit_decode_64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    ord: Value,
    slow_blk: Block,
) -> (Value, Value) {
    if sc == RtScalarType::F64 {
        let f = fl
            .builder
            .ins()
            .bitcast(types::F64, MachMemFlags::new(), ord);
        emit_canon_f64_word(fl, f)
    } else {
        if sc == RtScalarType::U64 {
            let fits = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, ord, 0);
            guard_step(&mut fl.builder, fits, slow_blk);
        }
        let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
        (t, ord)
    }
}

fn emit_decode_32<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    ord: Value,
) -> (Value, Value) {
    match sc {
        RtScalarType::U32 => {
            let v = fl.builder.ins().uextend(types::I64, ord);
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        RtScalarType::I32 => {
            let v = fl.builder.ins().sextend(types::I64, ord);
            let t = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            (t, v)
        }
        _ => {
            let f32_v = fl
                .builder
                .ins()
                .bitcast(types::F32, MachMemFlags::new(), ord);
            let f64_v = fl.builder.ins().fpromote(types::F64, f32_v);
            emit_canon_f64_word(fl, f64_v)
        }
    }
}

fn emit_canon_f64_word<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, f: Value) -> (Value, Value) {
    let is_nan = fl.builder.ins().fcmp(FloatCC::Unordered, f, f);
    let raw_bits = fl.builder.ins().bitcast(types::I64, MachMemFlags::new(), f);
    let canon = fl.builder.ins().iconst(types::I64, CANON_NAN_BITS as i64);
    let bits = fl.builder.ins().select(is_nan, canon, raw_bits);
    let t = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
    (t, bits)
}

fn emit_sorted_record<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    decoded: &[Option<(Value, Value)>],
) -> (Value, Value) {
    let atom_tag = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let mut words = Vec::with_capacity(plan.sorted_fields.len() * 2);
    for &(sym, step_idx) in &plan.sorted_fields {
        let sym_v = fl.builder.ins().iconst(types::I64, i64::from(sym));
        words.push(SsaVal::Word(atom_tag, sym_v));
        if let Some((vt, vp)) = decoded[step_idx] {
            words.push(SsaVal::Word(vt, vp));
        }
    }
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &words);
    let atoms = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.record_make, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms, ptr, len]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn bswap_if<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, val: Value, swap: bool) -> Value {
    if swap {
        fl.builder.ins().bswap(val)
    } else {
        val
    }
}
