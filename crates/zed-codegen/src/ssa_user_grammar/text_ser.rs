//! Direct-to-Cranelift SSA lowering for constant `ZUG1` text `GrammarSerialize`.
//!
//! Specializes `Token` rules (zero-alloc `SmallString` / `RopeLeaf` passthrough) and
//! deterministic `StructPhrase` rules (literals + string field captures formatted into a
//! stack buffer up to 256 bytes with canonical word-boundary spacing, then materialized via
//! `zed_jit_const_str`), falling back cleanly to `zed_rt_user_grammar_serialize` for
//! `RopeConcat`, oversized outputs, or invalid value shapes.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::RtGrammarProgram;
use zed_rt::{ObjTag, tag};
use zed_zir::ValueId;

use super::emit_grammar_call;
use super::plan::{TextSerPlan, TextSerStep, plan_text_serialize};
use super::text_parse::emit_retain_input_str;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF, create_slow_merge, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_str_fast::ssa_str_licm::emit_str_view;

const TEXT_SER_BUF_CAP: usize = 256;
const REC_KEY_BASE: i32 = 24;
const REC_VAL_TAG_BASE: i32 = 32;
const REC_VAL_PAY_BASE: i32 = 40;
const REC_FIELD_STRIDE: i32 = 24;

/// Emits specialized inline Cranelift SSA for constant text `GrammarSerialize`,
/// returning `None` if the rule is not a deterministic `Token` or `StructPhrase`.
pub(super) fn try_emit_text_serialize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    prog: &RtGrammarProgram,
    rule_idx: u32,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if inputs.len() != 3 {
        return None;
    }
    let plan = plan_text_serialize(prog, rule_idx)?;
    Some(match plan {
        TextSerPlan::Token => emit_token_serialize(fl, inputs, out_repr),
        TextSerPlan::Phrase { sorted_syms, steps } => {
            emit_phrase_serialize(fl, &sorted_syms, &steps, inputs, out_repr)
        }
    })
}

fn emit_token_serialize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = fl.val(inputs[2]);
    let (st, sp) = box_to_word(&mut fl.builder, val);
    let view = emit_str_view(&mut fl.builder, st, sp, false);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);

    let ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
    guard_step(&mut fl.builder, ok, slow_blk);
    let (rt, rp) = emit_retain_input_str(fl, st, sp);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    finish_ser_merge(fl, slow_blk, merge_blk, inputs, out_repr)
}

fn emit_phrase_serialize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sorted_syms: &[u32],
    steps: &[TextSerStep],
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = fl.val(inputs[2]);
    let (rt, rp) = box_to_word(&mut fl.builder, val);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);

    let fields = emit_load_str_record_fields(fl, rt, rp, sorted_syms, slow_blk);
    let slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        TEXT_SER_BUF_CAP as u32,
        3,
    ));
    let dst_base = fl.builder.ins().stack_addr(types::I64, slot, 0);
    let mut out_len = fl.builder.ins().iconst(types::I64, 0);
    let mut last_is_word = fl.builder.ins().iconst(types::I8, 0);

    for step in steps {
        match step {
            TextSerStep::Lit(lit) => {
                (out_len, last_is_word) =
                    emit_append_const_bytes(fl, dst_base, out_len, last_is_word, lit, slow_blk);
            }
            TextSerStep::Field(idx) => {
                let (fptr, flen) = fields[*idx];
                (out_len, last_is_word) = emit_append_dyn_bytes(
                    fl,
                    dst_base,
                    out_len,
                    last_is_word,
                    (fptr, flen),
                    slow_blk,
                );
            }
        }
    }

    let atoms = fl.atoms_ptr_val();
    let str_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.const_str, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(str_fn, &[fl.ctx_val, atoms, dst_base, out_len]);
    let (ot, op) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(ot), BlockArg::Value(op)]);

    finish_ser_merge(fl, slow_blk, merge_blk, inputs, out_repr)
}

fn emit_load_str_record_fields<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rt: Value,
    rp: Value,
    sorted_syms: &[u32],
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
        .icmp_imm_s(IntCC::Equal, rlen, sorted_syms.len() as i64);
    guard_step(&mut fl.builder, len_ok, slow_blk);

    let mut out = Vec::with_capacity(sorted_syms.len());
    for (i, &sym) in sorted_syms.iter().enumerate() {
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
        let view = emit_str_view(&mut fl.builder, vt, vp, false);
        let ok = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
        guard_step(&mut fl.builder, ok, slow_blk);
        out.push((view.data_ptr, view.byte_len));
    }
    out
}

const fn is_word_byte_const(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn emit_is_word_byte<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, b: Value) -> Value {
    let d0 = fl.builder.ins().iadd_imm_s(b, -i64::from(b'0'));
    let is_d = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, d0, 10);
    let lower = fl.builder.ins().bor_imm_u(b, 0x20);
    let a0 = fl.builder.ins().iadd_imm_s(lower, -i64::from(b'a'));
    let is_a = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, a0, 26);
    let is_u = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, b, i64::from(b'_'));
    let da = fl.builder.ins().bor(is_d, is_a);
    fl.builder.ins().bor(da, is_u)
}

fn emit_append_const_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    mut out_len: Value,
    last_is_word: Value,
    lit: &[u8],
    slow_blk: Block,
) -> (Value, Value) {
    if lit.is_empty() {
        return (out_len, last_is_word);
    }
    if is_word_byte_const(lit[0]) {
        out_len = emit_maybe_space(fl, dst_base, out_len, last_is_word, slow_blk);
    }
    let next_len = fl.builder.ins().iadd_imm_s(out_len, lit.len() as i64);
    let fits = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        next_len,
        TEXT_SER_BUF_CAP as i64,
    );
    guard_step(&mut fl.builder, fits, slow_blk);
    let dst = fl.builder.ins().iadd(dst_base, out_len);
    let mf = MachMemFlags::trusted();
    for (i, &b) in lit.iter().enumerate() {
        let bv = fl.builder.ins().iconst(types::I8, i64::from(b));
        fl.builder.ins().store(mf, bv, dst, i as i32);
    }
    let end_word = fl.builder.ins().iconst(
        types::I8,
        i64::from(lit.last().is_some_and(|&b| is_word_byte_const(b))),
    );
    (next_len, end_word)
}

fn emit_append_dyn_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    out_len: Value,
    last_is_word: Value,
    (src_ptr, src_len): (Value, Value),
    slow_blk: Block,
) -> (Value, Value) {
    let nonempty = fl.builder.create_block();
    let done = fl.builder.create_block();
    fl.builder.append_block_param(done, types::I64);
    fl.builder.append_block_param(done, types::I8);
    let is_empty = fl.builder.ins().icmp_imm_s(IntCC::Equal, src_len, 0);
    fl.builder.ins().brif(
        is_empty,
        done,
        &[BlockArg::Value(out_len), BlockArg::Value(last_is_word)],
        nonempty,
        &[],
    );

    fl.builder.switch_to_block(nonempty);
    fl.builder.seal_block(nonempty);
    let mf = MachMemFlags::trusted();
    let first_b = fl.builder.ins().uload8(types::I64, mf, src_ptr, 0);
    let first_w = emit_is_word_byte(fl, first_b);
    let need_sp = fl.builder.ins().band(last_is_word, first_w);
    let len_after_sp = emit_maybe_space(fl, dst_base, out_len, need_sp, slow_blk);
    let next_len = fl.builder.ins().iadd(len_after_sp, src_len);
    let fits = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        next_len,
        TEXT_SER_BUF_CAP as i64,
    );
    guard_step(&mut fl.builder, fits, slow_blk);
    emit_byte_copy_loop(fl, dst_base, len_after_sp, src_ptr, src_len);
    let last_idx = fl.builder.ins().iadd_imm_s(src_len, -1);
    let last_ptr = fl.builder.ins().iadd(src_ptr, last_idx);
    let last_b = fl.builder.ins().uload8(types::I64, mf, last_ptr, 0);
    let end_w = emit_is_word_byte(fl, last_b);
    fl.builder
        .ins()
        .jump(done, &[BlockArg::Value(next_len), BlockArg::Value(end_w)]);

    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    let ps = fl.builder.block_params(done);
    (ps[0], ps[1])
}

fn emit_maybe_space<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    out_len: Value,
    cond: Value,
    slow_blk: Block,
) -> Value {
    let put_sp = fl.builder.create_block();
    let done = fl.builder.create_block();
    fl.builder.append_block_param(done, types::I64);
    fl.builder
        .ins()
        .brif(cond, put_sp, &[], done, &[BlockArg::Value(out_len)]);

    fl.builder.switch_to_block(put_sp);
    fl.builder.seal_block(put_sp);
    let next = fl.builder.ins().iadd_imm_s(out_len, 1);
    let fits = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        next,
        TEXT_SER_BUF_CAP as i64,
    );
    guard_step(&mut fl.builder, fits, slow_blk);
    let p = fl.builder.ins().iadd(dst_base, out_len);
    let sp_b = fl.builder.ins().iconst(types::I8, i64::from(b' '));
    fl.builder.ins().store(MachMemFlags::trusted(), sp_b, p, 0);
    fl.builder.ins().jump(done, &[BlockArg::Value(next)]);

    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    fl.builder.block_params(done)[0]
}

fn emit_byte_copy_loop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    dst_off: Value,
    src_ptr: Value,
    len: Value,
) {
    let dst = fl.builder.ins().iadd(dst_base, dst_off);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let hdr = fl.builder.create_block();
    fl.builder.append_block_param(hdr, types::I64);
    let body = fl.builder.create_block();
    let done = fl.builder.create_block();
    fl.builder.ins().jump(hdr, &[BlockArg::Value(zero)]);

    fl.builder.switch_to_block(hdr);
    let idx = fl.builder.block_params(hdr)[0];
    let has = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
    fl.builder.ins().brif(has, body, &[], done, &[]);

    fl.builder.switch_to_block(body);
    fl.builder.seal_block(body);
    let mf = MachMemFlags::trusted();
    let sp = fl.builder.ins().iadd(src_ptr, idx);
    let dp = fl.builder.ins().iadd(dst, idx);
    let b = fl.builder.ins().load(types::I8, mf, sp, 0);
    fl.builder.ins().store(mf, b, dp, 0);
    let next = fl.builder.ins().iadd_imm_s(idx, 1);
    fl.builder.ins().jump(hdr, &[BlockArg::Value(next)]);

    fl.builder.seal_block(hdr);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
}

fn finish_ser_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slow_blk: Block,
    merge_blk: Block,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_res = emit_grammar_call(
        fl,
        fl.mctx.rt.r7.user_grammar.serialize,
        inputs,
        ValRepr::BoxedWord,
    );
    let (ft, fp) = box_to_word(&mut fl.builder, slow_res);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(ft), BlockArg::Value(fp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let (mt, mp) = {
        let ps = fl.builder.block_params(merge_blk);
        (ps[0], ps[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, mt, mp)
}
