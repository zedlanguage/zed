//! Direct-to-Cranelift SSA lowering for constant `ZUG1` text `GrammarParse`.
//!
//! Operates directly over the hoisted contiguous byte view (`emit_str_view` for
//! `SmallString` and `ObjTag::RopeLeaf`, falling back cleanly to `zed_rt_user_grammar_parse`
//! for `RopeConcat` or any parse mismatch so `#syntaxError(pos:, expected:)` is bit-exact).
//! Zero intermediate heap allocations happen during scanning: capture `(start, end)` byte
//! offsets live in SSA registers and are materialized only after the full input matches.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_rt::user_grammar_rt::{RtCharClass, RtGrammarProgram};
use zed_zir::ValueId;

use super::emit_grammar_call;
use super::plan::{TextParsePlan, TextRepeat, TextStep, plan_text_parse};
use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_flat_vec::{create_slow_merge, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_str_fast::ssa_str_licm::emit_str_view;

/// Emits specialized inline Cranelift SSA for constant text `GrammarParse`,
/// returning `None` if the rule is not a deterministic linear-scan text rule.
pub(super) fn try_emit_text_parse<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    prog: &RtGrammarProgram,
    rule_idx: u32,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if inputs.len() != 3 {
        return None;
    }
    let plan = plan_text_parse(prog, rule_idx)?;
    Some(emit_text_parse_plan(fl, &plan, inputs, out_repr))
}

fn emit_text_parse_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &TextParsePlan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let input_val = fl.val(inputs[2]);
    let (st, sp) = box_to_word(&mut fl.builder, input_val);
    let view = emit_str_view(&mut fl.builder, st, sp, false);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);

    let has_ptr = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
    guard_step(&mut fl.builder, has_ptr, slow_blk);

    let mut pos = fl.builder.ins().iconst(types::I64, 0);
    let mut cap_starts: Vec<Option<Value>> = vec![None; plan.capture_syms.len()];
    let mut cap_ends: Vec<Option<Value>> = vec![None; plan.capture_syms.len()];

    for step in &plan.steps {
        match step {
            TextStep::SkipWs => {
                pos = emit_skip_ws(fl, view.data_ptr, view.byte_len, pos);
            }
            TextStep::Literal(lit) => {
                pos = emit_match_literal(fl, view.data_ptr, view.byte_len, pos, lit, slow_blk);
            }
            TextStep::CharClass { cc, repeat } => {
                pos = emit_match_cc(
                    fl,
                    view.data_ptr,
                    view.byte_len,
                    pos,
                    *cc,
                    *repeat,
                    slow_blk,
                );
            }
            TextStep::CaptureStart(slot) => cap_starts[*slot] = Some(pos),
            TextStep::CaptureEnd(slot) => cap_ends[*slot] = Some(pos),
        }
    }

    let at_end = fl.builder.ins().icmp(IntCC::Equal, pos, view.byte_len);
    guard_step(&mut fl.builder, at_end, slow_blk);

    let (res_t, res_p) = if plan.returns_record {
        emit_text_record_commit(fl, plan, view.data_ptr, &cap_starts, &cap_ends)
    } else {
        emit_retain_input_str(fl, st, sp)
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(res_t), BlockArg::Value(res_p)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_res = emit_grammar_call(
        fl,
        fl.mctx.rt.r7.user_grammar.parse,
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

fn emit_skip_ws<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    byte_len: Value,
    start_pos: Value,
) -> Value {
    emit_cc_loop(fl, data_ptr, byte_len, start_pos, RtCharClass::Space)
}

fn emit_match_literal<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    byte_len: Value,
    pos: Value,
    lit: &[u8],
    slow_blk: Block,
) -> Value {
    let end = fl.builder.ins().iadd_imm_s(pos, lit.len() as i64);
    let in_bounds = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, end, byte_len);
    guard_step(&mut fl.builder, in_bounds, slow_blk);
    let base = fl.builder.ins().iadd(data_ptr, pos);
    let mf = MachMemFlags::trusted();
    for (i, &want) in lit.iter().enumerate() {
        let b = fl.builder.ins().uload8(types::I64, mf, base, i as i32);
        let eq = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, b, i64::from(want));
        guard_step(&mut fl.builder, eq, slow_blk);
    }
    end
}

fn emit_match_cc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    byte_len: Value,
    pos: Value,
    cc: RtCharClass,
    repeat: TextRepeat,
    slow_blk: Block,
) -> Value {
    match repeat {
        TextRepeat::Once => {
            let has = fl
                .builder
                .ins()
                .icmp(IntCC::UnsignedLessThan, pos, byte_len);
            guard_step(&mut fl.builder, has, slow_blk);
            let p = fl.builder.ins().iadd(data_ptr, pos);
            let b = fl
                .builder
                .ins()
                .uload8(types::I64, MachMemFlags::trusted(), p, 0);
            let ok = emit_is_ascii_class(fl, b, cc);
            guard_step(&mut fl.builder, ok, slow_blk);
            fl.builder.ins().iadd_imm_s(pos, 1)
        }
        TextRepeat::ZeroOrMore => emit_cc_loop(fl, data_ptr, byte_len, pos, cc),
        TextRepeat::OneOrMore => {
            let next = emit_cc_loop(fl, data_ptr, byte_len, pos, cc);
            let grew = fl.builder.ins().icmp(IntCC::UnsignedGreaterThan, next, pos);
            guard_step(&mut fl.builder, grew, slow_blk);
            next
        }
    }
}

fn emit_cc_loop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    byte_len: Value,
    start_pos: Value,
    cc: RtCharClass,
) -> Value {
    let hdr = fl.builder.create_block();
    fl.builder.append_block_param(hdr, types::I64);
    let body = fl.builder.create_block();
    let done = fl.builder.create_block();
    fl.builder.ins().jump(hdr, &[BlockArg::Value(start_pos)]);

    fl.builder.switch_to_block(hdr);
    let cur = fl.builder.block_params(hdr)[0];
    let has = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, cur, byte_len);
    fl.builder.ins().brif(has, body, &[], done, &[]);

    fl.builder.switch_to_block(body);
    fl.builder.seal_block(body);
    let ptr = fl.builder.ins().iadd(data_ptr, cur);
    let b = fl
        .builder
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), ptr, 0);
    let ok = emit_is_ascii_class(fl, b, cc);
    let next = fl.builder.ins().iadd_imm_s(cur, 1);
    fl.builder
        .ins()
        .brif(ok, hdr, &[BlockArg::Value(next)], done, &[]);

    fl.builder.seal_block(hdr);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    cur
}

fn emit_is_ascii_class<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    b: Value,
    cc: RtCharClass,
) -> Value {
    match cc {
        RtCharClass::Digit => {
            let d = fl.builder.ins().iadd_imm_s(b, -i64::from(b'0'));
            fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, d, 10)
        }
        RtCharClass::Alpha => {
            let lower = fl.builder.ins().bor_imm_u(b, 0x20);
            let d = fl.builder.ins().iadd_imm_s(lower, -i64::from(b'a'));
            fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, d, 26)
        }
        RtCharClass::Alnum => {
            let is_d = emit_is_ascii_class(fl, b, RtCharClass::Digit);
            let is_a = emit_is_ascii_class(fl, b, RtCharClass::Alpha);
            fl.builder.ins().bor(is_d, is_a)
        }
        RtCharClass::Space | RtCharClass::Any => {
            let is_sp = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, b, i64::from(b' '));
            let is_tb = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, b, i64::from(b'\t'));
            let is_cr = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, b, i64::from(b'\r'));
            let is_lf = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, b, i64::from(b'\n'));
            let a = fl.builder.ins().bor(is_sp, is_tb);
            let c = fl.builder.ins().bor(is_cr, is_lf);
            fl.builder.ins().bor(a, c)
        }
    }
}

fn emit_text_record_commit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &TextParsePlan,
    data_ptr: Value,
    cap_starts: &[Option<Value>],
    cap_ends: &[Option<Value>],
) -> (Value, Value) {
    let atom_tag = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let atoms = fl.atoms_ptr_val();
    let str_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.const_str, fl.builder.func);
    let mut words = Vec::with_capacity(plan.sorted_fields.len() * 2);
    for &(sym, slot) in &plan.sorted_fields {
        let sym_v = fl.builder.ins().iconst(types::I64, i64::from(sym));
        words.push(SsaVal::Word(atom_tag, sym_v));
        let (Some(start), Some(end)) = (cap_starts[slot], cap_ends[slot]) else {
            continue;
        };
        let slice_ptr = fl.builder.ins().iadd(data_ptr, start);
        let slice_len = fl.builder.ins().isub(end, start);
        let call = fl
            .builder
            .ins()
            .call(str_fn, &[fl.ctx_val, atoms, slice_ptr, slice_len]);
        let r = fl.builder.inst_results(call);
        words.push(SsaVal::Word(r[0], r[1]));
    }
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &words);
    let rec_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.record_make, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(rec_fn, &[fl.ctx_val, atoms, ptr, len]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

/// Retains `st, sp` (calling `inc_rc` only when `st == tag::HEAP_PTR`) and returns it.
pub(super) fn emit_retain_input_str<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    st: Value,
    sp: Value,
) -> (Value, Value) {
    let inc_blk = fl.builder.create_block();
    let done = fl.builder.create_block();
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    fl.builder.ins().brif(is_heap, inc_blk, &[], done, &[]);

    fl.builder.switch_to_block(inc_blk);
    fl.builder.seal_block(inc_blk);
    let inc_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
    fl.builder.ins().call(inc_fn, &[fl.ctx_val, st, sp]);
    fl.builder.ins().jump(done, &[]);

    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    (st, sp)
}
