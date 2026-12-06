//! Native Cranelift 128-bit SIMD IR builder for `#i1` bit-packed binary
//! XNOR + POPCNT dot product (`R7-02b/quant-lut`, `design/04-05 §6.1`,
//! `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::ir_bits_i8::quant_unaligned_mem;

fn emit_load_u8_as_i64(b: &mut FunctionBuilder<'_>, base: Value, off: Value) -> Value {
    let p = b.ins().iadd(base, off);
    let raw = b.ins().load(types::I8, quant_unaligned_mem(), p, 0);
    b.ins().uextend(types::I64, raw)
}

fn emit_i1_simd_step(b: &mut FunctionBuilder<'_>, va: Value, vb: Value, acc_v: Value) -> Value {
    let xored = b.ins().bxor(va, vb);
    let xnor = b.ins().bnot(xored);
    let pc8 = b.ins().popcnt(xnor);
    let w16_lo = b.ins().uwiden_low(pc8);
    let w16_hi = b.ins().uwiden_high(pc8);
    let s16 = b.ins().iadd_pairwise(w16_lo, w16_hi);
    let w32_lo = b.ins().uwiden_low(s16);
    let w32_hi = b.ins().uwiden_high(s16);
    let s32 = b.ins().iadd_pairwise(w32_lo, w32_hi);
    let w64_lo = b.ins().uwiden_low(s32);
    let w64_hi = b.ins().uwiden_high(s32);
    let s64 = b.ins().iadd(w64_lo, w64_hi);
    b.ins().iadd(acc_v, s64)
}

fn emit_i1_rem_byte(
    b: &mut FunctionBuilder<'_>,
    a_ptr: Value,
    b_ptr: Value,
    full_bytes: Value,
    rem_bits: Value,
    acc_rem: Value,
) -> Value {
    let rem_blk = b.create_block();
    let exit = b.create_block();
    b.append_block_param(exit, types::I64);
    let has_rem = b.ins().icmp_imm_s(IntCC::NotEqual, rem_bits, 0);
    b.ins().brif(has_rem, rem_blk, &[], exit, &[acc_rem.into()]);

    b.switch_to_block(rem_blk);
    b.seal_block(rem_blk);
    let bar = emit_load_u8_as_i64(b, a_ptr, full_bytes);
    let bbr = emit_load_u8_as_i64(b, b_ptr, full_bytes);
    let one = b.ins().iconst(types::I64, 1);
    let sh = b.ins().ishl(one, rem_bits);
    let mask = b.ins().iadd_imm_s(sh, -1);
    let xr = b.ins().bxor(bar, bbr);
    let nr = b.ins().bnot(xr);
    let mr = b.ins().band(nr, mask);
    let pcr = b.ins().popcnt(mr);
    let acc_final = b.ins().iadd(acc_rem, pcr);
    b.ins().jump(exit, &[acc_final.into()]);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.block_params(exit)[0]
}

fn emit_i1_scalar_tail(
    b: &mut FunctionBuilder<'_>,
    a_ptr: Value,
    b_ptr: Value,
    full_bytes: Value,
    rem_bits: Value,
    start_i: Value,
    start_acc: Value,
) -> Value {
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();
    let rem_check = b.create_block();

    b.ins().jump(tail_hdr, &[start_i.into(), start_acc.into()]);

    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let acc_t = b.block_params(tail_hdr)[1];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, full_bytes);
    b.ins().brif(has_t, tail_body, &[], rem_check, &[]);

    b.switch_to_block(tail_body);
    let ba = emit_load_u8_as_i64(b, a_ptr, it);
    let bb = emit_load_u8_as_i64(b, b_ptr, it);
    let xb = b.ins().bxor(ba, bb);
    let nb = b.ins().bnot(xb);
    let mb = b.ins().band_imm_s(nb, 0xFF);
    let pc_b = b.ins().popcnt(mb);
    let acc_t_next = b.ins().iadd(acc_t, pc_b);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next_t.into(), acc_t_next.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(rem_check);
    b.seal_block(rem_check);
    emit_i1_rem_byte(b, a_ptr, b_ptr, full_bytes, rem_bits, acc_t)
}

/// Emits native 128-bit SIMD `#i1` bit-packed XNOR + POPCNT dot product
/// (`2 * popcnt(xnor(a, b)) - n_bits`), with scalar byte tail and final partial-byte bitmask.
pub(crate) fn build_i1_xnor_dot_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let a_ptr = b.block_params(entry)[0];
    let b_ptr = b.block_params(entry)[1];
    let n_bits = b.block_params(entry)[4];
    let full_bytes = b.ins().ushr_imm_s(n_bits, 3);
    let rem_bits = b.ins().band_imm_s(n_bits, 7);
    let zero = b.ins().iconst(types::I64, 0);
    let acc_init = b.ins().splat(types::I64X2, zero);

    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    b.append_block_param(vec_hdr, types::I64X2);
    let vec_body = b.create_block();
    let tail_blk = b.create_block();

    b.ins().jump(vec_hdr, &[zero.into(), acc_init.into()]);

    b.switch_to_block(vec_hdr);
    let iv = b.block_params(vec_hdr)[0];
    let acc_v = b.block_params(vec_hdr)[1];
    let next_v = b.ins().iadd_imm_s(iv, 16);
    let has_v = b
        .ins()
        .icmp(IntCC::SignedLessThanOrEqual, next_v, full_bytes);
    b.ins().brif(has_v, vec_body, &[], tail_blk, &[]);

    b.switch_to_block(vec_body);
    let pa = b.ins().iadd(a_ptr, iv);
    let pb = b.ins().iadd(b_ptr, iv);
    let va = b.ins().load(types::I8X16, quant_unaligned_mem(), pa, 0);
    let vb = b.ins().load(types::I8X16, quant_unaligned_mem(), pb, 0);
    let acc_next = emit_i1_simd_step(&mut b, va, vb, acc_v);
    b.ins().jump(vec_hdr, &[next_v.into(), acc_next.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(tail_blk);
    b.seal_block(tail_blk);
    let lane0 = b.ins().extractlane(acc_v, 0);
    let lane1 = b.ins().extractlane(acc_v, 1);
    let hsum = b.ins().iadd(lane0, lane1);
    let total_matches = emit_i1_scalar_tail(&mut b, a_ptr, b_ptr, full_bytes, rem_bits, iv, hsum);
    let twice = b.ins().ishl_imm_s(total_matches, 1);
    let dot = b.ins().isub(twice, n_bits);
    b.ins().return_(&[dot]);
    b.finalize(target_cfg);
}
