//! Native Cranelift 128-bit SIMD `swizzle` (`PSHUFB`/`VPERMB`/`TBL`) dynamic
//! lookup-table IR builders for `#t1_58` (`TwoBit` & 1.6-bit `Base3FivePerByte`)
//! and `#i2`/`#u2`/`#i4`/`#u4` 1D quantized dot products (`R7-02b/quant-lut`,
//! `design/04-05 §6.1`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::ir_bits_i8::{
    emit_const_i8x16, emit_hsum_i32x4_to_i64, emit_i8x16_dot_step_ss, emit_shuffle_i8x16,
    quant_unaligned_mem,
};
use super::types::LutQuantFormat;

const UNPACK_LO_8: [u8; 16] = [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23];
const UNPACK_HI_8: [u8; 16] = [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31];
const UNPACK_LO_16: [u8; 16] = [0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23];
const UNPACK_HI_16: [u8; 16] = [8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31];

fn two_bit_nibble_luts(format: LutQuantFormat) -> ([u8; 16], [u8; 16]) {
    let mut even = [0u8; 16];
    let mut odd = [0u8; 16];
    for nib in 0..16u8 {
        even[usize::from(nib)] = format.decode_two_bit(nib & 0x03) as u8;
        odd[usize::from(nib)] = format.decode_two_bit(nib >> 2) as u8;
    }
    (even, odd)
}

fn four_bit_nibble_lut(format: LutQuantFormat) -> [u8; 16] {
    let mut lut = [0u8; 16];
    for nib in 0..16u8 {
        lut[usize::from(nib)] = format.decode_nibble_scalar(nib) as u8;
    }
    lut
}

fn emit_decode_scalar_code(
    b: &mut FunctionBuilder<'_>,
    format: LutQuantFormat,
    code: Value,
) -> Value {
    match format {
        LutQuantFormat::T158Pair => {
            let is_pos = b.ins().icmp_imm_s(IntCC::Equal, code, 1);
            let is_neg = b.ins().icmp_imm_s(IntCC::Equal, code, 2);
            let one = b.ins().iconst(types::I64, 1);
            let neg_one = b.ins().iconst(types::I64, -1);
            let zero = b.ins().iconst(types::I64, 0);
            let p = b.ins().select(is_pos, one, zero);
            b.ins().select(is_neg, neg_one, p)
        }
        LutQuantFormat::I2Pair => {
            let sh = b.ins().ishl_imm_s(code, 62);
            b.ins().sshr_imm_s(sh, 62)
        }
        LutQuantFormat::U2Pair | LutQuantFormat::U4 => code,
        LutQuantFormat::I4 => {
            let sh = b.ins().ishl_imm_s(code, 60);
            b.ins().sshr_imm_s(sh, 60)
        }
    }
}

/// Overflow-safe chunk size for `I32X4` accumulation: worst-case per-lane sum
/// is `(16_384 / 4) * 15 * 128 = 7_864_320 << i32::MAX`.
const LUT_CHUNK_ELEMS: i64 = 16_384;

#[derive(Clone, Copy)]
struct LutLoopConsts {
    lut_a: Value,
    lut_b: Value,
    v_0f: Value,
    sh4: Value,
    zero_v: Value,
    is_four: bool,
}

fn emit_four_per_byte_step(
    b: &mut FunctionBuilder<'_>,
    w_vec: Value,
    acts_base: Value,
    c: LutLoopConsts,
    mut acc: Value,
) -> Value {
    let lo_nibs = b.ins().band(w_vec, c.v_0f);
    let shifted = b.ins().ushr(w_vec, c.sh4);
    let hi_nibs = b.ins().band(shifted, c.v_0f);

    let t0 = b.ins().swizzle(c.lut_a, lo_nibs);
    let t1 = b.ins().swizzle(c.lut_b, lo_nibs);
    let t2 = b.ins().swizzle(c.lut_a, hi_nibs);
    let t3 = b.ins().swizzle(c.lut_b, hi_nibs);

    let p01_lo = emit_shuffle_i8x16(b, t0, t1, UNPACK_LO_8);
    let p01_hi = emit_shuffle_i8x16(b, t0, t1, UNPACK_HI_8);
    let p23_lo = emit_shuffle_i8x16(b, t2, t3, UNPACK_LO_8);
    let p23_hi = emit_shuffle_i8x16(b, t2, t3, UNPACK_HI_8);

    let chunks = [
        emit_shuffle_i8x16(b, p01_lo, p23_lo, UNPACK_LO_16),
        emit_shuffle_i8x16(b, p01_lo, p23_lo, UNPACK_HI_16),
        emit_shuffle_i8x16(b, p01_hi, p23_hi, UNPACK_LO_16),
        emit_shuffle_i8x16(b, p01_hi, p23_hi, UNPACK_HI_16),
    ];
    for (idx, chunk) in chunks.into_iter().enumerate() {
        let a = b.ins().load(
            types::I8X16,
            quant_unaligned_mem(),
            acts_base,
            (idx * 16) as i32,
        );
        acc = emit_i8x16_dot_step_ss(b, chunk, a, acc);
    }
    acc
}

fn emit_two_per_byte_step(
    b: &mut FunctionBuilder<'_>,
    w_vec: Value,
    acts_base: Value,
    c: LutLoopConsts,
    acc: Value,
) -> Value {
    let lo_nibs = b.ins().band(w_vec, c.v_0f);
    let shifted = b.ins().ushr(w_vec, c.sh4);
    let hi_nibs = b.ins().band(shifted, c.v_0f);

    let d_lo = b.ins().swizzle(c.lut_a, lo_nibs);
    let d_hi = b.ins().swizzle(c.lut_a, hi_nibs);
    let c0 = emit_shuffle_i8x16(b, d_lo, d_hi, UNPACK_LO_8);
    let c1 = emit_shuffle_i8x16(b, d_lo, d_hi, UNPACK_HI_8);

    let a0 = b
        .ins()
        .load(types::I8X16, quant_unaligned_mem(), acts_base, 0);
    let a1 = b
        .ins()
        .load(types::I8X16, quant_unaligned_mem(), acts_base, 16);
    let acc1 = emit_i8x16_dot_step_ss(b, c0, a0, acc);
    emit_i8x16_dot_step_ss(b, c1, a1, acc1)
}

fn emit_quant_lut_scalar_tail(
    b: &mut FunctionBuilder<'_>,
    format: LutQuantFormat,
    w_ptr: Value,
    a_ptr: Value,
    len: Value,
    start_i: Value,
    start_acc: Value,
) -> Value {
    let is_four = format.elems_per_byte() == 4;
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();
    let exit = b.create_block();

    b.ins().jump(tail_hdr, &[start_i.into(), start_acc.into()]);

    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let acc_t = b.block_params(tail_hdr)[1];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(has_t, tail_body, &[], exit, &[]);

    b.switch_to_block(tail_body);
    let b_idx = b.ins().ushr_imm_s(it, if is_four { 2 } else { 1 });
    let pw_t = b.ins().iadd(w_ptr, b_idx);
    let pa_t = b.ins().iadd(a_ptr, it);
    let wb_raw = b.ins().load(types::I8, quant_unaligned_mem(), pw_t, 0);
    let wb = b.ins().uextend(types::I64, wb_raw);
    let shift = if is_four {
        let sub = b.ins().band_imm_s(it, 3);
        b.ins().ishl_imm_s(sub, 1)
    } else {
        let sub = b.ins().band_imm_s(it, 1);
        b.ins().ishl_imm_s(sub, 2)
    };
    let shifted = b.ins().ushr(wb, shift);
    let code = b.ins().band_imm_s(shifted, if is_four { 3 } else { 15 });
    let w_val = emit_decode_scalar_code(b, format, code);
    let a_raw = b.ins().load(types::I8, quant_unaligned_mem(), pa_t, 0);
    let a_val = b.ins().sextend(types::I64, a_raw);
    let prod = b.ins().imul(w_val, a_val);
    let acc_next = b.ins().iadd(acc_t, prod);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next_t.into(), acc_next.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    acc_t
}

fn emit_quant_lut_vec_loop(
    b: &mut FunctionBuilder<'_>,
    w_ptr: Value,
    a_ptr: Value,
    len: Value,
    c: LutLoopConsts,
) -> (Value, Value) {
    let zero = b.ins().iconst(types::I64, 0);
    let elem_step: i64 = if c.is_four { 64 } else { 32 };
    let chunk_hdr = b.create_block();
    b.append_block_param(chunk_hdr, types::I64);
    b.append_block_param(chunk_hdr, types::I64);
    let chunk_enter = b.create_block();
    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    b.append_block_param(vec_hdr, types::I32X4);
    let vec_body = b.create_block();
    let chunk_drain = b.create_block();
    let tail_blk = b.create_block();

    b.ins().jump(chunk_hdr, &[zero.into(), zero.into()]);

    b.switch_to_block(chunk_hdr);
    let ie = b.block_params(chunk_hdr)[0];
    let acc_s = b.block_params(chunk_hdr)[1];
    let next_chk = b.ins().iadd_imm_s(ie, elem_step);
    let has_c = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_chk, len);
    b.ins().brif(has_c, chunk_enter, &[], tail_blk, &[]);

    b.switch_to_block(chunk_enter);
    let cand_end = b.ins().iadd_imm_s(ie, LUT_CHUNK_ELEMS);
    let use_cand = b.ins().icmp(IntCC::SignedLessThan, cand_end, len);
    let chunk_end = b.ins().select(use_cand, cand_end, len);
    b.ins().jump(vec_hdr, &[ie.into(), c.zero_v.into()]);
    b.seal_block(chunk_enter);

    b.switch_to_block(vec_hdr);
    let iv = b.block_params(vec_hdr)[0];
    let acc_v = b.block_params(vec_hdr)[1];
    let next_e = b.ins().iadd_imm_s(iv, elem_step);
    let has_v = b
        .ins()
        .icmp(IntCC::SignedLessThanOrEqual, next_e, chunk_end);
    b.ins().brif(has_v, vec_body, &[], chunk_drain, &[]);

    b.switch_to_block(vec_body);
    let byte_off = b.ins().ushr_imm_s(iv, if c.is_four { 2 } else { 1 });
    let pw = b.ins().iadd(w_ptr, byte_off);
    let pa = b.ins().iadd(a_ptr, iv);
    let w_vec = b.ins().load(types::I8X16, quant_unaligned_mem(), pw, 0);
    let acc_next = if c.is_four {
        emit_four_per_byte_step(b, w_vec, pa, c, acc_v)
    } else {
        emit_two_per_byte_step(b, w_vec, pa, c, acc_v)
    };
    b.ins().jump(vec_hdr, &[next_e.into(), acc_next.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(chunk_drain);
    let delta = emit_hsum_i32x4_to_i64(b, acc_v, false);
    let acc_s_next = b.ins().iadd(acc_s, delta);
    b.ins().jump(chunk_hdr, &[iv.into(), acc_s_next.into()]);
    b.seal_block(chunk_drain);
    b.seal_block(chunk_hdr);

    b.switch_to_block(tail_blk);
    b.seal_block(tail_blk);
    (ie, acc_s)
}

/// Emits native 128-bit SIMD `swizzle` LUT 1D dot product for `#t1_58`, `#i2`, `#u2`, `#i4`, `#u4`.
pub(crate) fn build_quant_lut_dot_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    format: LutQuantFormat,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let w_ptr = b.block_params(entry)[0];
    let a_ptr = b.block_params(entry)[1];
    let len = b.block_params(entry)[4];
    let is_four = format.elems_per_byte() == 4;
    let (lut_a, lut_b) = if is_four {
        let (ev, od) = two_bit_nibble_luts(format);
        (emit_const_i8x16(&mut b, ev), emit_const_i8x16(&mut b, od))
    } else {
        let l = emit_const_i8x16(&mut b, four_bit_nibble_lut(format));
        (l, l)
    };
    let c_0f = b.ins().iconst(types::I8, 0x0F);
    let v_0f = b.ins().splat(types::I8X16, c_0f);
    let sh4 = b.ins().iconst(types::I32, 4);
    let z32 = b.ins().iconst(types::I32, 0);
    let zero_v = b.ins().splat(types::I32X4, z32);
    let consts = LutLoopConsts {
        lut_a,
        lut_b,
        v_0f,
        sh4,
        zero_v,
        is_four,
    };

    let (ie, acc_s) = emit_quant_lut_vec_loop(&mut b, w_ptr, a_ptr, len, consts);
    let res = emit_quant_lut_scalar_tail(&mut b, format, w_ptr, a_ptr, len, ie, acc_s);
    b.ins().return_(&[res]);
    b.finalize(target_cfg);
}
