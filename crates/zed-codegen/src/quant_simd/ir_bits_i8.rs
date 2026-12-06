//! Shared Cranelift 128-bit SIMD IR helpers and `#i8`/`#u8` wide widening
//! `i32` (chunked `i64`) dot product builder matching AVX-VNNI `vpdpbusd` and
//! AArch64 `sdot` ISLE folds (`R7-02b/quant-lut`, `design/04-05 §6.1`,
//! `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, ConstantData, Function, InstBuilder, MachMemFlags, Signature, Type, Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::types::Int8DotMode;

/// Chunk size in bytes for inner `i32x4` accumulation (`8192 * 16 = 131_072` bytes):
/// `8192 * 4 * 255 * 255 = 2_130_739_200 < i32::MAX`, guaranteeing zero `i32` wraparound
/// while keeping the inner loop 100% pure VNNI/SDOT SIMD.
pub(crate) const I8_DOT_CHUNK_BYTES: i64 = 8_192 * 16;

/// Uniform 6-register C-ABI signature matching `crate::invoke_simd_jit_6`:
/// `extern "C" fn(in0: *const u8, in1: *const u8, out0: *mut u8, out1: *mut u8, a0: i64, a1: i64) -> i64`.
pub(crate) fn init_quant_sig(sig: &mut Signature, ptr_ty: Type) {
    sig.params.clear();
    sig.returns.clear();
    for _ in 0..4 {
        sig.params.push(AbiParam::new(ptr_ty));
    }
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
}

/// Non-trapping, unaligned memory flags required for all 128-bit SIMD slice loads/stores
/// (safe under baseline SSE2 `has_avx = false` on odd-offset subslices `&x[1..]`).
#[inline]
pub(crate) const fn quant_unaligned_mem() -> MachMemFlags {
    MachMemFlags::new().with_notrap()
}

/// Emits a 16-byte `I8X16` vector constant in little-endian lane order (`lane 0 = bytes[0]`).
pub(crate) fn emit_const_i8x16(b: &mut FunctionBuilder<'_>, bytes: [u8; 16]) -> Value {
    let c = b
        .func
        .dfg
        .constants
        .insert(ConstantData::from(bytes.as_slice()));
    b.ins().vconst(types::I8X16, c)
}

/// Emits a 16-byte `shuffle(a, b, mask)` instruction over two `I8X16` vectors.
pub(crate) fn emit_shuffle_i8x16(
    b: &mut FunctionBuilder<'_>,
    a: Value,
    rhs: Value,
    mask: [u8; 16],
) -> Value {
    let imm = b
        .func
        .dfg
        .immediates
        .push(ConstantData::from(mask.as_slice()));
    b.ins().shuffle(a, rhs, imm)
}

/// Emits one 16-lane `i8 * i8 -> i32x4` widening dot-accumulate step matching Cranelift's
/// AArch64 `sdot` ISLE fold (and `pmaddwd` on x86-64 SSE2/AVX2).
pub(crate) fn emit_i8x16_dot_step_ss(
    b: &mut FunctionBuilder<'_>,
    va: Value,
    vb: Value,
    acc_v: Value,
) -> Value {
    let a_lo = b.ins().swiden_low(va);
    let b_lo = b.ins().swiden_low(vb);
    let lo = b.ins().imul(a_lo, b_lo);
    let a_hi = b.ins().swiden_high(va);
    let b_hi = b.ins().swiden_high(vb);
    let hi = b.ins().imul(a_hi, b_hi);
    let lo_l = b.ins().swiden_low(lo);
    let lo_h = b.ins().swiden_high(lo);
    let sum_lo = b.ins().iadd_pairwise(lo_l, lo_h);
    let hi_l = b.ins().swiden_low(hi);
    let hi_h = b.ins().swiden_high(hi);
    let sum_hi = b.ins().iadd_pairwise(hi_l, hi_h);
    let dot4 = b.ins().iadd_pairwise(sum_lo, sum_hi);
    b.ins().iadd(dot4, acc_v)
}

/// Emits one 16-lane `i8 * u8 -> i32x4` widening dot-accumulate step matching Cranelift's
/// x86-64 AVX-VNNI / AVX512-VNNI `vpdpbusd` ISLE fold verbatim.
pub(crate) fn emit_i8x16_dot_step_su(
    b: &mut FunctionBuilder<'_>,
    va_signed: Value,
    vb_unsigned: Value,
    acc_v: Value,
) -> Value {
    let a_lo = b.ins().swiden_low(va_signed);
    let b_lo = b.ins().uwiden_low(vb_unsigned);
    let lo = b.ins().imul(a_lo, b_lo);
    let a_hi = b.ins().swiden_high(va_signed);
    let b_hi = b.ins().uwiden_high(vb_unsigned);
    let hi = b.ins().imul(a_hi, b_hi);
    let lo_l = b.ins().swiden_low(lo);
    let lo_h = b.ins().swiden_high(lo);
    let sum_lo = b.ins().iadd_pairwise(lo_l, lo_h);
    let hi_l = b.ins().swiden_low(hi);
    let hi_h = b.ins().swiden_high(hi);
    let sum_hi = b.ins().iadd_pairwise(hi_l, hi_h);
    let dot4 = b.ins().iadd_pairwise(sum_lo, sum_hi);
    b.ins().iadd(dot4, acc_v)
}

/// Emits one 16-lane `u8 * u8 -> u32x4` widening dot-accumulate step (exact `u16` products `<= 65025`).
pub(crate) fn emit_i8x16_dot_step_uu(
    b: &mut FunctionBuilder<'_>,
    va: Value,
    vb: Value,
    acc_v: Value,
) -> Value {
    let a_lo = b.ins().uwiden_low(va);
    let b_lo = b.ins().uwiden_low(vb);
    let lo = b.ins().imul(a_lo, b_lo);
    let a_hi = b.ins().uwiden_high(va);
    let b_hi = b.ins().uwiden_high(vb);
    let hi = b.ins().imul(a_hi, b_hi);
    let lo_l = b.ins().uwiden_low(lo);
    let lo_h = b.ins().uwiden_high(lo);
    let sum_lo = b.ins().iadd_pairwise(lo_l, lo_h);
    let hi_l = b.ins().uwiden_low(hi);
    let hi_h = b.ins().uwiden_high(hi);
    let sum_hi = b.ins().iadd_pairwise(hi_l, hi_h);
    let dot4 = b.ins().iadd_pairwise(sum_lo, sum_hi);
    b.ins().iadd(dot4, acc_v)
}

/// Horizontally sums 4 lanes of `acc_v: I32X4` into `i64` (signed or unsigned extension).
pub(crate) fn emit_hsum_i32x4_to_i64(
    b: &mut FunctionBuilder<'_>,
    acc_v: Value,
    unsigned: bool,
) -> Value {
    let ext = |b: &mut FunctionBuilder<'_>, lane: u8| {
        let x = b.ins().extractlane(acc_v, lane);
        if unsigned {
            b.ins().uextend(types::I64, x)
        } else {
            b.ins().sextend(types::I64, x)
        }
    };
    let l0 = ext(b, 0);
    let l1 = ext(b, 1);
    let l2 = ext(b, 2);
    let l3 = ext(b, 3);
    let s01 = b.ins().iadd(l0, l1);
    let s23 = b.ins().iadd(l2, l3);
    b.ins().iadd(s01, s23)
}

fn emit_i8_scalar_lane_prod(
    b: &mut FunctionBuilder<'_>,
    mode: Int8DotMode,
    pa: Value,
    pb: Value,
) -> Value {
    let ba = b.ins().load(types::I8, quant_unaligned_mem(), pa, 0);
    let bb = b.ins().load(types::I8, quant_unaligned_mem(), pb, 0);
    let (xa, xb) = match mode {
        Int8DotMode::SignedSigned => (
            b.ins().sextend(types::I64, ba),
            b.ins().sextend(types::I64, bb),
        ),
        Int8DotMode::SignedUnsigned => (
            b.ins().sextend(types::I64, ba),
            b.ins().uextend(types::I64, bb),
        ),
        Int8DotMode::UnsignedUnsigned => (
            b.ins().uextend(types::I64, ba),
            b.ins().uextend(types::I64, bb),
        ),
    };
    b.ins().imul(xa, xb)
}

fn emit_i8_chunk_inner(
    b: &mut FunctionBuilder<'_>,
    mode: Int8DotMode,
    a_ptr: Value,
    b_ptr: Value,
    start_i: Value,
    chunk_end: Value,
    zero_v: Value,
) -> Value {
    let inner_hdr = b.create_block();
    b.append_block_param(inner_hdr, types::I64);
    b.append_block_param(inner_hdr, types::I32X4);
    let inner_body = b.create_block();
    let chunk_drain = b.create_block();

    b.ins().jump(inner_hdr, &[start_i.into(), zero_v.into()]);

    b.switch_to_block(inner_hdr);
    let iv = b.block_params(inner_hdr)[0];
    let acc_v = b.block_params(inner_hdr)[1];
    let has_v = b.ins().icmp(IntCC::SignedLessThan, iv, chunk_end);
    b.ins().brif(has_v, inner_body, &[], chunk_drain, &[]);

    b.switch_to_block(inner_body);
    let pa = b.ins().iadd(a_ptr, iv);
    let pb = b.ins().iadd(b_ptr, iv);
    let va = b.ins().load(types::I8X16, quant_unaligned_mem(), pa, 0);
    let vb = b.ins().load(types::I8X16, quant_unaligned_mem(), pb, 0);
    let acc_next = match mode {
        Int8DotMode::SignedSigned => emit_i8x16_dot_step_ss(b, va, vb, acc_v),
        Int8DotMode::SignedUnsigned => emit_i8x16_dot_step_su(b, va, vb, acc_v),
        Int8DotMode::UnsignedUnsigned => emit_i8x16_dot_step_uu(b, va, vb, acc_v),
    };
    let next_v = b.ins().iadd_imm_s(iv, 16);
    b.ins().jump(inner_hdr, &[next_v.into(), acc_next.into()]);
    b.seal_block(inner_body);
    b.seal_block(inner_hdr);

    b.switch_to_block(chunk_drain);
    b.seal_block(chunk_drain);
    emit_hsum_i32x4_to_i64(b, acc_v, mode == Int8DotMode::UnsignedUnsigned)
}

fn emit_i8_tail_loop(
    b: &mut FunctionBuilder<'_>,
    mode: Int8DotMode,
    a_ptr: Value,
    b_ptr: Value,
    len: Value,
    start_i: Value,
    start_total: Value,
) -> Value {
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();
    let exit = b.create_block();

    b.ins()
        .jump(tail_hdr, &[start_i.into(), start_total.into()]);

    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let total_t = b.block_params(tail_hdr)[1];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(has_t, tail_body, &[], exit, &[]);

    b.switch_to_block(tail_body);
    let pat = b.ins().iadd(a_ptr, it);
    let pbt = b.ins().iadd(b_ptr, it);
    let prod = emit_i8_scalar_lane_prod(b, mode, pat, pbt);
    let total_t_next = b.ins().iadd(total_t, prod);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins()
        .jump(tail_hdr, &[next_t.into(), total_t_next.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    total_t
}

/// Emits native 128-bit SIMD `#i8`/`#u8` wide widening `i32` (chunked `i64`) dot product,
/// matching Cranelift's AVX-VNNI `vpdpbusd` (`SignedUnsigned`) and AArch64 `sdot` (`SignedSigned`).
pub(crate) fn build_i8_wide_dot_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    mode: Int8DotMode,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let a_ptr = b.block_params(entry)[0];
    let b_ptr = b.block_params(entry)[1];
    let len = b.block_params(entry)[4];
    let zero = b.ins().iconst(types::I64, 0);
    let zero32 = b.ins().iconst(types::I32, 0);
    let zero_v = b.ins().splat(types::I32X4, zero32);
    let vec_total_end = b.ins().band_imm_s(len, !15i64);

    let chunk_hdr = b.create_block();
    b.append_block_param(chunk_hdr, types::I64);
    b.append_block_param(chunk_hdr, types::I64);
    let chunk_prep = b.create_block();
    let tail_blk = b.create_block();

    b.ins().jump(chunk_hdr, &[zero.into(), zero.into()]);

    b.switch_to_block(chunk_hdr);
    let ic = b.block_params(chunk_hdr)[0];
    let total_c = b.block_params(chunk_hdr)[1];
    let has_c = b.ins().icmp(IntCC::SignedLessThan, ic, vec_total_end);
    b.ins().brif(has_c, chunk_prep, &[], tail_blk, &[]);

    b.switch_to_block(chunk_prep);
    let cand_end = b.ins().iadd_imm_s(ic, I8_DOT_CHUNK_BYTES);
    let use_cand = b.ins().icmp(IntCC::SignedLessThan, cand_end, vec_total_end);
    let chunk_end = b.ins().select(use_cand, cand_end, vec_total_end);
    let chunk_sum = emit_i8_chunk_inner(&mut b, mode, a_ptr, b_ptr, ic, chunk_end, zero_v);
    let total_next = b.ins().iadd(total_c, chunk_sum);
    b.ins()
        .jump(chunk_hdr, &[chunk_end.into(), total_next.into()]);
    b.seal_block(chunk_prep);
    b.seal_block(chunk_hdr);

    b.switch_to_block(tail_blk);
    b.seal_block(tail_blk);
    let res = emit_i8_tail_loop(&mut b, mode, a_ptr, b_ptr, len, ic, total_c);
    b.ins().return_(&[res]);
    b.finalize(target_cfg);
}
