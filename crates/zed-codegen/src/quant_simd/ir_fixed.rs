//! Native Cranelift 128-bit zero-FPU SIMD IR builders for `Fixed(m, n)` exact
//! Q-format add/sub/mul (`I16X8` for 16-bit Q-formats, `I32X4` for 32-bit
//! Q-formats) with unbiased ties-to-even shift rounding (`R7-02b/quant-lut`,
//! `design/04-05 §5`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::ir_bits_i8::quant_unaligned_mem;
use super::types::{FixedBinOp, FixedFormat, FixedOverflowMode, FixedStorage};

fn emit_ties_to_even_vec_i32x4(b: &mut FunctionBuilder<'_>, prod: Value, shift: u8) -> Value {
    if shift == 0 {
        return prod;
    }
    let s = b.ins().iconst(types::I32, i64::from(shift));
    let bias_s = b.ins().iconst(types::I32, (1i64 << (shift - 1)) - 1);
    let bias = b.ins().splat(types::I32X4, bias_s);
    let c1 = b.ins().iconst(types::I32, 1);
    let one = b.ins().splat(types::I32X4, c1);
    let q = b.ins().sshr(prod, s);
    let q_lsb = b.ins().band(q, one);
    let p_bias = b.ins().iadd(prod, bias);
    let sum = b.ins().iadd(p_bias, q_lsb);
    b.ins().sshr(sum, s)
}

fn emit_ties_to_even_vec_i64x2(b: &mut FunctionBuilder<'_>, prod: Value, shift: u8) -> Value {
    if shift == 0 {
        return prod;
    }
    let s = b.ins().iconst(types::I32, i64::from(shift));
    let bias_s = b.ins().iconst(types::I64, (1i64 << (shift - 1)) - 1);
    let bias = b.ins().splat(types::I64X2, bias_s);
    let c1 = b.ins().iconst(types::I64, 1);
    let one = b.ins().splat(types::I64X2, c1);
    let q = b.ins().sshr(prod, s);
    let q_lsb = b.ins().band(q, one);
    let p_bias = b.ins().iadd(prod, bias);
    let sum = b.ins().iadd(p_bias, q_lsb);
    b.ins().sshr(sum, s)
}

fn emit_ties_to_even_scalar(b: &mut FunctionBuilder<'_>, prod: Value, shift: u8) -> Value {
    if shift == 0 {
        return prod;
    }
    let bias = (1i64 << (shift - 1)) - 1;
    let q = b.ins().sshr_imm_s(prod, i64::from(shift));
    let lsb = b.ins().band_imm_s(q, 1);
    let p_bias = b.ins().iadd_imm_s(prod, bias);
    let sum = b.ins().iadd(p_bias, lsb);
    b.ins().sshr_imm_s(sum, i64::from(shift))
}

fn emit_clamp_i64x2_to_i32(b: &mut FunctionBuilder<'_>, v: Value) -> Value {
    let min_c = b.ins().iconst(types::I64, i64::from(i32::MIN));
    let max_c = b.ins().iconst(types::I64, i64::from(i32::MAX));
    let min_v = b.ins().splat(types::I64X2, min_c);
    let max_v = b.ins().splat(types::I64X2, max_c);
    let lt_min = b.ins().icmp(IntCC::SignedLessThan, v, min_v);
    let clamped_lo = b.ins().bitselect(lt_min, min_v, v);
    let gt_max = b.ins().icmp(IntCC::SignedGreaterThan, clamped_lo, max_v);
    b.ins().bitselect(gt_max, max_v, clamped_lo)
}

fn emit_pack_i64x2_pair_to_i32x4(
    b: &mut FunctionBuilder<'_>,
    lo: Value,
    hi: Value,
    saturate: bool,
) -> Value {
    let (v_lo, v_hi) = if saturate {
        (
            emit_clamp_i64x2_to_i32(b, lo),
            emit_clamp_i64x2_to_i32(b, hi),
        )
    } else {
        (lo, hi)
    };
    let x0 = b.ins().extractlane(v_lo, 0);
    let x1 = b.ins().extractlane(v_lo, 1);
    let x2 = b.ins().extractlane(v_hi, 0);
    let x3 = b.ins().extractlane(v_hi, 1);
    let e0 = b.ins().ireduce(types::I32, x0);
    let e1 = b.ins().ireduce(types::I32, x1);
    let e2 = b.ins().ireduce(types::I32, x2);
    let e3 = b.ins().ireduce(types::I32, x3);
    let r0 = b.ins().splat(types::I32X4, e0);
    let r1 = b.ins().insertlane(r0, e1, 1);
    let r2 = b.ins().insertlane(r1, e2, 2);
    b.ins().insertlane(r2, e3, 3)
}

fn emit_fixed_i16x8_step(
    b: &mut FunctionBuilder<'_>,
    va: Value,
    vb: Value,
    frac_bits: u8,
    op: FixedBinOp,
    overflow: FixedOverflowMode,
) -> Value {
    match (op, overflow) {
        (FixedBinOp::Add, FixedOverflowMode::WrappingExact) => b.ins().iadd(va, vb),
        (FixedBinOp::Add, FixedOverflowMode::Saturating) => b.ins().sadd_sat(va, vb),
        (FixedBinOp::Sub, FixedOverflowMode::WrappingExact) => b.ins().isub(va, vb),
        (FixedBinOp::Sub, FixedOverflowMode::Saturating) => b.ins().ssub_sat(va, vb),
        (FixedBinOp::Mul, overflow) => {
            let a_lo = b.ins().swiden_low(va);
            let b_lo = b.ins().swiden_low(vb);
            let p_lo = b.ins().imul(a_lo, b_lo);
            let a_hi = b.ins().swiden_high(va);
            let b_hi = b.ins().swiden_high(vb);
            let p_hi = b.ins().imul(a_hi, b_hi);
            let r_lo = emit_ties_to_even_vec_i32x4(b, p_lo, frac_bits);
            let r_hi = emit_ties_to_even_vec_i32x4(b, p_hi, frac_bits);
            match overflow {
                FixedOverflowMode::Saturating => b.ins().snarrow(r_lo, r_hi),
                FixedOverflowMode::WrappingExact => {
                    let sh16 = b.ins().iconst(types::I32, 16);
                    let sl_lo = b.ins().ishl(r_lo, sh16);
                    let w_lo = b.ins().sshr(sl_lo, sh16);
                    let sl_hi = b.ins().ishl(r_hi, sh16);
                    let w_hi = b.ins().sshr(sl_hi, sh16);
                    b.ins().snarrow(w_lo, w_hi)
                }
            }
        }
    }
}

fn emit_fixed_i32x4_step(
    b: &mut FunctionBuilder<'_>,
    va: Value,
    vb: Value,
    frac_bits: u8,
    op: FixedBinOp,
    overflow: FixedOverflowMode,
) -> Value {
    match (op, overflow) {
        (FixedBinOp::Add, FixedOverflowMode::WrappingExact) => b.ins().iadd(va, vb),
        (FixedBinOp::Sub, FixedOverflowMode::WrappingExact) => b.ins().isub(va, vb),
        (FixedBinOp::Add, FixedOverflowMode::Saturating) => {
            let a_lo = b.ins().swiden_low(va);
            let b_lo = b.ins().swiden_low(vb);
            let lo = b.ins().iadd(a_lo, b_lo);
            let a_hi = b.ins().swiden_high(va);
            let b_hi = b.ins().swiden_high(vb);
            let hi = b.ins().iadd(a_hi, b_hi);
            emit_pack_i64x2_pair_to_i32x4(b, lo, hi, true)
        }
        (FixedBinOp::Sub, FixedOverflowMode::Saturating) => {
            let a_lo = b.ins().swiden_low(va);
            let b_lo = b.ins().swiden_low(vb);
            let lo = b.ins().isub(a_lo, b_lo);
            let a_hi = b.ins().swiden_high(va);
            let b_hi = b.ins().swiden_high(vb);
            let hi = b.ins().isub(a_hi, b_hi);
            emit_pack_i64x2_pair_to_i32x4(b, lo, hi, true)
        }
        (FixedBinOp::Mul, overflow) => {
            let a_lo = b.ins().swiden_low(va);
            let b_lo = b.ins().swiden_low(vb);
            let p_lo = b.ins().imul(a_lo, b_lo);
            let a_hi = b.ins().swiden_high(va);
            let b_hi = b.ins().swiden_high(vb);
            let p_hi = b.ins().imul(a_hi, b_hi);
            let r_lo = emit_ties_to_even_vec_i64x2(b, p_lo, frac_bits);
            let r_hi = emit_ties_to_even_vec_i64x2(b, p_hi, frac_bits);
            emit_pack_i64x2_pair_to_i32x4(b, r_lo, r_hi, overflow == FixedOverflowMode::Saturating)
        }
    }
}

fn emit_fixed_scalar_step(
    b: &mut FunctionBuilder<'_>,
    storage: FixedStorage,
    frac_bits: u8,
    op: FixedBinOp,
    overflow: FixedOverflowMode,
    sa: Value,
    sb: Value,
) -> Value {
    let (wide_ty, narrow_ty, min_lim, max_lim) = match storage {
        FixedStorage::I16 => (
            types::I32,
            types::I16,
            i64::from(i16::MIN),
            i64::from(i16::MAX),
        ),
        FixedStorage::I32 => (
            types::I64,
            types::I32,
            i64::from(i32::MIN),
            i64::from(i32::MAX),
        ),
    };
    let xa = b.ins().sextend(wide_ty, sa);
    let xb = b.ins().sextend(wide_ty, sb);
    let wide = match op {
        FixedBinOp::Add => b.ins().iadd(xa, xb),
        FixedBinOp::Sub => b.ins().isub(xa, xb),
        FixedBinOp::Mul => {
            let prod = b.ins().imul(xa, xb);
            emit_ties_to_even_scalar(b, prod, frac_bits)
        }
    };
    let narrowed = match overflow {
        FixedOverflowMode::WrappingExact => wide,
        FixedOverflowMode::Saturating => {
            let lo = b.ins().iconst(wide_ty, min_lim);
            let hi = b.ins().iconst(wide_ty, max_lim);
            let lt = b.ins().icmp(IntCC::SignedLessThan, wide, lo);
            let c1 = b.ins().select(lt, lo, wide);
            let gt = b.ins().icmp(IntCC::SignedGreaterThan, c1, hi);
            b.ins().select(gt, hi, c1)
        }
    };
    b.ins().ireduce(narrow_ty, narrowed)
}

fn emit_fixed_tail_loop(
    b: &mut FunctionBuilder<'_>,
    format: FixedFormat,
    op: FixedBinOp,
    overflow: FixedOverflowMode,
    ptrs: [Value; 3],
    len: Value,
    start_i: Value,
) {
    let [a_ptr, b_ptr, out_ptr] = ptrs;
    let storage = format.storage();
    let (s_ty, elem_shift) = match storage {
        FixedStorage::I16 => (types::I16, 1i64),
        FixedStorage::I32 => (types::I32, 2i64),
    };
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();
    let exit = b.create_block();

    b.ins().jump(tail_hdr, &[start_i.into()]);

    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(has_t, tail_body, &[], exit, &[]);

    b.switch_to_block(tail_body);
    let off_t = b.ins().ishl_imm_s(it, elem_shift);
    let pat = b.ins().iadd(a_ptr, off_t);
    let pbt = b.ins().iadd(b_ptr, off_t);
    let pot = b.ins().iadd(out_ptr, off_t);
    let sa = b.ins().load(s_ty, quant_unaligned_mem(), pat, 0);
    let sb = b.ins().load(s_ty, quant_unaligned_mem(), pbt, 0);
    let sres = emit_fixed_scalar_step(b, storage, format.frac_bits, op, overflow, sa, sb);
    b.ins().store(quant_unaligned_mem(), sres, pot, 0);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next_t.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
}

/// Emits native 128-bit zero-FPU SIMD loop + scalar remainder for `Fixed(m, n)` add/sub/mul.
pub(crate) fn build_fixed_simd_binop_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    format: FixedFormat,
    op: FixedBinOp,
    overflow: FixedOverflowMode,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ptrs = [
        b.block_params(entry)[0],
        b.block_params(entry)[1],
        b.block_params(entry)[2],
    ];
    let len = b.block_params(entry)[4];
    let storage = format.storage();
    let (v_ty, elem_shift) = match storage {
        FixedStorage::I16 => (types::I16X8, 1i64),
        FixedStorage::I32 => (types::I32X4, 2i64),
    };
    let lanes = storage.lanes_128();
    let zero = b.ins().iconst(types::I64, 0);

    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    let vec_body = b.create_block();
    let tail_blk = b.create_block();

    b.ins().jump(vec_hdr, &[zero.into()]);

    b.switch_to_block(vec_hdr);
    let iv = b.block_params(vec_hdr)[0];
    let next_v = b.ins().iadd_imm_s(iv, lanes);
    let has_v = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_v, len);
    b.ins().brif(has_v, vec_body, &[], tail_blk, &[]);

    b.switch_to_block(vec_body);
    let off_v = b.ins().ishl_imm_s(iv, elem_shift);
    let pa = b.ins().iadd(ptrs[0], off_v);
    let pb = b.ins().iadd(ptrs[1], off_v);
    let po = b.ins().iadd(ptrs[2], off_v);
    let va = b.ins().load(v_ty, quant_unaligned_mem(), pa, 0);
    let vb = b.ins().load(v_ty, quant_unaligned_mem(), pb, 0);
    let vres = match storage {
        FixedStorage::I16 => emit_fixed_i16x8_step(&mut b, va, vb, format.frac_bits, op, overflow),
        FixedStorage::I32 => emit_fixed_i32x4_step(&mut b, va, vb, format.frac_bits, op, overflow),
    };
    b.ins().store(quant_unaligned_mem(), vres, po, 0);
    b.ins().jump(vec_hdr, &[next_v.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(tail_blk);
    b.seal_block(tail_blk);
    emit_fixed_tail_loop(&mut b, format, op, overflow, ptrs, len, iv);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
