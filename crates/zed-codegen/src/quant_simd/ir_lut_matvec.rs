//! Native Cranelift 128-bit SIMD T-MAC dynamic split-`i16` `swizzle`
//! (`PSHUFB`/`VPERMB`/`TBL`) LUT quantized matvec IR builder
//! (`R7-02b/quant-lut`, `design/04-05 §6.1`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::ir_bits_i8::quant_unaligned_mem;

fn emit_lut16_acc(
    b: &mut FunctionBuilder<'_>,
    lut_ptr: Value,
    idx: Value,
    acc: [Value; 4],
) -> [Value; 4] {
    let lut_lo = b
        .ins()
        .load(types::I8X16, quant_unaligned_mem(), lut_ptr, 0);
    let lut_hi = b
        .ins()
        .load(types::I8X16, quant_unaligned_mem(), lut_ptr, 16);
    let v_lo = b.ins().swizzle(lut_lo, idx);
    let v_hi = b.ins().swizzle(lut_hi, idx);
    let sh8 = b.ins().iconst(types::I32, 8);
    let w0_lo = b.ins().uwiden_low(v_lo);
    let w0_hi_u = b.ins().uwiden_low(v_hi);
    let w0_hi = b.ins().ishl(w0_hi_u, sh8);
    let w0 = b.ins().bor(w0_lo, w0_hi);
    let w1_lo = b.ins().uwiden_high(v_lo);
    let w1_hi_u = b.ins().uwiden_high(v_hi);
    let w1_hi = b.ins().ishl(w1_hi_u, sh8);
    let w1 = b.ins().bor(w1_lo, w1_hi);
    let d0 = b.ins().swiden_low(w0);
    let d1 = b.ins().swiden_high(w0);
    let d2 = b.ins().swiden_low(w1);
    let d3 = b.ins().swiden_high(w1);
    [
        b.ins().iadd(acc[0], d0),
        b.ins().iadd(acc[1], d1),
        b.ins().iadd(acc[2], d2),
        b.ins().iadd(acc[3], d3),
    ]
}

/// Constant-time register-resident 16-entry LUT lookup via `I8X16` `swizzle`
/// (`PSHUFB`/`VPERMB`/`TBL`), eliminating secret-dependent memory indexing in
/// `< 16`-row remainder tails under `@cryptosafe` and normal modes alike.
fn emit_ct_lut16_lookup(b: &mut FunctionBuilder<'_>, lut_ptr: Value, nib_i8: Value) -> Value {
    let lut_lo = b
        .ins()
        .load(types::I8X16, quant_unaligned_mem(), lut_ptr, 0);
    let lut_hi = b
        .ins()
        .load(types::I8X16, quant_unaligned_mem(), lut_ptr, 16);
    let idx_v = b.ins().splat(types::I8X16, nib_i8);
    let v_lo = b.ins().swizzle(lut_lo, idx_v);
    let v_hi = b.ins().swizzle(lut_hi, idx_v);
    let lo_b = b.ins().extractlane(v_lo, 0);
    let hi_b = b.ins().extractlane(v_hi, 0);
    let lo = b.ins().uextend(types::I32, lo_b);
    let hi_u = b.ins().uextend(types::I32, hi_b);
    let hi = b.ins().ishl_imm_s(hi_u, 8);
    let combined = b.ins().bor(lo, hi);
    let sh = b.ins().ishl_imm_s(combined, 16);
    b.ins().sshr_imm_s(sh, 16)
}

fn emit_matvec_row_tile16_odd_and_store(
    b: &mut FunctionBuilder<'_>,
    ptrs: [Value; 3],
    dims: [Value; 3],
    r_idx: Value,
    v_0f: Value,
    acc: [Value; 4],
) {
    let [w_ptr, lut_ptr, y_ptr] = ptrs;
    let [rows, n_pairs, has_odd] = dims;
    let odd_blk = b.create_block();
    let store_blk = b.create_block();
    for _ in 0..4 {
        b.append_block_param(store_blk, types::I32X4);
    }
    b.ins().brif(
        has_odd,
        odd_blk,
        &[],
        store_blk,
        &[acc[0].into(), acc[1].into(), acc[2].into(), acc[3].into()],
    );

    b.switch_to_block(odd_blk);
    b.seal_block(odd_blk);
    let pair_off = b.ins().imul(n_pairs, rows);
    let w_off_o = b.ins().iadd(pair_off, r_idx);
    let pw_o = b.ins().iadd(w_ptr, w_off_o);
    let vb_o = b.ins().load(types::I8X16, quant_unaligned_mem(), pw_o, 0);
    let idx_o = b.ins().band(vb_o, v_0f);
    let lut_off_o = b.ins().ishl_imm_s(n_pairs, 6);
    let lut_o = b.ins().iadd(lut_ptr, lut_off_o);
    let ao = emit_lut16_acc(b, lut_o, idx_o, acc);
    b.ins().jump(
        store_blk,
        &[ao[0].into(), ao[1].into(), ao[2].into(), ao[3].into()],
    );

    b.switch_to_block(store_blk);
    b.seal_block(store_blk);
    let y_off = b.ins().ishl_imm_s(r_idx, 2);
    let py = b.ins().iadd(y_ptr, y_off);
    for k in 0..4usize {
        let v = b.block_params(store_blk)[k];
        b.ins().store(quant_unaligned_mem(), v, py, (k * 16) as i32);
    }
}

fn emit_matvec_row_tile16(
    b: &mut FunctionBuilder<'_>,
    ptrs: [Value; 3],
    dims: [Value; 3],
    r_idx: Value,
) {
    let [w_ptr, lut_ptr, _] = ptrs;
    let [rows, n_pairs, _] = dims;
    let zero = b.ins().iconst(types::I64, 0);
    let z32 = b.ins().iconst(types::I32, 0);
    let z_v = b.ins().splat(types::I32X4, z32);
    let c_0f = b.ins().iconst(types::I8, 0x0F);
    let v_0f = b.ins().splat(types::I8X16, c_0f);
    let sh4 = b.ins().iconst(types::I32, 4);

    let g_hdr = b.create_block();
    b.append_block_param(g_hdr, types::I64);
    for _ in 0..4 {
        b.append_block_param(g_hdr, types::I32X4);
    }
    let g_body = b.create_block();
    let odd_chk = b.create_block();

    b.ins().jump(
        g_hdr,
        &[zero.into(), z_v.into(), z_v.into(), z_v.into(), z_v.into()],
    );

    b.switch_to_block(g_hdr);
    let p = b.block_params(g_hdr)[0];
    let acc = [
        b.block_params(g_hdr)[1],
        b.block_params(g_hdr)[2],
        b.block_params(g_hdr)[3],
        b.block_params(g_hdr)[4],
    ];
    let has_p = b.ins().icmp(IntCC::SignedLessThan, p, n_pairs);
    b.ins().brif(has_p, g_body, &[], odd_chk, &[]);

    b.switch_to_block(g_body);
    let p_rows = b.ins().imul(p, rows);
    let w_off = b.ins().iadd(p_rows, r_idx);
    let pw = b.ins().iadd(w_ptr, w_off);
    let vb = b.ins().load(types::I8X16, quant_unaligned_mem(), pw, 0);
    let idx_lo = b.ins().band(vb, v_0f);
    let vb_hi = b.ins().ushr(vb, sh4);
    let idx_hi = b.ins().band(vb_hi, v_0f);
    let lut_off = b.ins().ishl_imm_s(p, 6);
    let lut0 = b.ins().iadd(lut_ptr, lut_off);
    let lut1 = b.ins().iadd_imm_s(lut0, 32);
    let a1 = emit_lut16_acc(b, lut0, idx_lo, acc);
    let a2 = emit_lut16_acc(b, lut1, idx_hi, a1);
    let next_p = b.ins().iadd_imm_s(p, 1);
    b.ins().jump(
        g_hdr,
        &[
            next_p.into(),
            a2[0].into(),
            a2[1].into(),
            a2[2].into(),
            a2[3].into(),
        ],
    );
    b.seal_block(g_body);
    b.seal_block(g_hdr);

    b.switch_to_block(odd_chk);
    b.seal_block(odd_chk);
    emit_matvec_row_tile16_odd_and_store(b, ptrs, dims, r_idx, v_0f, acc);
}

fn emit_matvec_scalar_row_finish(
    b: &mut FunctionBuilder<'_>,
    ptrs: [Value; 3],
    dims: [Value; 3],
    r_idx: Value,
    acc: Value,
) {
    let [w_ptr, lut_ptr, y_ptr] = ptrs;
    let [rows, n_pairs, has_odd] = dims;
    let odd_blk = b.create_block();
    let store_blk = b.create_block();
    b.append_block_param(store_blk, types::I32);
    b.ins()
        .brif(has_odd, odd_blk, &[], store_blk, &[acc.into()]);

    b.switch_to_block(odd_blk);
    b.seal_block(odd_blk);
    let p_rows = b.ins().imul(n_pairs, rows);
    let w_off = b.ins().iadd(p_rows, r_idx);
    let pw_o = b.ins().iadd(w_ptr, w_off);
    let raw_o = b.ins().load(types::I8, quant_unaligned_mem(), pw_o, 0);
    let n_o = b.ins().band_imm_s(raw_o, 0x0F);
    let lut_off = b.ins().ishl_imm_s(n_pairs, 6);
    let lut_o = b.ins().iadd(lut_ptr, lut_off);
    let vo = emit_ct_lut16_lookup(b, lut_o, n_o);
    let acc_o = b.ins().iadd(acc, vo);
    b.ins().jump(store_blk, &[acc_o.into()]);

    b.switch_to_block(store_blk);
    b.seal_block(store_blk);
    let final_acc = b.block_params(store_blk)[0];
    let y_off = b.ins().ishl_imm_s(r_idx, 2);
    let py = b.ins().iadd(y_ptr, y_off);
    b.ins().store(quant_unaligned_mem(), final_acc, py, 0);
}

fn emit_matvec_scalar_row(
    b: &mut FunctionBuilder<'_>,
    ptrs: [Value; 3],
    dims: [Value; 3],
    r_idx: Value,
) {
    let [w_ptr, lut_ptr, _] = ptrs;
    let [rows, n_pairs, _] = dims;
    let zero = b.ins().iconst(types::I64, 0);
    let z32 = b.ins().iconst(types::I32, 0);

    let g_hdr = b.create_block();
    b.append_block_param(g_hdr, types::I64);
    b.append_block_param(g_hdr, types::I32);
    let g_body = b.create_block();
    let odd_chk = b.create_block();

    b.ins().jump(g_hdr, &[zero.into(), z32.into()]);

    b.switch_to_block(g_hdr);
    let p = b.block_params(g_hdr)[0];
    let acc = b.block_params(g_hdr)[1];
    let has_p = b.ins().icmp(IntCC::SignedLessThan, p, n_pairs);
    b.ins().brif(has_p, g_body, &[], odd_chk, &[]);

    b.switch_to_block(g_body);
    let p_rows = b.ins().imul(p, rows);
    let w_off = b.ins().iadd(p_rows, r_idx);
    let pw = b.ins().iadd(w_ptr, w_off);
    let raw = b.ins().load(types::I8, quant_unaligned_mem(), pw, 0);
    let n_lo = b.ins().band_imm_s(raw, 0x0F);
    let raw_hi = b.ins().ushr_imm_s(raw, 4);
    let n_hi = b.ins().band_imm_s(raw_hi, 0x0F);
    let lut_off = b.ins().ishl_imm_s(p, 6);
    let lut0 = b.ins().iadd(lut_ptr, lut_off);
    let lut1 = b.ins().iadd_imm_s(lut0, 32);
    let v0 = emit_ct_lut16_lookup(b, lut0, n_lo);
    let v1 = emit_ct_lut16_lookup(b, lut1, n_hi);
    let acc0 = b.ins().iadd(acc, v0);
    let acc_next = b.ins().iadd(acc0, v1);
    let next_p = b.ins().iadd_imm_s(p, 1);
    b.ins().jump(g_hdr, &[next_p.into(), acc_next.into()]);
    b.seal_block(g_body);
    b.seal_block(g_hdr);

    b.switch_to_block(odd_chk);
    b.seal_block(odd_chk);
    emit_matvec_scalar_row_finish(b, ptrs, dims, r_idx, acc);
}

/// Emits native 128-bit SIMD T-MAC split-`i16` dynamic `swizzle` (`PSHUFB`/`VPERMB`/`TBL`)
/// LUT quantized matvec across 16 output rows per tile + scalar row remainder.
pub(crate) fn build_quant_lut_matvec_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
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
    let rows = b.block_params(entry)[4];
    let n_groups = b.block_params(entry)[5];
    let n_pairs = b.ins().ushr_imm_s(n_groups, 1);
    let odd_bit = b.ins().band_imm_s(n_groups, 1);
    let has_odd = b.ins().icmp_imm_s(IntCC::NotEqual, odd_bit, 0);
    let dims = [rows, n_pairs, has_odd];
    let zero = b.ins().iconst(types::I64, 0);

    let tile_hdr = b.create_block();
    b.append_block_param(tile_hdr, types::I64);
    let tile_body = b.create_block();
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();
    let exit = b.create_block();

    b.ins().jump(tile_hdr, &[zero.into()]);

    b.switch_to_block(tile_hdr);
    let rv = b.block_params(tile_hdr)[0];
    let next_rv = b.ins().iadd_imm_s(rv, 16);
    let has_tile = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_rv, rows);
    b.ins()
        .brif(has_tile, tile_body, &[], tail_hdr, &[rv.into()]);

    b.switch_to_block(tile_body);
    emit_matvec_row_tile16(&mut b, ptrs, dims, rv);
    b.ins().jump(tile_hdr, &[next_rv.into()]);
    b.seal_block(tile_body);
    b.seal_block(tile_hdr);

    b.switch_to_block(tail_hdr);
    let rt = b.block_params(tail_hdr)[0];
    let has_rt = b.ins().icmp(IntCC::SignedLessThan, rt, rows);
    b.ins().brif(has_rt, tail_body, &[], exit, &[]);

    b.switch_to_block(tail_body);
    emit_matvec_scalar_row(&mut b, ptrs, dims, rt);
    let next_rt = b.ins().iadd_imm_s(rt, 1);
    b.ins().jump(tail_hdr, &[next_rt.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
