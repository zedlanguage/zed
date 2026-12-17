//! Native Cranelift 128-bit SIMD 1.6-bit `Base3FivePerByte` (`#t1_58` BitNet)
//! ternary dot product lowered via exact multiply-shift div-by-3 (`(x * 171) >> 9`),
//! `snarrow`, and 5-phase `swizzle` (`PSHUFB`/`VPERMB`/`TBL`) LUT unpacking with
//! zero hardware `idiv` (`R7-02b/quant-lut`, `design/04-05 §6.1`,
//! `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::ir_bits_i8::{
    emit_const_i8x16, emit_hsum_i32x4_to_i64, emit_i8x16_dot_step_ss, quant_unaligned_mem,
};
use super::ir_lut::build_quant_lut_dot_ir;
use super::types::{LutQuantFormat, TernaryPack};

fn base3_interleave_mask(chunk: usize, phase: usize) -> [u8; 16] {
    let mut m = [0xFFu8; 16];
    for (j, slot) in m.iter_mut().enumerate() {
        let g = chunk * 16 + j;
        if g % 5 == phase {
            *slot = (g / 5) as u8;
        }
    }
    m
}

/// Overflow-safe chunk size (`200 * 80` trits): worst-case per-lane sum is
/// `(16_000 / 4) * 1 * 128 = 512_000 << i32::MAX`.
const BASE3_CHUNK_ELEMS: i64 = 16_000;

struct Base3LoopConsts {
    lut_trit: Value,
    v171: Value,
    v3: Value,
    sh9: Value,
    zero_v: Value,
    masks: [[Value; 5]; 5],
}

fn build_base3_loop_consts(b: &mut FunctionBuilder<'_>) -> Base3LoopConsts {
    let mut trit_tbl = [0u8; 16];
    trit_tbl[0] = (-1i8) as u8;
    trit_tbl[1] = 0;
    trit_tbl[2] = 1;
    let lut_trit = emit_const_i8x16(b, trit_tbl);
    let c171 = b.ins().iconst(types::I16, 171);
    let v171 = b.ins().splat(types::I16X8, c171);
    let c3 = b.ins().iconst(types::I16, 3);
    let v3 = b.ins().splat(types::I16X8, c3);
    let sh9 = b.ins().iconst(types::I32, 9);
    let z32 = b.ins().iconst(types::I32, 0);
    let zero_v = b.ins().splat(types::I32X4, z32);
    let mut masks = [[lut_trit; 5]; 5];
    for (c, row) in masks.iter_mut().enumerate() {
        for (phase, slot) in row.iter_mut().enumerate() {
            *slot = emit_const_i8x16(b, base3_interleave_mask(c, phase));
        }
    }
    Base3LoopConsts {
        lut_trit,
        v171,
        v3,
        sh9,
        zero_v,
        masks,
    }
}

fn emit_base3_80trit_step(
    b: &mut FunctionBuilder<'_>,
    w_vec: Value,
    acts_base: Value,
    c: &Base3LoopConsts,
    mut acc: Value,
) -> Value {
    let mut cur_lo = b.ins().uwiden_low(w_vec);
    let mut cur_hi = b.ins().uwiden_high(w_vec);
    let mut trits = [w_vec; 5];

    for slot in &mut trits {
        let m_lo = b.ins().imul(cur_lo, c.v171);
        let q_lo = b.ins().ushr(m_lo, c.sh9);
        let q3_lo = b.ins().imul(q_lo, c.v3);
        let r_lo = b.ins().isub(cur_lo, q3_lo);
        let m_hi = b.ins().imul(cur_hi, c.v171);
        let q_hi = b.ins().ushr(m_hi, c.sh9);
        let q3_hi = b.ins().imul(q_hi, c.v3);
        let r_hi = b.ins().isub(cur_hi, q3_hi);
        let r_bytes = b.ins().snarrow(r_lo, r_hi);
        *slot = b.ins().swizzle(c.lut_trit, r_bytes);
        cur_lo = q_lo;
        cur_hi = q_hi;
    }

    for (chunk_idx, mask_row) in c.masks.iter().enumerate() {
        let mut chunk = b.ins().swizzle(trits[0], mask_row[0]);
        for (phase, &t_vec) in trits.iter().enumerate().skip(1) {
            let part = b.ins().swizzle(t_vec, mask_row[phase]);
            chunk = b.ins().bor(chunk, part);
        }
        let a = b.ins().load(
            types::I8X16,
            quant_unaligned_mem(),
            acts_base,
            (chunk_idx * 16) as i32,
        );
        acc = emit_i8x16_dot_step_ss(b, chunk, a, acc);
    }
    acc
}

fn emit_base3_byte_lanes(
    b: &mut FunctionBuilder<'_>,
    a_ptr: Value,
    len: Value,
    cur0: Value,
    ei: Value,
    acc_b: Value,
) -> (Value, Value) {
    let lane_hdr = b.create_block();
    for _ in 0..4 {
        b.append_block_param(lane_hdr, types::I64);
    }
    let lane_body = b.create_block();
    let done = b.create_block();
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(
        lane_hdr,
        &[zero.into(), cur0.into(), ei.into(), acc_b.into()],
    );

    b.switch_to_block(lane_hdr);
    let lane = b.block_params(lane_hdr)[0];
    let cur = b.block_params(lane_hdr)[1];
    let e_cur = b.block_params(lane_hdr)[2];
    let acc_l = b.block_params(lane_hdr)[3];
    let ok_l = b.ins().icmp_imm_s(IntCC::SignedLessThan, lane, 5);
    let ok_e = b.ins().icmp(IntCC::SignedLessThan, e_cur, len);
    let ok = b.ins().band(ok_l, ok_e);
    b.ins().brif(ok, lane_body, &[], done, &[]);

    b.switch_to_block(lane_body);
    let p171 = b.ins().imul_imm_s(cur, 171);
    let q = b.ins().ushr_imm_s(p171, 9);
    let q3 = b.ins().imul_imm_s(q, 3);
    let rem = b.ins().isub(cur, q3);
    let trit = b.ins().iadd_imm_s(rem, -1);
    let pa = b.ins().iadd(a_ptr, e_cur);
    let a_raw = b.ins().load(types::I8, quant_unaligned_mem(), pa, 0);
    let a_val = b.ins().sextend(types::I64, a_raw);
    let prod = b.ins().imul(trit, a_val);
    let acc_next = b.ins().iadd(acc_l, prod);
    let next_lane = b.ins().iadd_imm_s(lane, 1);
    let next_e = b.ins().iadd_imm_s(e_cur, 1);
    b.ins().jump(
        lane_hdr,
        &[next_lane.into(), q.into(), next_e.into(), acc_next.into()],
    );
    b.seal_block(lane_body);
    b.seal_block(lane_hdr);

    b.switch_to_block(done);
    b.seal_block(done);
    (e_cur, acc_l)
}

fn emit_base3_scalar_tail(
    b: &mut FunctionBuilder<'_>,
    w_ptr: Value,
    a_ptr: Value,
    len: Value,
    start_byte: Value,
    start_elem: Value,
    start_acc: Value,
) -> Value {
    let byte_hdr = b.create_block();
    for _ in 0..3 {
        b.append_block_param(byte_hdr, types::I64);
    }
    let byte_body = b.create_block();
    let exit = b.create_block();
    b.ins().jump(
        byte_hdr,
        &[start_byte.into(), start_elem.into(), start_acc.into()],
    );

    b.switch_to_block(byte_hdr);
    let bi = b.block_params(byte_hdr)[0];
    let ei = b.block_params(byte_hdr)[1];
    let acc_b = b.block_params(byte_hdr)[2];
    let has_b = b.ins().icmp(IntCC::SignedLessThan, ei, len);
    b.ins().brif(has_b, byte_body, &[], exit, &[]);

    b.switch_to_block(byte_body);
    let pw = b.ins().iadd(w_ptr, bi);
    let raw = b.ins().load(types::I8, quant_unaligned_mem(), pw, 0);
    let cur0 = b.ins().uextend(types::I64, raw);
    let (e_end, acc_end) = emit_base3_byte_lanes(b, a_ptr, len, cur0, ei, acc_b);
    let next_bi = b.ins().iadd_imm_s(bi, 1);
    b.ins()
        .jump(byte_hdr, &[next_bi.into(), e_end.into(), acc_end.into()]);
    b.seal_block(byte_body);
    b.seal_block(byte_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    acc_b
}

fn emit_base3_vec_loop(
    b: &mut FunctionBuilder<'_>,
    w_ptr: Value,
    a_ptr: Value,
    len: Value,
    c: &Base3LoopConsts,
) -> (Value, Value, Value) {
    let zero = b.ins().iconst(types::I64, 0);
    let chunk_hdr = b.create_block();
    for _ in 0..3 {
        b.append_block_param(chunk_hdr, types::I64);
    }
    let chunk_enter = b.create_block();
    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    b.append_block_param(vec_hdr, types::I64);
    b.append_block_param(vec_hdr, types::I32X4);
    let vec_body = b.create_block();
    let chunk_drain = b.create_block();
    let tail_blk = b.create_block();

    b.ins()
        .jump(chunk_hdr, &[zero.into(), zero.into(), zero.into()]);

    b.switch_to_block(chunk_hdr);
    let bi = b.block_params(chunk_hdr)[0];
    let ei = b.block_params(chunk_hdr)[1];
    let acc_s = b.block_params(chunk_hdr)[2];
    let next_chk = b.ins().iadd_imm_s(ei, 80);
    let has_c = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_chk, len);
    b.ins().brif(has_c, chunk_enter, &[], tail_blk, &[]);

    b.switch_to_block(chunk_enter);
    let cand_end = b.ins().iadd_imm_s(ei, BASE3_CHUNK_ELEMS);
    let use_cand = b.ins().icmp(IntCC::SignedLessThan, cand_end, len);
    let chunk_end = b.ins().select(use_cand, cand_end, len);
    b.ins()
        .jump(vec_hdr, &[bi.into(), ei.into(), c.zero_v.into()]);
    b.seal_block(chunk_enter);

    b.switch_to_block(vec_hdr);
    let bv = b.block_params(vec_hdr)[0];
    let ev = b.block_params(vec_hdr)[1];
    let acc_v = b.block_params(vec_hdr)[2];
    let next_ev = b.ins().iadd_imm_s(ev, 80);
    let has_v = b
        .ins()
        .icmp(IntCC::SignedLessThanOrEqual, next_ev, chunk_end);
    b.ins().brif(has_v, vec_body, &[], chunk_drain, &[]);

    b.switch_to_block(vec_body);
    let pw = b.ins().iadd(w_ptr, bv);
    let pa = b.ins().iadd(a_ptr, ev);
    let w_vec = b.ins().load(types::I8X16, quant_unaligned_mem(), pw, 0);
    let acc_next = emit_base3_80trit_step(b, w_vec, pa, c, acc_v);
    let next_bv = b.ins().iadd_imm_s(bv, 16);
    b.ins()
        .jump(vec_hdr, &[next_bv.into(), next_ev.into(), acc_next.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(chunk_drain);
    let delta = emit_hsum_i32x4_to_i64(b, acc_v, false);
    let acc_s_next = b.ins().iadd(acc_s, delta);
    b.ins()
        .jump(chunk_hdr, &[bv.into(), ev.into(), acc_s_next.into()]);
    b.seal_block(chunk_drain);
    b.seal_block(chunk_hdr);

    b.switch_to_block(tail_blk);
    b.seal_block(tail_blk);
    (bi, ei, acc_s)
}

/// Emits native 128-bit SIMD `#t1_58` ternary dot product (`TwoBit` 2.0-bit or
/// `Base3FivePerByte` 1.6-bit using multiply-shift div-by-3 + `swizzle` LUT unpack).
pub(crate) fn build_t1_58_dot_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    pack: TernaryPack,
) {
    if pack == TernaryPack::TwoBit {
        build_quant_lut_dot_ir(func, target_cfg, LutQuantFormat::T158Pair);
        return;
    }
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let w_ptr = b.block_params(entry)[0];
    let a_ptr = b.block_params(entry)[1];
    let len = b.block_params(entry)[4];
    let consts = build_base3_loop_consts(&mut b);

    let (bi, ei, acc_s) = emit_base3_vec_loop(&mut b, w_ptr, a_ptr, len, &consts);
    let res = emit_base3_scalar_tail(&mut b, w_ptr, a_ptr, len, bi, ei, acc_s);
    b.ins().return_(&[res]);
    b.finalize(target_cfg);
}
