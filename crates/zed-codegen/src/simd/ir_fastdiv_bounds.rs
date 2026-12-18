//! Native Cranelift SSA IR builders for hoisted positive Euclidean `FastDiv`
//! loops (zero `sdiv`/`udiv`/`srem`/`idiv`), single-branch unsigned bounds
//! checks (`icmp(IntCC::UnsignedLessThan, idx, len)`), and straight-line SLP
//! packed binary ops (`R7-02b/simd-vec`, `design/05-03 §6.4(3)-(4)`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::ir_vec::{emit_add, emit_mul, emit_sub, simd_unaligned_mem, vec_ty};
use super::types::{FastDivParams, SimdElem, SimdVecBinOp};

#[derive(Clone, Copy)]
struct FastDivRegs {
    d: Value,
    magic: Value,
    q0: Value,
    r0: Value,
    sign_bit: Value,
}

fn emit_fastdiv_step(
    b: &mut FunctionBuilder<'_>,
    a: Value,
    params: FastDivParams,
    regs: FastDivRegs,
) -> (Value, Value) {
    if params.is_power_of_two {
        let q = b.ins().sshr_imm_s(a, i64::from(params.pow2_shift));
        let mask = b.ins().iconst(types::I64, params.divisor - 1);
        let r = b.ins().band(a, mask);
        return (q, r);
    }
    let u = b.ins().bxor(a, regs.sign_bit);
    let t = b.ins().umulhi(u, regs.magic);
    let diff = b.ins().isub(u, t);
    let half = b.ins().ushr_imm_s(diff, 1);
    let sum = b.ins().iadd(half, t);
    let q_u = b.ins().ushr_imm_s(sum, i64::from(params.post_shift));
    let qd = b.ins().imul(q_u, regs.d);
    let r_u = b.ins().isub(u, qd);

    let need_borrow = b.ins().icmp(IntCC::UnsignedLessThan, r_u, regs.r0);
    let q_base = b.ins().isub(q_u, regs.q0);
    let q_minus_one = b.ins().iadd_imm_s(q_base, -1);
    let q = b
        .ins()
        .select_spectre_guard(need_borrow, q_minus_one, q_base);

    let r_raw = b.ins().isub(r_u, regs.r0);
    let r_adj = b.ins().iadd(r_raw, regs.d);
    let r = b.ins().select_spectre_guard(need_borrow, r_adj, r_raw);
    (q, r)
}

/// Emits a loop-invariant hoisted Euclidean `FastDiv` loop computing
/// `(quo[i], rem[i]) = (src[i].div_euclid(d), src[i].rem_euclid(d))` with ZERO
/// `sdiv`/`udiv`/`srem`/`urem`/`idiv` instructions inside the loop body.
pub(crate) fn build_fastdiv_loop_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    params: FastDivParams,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let src = b.block_params(entry)[0];
    let quo = b.block_params(entry)[2];
    let rem = b.block_params(entry)[3];
    let len = b.block_params(entry)[4];

    let regs = FastDivRegs {
        d: b.ins().iconst(types::I64, params.divisor),
        magic: b.ins().iconst(types::I64, params.magic_mul as i64),
        q0: b.ins().iconst(types::I64, params.bias_quot as i64),
        r0: b.ins().iconst(types::I64, params.bias_rem as i64),
        sign_bit: b.ins().iconst(types::I64, i64::MIN),
    };

    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    let body = b.create_block();
    let exit = b.create_block();

    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(hdr, &[zero.into()]);

    b.switch_to_block(hdr);
    let idx = b.block_params(hdr)[0];
    let has_more = b.ins().icmp(IntCC::SignedLessThan, idx, len);
    b.ins().brif(has_more, body, &[], exit, &[]);

    b.switch_to_block(body);
    let byte_off = b.ins().ishl_imm_s(idx, 3);
    let p_src = b.ins().iadd(src, byte_off);
    let p_quo = b.ins().iadd(quo, byte_off);
    let p_rem = b.ins().iadd(rem, byte_off);
    let a = b.ins().load(types::I64, MachMemFlags::trusted(), p_src, 0);
    let (q, r) = emit_fastdiv_step(&mut b, a, params, regs);
    b.ins().store(MachMemFlags::trusted(), q, p_quo, 0);
    b.ins().store(MachMemFlags::trusted(), r, p_rem, 0);
    let next_idx = b.ins().iadd_imm_s(idx, 1);
    b.ins().jump(hdr, &[next_idx.into()]);
    b.seal_block(body);
    b.seal_block(hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits a single-branch unsigned bounds check `icmp(IntCC::UnsignedLessThan, idx, len)`
/// catching BOTH negative indices (`idx < 0`) and upper-bound overflow (`idx >= len`)
/// in ONE comparison (`design/05-03 §6.4(4)`).
pub(crate) fn build_unsigned_bounds_read_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem_is_i64: bool,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let buf = b.block_params(entry)[0];
    let status_ptr = b.block_params(entry)[2];
    let len = b.block_params(entry)[4];
    let idx = b.block_params(entry)[5];

    let in_bounds_blk = b.create_block();
    let oob_blk = b.create_block();
    b.set_cold_block(oob_blk);

    let ok = b.ins().icmp(IntCC::UnsignedLessThan, idx, len);
    b.ins().brif(ok, in_bounds_blk, &[], oob_blk, &[]);

    b.switch_to_block(in_bounds_blk);
    b.seal_block(in_bounds_blk);
    let shift = if elem_is_i64 { 3i64 } else { 2i64 };
    let off = b.ins().ishl_imm_s(idx, shift);
    let addr = b.ins().iadd(buf, off);
    let val = if elem_is_i64 {
        b.ins().load(types::I64, MachMemFlags::trusted(), addr, 0)
    } else {
        let v32 = b.ins().load(types::I32, MachMemFlags::trusted(), addr, 0);
        b.ins().sextend(types::I64, v32)
    };
    let ok_flag = b.ins().iconst(types::I8, 0);
    b.ins()
        .store(MachMemFlags::trusted(), ok_flag, status_ptr, 0);
    b.ins().return_(&[val]);

    b.switch_to_block(oob_blk);
    b.seal_block(oob_blk);
    let oob_flag = b.ins().iconst(types::I8, 1);
    b.ins()
        .store(MachMemFlags::trusted(), oob_flag, status_ptr, 0);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[zero]);

    b.finalize(target_cfg);
}

/// Emits straight-line unrolled 128-bit Cranelift SIMD instructions for an
/// SLP-packed binary vector operation (`lanes` in `{2, 4, 8}`, zero loop).
pub(crate) fn build_slp_packed_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
    op: SimdVecBinOp,
    lanes: u8,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let lhs = b.block_params(entry)[0];
    let rhs = b.block_params(entry)[1];
    let out = b.block_params(entry)[2];

    let v_ty = vec_ty(elem);
    let n_vecs = i32::from(lanes) / (elem.lanes_128() as i32);
    for k in 0..n_vecs {
        let byte_off = k * 16;
        let va = b.ins().load(v_ty, simd_unaligned_mem(), lhs, byte_off);
        let vb = b.ins().load(v_ty, simd_unaligned_mem(), rhs, byte_off);
        let vr = match op {
            SimdVecBinOp::Add => emit_add(&mut b, elem, va, vb),
            SimdVecBinOp::Sub => emit_sub(&mut b, elem, va, vb),
            SimdVecBinOp::Mul => emit_mul(&mut b, elem, va, vb),
        };
        b.ins().store(simd_unaligned_mem(), vr, out, byte_off);
    }

    let zero = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
