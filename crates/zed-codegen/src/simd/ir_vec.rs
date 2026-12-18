//! Native Cranelift 128-bit SIMD (`F64X2`, `F32X4`, `I64X2`, `I32X4`) SSA IR
//! builders for `MapAffine`, `Axpy`, and 3-region boundary-unswitched
//! `Stencil1D3Pt` kernels (`R7-02b/simd-vec`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, Block, Function, InstBuilder, MachMemFlags, Signature, Type, Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::types::SimdElem;

/// Initializes the uniform 6-register C-ABI signature shared by all SIMD kernels:
/// `extern "C" fn(in0: *const u8, in1: *const u8, out0: *mut u8, out1: *mut u8, a0: i64, a1: i64) -> i64`.
pub(crate) fn init_simd_sig(sig: &mut Signature, ptr_ty: Type) {
    sig.params.clear();
    sig.returns.clear();
    for _ in 0..4 {
        sig.params.push(AbiParam::new(ptr_ty));
    }
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
}

/// Non-trapping, unaligned memory flags for 128-bit SIMD slice loads/stores
/// (element slices `&[f64]`/`&[f32]`/`&[i64]`/`&[i32]` guarantee only 4/8-byte alignment).
#[inline]
pub(crate) const fn simd_unaligned_mem() -> MachMemFlags {
    MachMemFlags::new().with_notrap()
}

#[inline]
pub(crate) const fn scalar_ty(elem: SimdElem) -> Type {
    match elem {
        SimdElem::F64 => types::F64,
        SimdElem::F32 => types::F32,
        SimdElem::I64 => types::I64,
        SimdElem::I32 => types::I32,
    }
}

#[inline]
pub(crate) const fn vec_ty(elem: SimdElem) -> Type {
    match elem {
        SimdElem::F64 => types::F64X2,
        SimdElem::F32 => types::F32X4,
        SimdElem::I64 => types::I64X2,
        SimdElem::I32 => types::I32X4,
    }
}

pub(crate) fn const_scalar_from_bits(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    bits: u64,
) -> Value {
    match elem {
        SimdElem::F64 => b.ins().f64const(f64::from_bits(bits)),
        SimdElem::F32 => b.ins().f32const(f32::from_bits(bits as u32)),
        SimdElem::I64 => b.ins().iconst(types::I64, bits as i64),
        SimdElem::I32 => b.ins().iconst(types::I32, i64::from(bits as i32)),
    }
}

pub(crate) fn decode_arg_scalar(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    raw_i64: Value,
) -> Value {
    match elem {
        SimdElem::F64 => b.ins().bitcast(types::F64, MachMemFlags::new(), raw_i64),
        SimdElem::F32 => {
            let lo = b.ins().ireduce(types::I32, raw_i64);
            b.ins().bitcast(types::F32, MachMemFlags::new(), lo)
        }
        SimdElem::I64 => raw_i64,
        SimdElem::I32 => b.ins().ireduce(types::I32, raw_i64),
    }
}

pub(crate) fn emit_add(b: &mut FunctionBuilder<'_>, elem: SimdElem, x: Value, y: Value) -> Value {
    if elem.is_float() {
        b.ins().fadd(x, y)
    } else {
        b.ins().iadd(x, y)
    }
}

pub(crate) fn emit_sub(b: &mut FunctionBuilder<'_>, elem: SimdElem, x: Value, y: Value) -> Value {
    if elem.is_float() {
        b.ins().fsub(x, y)
    } else {
        b.ins().isub(x, y)
    }
}

pub(crate) fn emit_mul(b: &mut FunctionBuilder<'_>, elem: SimdElem, x: Value, y: Value) -> Value {
    if elem.is_float() {
        b.ins().fmul(x, y)
    } else {
        b.ins().imul(x, y)
    }
}

pub(crate) fn ptr_at(
    b: &mut FunctionBuilder<'_>,
    base: Value,
    idx: Value,
    elem: SimdElem,
) -> Value {
    let shift = if elem.byte_size() == 8 { 3i64 } else { 2i64 };
    let off = b.ins().ishl_imm_s(idx, shift);
    b.ins().iadd(base, off)
}

fn emit_dual_and_cleanup_loop<F>(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    len: Value,
    tail_hdr: Block,
    mut emit_step: F,
) where
    F: FnMut(&mut FunctionBuilder<'_>, Value, bool),
{
    let lanes = elem.lanes_128();
    let (dual_hdr, dual_body) = (b.create_block(), b.create_block());
    b.append_block_param(dual_hdr, types::I64);
    let (rem_v, rem_vb) = (b.create_block(), b.create_block());
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(dual_hdr, &[zero.into()]);

    b.switch_to_block(dual_hdr);
    let iv = b.block_params(dual_hdr)[0];
    let next_dual = b.ins().iadd_imm_s(iv, lanes * 2);
    let has_dual = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_dual, len);
    b.ins().brif(has_dual, dual_body, &[], rem_v, &[]);

    b.switch_to_block(dual_body);
    emit_step(b, iv, true);
    b.ins().jump(dual_hdr, &[next_dual.into()]);
    b.seal_block(dual_body);
    b.seal_block(dual_hdr);

    b.switch_to_block(rem_v);
    b.seal_block(rem_v);
    let next_one = b.ins().iadd_imm_s(iv, lanes);
    let has_one = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_one, len);
    b.ins().brif(has_one, rem_vb, &[], tail_hdr, &[iv.into()]);

    b.switch_to_block(rem_vb);
    b.seal_block(rem_vb);
    emit_step(b, iv, false);
    b.ins().jump(tail_hdr, &[next_one.into()]);
}

fn emit_scalar_epilogue<F>(
    b: &mut FunctionBuilder<'_>,
    len: Value,
    tail_hdr: Block,
    mut emit_elem: F,
) where
    F: FnMut(&mut FunctionBuilder<'_>, Value),
{
    let (tail_body, exit) = (b.create_block(), b.create_block());
    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(has_t, tail_body, &[], exit, &[]);
    b.switch_to_block(tail_body);
    emit_elem(b, it);
    let next = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);
    b.switch_to_block(exit);
    b.seal_block(exit);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[zero]);
}

/// Emits native Cranelift 256-bit dual-128b SIMD loop + scalar remainder
/// epilogue for `dst[i] = scale * src[i] + bias`.
pub(crate) fn build_map_affine_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
    scale_bits: u64,
    bias_bits: u64,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let (src, dst, len) = (
        b.block_params(entry)[0],
        b.block_params(entry)[2],
        b.block_params(entry)[4],
    );
    let (s_ty, v_ty) = (scalar_ty(elem), vec_ty(elem));
    let s_scale = const_scalar_from_bits(&mut b, elem, scale_bits);
    let s_bias = const_scalar_from_bits(&mut b, elem, bias_bits);
    let (v_scale, v_bias) = (b.ins().splat(v_ty, s_scale), b.ins().splat(v_ty, s_bias));
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);

    emit_dual_and_cleanup_loop(&mut b, elem, len, tail_hdr, |b, iv, is_dual| {
        let (pi, po) = (ptr_at(b, src, iv, elem), ptr_at(b, dst, iv, elem));
        let offs: &[i32] = if is_dual { &[0, 16] } else { &[0] };
        for &off in offs {
            let v_in = b.ins().load(v_ty, simd_unaligned_mem(), pi, off);
            let v_prod = emit_mul(b, elem, v_in, v_scale);
            let v_res = emit_add(b, elem, v_prod, v_bias);
            b.ins().store(simd_unaligned_mem(), v_res, po, off);
        }
    });
    emit_scalar_epilogue(&mut b, len, tail_hdr, |b, it| {
        let (pi, po) = (ptr_at(b, src, it, elem), ptr_at(b, dst, it, elem));
        let val = b.ins().load(s_ty, MachMemFlags::trusted(), pi, 0);
        let prod = emit_mul(b, elem, val, s_scale);
        let res = emit_add(b, elem, prod, s_bias);
        b.ins().store(MachMemFlags::trusted(), res, po, 0);
    });
    b.finalize(target_cfg);
}

/// Emits native Cranelift 256-bit dual-128b SIMD loop + scalar remainder
/// epilogue for `out[i] = a * x[i] + y[i]`.
pub(crate) fn build_axpy_ir(func: &mut Function, target_cfg: TargetFrontendConfig, elem: SimdElem) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let (x_ptr, y_ptr, out_ptr) = (
        b.block_params(entry)[0],
        b.block_params(entry)[1],
        b.block_params(entry)[2],
    );
    let (len, a_raw) = (b.block_params(entry)[4], b.block_params(entry)[5]);
    let (s_ty, v_ty) = (scalar_ty(elem), vec_ty(elem));
    let s_a = decode_arg_scalar(&mut b, elem, a_raw);
    let v_a = b.ins().splat(v_ty, s_a);
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);

    emit_dual_and_cleanup_loop(&mut b, elem, len, tail_hdr, |b, iv, is_dual| {
        let px = ptr_at(b, x_ptr, iv, elem);
        let py = ptr_at(b, y_ptr, iv, elem);
        let po = ptr_at(b, out_ptr, iv, elem);
        let offs: &[i32] = if is_dual { &[0, 16] } else { &[0] };
        for &off in offs {
            let vx = b.ins().load(v_ty, simd_unaligned_mem(), px, off);
            let vy = b.ins().load(v_ty, simd_unaligned_mem(), py, off);
            let vp = emit_mul(b, elem, v_a, vx);
            let vr = emit_add(b, elem, vp, vy);
            b.ins().store(simd_unaligned_mem(), vr, po, off);
        }
    });
    emit_scalar_epilogue(&mut b, len, tail_hdr, |b, it| {
        let px = ptr_at(b, x_ptr, it, elem);
        let py = ptr_at(b, y_ptr, it, elem);
        let po = ptr_at(b, out_ptr, it, elem);
        let sx = b.ins().load(s_ty, MachMemFlags::trusted(), px, 0);
        let sy = b.ins().load(s_ty, MachMemFlags::trusted(), py, 0);
        let sp = emit_mul(b, elem, s_a, sx);
        let sr = emit_add(b, elem, sp, sy);
        b.ins().store(MachMemFlags::trusted(), sr, po, 0);
    });
    b.finalize(target_cfg);
}

fn emit_stencil_3pt_expr(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    w: [Value; 3],
    s: [Value; 3],
) -> Value {
    let t0 = emit_mul(b, elem, w[0], s[0]);
    let t1 = emit_mul(b, elem, w[1], s[1]);
    let s01 = emit_add(b, elem, t0, t1);
    let t2 = emit_mul(b, elem, w[2], s[2]);
    emit_add(b, elem, s01, t2)
}

fn emit_stencil_interior_loops(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    io: [Value; 2],
    end_mid: Value,
    s_w: [Value; 3],
    right_blk: Block,
) {
    let [src, dst] = io;
    let s_ty = scalar_ty(elem);
    let v_ty = vec_ty(elem);
    let lanes = elem.lanes_128();
    let v_w = [
        b.ins().splat(v_ty, s_w[0]),
        b.ins().splat(v_ty, s_w[1]),
        b.ins().splat(v_ty, s_w[2]),
    ];

    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    let vec_body = b.create_block();
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();

    let one = b.ins().iconst(types::I64, 1);
    b.ins().jump(vec_hdr, &[one.into()]);

    b.switch_to_block(vec_hdr);
    let iv = b.block_params(vec_hdr)[0];
    let next_v = b.ins().iadd_imm_s(iv, lanes);
    let has_v = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_v, end_mid);
    b.ins().brif(has_v, vec_body, &[], tail_hdr, &[iv.into()]);

    b.switch_to_block(vec_body);
    let im1 = b.ins().iadd_imm_s(iv, -1);
    let ip1 = b.ins().iadd_imm_s(iv, 1);
    let pl = ptr_at(b, src, im1, elem);
    let pm = ptr_at(b, src, iv, elem);
    let pr = ptr_at(b, src, ip1, elem);
    let po = ptr_at(b, dst, iv, elem);
    let vl = b.ins().load(v_ty, simd_unaligned_mem(), pl, 0);
    let vm = b.ins().load(v_ty, simd_unaligned_mem(), pm, 0);
    let vr = b.ins().load(v_ty, simd_unaligned_mem(), pr, 0);
    let vres = emit_stencil_3pt_expr(b, elem, v_w, [vl, vm, vr]);
    b.ins().store(simd_unaligned_mem(), vres, po, 0);
    b.ins().jump(vec_hdr, &[next_v.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, end_mid);
    b.ins().brif(has_t, tail_body, &[], right_blk, &[]);

    b.switch_to_block(tail_body);
    let tm1 = b.ins().iadd_imm_s(it, -1);
    let tp1 = b.ins().iadd_imm_s(it, 1);
    let ptl = ptr_at(b, src, tm1, elem);
    let ptm = ptr_at(b, src, it, elem);
    let ptr = ptr_at(b, src, tp1, elem);
    let pto = ptr_at(b, dst, it, elem);
    let sl = b.ins().load(s_ty, MachMemFlags::trusted(), ptl, 0);
    let sm = b.ins().load(s_ty, MachMemFlags::trusted(), ptm, 0);
    let sr = b.ins().load(s_ty, MachMemFlags::trusted(), ptr, 0);
    let sres = emit_stencil_3pt_expr(b, elem, s_w, [sl, sm, sr]);
    b.ins().store(MachMemFlags::trusted(), sres, pto, 0);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next_t.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);
}

fn emit_stencil_right_boundary(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    io: [Value; 2],
    len: Value,
    end_mid: Value,
    w: [Value; 3],
    exit: Block,
) {
    let [src, dst] = io;
    let s_ty = scalar_ty(elem);
    let prev_idx = b.ins().iadd_imm_s(len, -2);
    let p_prev = ptr_at(b, src, prev_idx, elem);
    let p_last = ptr_at(b, src, end_mid, elem);
    let p_out = ptr_at(b, dst, end_mid, elem);
    let s_prev = b.ins().load(s_ty, MachMemFlags::trusted(), p_prev, 0);
    let s_last = b.ins().load(s_ty, MachMemFlags::trusted(), p_last, 0);
    let r_last = emit_stencil_3pt_expr(b, elem, w, [s_prev, s_last, s_last]);
    b.ins().store(MachMemFlags::trusted(), r_last, p_out, 0);
    b.ins().jump(exit, &[]);
}

/// Emits an explicit 3-region boundary-unswitched 3-point 1D stencil kernel:
/// left boundary (`i = 0`), 100% branchless 128-bit SIMD interior (`[1..len-1)`),
/// and right boundary (`i = len - 1`).
pub(crate) fn build_stencil_1d_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
    w_left_bits: u64,
    w_center_bits: u64,
    w_right_bits: u64,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let src = b.block_params(entry)[0];
    let dst = b.block_params(entry)[2];
    let len = b.block_params(entry)[4];
    let s_ty = scalar_ty(elem);
    let zero = b.ins().iconst(types::I64, 0);
    let one = b.ins().iconst(types::I64, 1);
    let w = [
        const_scalar_from_bits(&mut b, elem, w_left_bits),
        const_scalar_from_bits(&mut b, elem, w_center_bits),
        const_scalar_from_bits(&mut b, elem, w_right_bits),
    ];

    let non_empty = b.create_block();
    let len_one = b.create_block();
    let len_ge_two = b.create_block();
    let right_blk = b.create_block();
    let exit = b.create_block();

    let is_pos = b.ins().icmp(IntCC::SignedGreaterThan, len, zero);
    b.ins().brif(is_pos, non_empty, &[], exit, &[]);

    b.switch_to_block(non_empty);
    b.seal_block(non_empty);
    let is_one = b.ins().icmp(IntCC::Equal, len, one);
    b.ins().brif(is_one, len_one, &[], len_ge_two, &[]);

    b.switch_to_block(len_one);
    b.seal_block(len_one);
    let s0_only = b.ins().load(s_ty, MachMemFlags::trusted(), src, 0);
    let r0_only = emit_stencil_3pt_expr(&mut b, elem, w, [s0_only, s0_only, s0_only]);
    b.ins().store(MachMemFlags::trusted(), r0_only, dst, 0);
    b.ins().jump(exit, &[]);

    b.switch_to_block(len_ge_two);
    b.seal_block(len_ge_two);
    let s0 = b.ins().load(s_ty, MachMemFlags::trusted(), src, 0);
    let p1 = ptr_at(&mut b, src, one, elem);
    let s1 = b.ins().load(s_ty, MachMemFlags::trusted(), p1, 0);
    let r0 = emit_stencil_3pt_expr(&mut b, elem, w, [s0, s0, s1]);
    b.ins().store(MachMemFlags::trusted(), r0, dst, 0);

    let end_mid = b.ins().iadd_imm_s(len, -1);
    emit_stencil_interior_loops(&mut b, elem, [src, dst], end_mid, w, right_blk);

    b.switch_to_block(right_blk);
    b.seal_block(right_blk);
    emit_stencil_right_boundary(&mut b, elem, [src, dst], len, end_mid, w, exit);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
