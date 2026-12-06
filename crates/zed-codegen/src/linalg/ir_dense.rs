//! Native Cranelift SSA IR builders for dense strided `GEMM`, batched `GEMM`,
//! `GEMV`, `dot`, and `outer` contractions (`R6-02a/linalg-lower`,
//! `design/04-05 §8.4`, `design/05-03 §4`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::desc::{BatchedMatDesc, DenseMatDesc, VecDesc};
use super::swizzle_ir::{
    emit_accum_loop, emit_affine_2d_offset, emit_range_loop, emit_typed_load, emit_typed_mul,
    emit_typed_mul_add, emit_typed_store, emit_typed_zero,
};

fn emit_1d_offset(b: &mut FunctionBuilder<'_>, idx: Value, stride: usize) -> Value {
    if stride == 1 {
        idx
    } else {
        let s = b.ins().iconst(types::I64, stride as i64);
        b.ins().imul(idx, s)
    }
}

fn emit_gemm_2d_body(
    b: &mut FunctionBuilder<'_>,
    a_ptr: Value,
    b_ptr: Value,
    c_ptr: Value,
    a: DenseMatDesc,
    b_desc: DenseMatDesc,
    c: DenseMatDesc,
) {
    let elem = a.elem;
    let zero = b.ins().iconst(types::I64, 0);
    let m_val = b.ins().iconst(types::I64, a.rows as i64);
    let n_val = b.ins().iconst(types::I64, b_desc.cols as i64);
    let k_val = b.ins().iconst(types::I64, a.cols as i64);
    let (a_rs, a_cs) = (a.row_stride as usize, a.col_stride as usize);
    let (b_rs, b_cs) = (b_desc.row_stride as usize, b_desc.col_stride as usize);
    let (c_rs, c_cs) = (c.row_stride as usize, c.col_stride as usize);

    emit_range_loop(b, zero, m_val, 1, |b, i| {
        emit_range_loop(b, zero, n_val, 1, |b, j| {
            let init = emit_typed_zero(b, elem);
            let sum = emit_accum_loop(b, elem, zero, k_val, init, |b, k, acc| {
                let a_off = emit_affine_2d_offset(b, i, k, a_rs, a_cs);
                let b_off = emit_affine_2d_offset(b, k, j, b_rs, b_cs);
                let av = emit_typed_load(b, elem, a_ptr, a_off);
                let bv = emit_typed_load(b, elem, b_ptr, b_off);
                emit_typed_mul_add(b, elem, acc, av, bv)
            });
            let c_off = emit_affine_2d_offset(b, i, j, c_rs, c_cs);
            emit_typed_store(b, elem, c_ptr, c_off, sum);
        });
    });
}

/// Emits `(a_ptr, b_ptr, c_ptr) -> 0` for unblocked dense strided `GEMM`
/// preserving strict left-to-right `k = 0..K` IEEE summation order.
pub(super) fn build_gemm_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    a: DenseMatDesc,
    b_desc: DenseMatDesc,
    c: DenseMatDesc,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let (a_ptr, b_ptr, c_ptr) = (ps[0], ps[1], ps[2]);
    emit_gemm_2d_body(&mut b, a_ptr, b_ptr, c_ptr, a, b_desc, c);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits `(a_ptr, b_ptr, c_ptr) -> 0` for batched 3D `GEMM` `[B, M, K] x [B, K, N]`.
pub(super) fn build_batched_gemm_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    a: BatchedMatDesc,
    b_desc: BatchedMatDesc,
    c: BatchedMatDesc,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let (a_base, b_base, c_base) = (ps[0], ps[1], ps[2]);
    let zero = b.ins().iconst(types::I64, 0);
    let batches = b.ins().iconst(types::I64, a.batch as i64);
    let elem_shift = a.mat.elem.log2_bytes();
    let a_bs = b.ins().iconst(types::I64, a.batch_stride as i64);
    let b_bs = b.ins().iconst(types::I64, b_desc.batch_stride as i64);
    let c_bs = b.ins().iconst(types::I64, c.batch_stride as i64);

    emit_range_loop(&mut b, zero, batches, 1, |b, batch_idx| {
        let a_el = b.ins().imul(batch_idx, a_bs);
        let b_el = b.ins().imul(batch_idx, b_bs);
        let c_el = b.ins().imul(batch_idx, c_bs);
        let a_off = b.ins().ishl_imm_u(a_el, elem_shift);
        let b_off = b.ins().ishl_imm_u(b_el, elem_shift);
        let c_off = b.ins().ishl_imm_u(c_el, elem_shift);
        let ap = b.ins().iadd(a_base, a_off);
        let bp = b.ins().iadd(b_base, b_off);
        let cp = b.ins().iadd(c_base, c_off);
        emit_gemm_2d_body(b, ap, bp, cp, a.mat, b_desc.mat, c.mat);
    });

    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits `(a_ptr, x_ptr, y_ptr) -> 0` for dense strided `GEMV`: `y[i] = sum_j A[i,j] * x[j]`.
pub(super) fn build_gemv_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    a: DenseMatDesc,
    x: VecDesc,
    y: VecDesc,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let (a_ptr, x_ptr, y_ptr) = (ps[0], ps[1], ps[2]);
    let elem = a.elem;
    let zero = b.ins().iconst(types::I64, 0);
    let m_val = b.ins().iconst(types::I64, a.rows as i64);
    let n_val = b.ins().iconst(types::I64, a.cols as i64);
    let (a_rs, a_cs) = (a.row_stride as usize, a.col_stride as usize);
    let (xs, ys) = (x.stride as usize, y.stride as usize);

    emit_range_loop(&mut b, zero, m_val, 1, |b, i| {
        let init = emit_typed_zero(b, elem);
        let sum = emit_accum_loop(b, elem, zero, n_val, init, |b, j, acc| {
            let a_off = emit_affine_2d_offset(b, i, j, a_rs, a_cs);
            let x_off = emit_1d_offset(b, j, xs);
            let av = emit_typed_load(b, elem, a_ptr, a_off);
            let xv = emit_typed_load(b, elem, x_ptr, x_off);
            emit_typed_mul_add(b, elem, acc, av, xv)
        });
        let y_off = emit_1d_offset(b, i, ys);
        emit_typed_store(b, elem, y_ptr, y_off, sum);
    });

    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits `(u_ptr, v_ptr, out_scalar_ptr) -> 0` for strided inner product `dot(u, v)`.
pub(super) fn build_dot_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    u: VecDesc,
    v: VecDesc,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let (u_ptr, v_ptr, out_ptr) = (ps[0], ps[1], ps[2]);
    let elem = u.elem;
    let zero = b.ins().iconst(types::I64, 0);
    let len_val = b.ins().iconst(types::I64, u.len as i64);
    let (us, vs) = (u.stride as usize, v.stride as usize);

    let init = emit_typed_zero(&mut b, elem);
    let sum = emit_accum_loop(&mut b, elem, zero, len_val, init, |b, i, acc| {
        let u_off = emit_1d_offset(b, i, us);
        let v_off = emit_1d_offset(b, i, vs);
        let uv = emit_typed_load(b, elem, u_ptr, u_off);
        let vv = emit_typed_load(b, elem, v_ptr, v_off);
        emit_typed_mul_add(b, elem, acc, uv, vv)
    });
    emit_typed_store(&mut b, elem, out_ptr, zero, sum);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits `(u_ptr, v_ptr, out_ptr) -> 0` for strided outer product `out[i,j] = u[i] * v[j]`.
pub(super) fn build_outer_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    u: VecDesc,
    v: VecDesc,
    out: DenseMatDesc,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let (u_ptr, v_ptr, out_ptr) = (ps[0], ps[1], ps[2]);
    let elem = u.elem;
    let zero = b.ins().iconst(types::I64, 0);
    let m_val = b.ins().iconst(types::I64, u.len as i64);
    let n_val = b.ins().iconst(types::I64, v.len as i64);
    let (us, vs) = (u.stride as usize, v.stride as usize);
    let (o_rs, o_cs) = (out.row_stride as usize, out.col_stride as usize);

    emit_range_loop(&mut b, zero, m_val, 1, |b, i| {
        let u_off = emit_1d_offset(b, i, us);
        let uv = emit_typed_load(b, elem, u_ptr, u_off);
        emit_range_loop(b, zero, n_val, 1, |b, j| {
            let v_off = emit_1d_offset(b, j, vs);
            let vv = emit_typed_load(b, elem, v_ptr, v_off);
            let prod = emit_typed_mul(b, elem, uv, vv);
            let o_off = emit_affine_2d_offset(b, i, j, o_rs, o_cs);
            emit_typed_store(b, elem, out_ptr, o_off, prod);
        });
    });

    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
