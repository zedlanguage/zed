//! Native Cranelift SSA IR builders for structured matrix fast paths
//! (`Diagonal`, `UpperTriangular`, `LowerTriangular`, `Symmetric`) in matmul
//! and matvec contractions (`R6-02a/linalg-lower`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::desc::{DenseMatDesc, VecDesc};
use super::plan::StructuredKind;
use super::swizzle_ir::{
    emit_accum_loop, emit_affine_2d_offset, emit_range_loop, emit_smax, emit_smin, emit_typed_load,
    emit_typed_mul, emit_typed_mul_add, emit_typed_store, emit_typed_zero,
};

fn emit_1d_off(b: &mut FunctionBuilder<'_>, idx: Value, stride: usize) -> Value {
    if stride == 1 {
        idx
    } else {
        let s = b.ins().iconst(types::I64, stride as i64);
        b.ins().imul(idx, s)
    }
}

fn emit_structured_a_load(
    b: &mut FunctionBuilder<'_>,
    kind: StructuredKind,
    a_ptr: Value,
    a: DenseMatDesc,
    i: Value,
    k: Value,
) -> Value {
    let (a_rs, a_cs) = (a.row_stride as usize, a.col_stride as usize);
    let (row, col) = match kind {
        StructuredKind::Symmetric => (emit_smin(b, i, k), emit_smax(b, i, k)),
        _ => (i, k),
    };
    let off = emit_affine_2d_offset(b, row, col, a_rs, a_cs);
    emit_typed_load(b, a.elem, a_ptr, off)
}

/// Emits `(a_ptr, b_ptr, c_ptr) -> 0` for structured matrix multiplication:
/// - `Diagonal`: `O(M * N)` row scaling `C[i, j] = A[i, i] * B[i, j]`.
/// - `UpperTriangular`: inner loop `k in i..M` (skips zero lower triangle).
/// - `LowerTriangular`: inner loop `k in 0..=i` (skips zero upper triangle).
/// - `Symmetric`: reads strictly from upper triangle `A[min(i, k), max(i, k)]`.
pub(super) fn build_structured_matmul_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    kind: StructuredKind,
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
    let elem = a.elem;
    let zero = b.ins().iconst(types::I64, 0);
    let m_val = b.ins().iconst(types::I64, a.rows as i64);
    let n_val = b.ins().iconst(types::I64, b_desc.cols as i64);
    let (a_rs, a_cs) = (a.row_stride as usize, a.col_stride as usize);
    let (b_rs, b_cs) = (b_desc.row_stride as usize, b_desc.col_stride as usize);
    let (c_rs, c_cs) = (c.row_stride as usize, c.col_stride as usize);

    if kind == StructuredKind::Diagonal {
        emit_range_loop(&mut b, zero, m_val, 1, |b, i| {
            let d_off = emit_affine_2d_offset(b, i, i, a_rs, a_cs);
            let d_val = emit_typed_load(b, elem, a_ptr, d_off);
            emit_range_loop(b, zero, n_val, 1, |b, j| {
                let b_off = emit_affine_2d_offset(b, i, j, b_rs, b_cs);
                let bv = emit_typed_load(b, elem, b_ptr, b_off);
                let prod = emit_typed_mul(b, elem, d_val, bv);
                let c_off = emit_affine_2d_offset(b, i, j, c_rs, c_cs);
                emit_typed_store(b, elem, c_ptr, c_off, prod);
            });
        });
    } else {
        emit_range_loop(&mut b, zero, m_val, 1, |b, i| {
            let (k_start, k_end) = match kind {
                StructuredKind::UpperTriangular => (i, m_val),
                StructuredKind::LowerTriangular => (zero, b.ins().iadd_imm_s(i, 1)),
                StructuredKind::Symmetric | StructuredKind::Diagonal => (zero, m_val),
            };
            emit_range_loop(b, zero, n_val, 1, |b, j| {
                let init = emit_typed_zero(b, elem);
                let sum = emit_accum_loop(b, elem, k_start, k_end, init, |b, k, acc| {
                    let av = emit_structured_a_load(b, kind, a_ptr, a, i, k);
                    let b_off = emit_affine_2d_offset(b, k, j, b_rs, b_cs);
                    let bv = emit_typed_load(b, elem, b_ptr, b_off);
                    emit_typed_mul_add(b, elem, acc, av, bv)
                });
                let c_off = emit_affine_2d_offset(b, i, j, c_rs, c_cs);
                emit_typed_store(b, elem, c_ptr, c_off, sum);
            });
        });
    }

    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits `(a_ptr, x_ptr, y_ptr) -> 0` for structured matrix-vector product:
/// - `Diagonal`: `O(M)` elementwise scaling `y[i] = A[i, i] * x[i]`.
/// - `UpperTriangular`: `j in i..M`.
/// - `LowerTriangular`: `j in 0..=i`.
/// - `Symmetric`: reads strictly from upper triangle `A[min(i, j), max(i, j)]`.
pub(super) fn build_structured_matvec_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    kind: StructuredKind,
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
    let (a_rs, a_cs) = (a.row_stride as usize, a.col_stride as usize);
    let (xs, ys) = (x.stride as usize, y.stride as usize);

    if kind == StructuredKind::Diagonal {
        emit_range_loop(&mut b, zero, m_val, 1, |b, i| {
            let d_off = emit_affine_2d_offset(b, i, i, a_rs, a_cs);
            let dv = emit_typed_load(b, elem, a_ptr, d_off);
            let x_off = emit_1d_off(b, i, xs);
            let xv = emit_typed_load(b, elem, x_ptr, x_off);
            let prod = emit_typed_mul(b, elem, dv, xv);
            let y_off = emit_1d_off(b, i, ys);
            emit_typed_store(b, elem, y_ptr, y_off, prod);
        });
    } else {
        emit_range_loop(&mut b, zero, m_val, 1, |b, i| {
            let (j_start, j_end) = match kind {
                StructuredKind::UpperTriangular => (i, m_val),
                StructuredKind::LowerTriangular => (zero, b.ins().iadd_imm_s(i, 1)),
                StructuredKind::Symmetric | StructuredKind::Diagonal => (zero, m_val),
            };
            let init = emit_typed_zero(b, elem);
            let sum = emit_accum_loop(b, elem, j_start, j_end, init, |b, j, acc| {
                let av = emit_structured_a_load(b, kind, a_ptr, a, i, j);
                let x_off = emit_1d_off(b, j, xs);
                let xv = emit_typed_load(b, elem, x_ptr, x_off);
                emit_typed_mul_add(b, elem, acc, av, xv)
            });
            let y_off = emit_1d_off(b, i, ys);
            emit_typed_store(b, elem, y_ptr, y_off, sum);
        });
    }

    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
