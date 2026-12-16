//! Vectorized `OptLevel::Speed` Cranelift SSA IR kernels for flat dense ML
//! contractions (`Wave O27`).
//!
//! Uses `F64X2` SIMD and register-blocked tiling while preserving strict
//! left-to-right IEEE-754 summation order (100% bit-identical to scalar C
//! compiled with `-ffp-contract=off`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};

use super::desc::ScalarElemType;
use super::ml_ir::{define_ml_dyn_kernel, load_i64};
use super::swizzle_ir::{emit_accum_loop, emit_range_loop, emit_typed_load, emit_typed_store};
use crate::CodegenError;

const F64: ScalarElemType = ScalarElemType::F64;

/// Emits a zero-fill of `n` `f64` elements at `dst` using `F64X2` SIMD (4x unrolled).
pub(super) fn emit_zero_f64_buf(b: &mut FunctionBuilder<'_>, dst: Value, n: Value) {
    let zero = b.ins().iconst(types::I64, 0);
    let fzero = b.ins().f64const(0.0);
    let vz = b.ins().splat(types::F64X2, fzero);
    let n8 = b.ins().band_imm_s(n, -8);
    emit_range_loop(b, zero, n8, 8, |b, i| {
        let off = b.ins().ishl_imm_s(i, 3);
        let p = b.ins().iadd(dst, off);
        b.ins().store(MachMemFlags::trusted(), vz, p, 0);
        b.ins().store(MachMemFlags::trusted(), vz, p, 16);
        b.ins().store(MachMemFlags::trusted(), vz, p, 32);
        b.ins().store(MachMemFlags::trusted(), vz, p, 48);
    });
    emit_range_loop(b, n8, n, 1, |b, i| {
        emit_typed_store(b, F64, dst, i, fzero);
    });
}

/// Emits `dst[0..n] += alpha * src[0..n]` using 4x-unrolled `F64X2` SIMD
/// (8 `f64` FMAs per loop iteration) plus `F64X2` and scalar tails.
pub(super) fn emit_axpy_f64_simd(
    b: &mut FunctionBuilder<'_>,
    alpha: Value,
    src: Value,
    dst: Value,
    n: Value,
) {
    let zero = b.ins().iconst(types::I64, 0);
    let va = b.ins().splat(types::F64X2, alpha);
    let n8 = b.ins().band_imm_s(n, -8);
    emit_range_loop(b, zero, n8, 8, |b, k| {
        let off = b.ins().ishl_imm_s(k, 3);
        let sp = b.ins().iadd(src, off);
        let dp = b.ins().iadd(dst, off);
        for lane_off in [0i32, 16, 32, 48] {
            let sv = b
                .ins()
                .load(types::F64X2, MachMemFlags::trusted(), sp, lane_off);
            let dv = b
                .ins()
                .load(types::F64X2, MachMemFlags::trusted(), dp, lane_off);
            let prod = b.ins().fmul(va, sv);
            let sum = b.ins().fadd(dv, prod);
            b.ins().store(MachMemFlags::trusted(), sum, dp, lane_off);
        }
    });
    let n2 = b.ins().band_imm_s(n, -2);
    emit_range_loop(b, n8, n2, 2, |b, k| {
        let off = b.ins().ishl_imm_s(k, 3);
        let sp = b.ins().iadd(src, off);
        let dp = b.ins().iadd(dst, off);
        let sv = b.ins().load(types::F64X2, MachMemFlags::trusted(), sp, 0);
        let dv = b.ins().load(types::F64X2, MachMemFlags::trusted(), dp, 0);
        let prod = b.ins().fmul(va, sv);
        let sum = b.ins().fadd(dv, prod);
        b.ins().store(MachMemFlags::trusted(), sum, dp, 0);
    });
    emit_range_loop(b, n2, n, 1, |b, k| {
        let sv = emit_typed_load(b, F64, src, k);
        let dv = emit_typed_load(b, F64, dst, k);
        let prod = b.ins().fmul(alpha, sv);
        let sum = b.ins().fadd(dv, prod);
        emit_typed_store(b, F64, dst, k, sum);
    });
}

/// Emits 4x-output register-blocked biased forward linear kernel
/// `Y[b, o] = bias[o] + sum_k X[b, k] * W[o, k]`, preserving exact `k = 0..in_d`
/// summation order while sharing `X[b, k]` across 4 output rows `o..o+4`.
pub(crate) fn emit_flat_linear_fwd_kernel<M: Module>(
    module: &mut M,
    sym: &str,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (x_ptr, w_ptr, out_ptr, dims)| {
        let rows = load_i64(b, dims, 0);
        let in_d = load_i64(b, dims, 1);
        let out_d = load_i64(b, dims, 2);
        let bias_ptr = load_i64(b, dims, 3);
        let zero = b.ins().iconst(types::I64, 0);
        let in_bytes = b.ins().ishl_imm_s(in_d, 3);
        let out_bytes = b.ins().ishl_imm_s(out_d, 3);
        let out4 = b.ins().band_imm_s(out_d, -4);

        emit_range_loop(b, zero, rows, 1, |b, row| {
            let x_row_off = b.ins().imul(row, in_bytes);
            let x_row = b.ins().iadd(x_ptr, x_row_off);
            let y_row_off = b.ins().imul(row, out_bytes);
            let y_row = b.ins().iadd(out_ptr, y_row_off);

            emit_range_loop(b, zero, out4, 4, |b, o| {
                emit_fwd_o4_tile(b, x_row, w_ptr, bias_ptr, y_row, o, in_d, in_bytes);
            });
            emit_range_loop(b, out4, out_d, 1, |b, o| {
                let w_off = b.ins().imul(o, in_bytes);
                let w_row = b.ins().iadd(w_ptr, w_off);
                let init = emit_typed_load(b, F64, bias_ptr, o);
                let sum = emit_accum_loop(b, F64, zero, in_d, init, |b, k, s| {
                    let xv = emit_typed_load(b, F64, x_row, k);
                    let wv = emit_typed_load(b, F64, w_row, k);
                    let prod = b.ins().fmul(xv, wv);
                    b.ins().fadd(s, prod)
                });
                emit_typed_store(b, F64, y_row, o, sum);
            });
        });
    })
}

/// Computes 4 output elements `y_row[o..o+4]` simultaneously over `k = 0..in_d`.
#[expect(
    clippy::too_many_arguments,
    reason = "Cranelift IR tile emission helper"
)]
fn emit_fwd_o4_tile(
    b: &mut FunctionBuilder<'_>,
    x_row: Value,
    w_ptr: Value,
    bias_ptr: Value,
    y_row: Value,
    o: Value,
    in_d: Value,
    in_bytes: Value,
) {
    let w_off0 = b.ins().imul(o, in_bytes);
    let w0 = b.ins().iadd(w_ptr, w_off0);
    let w1 = b.ins().iadd(w0, in_bytes);
    let w2 = b.ins().iadd(w1, in_bytes);
    let w3 = b.ins().iadd(w2, in_bytes);
    let o_bytes = b.ins().ishl_imm_s(o, 3);
    let bp = b.ins().iadd(bias_ptr, o_bytes);
    let b0 = b.ins().load(types::F64, MachMemFlags::trusted(), bp, 0);
    let b1 = b.ins().load(types::F64, MachMemFlags::trusted(), bp, 8);
    let b2 = b.ins().load(types::F64, MachMemFlags::trusted(), bp, 16);
    let b3 = b.ins().load(types::F64, MachMemFlags::trusted(), bp, 24);

    let hdr = b.create_block();
    let body = b.create_block();
    let exit = b.create_block();
    for ty in [types::I64, types::F64, types::F64, types::F64, types::F64] {
        b.append_block_param(hdr, ty);
    }
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(zero),
            BlockArg::Value(b0),
            BlockArg::Value(b1),
            BlockArg::Value(b2),
            BlockArg::Value(b3),
        ],
    );
    b.switch_to_block(hdr);
    let ps = b.block_params(hdr);
    let (k, s0, s1, s2, s3) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let cond = b.ins().icmp(IntCC::SignedLessThan, k, in_d);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    let k_off = b.ins().ishl_imm_s(k, 3);
    let xp = b.ins().iadd(x_row, k_off);
    let xv = b.ins().load(types::F64, MachMemFlags::trusted(), xp, 0);
    let mut next_s = [s0, s1, s2, s3];
    for (idx, &wp_base) in [w0, w1, w2, w3].iter().enumerate() {
        let wp = b.ins().iadd(wp_base, k_off);
        let wv = b.ins().load(types::F64, MachMemFlags::trusted(), wp, 0);
        let prod = b.ins().fmul(xv, wv);
        next_s[idx] = b.ins().fadd(next_s[idx], prod);
    }
    let k_next = b.ins().iadd_imm_s(k, 1);
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(k_next),
            BlockArg::Value(next_s[0]),
            BlockArg::Value(next_s[1]),
            BlockArg::Value(next_s[2]),
            BlockArg::Value(next_s[3]),
        ],
    );
    b.seal_block(body);
    b.seal_block(hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let yp = b.ins().iadd(y_row, o_bytes);
    b.ins().store(MachMemFlags::trusted(), s0, yp, 0);
    b.ins().store(MachMemFlags::trusted(), s1, yp, 8);
    b.ins().store(MachMemFlags::trusted(), s2, yp, 16);
    b.ins().store(MachMemFlags::trusted(), s3, yp, 24);
}

/// Emits SIMD-vectorized transposed GEMM `dW[o, k] = sum_b dY[b, o] * X[b, k]`
/// with exact `b = 0..rows` summation order and 8-wide `F64X2` inner loops.
pub(crate) fn emit_flat_linear_dw_kernel<M: Module>(
    module: &mut M,
    sym: &str,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (dy_ptr, x_ptr, dw_ptr, dims)| {
        let rows = load_i64(b, dims, 0);
        let in_d = load_i64(b, dims, 1);
        let out_d = load_i64(b, dims, 2);
        let zero = b.ins().iconst(types::I64, 0);
        let total = b.ins().imul(out_d, in_d);
        emit_zero_f64_buf(b, dw_ptr, total);
        let in_bytes = b.ins().ishl_imm_s(in_d, 3);
        emit_range_loop(b, zero, rows, 1, |b, row| {
            let dy_off = b.ins().imul(row, out_d);
            let x_off = b.ins().imul(row, in_bytes);
            let x_row = b.ins().iadd(x_ptr, x_off);
            emit_range_loop(b, zero, out_d, 1, |b, o| {
                let dy_idx = b.ins().iadd(dy_off, o);
                let dy_val = emit_typed_load(b, F64, dy_ptr, dy_idx);
                let dw_off = b.ins().imul(o, in_bytes);
                let dw_row = b.ins().iadd(dw_ptr, dw_off);
                emit_axpy_f64_simd(b, dy_val, x_row, dw_row, in_d);
            });
        });
    })
}

/// Emits SIMD-vectorized right-multiply GEMM `dX[b, k] = sum_o dY[b, o] * W[o, k]`
/// with exact `o = 0..out_d` summation order and 8-wide `F64X2` inner loops.
pub(crate) fn emit_flat_linear_dx_kernel<M: Module>(
    module: &mut M,
    sym: &str,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (dy_ptr, w_ptr, dx_ptr, dims)| {
        let rows = load_i64(b, dims, 0);
        let in_d = load_i64(b, dims, 1);
        let out_d = load_i64(b, dims, 2);
        let zero = b.ins().iconst(types::I64, 0);
        let total = b.ins().imul(rows, in_d);
        emit_zero_f64_buf(b, dx_ptr, total);
        let in_bytes = b.ins().ishl_imm_s(in_d, 3);
        emit_range_loop(b, zero, rows, 1, |b, row| {
            let dy_off = b.ins().imul(row, out_d);
            let dx_off = b.ins().imul(row, in_bytes);
            let dx_row = b.ins().iadd(dx_ptr, dx_off);
            emit_range_loop(b, zero, out_d, 1, |b, o| {
                let dy_idx = b.ins().iadd(dy_off, o);
                let dy_val = emit_typed_load(b, F64, dy_ptr, dy_idx);
                let w_off = b.ins().imul(o, in_bytes);
                let w_row = b.ins().iadd(w_ptr, w_off);
                emit_axpy_f64_simd(b, dy_val, w_row, dx_row, in_d);
            });
        });
    })
}

/// Emits SIMD-vectorized column reduction `db[o] = sum_b dY[b, o]`.
pub(crate) fn emit_flat_linear_db_kernel<M: Module>(
    module: &mut M,
    sym: &str,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (dy_ptr, _unused, db_ptr, dims)| {
        let rows = load_i64(b, dims, 0);
        let out_d = load_i64(b, dims, 1);
        let zero = b.ins().iconst(types::I64, 0);
        emit_zero_f64_buf(b, db_ptr, out_d);
        let out_bytes = b.ins().ishl_imm_s(out_d, 3);
        let out2 = b.ins().band_imm_s(out_d, -2);
        emit_range_loop(b, zero, rows, 1, |b, row| {
            let dy_off = b.ins().imul(row, out_bytes);
            let dy_row = b.ins().iadd(dy_ptr, dy_off);
            emit_range_loop(b, zero, out2, 2, |b, o| {
                let off = b.ins().ishl_imm_s(o, 3);
                let sp = b.ins().iadd(dy_row, off);
                let dp = b.ins().iadd(db_ptr, off);
                let sv = b.ins().load(types::F64X2, MachMemFlags::trusted(), sp, 0);
                let dv = b.ins().load(types::F64X2, MachMemFlags::trusted(), dp, 0);
                let sum = b.ins().fadd(dv, sv);
                b.ins().store(MachMemFlags::trusted(), sum, dp, 0);
            });
            emit_range_loop(b, out2, out_d, 1, |b, o| {
                let v = emit_typed_load(b, F64, dy_row, o);
                let cur = emit_typed_load(b, F64, db_ptr, o);
                let next = b.ins().fadd(cur, v);
                emit_typed_store(b, F64, db_ptr, o, next);
            });
        });
    })
}
