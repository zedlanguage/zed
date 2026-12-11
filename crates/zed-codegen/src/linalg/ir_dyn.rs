//! Dynamic-dimension native Cranelift SSA IR builders for dense tiled `GEMM`,
//! batched `GEMM`, `GEMV`, `dot`, `outer`, structured contractions, and Hurwitz
//! `cross3` / `cross7` (`R6-02a/linalg-lower`, `design/04-05 §8.4`).
//!
//! All dynamic kernels share the uniform 4-register C-ABI signature
//! `(a_ptr: i64, b_ptr: i64, c_ptr: i64, dims_ptr: i64) -> i64` and preserve
//! strict left-to-right IEEE-754 `fmul` + `fadd` summation order matching
//! `zed/prelude/linalg.zed` bit-for-bit.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::desc::ScalarElemType;
use super::plan::{StructuredKind, TileConfig};
use super::swizzle_ir::{
    emit_accum_loop, emit_range_loop, emit_smax, emit_smin, emit_typed_load, emit_typed_mul,
    emit_typed_mul_add, emit_typed_store, emit_typed_zero,
};

const F64: ScalarElemType = ScalarElemType::F64;

fn load_dim(b: &mut FunctionBuilder<'_>, dims_ptr: Value, idx: i32) -> Value {
    b.ins()
        .load(types::I64, MachMemFlags::trusted(), dims_ptr, idx * 8)
}

fn dyn_2d_idx(b: &mut FunctionBuilder<'_>, r: Value, c: Value, cols: Value) -> Value {
    let row_off = b.ins().imul(r, cols);
    b.ins().iadd(row_off, c)
}

fn emit_dyn_tiled_gemm_body(
    b: &mut FunctionBuilder<'_>,
    a_ptr: Value,
    b_ptr: Value,
    c_ptr: Value,
    (m, k, n): (Value, Value, Value),
) {
    let zero = b.ins().iconst(types::I64, 0);
    let tile = TileConfig::DEFAULT;
    let bm = tile.bm as i64;
    let bn = tile.bn as i64;
    let bk = tile.bk as i64;

    emit_range_loop(b, zero, m, bm, |b, i0| {
        let i_plus = b.ins().iadd_imm_s(i0, bm);
        let i_end = emit_smin(b, i_plus, m);
        emit_range_loop(b, zero, n, bn, |b, j0| {
            let j_plus = b.ins().iadd_imm_s(j0, bn);
            let j_end = emit_smin(b, j_plus, n);
            emit_range_loop(b, i0, i_end, 1, |b, i| {
                emit_range_loop(b, j0, j_end, 1, |b, j| {
                    let z = emit_typed_zero(b, F64);
                    let c_idx = dyn_2d_idx(b, i, j, n);
                    emit_typed_store(b, F64, c_ptr, c_idx, z);
                });
            });
            emit_range_loop(b, zero, k, bk, |b, k0| {
                let k_plus = b.ins().iadd_imm_s(k0, bk);
                let k_end = emit_smin(b, k_plus, k);
                emit_range_loop(b, i0, i_end, 1, |b, i| {
                    emit_range_loop(b, j0, j_end, 1, |b, j| {
                        let c_idx = dyn_2d_idx(b, i, j, n);
                        let cur = emit_typed_load(b, F64, c_ptr, c_idx);
                        let sum = emit_accum_loop(b, F64, k0, k_end, cur, |b, kk, acc| {
                            let a_idx = dyn_2d_idx(b, i, kk, k);
                            let b_idx = dyn_2d_idx(b, kk, j, n);
                            let av = emit_typed_load(b, F64, a_ptr, a_idx);
                            let bv = emit_typed_load(b, F64, b_ptr, b_idx);
                            emit_typed_mul_add(b, F64, acc, av, bv)
                        });
                        emit_typed_store(b, F64, c_ptr, c_idx, sum);
                    });
                });
            });
        });
    });
}

fn with_dyn_builder(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    emit: impl FnOnce(&mut FunctionBuilder<'_>, (Value, Value, Value, Value)),
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let args = (ps[0], ps[1], ps[2], ps[3]);
    emit(&mut b, args);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits 3-level cache-blocked dynamic `f64` GEMM (`dims = [m, k, n]`).
pub(super) fn build_dyn_gemm_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    with_dyn_builder(func, target_cfg, |b, (a_ptr, b_ptr, c_ptr, dims)| {
        let m = load_dim(b, dims, 0);
        let k = load_dim(b, dims, 1);
        let n = load_dim(b, dims, 2);
        emit_dyn_tiled_gemm_body(b, a_ptr, b_ptr, c_ptr, (m, k, n));
    });
}

/// Emits batched 3D dynamic `f64` GEMM (`dims = [batch, m, k, n]`).
pub(super) fn build_dyn_batched_gemm_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    with_dyn_builder(func, target_cfg, |b, (a_base, b_base, c_base, dims)| {
        let batch = load_dim(b, dims, 0);
        let m = load_dim(b, dims, 1);
        let k = load_dim(b, dims, 2);
        let n = load_dim(b, dims, 3);
        let a_stride = b.ins().imul(m, k);
        let b_stride = b.ins().imul(k, n);
        let c_stride = b.ins().imul(m, n);
        let zero = b.ins().iconst(types::I64, 0);
        emit_range_loop(b, zero, batch, 1, |b, bi| {
            let a_el = b.ins().imul(bi, a_stride);
            let b_el = b.ins().imul(bi, b_stride);
            let c_el = b.ins().imul(bi, c_stride);
            let a_off = b.ins().ishl_imm_u(a_el, 3);
            let b_off = b.ins().ishl_imm_u(b_el, 3);
            let c_off = b.ins().ishl_imm_u(c_el, 3);
            let ap = b.ins().iadd(a_base, a_off);
            let bp = b.ins().iadd(b_base, b_off);
            let cp = b.ins().iadd(c_base, c_off);
            emit_dyn_tiled_gemm_body(b, ap, bp, cp, (m, k, n));
        });
    });
}

/// Emits dynamic `f64` dense `GEMV` (`dims = [m, k]`).
pub(super) fn build_dyn_gemv_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    with_dyn_builder(func, target_cfg, |b, (a_ptr, x_ptr, y_ptr, dims)| {
        let m = load_dim(b, dims, 0);
        let k = load_dim(b, dims, 1);
        let zero = b.ins().iconst(types::I64, 0);
        emit_range_loop(b, zero, m, 1, |b, i| {
            let init = emit_typed_zero(b, F64);
            let sum = emit_accum_loop(b, F64, zero, k, init, |b, j, acc| {
                let a_idx = dyn_2d_idx(b, i, j, k);
                let av = emit_typed_load(b, F64, a_ptr, a_idx);
                let xv = emit_typed_load(b, F64, x_ptr, j);
                emit_typed_mul_add(b, F64, acc, av, xv)
            });
            emit_typed_store(b, F64, y_ptr, i, sum);
        });
    });
}

/// Emits dynamic `f64` dot product (`dims = [k]`, stores result to `*out_ptr`).
pub(super) fn build_dyn_dot_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    with_dyn_builder(func, target_cfg, |b, (u_ptr, v_ptr, out_ptr, dims)| {
        let k = load_dim(b, dims, 0);
        let zero = b.ins().iconst(types::I64, 0);
        let init = emit_typed_zero(b, F64);
        let sum = emit_accum_loop(b, F64, zero, k, init, |b, i, acc| {
            let uv = emit_typed_load(b, F64, u_ptr, i);
            let vv = emit_typed_load(b, F64, v_ptr, i);
            emit_typed_mul_add(b, F64, acc, uv, vv)
        });
        emit_typed_store(b, F64, out_ptr, zero, sum);
    });
}

/// Emits dynamic `f64` outer product (`dims = [m, n]`).
pub(super) fn build_dyn_outer_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    with_dyn_builder(func, target_cfg, |b, (u_ptr, v_ptr, out_ptr, dims)| {
        let m = load_dim(b, dims, 0);
        let n = load_dim(b, dims, 1);
        let zero = b.ins().iconst(types::I64, 0);
        emit_range_loop(b, zero, m, 1, |b, i| {
            let uv = emit_typed_load(b, F64, u_ptr, i);
            emit_range_loop(b, zero, n, 1, |b, j| {
                let vv = emit_typed_load(b, F64, v_ptr, j);
                let prod = emit_typed_mul(b, F64, uv, vv);
                let idx = dyn_2d_idx(b, i, j, n);
                emit_typed_store(b, F64, out_ptr, idx, prod);
            });
        });
    });
}

/// Emits dynamic structured `f64` matrix-matrix multiply (`dims = [n, p]`).
/// For `Diagonal`, `a_ptr` points to the `n`-element diagonal vector.
pub(super) fn build_dyn_structured_matmul_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    kind: StructuredKind,
) {
    with_dyn_builder(func, target_cfg, |b, (a_ptr, b_ptr, c_ptr, dims)| {
        let n = load_dim(b, dims, 0);
        let p = load_dim(b, dims, 1);
        let zero = b.ins().iconst(types::I64, 0);
        emit_range_loop(b, zero, n, 1, |b, i| {
            emit_range_loop(b, zero, p, 1, |b, j| {
                let val = emit_struct_matmul_cell(b, kind, (a_ptr, b_ptr), (i, j, n, p), zero);
                let c_idx = dyn_2d_idx(b, i, j, p);
                emit_typed_store(b, F64, c_ptr, c_idx, val);
            });
        });
    });
}

fn emit_struct_matmul_cell(
    b: &mut FunctionBuilder<'_>,
    kind: StructuredKind,
    (a_ptr, b_ptr): (Value, Value),
    (i, j, n, p): (Value, Value, Value, Value),
    zero: Value,
) -> Value {
    match kind {
        StructuredKind::Diagonal => {
            let av = emit_typed_load(b, F64, a_ptr, i);
            let b_idx = dyn_2d_idx(b, i, j, p);
            let bv = emit_typed_load(b, F64, b_ptr, b_idx);
            // Match `la_scale_vec(row_b, diag[i])`: `b[i,j] * d[i]`
            emit_typed_mul(b, F64, bv, av)
        }
        StructuredKind::UpperTriangular | StructuredKind::LowerTriangular => {
            let (k_lo, k_hi) = if kind == StructuredKind::UpperTriangular {
                (i, n)
            } else {
                let i_plus_1 = b.ins().iadd_imm_s(i, 1);
                (zero, emit_smin(b, i_plus_1, n))
            };
            let init = emit_typed_zero(b, F64);
            emit_accum_loop(b, F64, k_lo, k_hi, init, |b, k, acc| {
                let a_idx = dyn_2d_idx(b, i, k, n);
                let b_idx = dyn_2d_idx(b, k, j, p);
                let av = emit_typed_load(b, F64, a_ptr, a_idx);
                let bv = emit_typed_load(b, F64, b_ptr, b_idx);
                emit_typed_mul_add(b, F64, acc, av, bv)
            })
        }
        StructuredKind::Symmetric => {
            let init = emit_typed_zero(b, F64);
            emit_accum_loop(b, F64, zero, n, init, |b, k, acc| {
                let r = emit_smin(b, i, k);
                let c = emit_smax(b, i, k);
                let a_idx = dyn_2d_idx(b, r, c, n);
                let b_idx = dyn_2d_idx(b, k, j, p);
                let av = emit_typed_load(b, F64, a_ptr, a_idx);
                let bv = emit_typed_load(b, F64, b_ptr, b_idx);
                emit_typed_mul_add(b, F64, acc, av, bv)
            })
        }
    }
}

/// Emits dynamic structured `f64` matrix-vector multiply (`dims = [n]`).
pub(super) fn build_dyn_structured_matvec_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    kind: StructuredKind,
) {
    with_dyn_builder(func, target_cfg, |b, (a_ptr, x_ptr, y_ptr, dims)| {
        let n = load_dim(b, dims, 0);
        let zero = b.ins().iconst(types::I64, 0);
        emit_range_loop(b, zero, n, 1, |b, i| {
            let val = match kind {
                StructuredKind::Diagonal => {
                    let av = emit_typed_load(b, F64, a_ptr, i);
                    let xv = emit_typed_load(b, F64, x_ptr, i);
                    emit_typed_mul(b, F64, av, xv)
                }
                StructuredKind::UpperTriangular | StructuredKind::LowerTriangular => {
                    let (k_lo, k_hi) = if kind == StructuredKind::UpperTriangular {
                        (i, n)
                    } else {
                        let i_plus_1 = b.ins().iadd_imm_s(i, 1);
                        (zero, emit_smin(b, i_plus_1, n))
                    };
                    let init = emit_typed_zero(b, F64);
                    emit_accum_loop(b, F64, k_lo, k_hi, init, |b, k, acc| {
                        let a_idx = dyn_2d_idx(b, i, k, n);
                        let av = emit_typed_load(b, F64, a_ptr, a_idx);
                        let xv = emit_typed_load(b, F64, x_ptr, k);
                        emit_typed_mul_add(b, F64, acc, av, xv)
                    })
                }
                StructuredKind::Symmetric => {
                    let init = emit_typed_zero(b, F64);
                    emit_accum_loop(b, F64, zero, n, init, |b, k, acc| {
                        let r = emit_smin(b, i, k);
                        let c = emit_smax(b, i, k);
                        let a_idx = dyn_2d_idx(b, r, c, n);
                        let av = emit_typed_load(b, F64, a_ptr, a_idx);
                        let xv = emit_typed_load(b, F64, x_ptr, k);
                        emit_typed_mul_add(b, F64, acc, av, xv)
                    })
                }
            };
            emit_typed_store(b, F64, y_ptr, i, val);
        });
    });
}

fn load_f64_imm(b: &mut FunctionBuilder<'_>, ptr: Value, idx: i32) -> Value {
    b.ins()
        .load(types::F64, MachMemFlags::trusted(), ptr, idx * 8)
}

fn store_f64_imm(b: &mut FunctionBuilder<'_>, ptr: Value, idx: i32, val: Value) {
    b.ins().store(MachMemFlags::trusted(), val, ptr, idx * 8);
}

fn emit_det2(b: &mut FunctionBuilder<'_>, u: &[Value], v: &[Value], a: usize, c: usize) -> Value {
    let p1 = b.ins().fmul(u[a], v[c]);
    let p2 = b.ins().fmul(u[c], v[a]);
    b.ins().fsub(p1, p2)
}

/// Emits unrolled native Cranelift SSA 3D cross product `cross3`.
pub(super) fn build_cross3_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    with_dyn_builder(func, target_cfg, |b, (u_ptr, v_ptr, out_ptr, _dims)| {
        let u = [
            load_f64_imm(b, u_ptr, 0),
            load_f64_imm(b, u_ptr, 1),
            load_f64_imm(b, u_ptr, 2),
        ];
        let v = [
            load_f64_imm(b, v_ptr, 0),
            load_f64_imm(b, v_ptr, 1),
            load_f64_imm(b, v_ptr, 2),
        ];
        let c0 = emit_det2(b, &u, &v, 1, 2);
        let c1 = emit_det2(b, &u, &v, 2, 0);
        let c2 = emit_det2(b, &u, &v, 0, 1);
        store_f64_imm(b, out_ptr, 0, c0);
        store_f64_imm(b, out_ptr, 1, c1);
        store_f64_imm(b, out_ptr, 2, c2);
    });
}

/// Emits unrolled native Cranelift SSA 7D octonion Fano-plane cross product `cross7`.
pub(super) fn build_cross7_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    const TRIPLES: [[(usize, usize); 3]; 7] = [
        [(1, 2), (3, 4), (6, 5)],
        [(2, 0), (3, 5), (4, 6)],
        [(0, 1), (3, 6), (5, 4)],
        [(4, 0), (5, 1), (6, 2)],
        [(0, 3), (6, 1), (2, 5)],
        [(1, 3), (4, 2), (0, 6)],
        [(2, 3), (5, 0), (1, 4)],
    ];
    with_dyn_builder(func, target_cfg, |b, (u_ptr, v_ptr, out_ptr, _dims)| {
        let mut u = [b.ins().f64const(0.0); 7];
        let mut v = [b.ins().f64const(0.0); 7];
        for i in 0..7 {
            u[i] = load_f64_imm(b, u_ptr, i as i32);
            v[i] = load_f64_imm(b, v_ptr, i as i32);
        }
        for (out_i, pairs) in TRIPLES.iter().enumerate() {
            let t0 = emit_det2(b, &u, &v, pairs[0].0, pairs[0].1);
            let t1 = emit_det2(b, &u, &v, pairs[1].0, pairs[1].1);
            let t2 = emit_det2(b, &u, &v, pairs[2].0, pairs[2].1);
            let s01 = b.ins().fadd(t0, t1);
            let sum = b.ins().fadd(s01, t2);
            store_f64_imm(b, out_ptr, out_i as i32, sum);
        }
    });
}
