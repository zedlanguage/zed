//! Native Cranelift SSA IR builder for 3-level cache-blocked `(i0, j0, k0)`
//! tiled `GEMM` with clean edge/fringe tails and exact GF(2) XOR swizzle
//! addressing (`R6-02a/linalg-lower`, `design/04-05 §8.4`, `design/05-03 §4`).
//!
//! For every `(i, j)`, `C[i, j]` is initialized to `+0.0` (or `0i64`) and
//! updated strictly in ascending `k0 = 0, bk, 2*bk, ...` and `k = k0..min(k0+bk, K)`
//! order, guaranteeing bit-for-bit IEEE 754 equivalence with unblocked `GEMM`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::desc::ScalarElemType;
use super::plan::TileConfig;
use super::swizzle_ir::{
    emit_accum_loop, emit_layout_elem_offset_ir, emit_range_loop, emit_smin, emit_typed_load,
    emit_typed_mul_add, emit_typed_store, emit_typed_zero,
};
use super::tiling::LayoutAccessPlan;

/// Emits `(a_ptr, b_ptr, c_ptr) -> 0` for 3-level cache-blocked `(i0, j0, k0)`
/// tiled `GEMM` over certified [`LayoutAccessPlan`]s.
///
/// - When `mode == LinearStrideStep`, `a`, `b`, and `c` have already passed the
///   normative `is_affine == true` guard and emit direct affine stride-stepping.
/// - When `mode == ExactAffineXor`, any non-affine GF(2) XOR swizzle computes
///   exact two-level bit-swizzled element offsets in Cranelift SSA IR.
pub(super) fn build_tiled_gemm_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    a: &LayoutAccessPlan,
    b_plan: &LayoutAccessPlan,
    c: &LayoutAccessPlan,
    tile: TileConfig,
    elem: ScalarElemType,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (a_ptr, b_ptr, c_ptr) = (ps[0], ps[1], ps[2]);
    let zero = b.ins().iconst(types::I64, 0);
    let m_val = b.ins().iconst(types::I64, a.rows as i64);
    let n_val = b.ins().iconst(types::I64, b_plan.cols as i64);
    let k_val = b.ins().iconst(types::I64, a.cols as i64);
    let (bm, bn, bk) = (tile.bm as i64, tile.bn as i64, tile.bk as i64);

    emit_range_loop(&mut b, zero, m_val, bm, |b, i0| {
        let i_hi = b.ins().iadd_imm_s(i0, bm);
        let i_end = emit_smin(b, i_hi, m_val);
        emit_range_loop(b, zero, n_val, bn, |b, j0| {
            let j_hi = b.ins().iadd_imm_s(j0, bn);
            let j_end = emit_smin(b, j_hi, n_val);
            emit_range_loop(b, i0, i_end, 1, |b, i| {
                emit_range_loop(b, j0, j_end, 1, |b, j| {
                    let z = emit_typed_zero(b, elem);
                    let c_off = emit_layout_elem_offset_ir(b, c, i, j);
                    emit_typed_store(b, elem, c_ptr, c_off, z);
                });
            });
            emit_range_loop(b, zero, k_val, bk, |b, k0| {
                let k_hi = b.ins().iadd_imm_s(k0, bk);
                let k_end = emit_smin(b, k_hi, k_val);
                emit_range_loop(b, i0, i_end, 1, |b, i| {
                    emit_range_loop(b, j0, j_end, 1, |b, j| {
                        let c_off = emit_layout_elem_offset_ir(b, c, i, j);
                        let acc_in = emit_typed_load(b, elem, c_ptr, c_off);
                        let acc_out = emit_accum_loop(b, elem, k0, k_end, acc_in, |b, k, acc| {
                            let a_off = emit_layout_elem_offset_ir(b, a, i, k);
                            let b_off = emit_layout_elem_offset_ir(b, b_plan, k, j);
                            let av = emit_typed_load(b, elem, a_ptr, a_off);
                            let bv = emit_typed_load(b, elem, b_ptr, b_off);
                            emit_typed_mul_add(b, elem, acc, av, bv)
                        });
                        emit_typed_store(b, elem, c_ptr, c_off, acc_out);
                    });
                });
            });
        });
    });

    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
