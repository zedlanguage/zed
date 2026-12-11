//! Native Cranelift SSA IR builder for dense linear system solving (`solve` /
//! `inv`) via partial-pivoting Gaussian elimination and back-substitution
//! (`R6-02a/linalg-lower`).
//!
//! Matches `zed/prelude/linalg.zed` (`la_gauss_fwd` + `la_back_sub`) bit-for-bit:
//! strict left-to-right IEEE-754 operations (`fmul`/`fadd`/`fsub`/`fdiv`),
//! strict `>` pivot selection, and `fabs(piv) <= tol || NaN` singular guard.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Block, BlockArg, Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::desc::ScalarElemType;
use super::swizzle_ir::{
    emit_accum_loop, emit_range_loop, emit_typed_load, emit_typed_mul_add, emit_typed_store,
    emit_typed_zero,
};

const F64: ScalarElemType = ScalarElemType::F64;

fn aug_idx(b: &mut FunctionBuilder<'_>, row: Value, col: Value, cols: Value) -> Value {
    let ro = b.ins().imul(row, cols);
    b.ins().iadd(ro, col)
}

/// Emits `(aug_ptr, x_out_ptr, tol_ptr, dims_ptr) -> i64` returning `0` on
/// success or `1` on `#singularMatrix`.
///
/// `aug_ptr` holds a writable `n * (n + 1)` row-major `[A | b]` buffer,
/// `x_out_ptr` receives the `n`-element solution vector, `tol_ptr` points to a
/// single `f64` pivot tolerance, and `dims_ptr[0]` holds `n`.
pub(super) fn build_dyn_solve_ir(func: &mut Function, target_cfg: TargetFrontendConfig) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (aug_ptr, x_ptr, tol_ptr, dims_ptr) = (ps[0], ps[1], ps[2], ps[3]);
    let n = b
        .ins()
        .load(types::I64, MachMemFlags::trusted(), dims_ptr, 0);
    let tol = b
        .ins()
        .load(types::F64, MachMemFlags::trusted(), tol_ptr, 0);
    let cols = b.ins().iadd_imm_s(n, 1);

    let singular_blk = b.create_block();
    emit_forward_elim(&mut b, aug_ptr, n, cols, tol, singular_blk);
    emit_back_sub(&mut b, aug_ptr, x_ptr, n, cols, tol, singular_blk);

    let ok = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[ok]);

    b.switch_to_block(singular_blk);
    b.seal_block(singular_blk);
    let err = b.ins().iconst(types::I64, 1);
    b.ins().return_(&[err]);
    b.finalize(target_cfg);
}

fn emit_forward_elim(
    b: &mut FunctionBuilder<'_>,
    aug_ptr: Value,
    n: Value,
    cols: Value,
    tol: Value,
    singular_blk: Block,
) {
    let zero = b.ins().iconst(types::I64, 0);
    let k_hdr = b.create_block();
    b.append_block_param(k_hdr, types::I64);
    let k_body = b.create_block();
    let k_exit = b.create_block();
    b.ins().jump(k_hdr, &[BlockArg::Value(zero)]);

    b.switch_to_block(k_hdr);
    let k = b.block_params(k_hdr)[0];
    let k_cond = b.ins().icmp(IntCC::SignedLessThan, k, n);
    b.ins().brif(k_cond, k_body, &[], k_exit, &[]);

    b.switch_to_block(k_body);
    b.seal_block(k_body);
    let best_r = emit_pivot_search(b, aug_ptr, k, n, cols);
    let piv_idx = aug_idx(b, best_r, k, cols);
    let piv_v = emit_typed_load(b, F64, aug_ptr, piv_idx);
    let abs_piv = b.ins().fabs(piv_v);
    let bad_piv = b
        .ins()
        .fcmp(FloatCC::UnorderedOrLessThanOrEqual, abs_piv, tol);
    let ok_blk = b.create_block();
    b.ins().brif(bad_piv, singular_blk, &[], ok_blk, &[]);

    b.switch_to_block(ok_blk);
    b.seal_block(ok_blk);
    emit_swap_rows(b, aug_ptr, k, best_r, cols);
    emit_eliminate_below(b, aug_ptr, k, n, cols);
    let next_k = b.ins().iadd_imm_s(k, 1);
    b.ins().jump(k_hdr, &[BlockArg::Value(next_k)]);
    b.seal_block(k_hdr);

    b.switch_to_block(k_exit);
    b.seal_block(k_exit);
}

fn emit_pivot_search(
    b: &mut FunctionBuilder<'_>,
    aug_ptr: Value,
    k: Value,
    n: Value,
    cols: Value,
) -> Value {
    let neg_one = b.ins().f64const(-1.0);
    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::F64);
    let body = b.create_block();
    let exit = b.create_block();
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(k),
            BlockArg::Value(k),
            BlockArg::Value(neg_one),
        ],
    );

    b.switch_to_block(hdr);
    let r = b.block_params(hdr)[0];
    let best_r = b.block_params(hdr)[1];
    let best_v = b.block_params(hdr)[2];
    let cond = b.ins().icmp(IntCC::SignedLessThan, r, n);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    b.seal_block(body);
    let idx = aug_idx(b, r, k, cols);
    let val = emit_typed_load(b, F64, aug_ptr, idx);
    let av = b.ins().fabs(val);
    let gt = b.ins().fcmp(FloatCC::GreaterThan, av, best_v);
    let next_best_r = b.ins().select(gt, r, best_r);
    let next_best_v = b.ins().select(gt, av, best_v);
    let next_r = b.ins().iadd_imm_s(r, 1);
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(next_r),
            BlockArg::Value(next_best_r),
            BlockArg::Value(next_best_v),
        ],
    );
    b.seal_block(hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    best_r
}

fn emit_swap_rows(b: &mut FunctionBuilder<'_>, aug_ptr: Value, r1: Value, r2: Value, cols: Value) {
    let ne = b.ins().icmp(IntCC::NotEqual, r1, r2);
    let swap_blk = b.create_block();
    let done_blk = b.create_block();
    b.ins().brif(ne, swap_blk, &[], done_blk, &[]);

    b.switch_to_block(swap_blk);
    b.seal_block(swap_blk);
    let zero = b.ins().iconst(types::I64, 0);
    emit_range_loop(b, zero, cols, 1, |b, j| {
        let idx1 = aug_idx(b, r1, j, cols);
        let idx2 = aug_idx(b, r2, j, cols);
        let v1 = emit_typed_load(b, F64, aug_ptr, idx1);
        let v2 = emit_typed_load(b, F64, aug_ptr, idx2);
        emit_typed_store(b, F64, aug_ptr, idx1, v2);
        emit_typed_store(b, F64, aug_ptr, idx2, v1);
    });
    b.ins().jump(done_blk, &[]);

    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
}

fn emit_eliminate_below(
    b: &mut FunctionBuilder<'_>,
    aug_ptr: Value,
    k: Value,
    n: Value,
    cols: Value,
) {
    let zero = b.ins().iconst(types::I64, 0);
    let r_start = b.ins().iadd_imm_s(k, 1);
    let piv_kk_idx = aug_idx(b, k, k, cols);
    let piv_kk = emit_typed_load(b, F64, aug_ptr, piv_kk_idx);
    emit_range_loop(b, r_start, n, 1, |b, r| {
        let cur_rk_idx = aug_idx(b, r, k, cols);
        let cur_rk = emit_typed_load(b, F64, aug_ptr, cur_rk_idx);
        let factor = b.ins().fdiv(cur_rk, piv_kk);
        emit_range_loop(b, zero, cols, 1, |b, j| {
            let p_idx = aug_idx(b, k, j, cols);
            let c_idx = aug_idx(b, r, j, cols);
            let pv = emit_typed_load(b, F64, aug_ptr, p_idx);
            let cv = emit_typed_load(b, F64, aug_ptr, c_idx);
            let prod = b.ins().fmul(factor, pv);
            let diff = b.ins().fsub(cv, prod);
            emit_typed_store(b, F64, aug_ptr, c_idx, diff);
        });
    });
}

fn emit_back_sub(
    b: &mut FunctionBuilder<'_>,
    aug_ptr: Value,
    x_ptr: Value,
    n: Value,
    cols: Value,
    tol: Value,
    singular_blk: Block,
) {
    let zero = b.ins().iconst(types::I64, 0);
    let s_hdr = b.create_block();
    b.append_block_param(s_hdr, types::I64);
    let s_body = b.create_block();
    let s_exit = b.create_block();
    b.ins().jump(s_hdr, &[BlockArg::Value(zero)]);

    b.switch_to_block(s_hdr);
    let step = b.block_params(s_hdr)[0];
    let cond = b.ins().icmp(IntCC::SignedLessThan, step, n);
    b.ins().brif(cond, s_body, &[], s_exit, &[]);

    b.switch_to_block(s_body);
    b.seal_block(s_body);
    let n_minus_1 = b.ins().iadd_imm_s(n, -1);
    let i = b.ins().isub(n_minus_1, step);
    let diag_idx = aug_idx(b, i, i, cols);
    let diag = emit_typed_load(b, F64, aug_ptr, diag_idx);
    let abs_diag = b.ins().fabs(diag);
    let bad_diag = b
        .ins()
        .fcmp(FloatCC::UnorderedOrLessThanOrEqual, abs_diag, tol);
    let ok_blk = b.create_block();
    b.ins().brif(bad_diag, singular_blk, &[], ok_blk, &[]);

    b.switch_to_block(ok_blk);
    b.seal_block(ok_blk);
    let j_start = b.ins().iadd_imm_s(i, 1);
    let init = emit_typed_zero(b, F64);
    let s = emit_accum_loop(b, F64, j_start, n, init, |b, j, acc| {
        let a_idx = aug_idx(b, i, j, cols);
        let av = emit_typed_load(b, F64, aug_ptr, a_idx);
        let xv = emit_typed_load(b, F64, x_ptr, j);
        emit_typed_mul_add(b, F64, acc, av, xv)
    });
    let rhs_idx = aug_idx(b, i, n, cols);
    let rhs = emit_typed_load(b, F64, aug_ptr, rhs_idx);
    let num = b.ins().fsub(rhs, s);
    let xi = b.ins().fdiv(num, diag);
    emit_typed_store(b, F64, x_ptr, i, xi);
    let next_step = b.ins().iadd_imm_s(step, 1);
    b.ins().jump(s_hdr, &[BlockArg::Value(next_step)]);
    b.seal_block(s_hdr);

    b.switch_to_block(s_exit);
    b.seal_block(s_exit);
}
