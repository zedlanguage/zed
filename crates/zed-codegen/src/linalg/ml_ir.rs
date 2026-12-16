//! Native `OptLevel::Speed` Cranelift SSA IR kernels for ML compiler-pushdown
//! lowering (`Wave O27`).
//!
//! Every array kernel uses the uniform 4-register C-ABI signature
//! `(a_ptr: i64, b_ptr: i64, c_ptr: i64, dims_ptr: i64) -> i64` so it plugs
//! directly into `rt_linalg::zed_jit_linalg_dyn_f64` with zero new runtime
//! symbols and preserves strict left-to-right IEEE-754 summation order.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{BlockArg, Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};

use super::desc::ScalarElemType;
use super::ml_match::ScalarF64Expr;
use super::swizzle_ir::{emit_accum_loop, emit_range_loop, emit_typed_load, emit_typed_store};
use crate::{CodegenError, backend_err};

const F64: ScalarElemType = ScalarElemType::F64;
const I64_TY: ScalarElemType = ScalarElemType::I64;

pub(super) fn load_i64(b: &mut FunctionBuilder<'_>, ptr: Value, idx: i32) -> Value {
    b.ins()
        .load(types::I64, MachMemFlags::trusted(), ptr, idx * 8)
}

fn load_f64_at(b: &mut FunctionBuilder<'_>, ptr: Value, idx: i32) -> Value {
    b.ins()
        .load(types::F64, MachMemFlags::trusted(), ptr, idx * 8)
}

pub(super) fn define_ml_dyn_kernel<M: Module>(
    module: &mut M,
    sym: &str,
    emit: impl FnOnce(&mut FunctionBuilder<'_>, (Value, Value, Value, Value)),
) -> Result<ClifFuncId, CodegenError> {
    let mut sig = module.make_signature();
    for _ in 0..4 {
        sig.params
            .push(cranelift_codegen::ir::AbiParam::new(types::I64));
    }
    sig.returns
        .push(cranelift_codegen::ir::AbiParam::new(types::I64));
    let fid = module
        .declare_function(sym, Linkage::Local, &sig)
        .map_err(backend_err)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_dyn_body(&mut ctx.func, module.target_config(), emit);
    module.define_function(fid, &mut ctx).map_err(backend_err)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}

fn build_dyn_body(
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
    let z = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[z]);
    b.finalize(target_cfg);
}

/// Emits native 2-row-blocked, 4x-unrolled Q4_0 x Q8_0 integer-domain GEMV kernel
/// sharing `x_scales` and `x_qs` loads across row pairs `(r, r + 1)`.
pub(crate) fn emit_q4_q8_gemv_kernel<M: Module>(
    module: &mut M,
    sym: &str,
    nibble_mask: i64,
    nibble_shift: i64,
    zero_point: i64,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (w_ptrs, x_ptrs, out_ptr, dims)| {
        let (w_sc, w_qs) = (load_i64(b, w_ptrs, 0), load_i64(b, w_ptrs, 1));
        let (x_sc, x_qs) = (load_i64(b, x_ptrs, 0), load_i64(b, x_ptrs, 1));
        let (rows, nb, blk) = (
            load_i64(b, dims, 0),
            load_i64(b, dims, 1),
            load_i64(b, dims, 2),
        );
        let half_blk = b.ins().ushr_imm_s(blk, 1);
        let row_bytes = b.ins().imul(nb, half_blk);
        let zero = b.ins().iconst(types::I64, 0);
        let fzero = b.ins().f64const(0.0);
        let rows2 = b.ins().band_imm_s(rows, -2);
        let qcfg = (nibble_mask, nibble_shift, zero_point);

        emit_range_loop(b, zero, rows2, 2, |b, r| {
            let r1 = b.ins().iadd_imm_s(r, 1);
            let s_b0 = b.ins().imul(r, nb);
            let s_b1 = b.ins().imul(r1, nb);
            let q_b0 = b.ins().imul(r, row_bytes);
            let q_b1 = b.ins().imul(r1, row_bytes);
            let (acc0, acc1) = emit_q4_pair_blocks(
                b,
                (w_sc, w_qs, x_sc, x_qs),
                (s_b0, s_b1, q_b0, q_b1),
                (nb, blk, half_blk),
                qcfg,
            );
            emit_typed_store(b, F64, out_ptr, r, acc0);
            emit_typed_store(b, F64, out_ptr, r1, acc1);
        });
        emit_range_loop(b, rows2, rows, 1, |b, r| {
            let s_base = b.ins().imul(r, nb);
            let q_base = b.ins().imul(r, row_bytes);
            let acc = emit_accum_loop(b, F64, zero, nb, fzero, |b, blk_i, sum| {
                let s_idx = b.ins().iadd(s_base, blk_i);
                let dw = emit_typed_load(b, F64, w_sc, s_idx);
                let dx = emit_typed_load(b, F64, x_sc, blk_i);
                let b_qoff = b.ins().imul(blk_i, half_blk);
                let qb = b.ins().iadd(q_base, b_qoff);
                let xb = b.ins().imul(blk_i, blk);
                let idot = emit_q4_block_dot_u4(b, w_qs, x_qs, qb, xb, half_blk, qcfg);
                let idot_f = b.ins().fcvt_from_sint(types::F64, idot);
                let prod_sc = b.ins().fmul(dw, dx);
                let term = b.ins().fmul(prod_sc, idot_f);
                b.ins().fadd(sum, term)
            });
            emit_typed_store(b, F64, out_ptr, r, acc);
        });
    })
}

fn emit_q4_pair_blocks(
    b: &mut FunctionBuilder<'_>,
    (w_sc, w_qs, x_sc, x_qs): (Value, Value, Value, Value),
    (s_b0, s_b1, q_b0, q_b1): (Value, Value, Value, Value),
    (nb, blk, half_blk): (Value, Value, Value),
    qcfg: (i64, i64, i64),
) -> (Value, Value) {
    let zero = b.ins().iconst(types::I64, 0);
    let fzero = b.ins().f64const(0.0);
    let hdr = b.create_block();
    let body = b.create_block();
    let exit = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::F64);
    b.append_block_param(hdr, types::F64);
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(zero),
            BlockArg::Value(fzero),
            BlockArg::Value(fzero),
        ],
    );
    b.switch_to_block(hdr);
    let blk_i = b.block_params(hdr)[0];
    let a0 = b.block_params(hdr)[1];
    let a1 = b.block_params(hdr)[2];
    let cond = b.ins().icmp(IntCC::SignedLessThan, blk_i, nb);
    b.ins().brif(cond, body, &[], exit, &[]);
    b.switch_to_block(body);
    let dx = emit_typed_load(b, F64, x_sc, blk_i);
    let s0 = b.ins().iadd(s_b0, blk_i);
    let s1 = b.ins().iadd(s_b1, blk_i);
    let dw0 = emit_typed_load(b, F64, w_sc, s0);
    let dw1 = emit_typed_load(b, F64, w_sc, s1);
    let b_qoff = b.ins().imul(blk_i, half_blk);
    let qb0 = b.ins().iadd(q_b0, b_qoff);
    let qb1 = b.ins().iadd(q_b1, b_qoff);
    let xb = b.ins().imul(blk_i, blk);
    let (id0, id1) = emit_q4_pair_dot_u4(b, w_qs, x_qs, qb0, qb1, xb, half_blk, qcfg);
    let f0 = b.ins().fcvt_from_sint(types::F64, id0);
    let f1 = b.ins().fcvt_from_sint(types::F64, id1);
    let p0 = b.ins().fmul(dw0, dx);
    let p1 = b.ins().fmul(dw1, dx);
    let t0 = b.ins().fmul(p0, f0);
    let t1 = b.ins().fmul(p1, f1);
    let n0 = b.ins().fadd(a0, t0);
    let n1 = b.ins().fadd(a1, t1);
    let next_i = b.ins().iadd_imm_s(blk_i, 1);
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(next_i),
            BlockArg::Value(n0),
            BlockArg::Value(n1),
        ],
    );
    b.seal_block(body);
    b.seal_block(hdr);
    b.switch_to_block(exit);
    b.seal_block(exit);
    (a0, a1)
}

fn emit_q4_nibble_pair(
    b: &mut FunctionBuilder<'_>,
    byte: Value,
    x0: Value,
    x1: Value,
    (mask, shift, zp): (i64, i64, i64),
) -> Value {
    let lo_m = b.ins().band_imm_s(byte, mask);
    let lo = b.ins().iadd_imm_s(lo_m, -zp);
    let hi_s = b.ins().sshr_imm_s(byte, shift);
    let hi_m = b.ins().band_imm_s(hi_s, mask);
    let hi = b.ins().iadd_imm_s(hi_m, -zp);
    let p0 = b.ins().imul(lo, x0);
    let p1 = b.ins().imul(hi, x1);
    b.ins().iadd(p0, p1)
}

#[expect(
    clippy::too_many_arguments,
    reason = "Cranelift Q4xQ8 pair dot SSA operands"
)]
fn emit_q4_pair_dot_u4(
    b: &mut FunctionBuilder<'_>,
    w_qs: Value,
    x_qs: Value,
    qb0: Value,
    qb1: Value,
    xb: Value,
    half_blk: Value,
    qcfg: (i64, i64, i64),
) -> (Value, Value) {
    let qb0_b = b.ins().ishl_imm_s(qb0, 3);
    let w0_base = b.ins().iadd(w_qs, qb0_b);
    let qb1_b = b.ins().ishl_imm_s(qb1, 3);
    let w1_base = b.ins().iadd(w_qs, qb1_b);
    let xb_b = b.ins().ishl_imm_s(xb, 3);
    let x_base = b.ins().iadd(x_qs, xb_b);
    let hb4 = b.ins().band_imm_s(half_blk, -4);
    let zero = b.ins().iconst(types::I64, 0);

    let hdr = b.create_block();
    let body = b.create_block();
    let tail = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::I64);
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(zero),
            BlockArg::Value(zero),
            BlockArg::Value(zero),
        ],
    );
    b.switch_to_block(hdr);
    let j = b.block_params(hdr)[0];
    let acc0 = b.block_params(hdr)[1];
    let acc1 = b.block_params(hdr)[2];
    let cond = b.ins().icmp(IntCC::SignedLessThan, j, hb4);
    b.ins().brif(cond, body, &[], tail, &[]);

    b.switch_to_block(body);
    let w_off = b.ins().ishl_imm_s(j, 3);
    let wp0 = b.ins().iadd(w0_base, w_off);
    let wp1 = b.ins().iadd(w1_base, w_off);
    let x_off = b.ins().ishl_imm_s(j, 4);
    let xp = b.ins().iadd(x_base, x_off);
    let (s0, s1) = emit_q4_pair_u4_lanes(b, (wp0, wp1, xp), (acc0, acc1), qcfg);
    let j_next = b.ins().iadd_imm_s(j, 4);
    b.ins().jump(
        hdr,
        &[
            BlockArg::Value(j_next),
            BlockArg::Value(s0),
            BlockArg::Value(s1),
        ],
    );
    b.seal_block(body);
    b.seal_block(hdr);

    b.switch_to_block(tail);
    b.seal_block(tail);
    let r0 = emit_q4_tail(b, w0_base, x_base, hb4, half_blk, acc0, qcfg);
    let r1 = emit_q4_tail(b, w1_base, x_base, hb4, half_blk, acc1, qcfg);
    (r0, r1)
}

fn emit_q4_pair_u4_lanes(
    b: &mut FunctionBuilder<'_>,
    (wp0, wp1, xp): (Value, Value, Value),
    (mut s0, mut s1): (Value, Value),
    qcfg: (i64, i64, i64),
) -> (Value, Value) {
    for lane in 0..4i32 {
        let x0 = b
            .ins()
            .load(types::I64, MachMemFlags::trusted(), xp, lane * 16);
        let x1 = b
            .ins()
            .load(types::I64, MachMemFlags::trusted(), xp, lane * 16 + 8);
        let b0 = b
            .ins()
            .load(types::I64, MachMemFlags::trusted(), wp0, lane * 8);
        let b1 = b
            .ins()
            .load(types::I64, MachMemFlags::trusted(), wp1, lane * 8);
        let d0 = emit_q4_nibble_pair(b, b0, x0, x1, qcfg);
        let d1 = emit_q4_nibble_pair(b, b1, x0, x1, qcfg);
        s0 = b.ins().iadd(s0, d0);
        s1 = b.ins().iadd(s1, d1);
    }
    (s0, s1)
}

fn emit_q4_tail(
    b: &mut FunctionBuilder<'_>,
    w_base: Value,
    x_base: Value,
    start: Value,
    end: Value,
    init: Value,
    qcfg: (i64, i64, i64),
) -> Value {
    emit_accum_loop(b, I64_TY, start, end, init, |b, jj, isum| {
        let byte = emit_typed_load(b, I64_TY, w_base, jj);
        let two_j = b.ins().ishl_imm_s(jj, 1);
        let x0 = emit_typed_load(b, I64_TY, x_base, two_j);
        let two_j1 = b.ins().iadd_imm_s(two_j, 1);
        let x1 = emit_typed_load(b, I64_TY, x_base, two_j1);
        let d = emit_q4_nibble_pair(b, byte, x0, x1, qcfg);
        b.ins().iadd(isum, d)
    })
}

fn emit_q4_block_dot_u4(
    b: &mut FunctionBuilder<'_>,
    w_qs: Value,
    x_qs: Value,
    qb: Value,
    xb: Value,
    half_blk: Value,
    qcfg: (i64, i64, i64),
) -> Value {
    let qb_b = b.ins().ishl_imm_s(qb, 3);
    let w_base = b.ins().iadd(w_qs, qb_b);
    let xb_b = b.ins().ishl_imm_s(xb, 3);
    let x_base = b.ins().iadd(x_qs, xb_b);
    let zero = b.ins().iconst(types::I64, 0);
    emit_q4_tail(b, w_base, x_base, zero, half_blk, zero, qcfg)
}

/// Emits two-pass RMSNorm kernel: `out[i] = x[i] * inv * w[i]`.
pub(crate) fn emit_rms_norm_kernel<M: Module>(
    module: &mut M,
    sym: &str,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (x_ptr, w_ptr, out_ptr, dims)| {
        let n = load_i64(b, dims, 0);
        let eps = load_f64_at(b, dims, 1);
        let zero = b.ins().iconst(types::I64, 0);
        let fzero = b.ins().f64const(0.0);
        let ss = emit_accum_loop(b, F64, zero, n, fzero, |b, i, s| {
            let xv = emit_typed_load(b, F64, x_ptr, i);
            let sq = b.ins().fmul(xv, xv);
            b.ins().fadd(s, sq)
        });
        let nf = b.ins().fcvt_from_sint(types::F64, n);
        let mean = b.ins().fdiv(ss, nf);
        let mean_eps = b.ins().fadd(mean, eps);
        let sqr = b.ins().sqrt(mean_eps);
        let one = b.ins().f64const(1.0);
        let inv = b.ins().fdiv(one, sqr);
        emit_range_loop(b, zero, n, 1, |b, i| {
            let xv = emit_typed_load(b, F64, x_ptr, i);
            let wv = emit_typed_load(b, F64, w_ptr, i);
            let t = b.ins().fmul(xv, inv);
            let y = b.ins().fmul(t, wv);
            emit_typed_store(b, F64, out_ptr, i, y);
        });
    })
}

/// Emits fused `F64X2`-vectorized 3-output AdamW kernel.
pub(crate) fn emit_adamw_kernel<M: Module>(
    module: &mut M,
    sym: &str,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (in_ptrs, out_ptrs, _unused, params)| {
        super::ml_ir_attn::emit_adamw_simd_body(b, in_ptrs, out_ptrs, params);
    })
}

/// Emits native Cranelift loop for any pure elementwise `[f64] -> [f64]` map.
pub(crate) fn emit_elem_f64_map_kernel<M: Module>(
    module: &mut M,
    sym: &str,
    expr: &ScalarF64Expr,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (in_ptr, _unused, out_ptr, dims)| {
        let n = load_i64(b, dims, 0);
        let zero = b.ins().iconst(types::I64, 0);
        emit_range_loop(b, zero, n, 1, |b, i| {
            let x = emit_typed_load(b, F64, in_ptr, i);
            let y = emit_scalar_expr(b, expr, x);
            emit_typed_store(b, F64, out_ptr, i, y);
        });
    })
}

fn emit_scalar_expr(b: &mut FunctionBuilder<'_>, expr: &ScalarF64Expr, x: Value) -> Value {
    match expr {
        ScalarF64Expr::Input => x,
        ScalarF64Expr::Const(c) => b.ins().f64const(*c),
        ScalarF64Expr::Neg(a) => {
            let av = emit_scalar_expr(b, a, x);
            b.ins().fneg(av)
        }
        ScalarF64Expr::Add(a, rhs) => {
            let (av, bv) = (emit_scalar_expr(b, a, x), emit_scalar_expr(b, rhs, x));
            b.ins().fadd(av, bv)
        }
        ScalarF64Expr::Sub(a, rhs) => {
            let (av, bv) = (emit_scalar_expr(b, a, x), emit_scalar_expr(b, rhs, x));
            b.ins().fsub(av, bv)
        }
        ScalarF64Expr::Mul(a, rhs) => {
            let (av, bv) = (emit_scalar_expr(b, a, x), emit_scalar_expr(b, rhs, x));
            b.ins().fmul(av, bv)
        }
        ScalarF64Expr::Div(a, rhs) => {
            let (av, bv) = (emit_scalar_expr(b, a, x), emit_scalar_expr(b, rhs, x));
            b.ins().fdiv(av, bv)
        }
    }
}

/// Emits fast IEEE-754 truncation `f64 -> i64` matching the 53-bit binary-search
/// loop (`trunc_i`) bit-for-bit on all finite inputs.
pub(crate) fn emit_trunc_f64_to_i64(b: &mut FunctionBuilder<'_>, x: Value) -> Value {
    let lim = b.ins().f64const(9_007_199_254_740_992.0);
    let ax = b.ins().fabs(x);
    let in_range = b.ins().fcmp(FloatCC::LessThan, ax, lim);
    let trunc_v = b.ins().fcvt_to_sint_sat(types::I64, x);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().select(in_range, trunc_v, zero)
}

/// Emits exact IEEE-754 `2^exp` in 4 instructions for `-1022 <= exp <= 1023`,
/// falling back to `0.0` (underflow) or `inf` (overflow) cleanly.
pub(crate) fn emit_pow2_i64_to_f64(b: &mut FunctionBuilder<'_>, exp: Value) -> Value {
    let min_e = b.ins().iconst(types::I64, -1022);
    let max_e = b.ins().iconst(types::I64, 1023);
    let ge_min = b.ins().icmp(IntCC::SignedGreaterThanOrEqual, exp, min_e);
    let le_max = b.ins().icmp(IntCC::SignedLessThanOrEqual, exp, max_e);
    let in_norm = b.ins().band(ge_min, le_max);
    let biased = b.ins().iadd_imm_s(exp, 1023);
    let bits = b.ins().ishl_imm_s(biased, 52);
    let norm_val = b.ins().bitcast(types::F64, MachMemFlags::new(), bits);
    let zero = b.ins().f64const(0.0);
    let inf = b.ins().f64const(f64::INFINITY);
    let oob = b.ins().select(ge_min, inf, zero);
    b.ins().select(in_norm, norm_val, oob)
}
