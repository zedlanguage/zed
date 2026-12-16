//! Native `OptLevel::Speed` Cranelift SSA IR for range-reduced `exp(x)`,
//! multi-head scaled dot-product causal attention, and `F64X2` SIMD AdamW
//! (`Wave O27`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::FloatCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};

use super::desc::ScalarElemType;
use super::ml_ir::{define_ml_dyn_kernel, emit_pow2_i64_to_f64, emit_trunc_f64_to_i64, load_i64};
use super::ml_ir_dense::{emit_axpy_f64_simd, emit_zero_f64_buf};
use super::swizzle_ir::{emit_accum_loop, emit_range_loop, emit_typed_load, emit_typed_store};
use crate::CodegenError;

const F64: ScalarElemType = ScalarElemType::F64;
const INV_LN2: f64 = std::f64::consts::LOG2_E;
const LN2: f64 = std::f64::consts::LN_2;
const EXP_CLAMP: f64 = 700.0;
const EXP_HORNER_COEFFS: [f64; 9] = [
    1.0 / 362_880.0,
    1.0 / 40_320.0,
    1.0 / 5_040.0,
    1.0 / 720.0,
    1.0 / 120.0,
    1.0 / 24.0,
    1.0 / 6.0,
    0.5,
    1.0,
];

/// Emits exact range-reduced degree-10 Horner `exp(x)` matching the pure-Zed
/// `exp_f` algorithm bit-for-bit with zero function calls or boxing.
pub(crate) fn emit_exp_f64(b: &mut FunctionBuilder<'_>, x: Value) -> Value {
    let neg_lim = b.ins().f64const(-EXP_CLAMP);
    let pos_lim = b.ins().f64const(EXP_CLAMP);
    let lt_min = b.ins().fcmp(FloatCC::LessThan, x, neg_lim);
    let gt_max = b.ins().fcmp(FloatCC::GreaterThan, x, pos_lim);
    let c1 = b.ins().select(gt_max, pos_lim, x);
    let cx = b.ins().select(lt_min, neg_lim, c1);

    let inv_ln2 = b.ins().f64const(INV_LN2);
    let scaled = b.ins().fmul(cx, inv_ln2);
    let zero = b.ins().f64const(0.0);
    let half = b.ins().f64const(0.5);
    let neg_half = b.ins().f64const(-0.5);
    let is_ge0 = b.ins().fcmp(FloatCC::GreaterThanOrEqual, scaled, zero);
    let adj = b.ins().select(is_ge0, half, neg_half);
    let rounded_in = b.ins().fadd(scaled, adj);
    let k = emit_trunc_f64_to_i64(b, rounded_in);
    let kf = b.ins().fcvt_from_sint(types::F64, k);
    let ln2 = b.ins().f64const(LN2);
    let k_ln2 = b.ins().fmul(kf, ln2);
    let r = b.ins().fsub(cx, k_ln2);

    let c10 = b.ins().f64const(3_628_800.0);
    let mut acc = b.ins().fdiv(r, c10);
    for &c in &EXP_HORNER_COEFFS {
        let cc = b.ins().f64const(c);
        let t = b.ins().fadd(cc, acc);
        acc = b.ins().fmul(r, t);
    }
    let one = b.ins().f64const(1.0);
    let poly_val = b.ins().fadd(one, acc);
    let p2 = emit_pow2_i64_to_f64(b, k);
    b.ins().fmul(poly_val, p2)
}

/// Emits native multi-head scaled dot-product causal attention kernel.
///
/// - `a_ptr`: `[q_ptr, k_ptr, v_ptr]`
/// - `b_ptr`: `scratch_ptr` (length `>= win_len`)
/// - `c_ptr`: `out_ptr` (length `d_model`)
/// - `dims_ptr`: `[win_len, n_heads, head_dim, d_model]`
pub(crate) fn emit_mha_attn_kernel<M: Module>(
    module: &mut M,
    sym: &str,
) -> Result<ClifFuncId, CodegenError> {
    define_ml_dyn_kernel(module, sym, |b, (ptrs, scratch_ptr, out_ptr, dims)| {
        let q_ptr = load_i64(b, ptrs, 0);
        let k_ptr = load_i64(b, ptrs, 1);
        let v_ptr = load_i64(b, ptrs, 2);
        let win_len = load_i64(b, dims, 0);
        let n_heads = load_i64(b, dims, 1);
        let head_dim = load_i64(b, dims, 2);
        let d_model = load_i64(b, dims, 3);
        let zero = b.ins().iconst(types::I64, 0);
        let fzero = b.ins().f64const(0.0);
        let one = b.ins().f64const(1.0);
        let hd_f = b.ins().fcvt_from_sint(types::F64, head_dim);
        let sq_hd = b.ins().sqrt(hd_f);
        let scale = b.ins().fdiv(one, sq_hd);
        let d_bytes = b.ins().ishl_imm_s(d_model, 3);
        let hd_bytes = b.ins().ishl_imm_s(head_dim, 3);

        emit_zero_f64_buf(b, out_ptr, d_model);

        emit_range_loop(b, zero, n_heads, 1, |b, h| {
            let ho_bytes = b.ins().imul(h, hd_bytes);
            let q_h = b.ins().iadd(q_ptr, ho_bytes);
            let out_h = b.ins().iadd(out_ptr, ho_bytes);
            let neg_inf = b.ins().f64const(-1.0e30);
            let mx = emit_accum_loop(b, F64, zero, win_len, neg_inf, |b, t, cur_mx| {
                let t_off = b.ins().imul(t, d_bytes);
                let k_t = b.ins().iadd(k_ptr, t_off);
                let k_row = b.ins().iadd(k_t, ho_bytes);
                let dot = emit_accum_loop(b, F64, zero, head_dim, fzero, |b, d, s| {
                    let qv = emit_typed_load(b, F64, q_h, d);
                    let kv = emit_typed_load(b, F64, k_row, d);
                    let prod = b.ins().fmul(qv, kv);
                    b.ins().fadd(s, prod)
                });
                let sc = b.ins().fmul(dot, scale);
                emit_typed_store(b, F64, scratch_ptr, t, sc);
                let is_gt = b.ins().fcmp(FloatCC::GreaterThan, sc, cur_mx);
                b.ins().select(is_gt, sc, cur_mx)
            });
            let esum = emit_accum_loop(b, F64, zero, win_len, fzero, |b, t, acc| {
                let sc = emit_typed_load(b, F64, scratch_ptr, t);
                let shifted = b.ins().fsub(sc, mx);
                let e = emit_exp_f64(b, shifted);
                emit_typed_store(b, F64, scratch_ptr, t, e);
                b.ins().fadd(acc, e)
            });
            let inv_es = b.ins().fdiv(one, esum);
            emit_range_loop(b, zero, win_len, 1, |b, t| {
                let e = emit_typed_load(b, F64, scratch_ptr, t);
                let w = b.ins().fmul(e, inv_es);
                let t_off = b.ins().imul(t, d_bytes);
                let v_t = b.ins().iadd(v_ptr, t_off);
                let v_row = b.ins().iadd(v_t, ho_bytes);
                emit_axpy_f64_simd(b, w, v_row, out_h, head_dim);
            });
        });
    })
}

struct AdamWParams {
    lr: Value,
    beta1: Value,
    beta2: Value,
    om_b1: Value,
    om_b2: Value,
    eps: Value,
    decay: Value,
    bc1: Value,
    bc2: Value,
}

fn emit_adamw_step_vals(
    b: &mut FunctionBuilder<'_>,
    p: &AdamWParams,
    (w0, m0, v0, g): (Value, Value, Value, Value),
) -> (Value, Value, Value) {
    let bm = b.ins().fmul(p.beta1, m0);
    let bg = b.ins().fmul(p.om_b1, g);
    let m1 = b.ins().fadd(bm, bg);
    let bv = b.ins().fmul(p.beta2, v0);
    let bg2 = b.ins().fmul(p.om_b2, g);
    let bg2g = b.ins().fmul(bg2, g);
    let v1 = b.ins().fadd(bv, bg2g);
    let mh = b.ins().fdiv(m1, p.bc1);
    let vh = b.ins().fdiv(v1, p.bc2);
    let sq = b.ins().sqrt(vh);
    let denom = b.ins().fadd(sq, p.eps);
    let step_num = b.ins().fmul(p.lr, mh);
    let upd = b.ins().fdiv(step_num, denom);
    let wd_w = b.ins().fmul(w0, p.decay);
    let w1 = b.ins().fsub(wd_w, upd);
    (w1, m1, v1)
}

fn load_adamw_params(b: &mut FunctionBuilder<'_>, params: Value) -> (AdamWParams, AdamWParams) {
    let ld = |b: &mut FunctionBuilder<'_>, idx: i32| {
        b.ins()
            .load(types::F64, MachMemFlags::trusted(), params, idx * 8)
    };
    let (lr, beta1, beta2, eps, decay, bc1, bc2) = (
        ld(b, 1),
        ld(b, 2),
        ld(b, 3),
        ld(b, 4),
        ld(b, 5),
        ld(b, 6),
        ld(b, 7),
    );
    let one = b.ins().f64const(1.0);
    let sp = AdamWParams {
        lr,
        beta1,
        beta2,
        om_b1: b.ins().fsub(one, beta1),
        om_b2: b.ins().fsub(one, beta2),
        eps,
        decay,
        bc1,
        bc2,
    };
    let vp = AdamWParams {
        lr: b.ins().splat(types::F64X2, sp.lr),
        beta1: b.ins().splat(types::F64X2, sp.beta1),
        beta2: b.ins().splat(types::F64X2, sp.beta2),
        om_b1: b.ins().splat(types::F64X2, sp.om_b1),
        om_b2: b.ins().splat(types::F64X2, sp.om_b2),
        eps: b.ins().splat(types::F64X2, sp.eps),
        decay: b.ins().splat(types::F64X2, sp.decay),
        bc1: b.ins().splat(types::F64X2, sp.bc1),
        bc2: b.ins().splat(types::F64X2, sp.bc2),
    };
    (sp, vp)
}

/// Emits `F64X2`-vectorized AdamW element loop (2 `f64` updates per iteration
/// with hardware `vsqrtpd` + scalar tail).
pub(crate) fn emit_adamw_simd_body(
    b: &mut FunctionBuilder<'_>,
    in_ptrs: Value,
    out_ptrs: Value,
    params: Value,
) {
    let (w_in, m_in, v_in, g_in) = (
        load_i64(b, in_ptrs, 0),
        load_i64(b, in_ptrs, 1),
        load_i64(b, in_ptrs, 2),
        load_i64(b, in_ptrs, 3),
    );
    let (w_out, m_out, v_out) = (
        load_i64(b, out_ptrs, 0),
        load_i64(b, out_ptrs, 1),
        load_i64(b, out_ptrs, 2),
    );
    let n = load_i64(b, params, 0);
    let (sp, vp) = load_adamw_params(b, params);
    let zero = b.ins().iconst(types::I64, 0);
    let n2 = b.ins().band_imm_s(n, -2);

    emit_range_loop(b, zero, n2, 2, |b, i| {
        let off = b.ins().ishl_imm_s(i, 3);
        let gp = b.ins().iadd(g_in, off);
        let mp = b.ins().iadd(m_in, off);
        let vp_addr = b.ins().iadd(v_in, off);
        let wp = b.ins().iadd(w_in, off);
        let g = b.ins().load(types::F64X2, MachMemFlags::trusted(), gp, 0);
        let m0 = b.ins().load(types::F64X2, MachMemFlags::trusted(), mp, 0);
        let v0 = b
            .ins()
            .load(types::F64X2, MachMemFlags::trusted(), vp_addr, 0);
        let w0 = b.ins().load(types::F64X2, MachMemFlags::trusted(), wp, 0);
        let (w1, m1, v1) = emit_adamw_step_vals(b, &vp, (w0, m0, v0, g));
        let wo = b.ins().iadd(w_out, off);
        let mo = b.ins().iadd(m_out, off);
        let vo = b.ins().iadd(v_out, off);
        b.ins().store(MachMemFlags::trusted(), w1, wo, 0);
        b.ins().store(MachMemFlags::trusted(), m1, mo, 0);
        b.ins().store(MachMemFlags::trusted(), v1, vo, 0);
    });
    emit_range_loop(b, n2, n, 1, |b, i| {
        let vals = (
            emit_typed_load(b, F64, w_in, i),
            emit_typed_load(b, F64, m_in, i),
            emit_typed_load(b, F64, v_in, i),
            emit_typed_load(b, F64, g_in, i),
        );
        let (w1, m1, v1) = emit_adamw_step_vals(b, &sp, vals);
        emit_typed_store(b, F64, w_out, i, w1);
        emit_typed_store(b, F64, m_out, i, m1);
        emit_typed_store(b, F64, v_out, i, v1);
    });
}
