//! Native Cranelift 128-bit SIMD (`F64X2`/`F32X4`) Remez minimax polynomial IR
//! builder with Horner & Estrin FMA schedules, domain-aware range-reduction
//! elision, Cody–Waite wide-domain reduction, and branchless IEEE special fixup
//! (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Function, InstBuilder, Value};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::FunctionBuilder;

use super::coeffs::{COS_TIERS, EXP_TIERS, SIN_TIERS, TANH_TIERS};
use super::ir_common::{LaneCtx, apply_elementary_specials, emit_unary_simd_loop};
use super::types::{ApproxFloatKind, PolyEvalScheme, RemezFuncKind};

fn eval_horner(b: &mut FunctionBuilder<'_>, ctx: LaneCtx, x: Value, coeffs: &[f64]) -> Value {
    let mut acc = ctx.fconst(b, coeffs[coeffs.len() - 1]);
    for &c in coeffs[..coeffs.len() - 1].iter().rev() {
        let cv = ctx.fconst(b, c);
        acc = ctx.fma_or_mul_add(b, acc, x, cv);
    }
    acc
}

fn eval_estrin(b: &mut FunctionBuilder<'_>, ctx: LaneCtx, x: Value, coeffs: &[f64]) -> Value {
    let mut level: Vec<Value> = Vec::with_capacity(coeffs.len().div_ceil(2));
    let mut i = 0usize;
    while i < coeffs.len() {
        let c0 = ctx.fconst(b, coeffs[i]);
        if i + 1 < coeffs.len() {
            let c1 = ctx.fconst(b, coeffs[i + 1]);
            level.push(ctx.fma_or_mul_add(b, c1, x, c0));
        } else {
            level.push(c0);
        }
        i += 2;
    }
    let mut x_pow = x;
    while level.len() > 1 {
        x_pow = b.ins().fmul(x_pow, x_pow);
        let mut next: Vec<Value> = Vec::with_capacity(level.len().div_ceil(2));
        let mut j = 0usize;
        while j < level.len() {
            if j + 1 < level.len() {
                next.push(ctx.fma_or_mul_add(b, level[j + 1], x_pow, level[j]));
            } else {
                next.push(level[j]);
            }
            j += 2;
        }
        level = next;
    }
    level[0]
}

fn eval_poly(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    x: Value,
    coeffs: &[f64],
    scheme: PolyEvalScheme,
) -> Value {
    match scheme {
        PolyEvalScheme::Horner => eval_horner(b, ctx, x, coeffs),
        PolyEvalScheme::Estrin => eval_estrin(b, ctx, x, coeffs),
    }
}

/// Cody–Waite wide-domain `exp(x)` with split `2^k1 * 2^k2` subnormal scaling.
fn emit_exp_wide(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    x: Value,
    coeffs: &[f64],
    scheme: PolyEvalScheme,
) -> Value {
    let (lo_clamp, hi_clamp, ln2_hi, ln2_lo) = match ctx.float_kind {
        ApproxFloatKind::F64 => (
            -746.0_f64,
            710.0_f64,
            0.693_147_180_369_123_8_f64,
            1.908_214_929_270_587_7e-10_f64,
        ),
        ApproxFloatKind::F32 => (
            -104.0_f64,
            89.0_f64,
            0.693_145_751_953_125_f64,
            1.428_606_820_309_417_2e-6_f64,
        ),
    };
    let v_lo = ctx.fconst(b, lo_clamp);
    let v_hi = ctx.fconst(b, hi_clamp);
    let x1 = ctx.select_fcmp(b, FloatCC::GreaterThanOrEqual, x, v_lo, x, v_lo);
    let xc = ctx.select_fcmp(b, FloatCC::LessThanOrEqual, x1, v_hi, x1, v_hi);

    let inv_ln2 = ctx.fconst(b, core::f64::consts::LOG2_E);
    let scaled = b.ins().fmul(xc, inv_ln2);
    let (k_f, k_i) = ctx.round_nearest(b, scaled);

    let neg_ln2_hi = ctx.fconst(b, -ln2_hi);
    let neg_ln2_lo = ctx.fconst(b, -ln2_lo);
    let r1 = ctx.fma_or_mul_add(b, k_f, neg_ln2_hi, xc);
    let r = ctx.fma_or_mul_add(b, k_f, neg_ln2_lo, r1);

    let p = eval_poly(b, ctx, r, coeffs, scheme);
    let mut out = ctx.scale_pow2_split(b, p, k_i);
    let pos_inf = ctx.fconst(b, f64::INFINITY);
    let zero = ctx.fconst(b, 0.0);
    out = ctx.select_fcmp(b, FloatCC::GreaterThan, x, v_hi, pos_inf, out);
    ctx.select_fcmp(b, FloatCC::LessThan, x, v_lo, zero, out)
}

/// Cody–Waite quadrant-folded `sin(x)` / `cos(x)` over wide finite domains.
fn emit_trig_wide(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    is_cos: bool,
    x: Value,
    coeffs: &[f64],
    scheme: PolyEvalScheme,
) -> Value {
    let (hp_hi, hp_lo) = match ctx.float_kind {
        ApproxFloatKind::F64 => (1.570_796_326_734_125_6_f64, 6.077_100_506_506_192e-11_f64),
        ApproxFloatKind::F32 => (1.570_785_522_460_937_5_f64, 1.080_433_412_493_499_7e-5_f64),
    };
    let bound = ctx.fconst(
        b,
        if ctx.float_kind == ApproxFloatKind::F64 {
            1.0e6
        } else {
            1.0e4
        },
    );
    let neg_bound = ctx.fconst(
        b,
        if ctx.float_kind == ApproxFloatKind::F64 {
            -1.0e6
        } else {
            -1.0e4
        },
    );
    let x1 = ctx.select_fcmp(b, FloatCC::GreaterThanOrEqual, x, neg_bound, x, neg_bound);
    let xc = ctx.select_fcmp(b, FloatCC::LessThanOrEqual, x1, bound, x1, bound);

    let inv_hp = ctx.fconst(b, core::f64::consts::FRAC_2_PI);
    let q_in = b.ins().fmul(xc, inv_hp);
    let (q_f, q_i_raw) = ctx.round_nearest(b, q_in);

    let neg_hp_hi = ctx.fconst(b, -hp_hi);
    let neg_hp_lo = ctx.fconst(b, -hp_lo);
    let r1 = ctx.fma_or_mul_add(b, q_f, neg_hp_hi, xc);
    let r = ctx.fma_or_mul_add(b, q_f, neg_hp_lo, r1);

    let (sin_c, cos_c) = if is_cos {
        (SIN_TIERS[2].coeffs, coeffs)
    } else {
        (coeffs, COS_TIERS[2].coeffs)
    };
    let s_val = eval_poly(b, ctx, r, sin_c, scheme);
    let c_val = eval_poly(b, ctx, r, cos_c, scheme);

    let c_one = ctx.iconst(b, 1);
    let q_i = if is_cos {
        b.ins().iadd(q_i_raw, c_one)
    } else {
        q_i_raw
    };
    let c_zero = ctx.iconst(b, 0);
    let c_two = ctx.iconst(b, 2);
    let bit0 = b.ins().band(q_i, c_one);
    let bit1 = b.ins().band(q_i, c_two);

    let mag = ctx.select_icmp_float(b, IntCC::NotEqual, bit0, c_zero, c_val, s_val);
    let neg_mag = b.ins().fneg(mag);
    ctx.select_icmp_float(b, IntCC::NotEqual, bit1, c_zero, neg_mag, mag)
}

fn emit_tanh_wide(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    x: Value,
    coeffs: &[f64],
    scheme: PolyEvalScheme,
) -> Value {
    let ax = b.ins().fabs(x);
    let one = ctx.fconst(b, 1.0);
    let neg_two = ctx.fconst(b, -2.0);
    let poly_val = eval_poly(b, ctx, x, coeffs, scheme);

    let arg = b.ins().fmul(ax, neg_two);
    let e = emit_exp_wide(b, ctx, arg, EXP_TIERS[2].coeffs, scheme);
    let num = b.ins().fsub(one, e);
    let den = b.ins().fadd(one, e);
    let ratio = b.ins().fdiv(num, den);
    let signed_tail = ctx.copysign(b, ratio, x);

    ctx.select_fcmp(b, FloatCC::LessThanOrEqual, ax, one, poly_val, signed_tail)
}

fn emit_sigmoid_wide(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    x: Value,
    scheme: PolyEvalScheme,
) -> Value {
    let ax = b.ins().fabs(x);
    let neg_ax = b.ins().fneg(ax);
    let e = emit_exp_wide(b, ctx, neg_ax, EXP_TIERS[2].coeffs, scheme);
    let one = ctx.fconst(b, 1.0);
    let zero = ctx.fconst(b, 0.0);
    let den = b.ins().fadd(one, e);
    let pos_val = b.ins().fdiv(one, den);
    let neg_val = b.ins().fdiv(e, den);
    ctx.select_fcmp(b, FloatCC::GreaterThanOrEqual, x, zero, pos_val, neg_val)
}

fn emit_gelu_wide(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    x: Value,
    scheme: PolyEvalScheme,
) -> Value {
    let ten = ctx.fconst(b, 10.0);
    let neg_ten = ctx.fconst(b, -10.0);
    let x1 = ctx.select_fcmp(b, FloatCC::GreaterThanOrEqual, x, neg_ten, x, neg_ten);
    let xc = ctx.select_fcmp(b, FloatCC::LessThanOrEqual, x1, ten, x1, ten);

    let x2 = b.ins().fmul(xc, xc);
    let x3 = b.ins().fmul(x2, xc);
    let k = ctx.fconst(b, 0.044_715_f64);
    let inner = ctx.fma_or_mul_add(b, k, x3, xc);
    let s2pi = ctx.fconst(b, 0.797_884_560_802_865_4_f64);
    let u = b.ins().fmul(s2pi, inner);
    let th = emit_tanh_wide(b, ctx, u, TANH_TIERS[2].coeffs, scheme);

    let one = ctx.fconst(b, 1.0);
    let half = ctx.fconst(b, 0.5);
    let zero = ctx.fconst(b, 0.0);
    let half_x = b.ins().fmul(half, x);
    let one_plus_th = b.ins().fadd(one, th);
    let mid = b.ins().fmul(half_x, one_plus_th);
    let out = ctx.select_fcmp(b, FloatCC::GreaterThan, x, ten, x, mid);
    ctx.select_fcmp(b, FloatCC::LessThan, x, neg_ten, zero, out)
}

/// Compact lowering config for [`build_remez_poly_ir`].
#[derive(Clone, Copy)]
pub(crate) struct RemezIrCfg {
    pub(crate) math_func: RemezFuncKind,
    pub(crate) float_kind: ApproxFloatKind,
    pub(crate) elide_range_reduction: bool,
    pub(crate) scheme: PolyEvalScheme,
    pub(crate) use_fma: bool,
}

/// Lowers a validated `ApproxMathOp::RemezPoly` into native 128-bit Cranelift
/// SIMD + scalar remainder epilogue IR with branchless IEEE special-value fixup.
pub(crate) fn build_remez_poly_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    cfg: RemezIrCfg,
    coeffs_bits: &[u64],
) {
    let coeffs: Vec<f64> = coeffs_bits.iter().map(|&b| f64::from_bits(b)).collect();
    emit_unary_simd_loop(
        func,
        target_cfg,
        cfg.float_kind,
        cfg.use_fma,
        |b, ctx, x, _, _| {
            let raw = if cfg.elide_range_reduction {
                eval_poly(b, ctx, x, &coeffs, cfg.scheme)
            } else {
                match cfg.math_func {
                    RemezFuncKind::Exp => emit_exp_wide(b, ctx, x, &coeffs, cfg.scheme),
                    RemezFuncKind::Sin => emit_trig_wide(b, ctx, false, x, &coeffs, cfg.scheme),
                    RemezFuncKind::Cos => emit_trig_wide(b, ctx, true, x, &coeffs, cfg.scheme),
                    RemezFuncKind::Tanh => emit_tanh_wide(b, ctx, x, &coeffs, cfg.scheme),
                    RemezFuncKind::Sigmoid => emit_sigmoid_wide(b, ctx, x, cfg.scheme),
                    RemezFuncKind::Gelu => emit_gelu_wide(b, ctx, x, cfg.scheme),
                }
            };
            apply_elementary_specials(b, ctx, cfg.math_func, x, raw)
        },
    );
}
