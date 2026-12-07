//! Native Cranelift 128-bit SIMD (`F64X2`/`F32X4`) piecewise-linear (PWL) LUT
//! and Newton–Raphson `Rcp` / `Rsqrt` / `Sqrt` IR builders with subnormal
//! prescaling and branchless IEEE special-value fixup (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::FunctionBuilder;

use super::ir_common::{LaneCtx, apply_elementary_specials, emit_unary_simd_loop};
use super::model::PwlTable;
use super::types::{ApproxFloatKind, NewtonFuncKind, NewtonStrategy, RemezFuncKind};

fn load_pwl_pair_scalar(
    b: &mut FunctionBuilder<'_>,
    table_ptr: Value,
    idx_i64: Value,
    float_kind: ApproxFloatKind,
) -> (Value, Value) {
    let s_ty = match float_kind {
        ApproxFloatKind::F64 => types::F64,
        ApproxFloatKind::F32 => types::F32,
    };
    let elem_bytes = if float_kind == ApproxFloatKind::F64 {
        8i32
    } else {
        4i32
    };
    let shift = float_kind.log2_bytes() + 1;
    let byte_off = b.ins().ishl_imm_s(idx_i64, shift);
    let p = b.ins().iadd(table_ptr, byte_off);
    let y0 = b.ins().load(s_ty, MachMemFlags::trusted(), p, 0);
    let dy = b.ins().load(s_ty, MachMemFlags::trusted(), p, elem_bytes);
    (y0, dy)
}

fn gather_pwl_pairs(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    table_ptr: Value,
    k_i: Value,
) -> (Value, Value) {
    if !ctx.is_vec {
        let idx64 = match ctx.float_kind {
            ApproxFloatKind::F64 => k_i,
            ApproxFloatKind::F32 => b.ins().uextend(types::I64, k_i),
        };
        return load_pwl_pair_scalar(b, table_ptr, idx64, ctx.float_kind);
    }
    let lanes = ctx.float_kind.lanes_128() as u8;
    let mut v_y0 = ctx.fconst(b, 0.0);
    let mut v_dy = ctx.fconst(b, 0.0);
    for lane in 0..lanes {
        let raw_idx = b.ins().extractlane(k_i, lane);
        let idx64 = match ctx.float_kind {
            ApproxFloatKind::F64 => raw_idx,
            ApproxFloatKind::F32 => b.ins().uextend(types::I64, raw_idx),
        };
        let (y0, dy) = load_pwl_pair_scalar(b, table_ptr, idx64, ctx.float_kind);
        v_y0 = b.ins().insertlane(v_y0, y0, lane);
        v_dy = b.ins().insertlane(v_dy, dy, lane);
    }
    (v_y0, v_dy)
}

fn emit_pwl_lane(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    math_func: RemezFuncKind,
    x: Value,
    table_ptr: Value,
    table: &PwlTable,
) -> Value {
    let (lo_hi, lo_lo) = match ctx.float_kind {
        ApproxFloatKind::F32 => {
            let hi = f64::from(table.lo as f32);
            let lo = f64::from((table.lo - hi) as f32);
            (hi, lo)
        }
        ApproxFloatKind::F64 => (table.lo, 0.0),
    };
    let v_lo_hi = ctx.fconst(b, lo_hi);
    let v_inv = ctx.fconst(b, table.inv_step);
    let zero_f = ctx.fconst(b, 0.0);
    let one_f = ctx.fconst(b, 1.0);
    let v_max_t = ctx.fconst(b, f64::from(table.segments));
    let v_max_idx_f = ctx.fconst(b, f64::from(table.segments - 1));
    let zero_i = ctx.iconst(b, 0);
    let one_i = ctx.iconst(b, 1);
    let max_i = ctx.iconst(b, u64::from(table.segments - 1));

    let dx_hi = b.ins().fsub(x, v_lo_hi);
    let dx = if lo_lo != 0.0 {
        let v_lo_lo = ctx.fconst(b, lo_lo);
        b.ins().fsub(dx_hi, v_lo_lo)
    } else {
        dx_hi
    };
    let raw_t = b.ins().fmul(dx, v_inv);
    let t0 = ctx.select_fcmp(b, FloatCC::GreaterThanOrEqual, raw_t, zero_f, raw_t, zero_f);
    let t = ctx.select_fcmp(b, FloatCC::LessThanOrEqual, t0, v_max_t, t0, v_max_t);

    let (r_f, r_i) = ctx.round_nearest(b, t);
    let r_f_m1 = b.ins().fsub(r_f, one_f);
    let r_i_m1 = b.ins().isub(r_i, one_i);
    let fl_f = ctx.select_fcmp(b, FloatCC::GreaterThan, r_f, t, r_f_m1, r_f);
    let fl_i = ctx.select_fcmp_int(b, FloatCC::GreaterThan, r_f, t, r_i_m1, r_i);
    let idx_f = ctx.select_fcmp(
        b,
        FloatCC::GreaterThan,
        fl_f,
        v_max_idx_f,
        v_max_idx_f,
        fl_f,
    );
    let idx0 = ctx.select_icmp_int(b, IntCC::SignedLessThan, fl_i, zero_i, zero_i, fl_i);
    let idx = ctx.select_icmp_int(b, IntCC::SignedGreaterThan, idx0, max_i, max_i, idx0);
    let frac = b.ins().fsub(t, idx_f);

    let (y0, dy) = gather_pwl_pairs(b, ctx, table_ptr, idx);
    let interp = ctx.fma_or_mul_add(b, dy, frac, y0);
    apply_elementary_specials(b, ctx, math_func, x, interp)
}

/// Lowers a validated `ApproxMathOp::PwlLut` into 128-bit SIMD coordinate
/// mapping, bounds-clamped LUT lookup, FMA interpolation, and IEEE special fixup.
pub(crate) fn build_pwl_lut_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    math_func: RemezFuncKind,
    float_kind: ApproxFloatKind,
    table: &PwlTable,
    use_fma: bool,
) {
    emit_unary_simd_loop(
        func,
        target_cfg,
        float_kind,
        use_fma,
        |b, ctx, x, table_ptr, _| emit_pwl_lane(b, ctx, math_func, x, table_ptr, table),
    );
}

fn prescale_positive(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    val: Value,
    in_scale: (f64, f64),
    out_scale: (f64, f64),
) -> (Value, Value) {
    let (sm, lg) = match ctx.float_kind {
        ApproxFloatKind::F64 => (2.0_f64.powi(-900), 2.0_f64.powi(900)),
        ApproxFloatKind::F32 => (2.0_f64.powi(-100), 2.0_f64.powi(100)),
    };
    let one = ctx.fconst(b, 1.0);
    let zero = ctx.fconst(b, 0.0);
    let pos_inf = ctx.fconst(b, f64::INFINITY);
    let v_sm = ctx.fconst(b, sm);
    let v_lg = ctx.fconst(b, lg);
    let c_in_up = ctx.fconst(b, in_scale.0);
    let c_in_dn = ctx.fconst(b, in_scale.1);
    let c_out_up = ctx.fconst(b, out_scale.0);
    let c_out_dn = ctx.fconst(b, out_scale.1);

    let s_in0 = ctx.select_fcmp(b, FloatCC::LessThan, val, v_sm, c_in_up, one);
    let s_in = ctx.select_fcmp(b, FloatCC::GreaterThan, val, v_lg, c_in_dn, s_in0);
    let s_out0 = ctx.select_fcmp(b, FloatCC::LessThan, val, v_sm, c_out_up, one);
    let s_out = ctx.select_fcmp(b, FloatCC::GreaterThan, val, v_lg, c_out_dn, s_out0);

    let raw = b.ins().fmul(val, s_in);
    let xs0 = ctx.select_fcmp(b, FloatCC::GreaterThan, raw, zero, raw, one);
    let xs = ctx.select_fcmp(b, FloatCC::LessThan, xs0, pos_inf, xs0, one);
    (xs, s_out)
}

fn emit_rcp_seed(b: &mut FunctionBuilder<'_>, ctx: LaneCtx, xs: Value) -> Value {
    let (mant_mask, exp_shift, bias, two_bias) = match ctx.float_kind {
        ApproxFloatKind::F64 => (0x000f_ffff_ffff_ffff_u64, 52i64, 1023u64, 2046u64),
        ApproxFloatKind::F32 => (0x007f_ffff_u64, 23i64, 127u64, 254u64),
    };
    let shift_s = b.ins().iconst(types::I32, exp_shift);
    let bits = ctx.to_int_bits(b, xs);
    let exp_b = b.ins().ushr(bits, shift_s);
    let c_two_bias = ctx.iconst(b, two_bias);
    let inv_exp = b.ins().isub(c_two_bias, exp_b);
    let inv_bits = b.ins().ishl(inv_exp, shift_s);
    let inv_pow2 = ctx.to_float_bits(b, inv_bits);

    let c_mask = ctx.iconst(b, mant_mask);
    let c_bias = ctx.iconst(b, bias << (exp_shift as u64));
    let frac_bits = b.ins().band(bits, c_mask);
    let m_bits = b.ins().bor(frac_bits, c_bias);
    let m = ctx.to_float_bits(b, m_bits);

    let c2 = ctx.fconst(b, 0.323_232_323_232_323_54);
    let c1 = ctx.fconst(b, -1.454_545_454_545_455_7);
    let c0 = ctx.fconst(b, 2.121_212_121_212_122);
    let p1 = ctx.fma_or_mul_add(b, c2, m, c1);
    let y_m = ctx.fma_or_mul_add(b, p1, m, c0);
    b.ins().fmul(y_m, inv_pow2)
}

fn emit_rcp_lane(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    x: Value,
    strategy: NewtonStrategy,
) -> Value {
    let one = ctx.fconst(b, 1.0);
    let iterations = match strategy {
        NewtonStrategy::ExactIeeeFallback => return b.ins().fdiv(one, x),
        NewtonStrategy::Refined { iterations } => iterations,
    };
    let (up, dn) = match ctx.float_kind {
        ApproxFloatKind::F64 => (2.0_f64.powi(64), 2.0_f64.powi(-64)),
        ApproxFloatKind::F32 => (2.0_f64.powi(32), 2.0_f64.powi(-32)),
    };
    let ax = b.ins().fabs(x);
    let (xs, s_out) = prescale_positive(b, ctx, ax, (up, dn), (up, dn));
    let mut y = emit_rcp_seed(b, ctx, xs);

    let two = ctx.fconst(b, 2.0);
    let neg_xs = b.ins().fneg(xs);
    for _ in 0..iterations {
        let err = ctx.fma_or_mul_add(b, neg_xs, y, two);
        y = b.ins().fmul(y, err);
    }

    let zero = ctx.fconst(b, 0.0);
    let pos_inf = ctx.fconst(b, f64::INFINITY);
    let qnan = ctx.fconst(b, f64::NAN);
    let scaled = b.ins().fmul(y, s_out);
    let signed_inf = ctx.copysign(b, pos_inf, x);
    let signed_zero = ctx.copysign(b, zero, x);
    let mut out = ctx.copysign(b, scaled, x);
    out = ctx.select_fcmp(b, FloatCC::Equal, x, zero, signed_inf, out);
    out = ctx.select_fcmp(b, FloatCC::Equal, ax, pos_inf, signed_zero, out);
    ctx.select_fcmp(b, FloatCC::Unordered, x, x, qnan, out)
}

fn emit_rsqrt_or_sqrt_lane(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    is_sqrt: bool,
    x: Value,
    strategy: NewtonStrategy,
) -> Value {
    let one = ctx.fconst(b, 1.0);
    let iterations = match strategy {
        NewtonStrategy::ExactIeeeFallback => {
            let sq = b.ins().sqrt(x);
            return if is_sqrt { sq } else { b.ins().fdiv(one, sq) };
        }
        NewtonStrategy::Refined { iterations } => iterations,
    };
    let (up_in, dn_in, up_out, dn_out, magic) = match ctx.float_kind {
        ApproxFloatKind::F64 => (
            2.0_f64.powi(64),
            2.0_f64.powi(-64),
            2.0_f64.powi(32),
            2.0_f64.powi(-32),
            0x5fe6_eb50_c7b5_37a9_u64,
        ),
        ApproxFloatKind::F32 => (
            2.0_f64.powi(32),
            2.0_f64.powi(-32),
            2.0_f64.powi(16),
            2.0_f64.powi(-16),
            0x5f37_5a86_u64,
        ),
    };
    let out_sc = if is_sqrt {
        (dn_out, up_out)
    } else {
        (up_out, dn_out)
    };
    let (xs, s_out) = prescale_positive(b, ctx, x, (up_in, dn_in), out_sc);

    let one_s = b.ins().iconst(types::I32, 1);
    let xs_bits = ctx.to_int_bits(b, xs);
    let half_bits = b.ins().ushr(xs_bits, one_s);
    let c_magic = ctx.iconst(b, magic);
    let seed_bits = b.ins().isub(c_magic, half_bits);
    let mut y = ctx.to_float_bits(b, seed_bits);

    let half = ctx.fconst(b, 0.5);
    let half_x = b.ins().fmul(half, xs);
    let neg_half_x = b.ins().fneg(half_x);
    let three_halves = ctx.fconst(b, 1.5);
    for _ in 0..iterations {
        let yy = b.ins().fmul(y, y);
        let term = ctx.fma_or_mul_add(b, neg_half_x, yy, three_halves);
        y = b.ins().fmul(y, term);
    }

    let zero = ctx.fconst(b, 0.0);
    let pos_inf = ctx.fconst(b, f64::INFINITY);
    let qnan = ctx.fconst(b, f64::NAN);
    let core_val = if is_sqrt { b.ins().fmul(xs, y) } else { y };
    let mut out = b.ins().fmul(core_val, s_out);
    if is_sqrt {
        out = ctx.select_fcmp(b, FloatCC::Equal, x, zero, x, out);
        out = ctx.select_fcmp(b, FloatCC::Equal, x, pos_inf, pos_inf, out);
    } else {
        let signed_inf = ctx.copysign(b, pos_inf, x);
        out = ctx.select_fcmp(b, FloatCC::Equal, x, zero, signed_inf, out);
        out = ctx.select_fcmp(b, FloatCC::Equal, x, pos_inf, zero, out);
    }
    out = ctx.select_fcmp(b, FloatCC::LessThan, x, zero, qnan, out);
    ctx.select_fcmp(b, FloatCC::Unordered, x, x, qnan, out)
}

/// Lowers a validated `ApproxMathOp::NewtonRefine` into 128-bit SIMD seed +
/// `0/1/2` Newton–Raphson refinement (or native IEEE `fdiv`/`sqrt` fallback).
pub(crate) fn build_newton_refine_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    newton_func: NewtonFuncKind,
    float_kind: ApproxFloatKind,
    strategy: NewtonStrategy,
    use_fma: bool,
) {
    emit_unary_simd_loop(
        func,
        target_cfg,
        float_kind,
        use_fma,
        |b, ctx, x, _, _| match newton_func {
            NewtonFuncKind::Rcp => emit_rcp_lane(b, ctx, x, strategy),
            NewtonFuncKind::Rsqrt => emit_rsqrt_or_sqrt_lane(b, ctx, false, x, strategy),
            NewtonFuncKind::Sqrt => emit_rsqrt_or_sqrt_lane(b, ctx, true, x, strategy),
        },
    );
}
