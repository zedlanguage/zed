//! Shared Cranelift scalar + 128-bit SIMD (`F64X2`/`F32X4`) IR primitives,
//! unaligned vector loop driver, SSE2 magic-adder rounding, and branchless IEEE
//! special-value fixups (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, Function, InstBuilder, MachMemFlags, Signature, Type, Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::types::{ApproxFloatKind, RemezFuncKind};

pub(crate) fn init_approx_sig(sig: &mut Signature, ptr_ty: Type) {
    sig.params.clear();
    sig.returns.clear();
    for _ in 0..4 {
        sig.params.push(AbiParam::new(ptr_ty));
    }
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
}

#[inline]
pub(crate) const fn approx_unaligned_mem() -> MachMemFlags {
    MachMemFlags::new().with_notrap()
}

/// Unified scalar / 128-bit SIMD lane descriptor passed into IR expression builders.
#[derive(Clone, Copy)]
pub(crate) struct LaneCtx {
    pub(crate) float_kind: ApproxFloatKind,
    pub(crate) is_vec: bool,
    pub(crate) use_fma: bool,
    pub(crate) f_ty: Type,
    pub(crate) i_ty: Type,
}

impl LaneCtx {
    pub(crate) const fn new(float_kind: ApproxFloatKind, is_vec: bool, use_fma: bool) -> Self {
        let (f_ty, i_ty) = match (float_kind, is_vec) {
            (ApproxFloatKind::F64, false) => (types::F64, types::I64),
            (ApproxFloatKind::F64, true) => (types::F64X2, types::I64X2),
            (ApproxFloatKind::F32, false) => (types::F32, types::I32),
            (ApproxFloatKind::F32, true) => (types::F32X4, types::I32X4),
        };
        Self {
            float_kind,
            is_vec,
            use_fma,
            f_ty,
            i_ty,
        }
    }

    pub(crate) fn fconst(self, b: &mut FunctionBuilder<'_>, val: f64) -> Value {
        let scalar = match self.float_kind {
            ApproxFloatKind::F64 => b.ins().f64const(val),
            ApproxFloatKind::F32 => b.ins().f32const(val as f32),
        };
        if self.is_vec {
            b.ins().splat(self.f_ty, scalar)
        } else {
            scalar
        }
    }

    pub(crate) fn iconst(self, b: &mut FunctionBuilder<'_>, val: u64) -> Value {
        let scalar = match self.float_kind {
            ApproxFloatKind::F64 => b.ins().iconst(types::I64, val as i64),
            ApproxFloatKind::F32 => b.ins().iconst(types::I32, i64::from(val as i32)),
        };
        if self.is_vec {
            b.ins().splat(self.i_ty, scalar)
        } else {
            scalar
        }
    }

    pub(crate) fn fma_or_mul_add(
        self,
        b: &mut FunctionBuilder<'_>,
        a: Value,
        x: Value,
        c: Value,
    ) -> Value {
        if self.use_fma {
            b.ins().fma(a, x, c)
        } else {
            let p = b.ins().fmul(a, x);
            b.ins().fadd(p, c)
        }
    }

    pub(crate) fn to_int_bits(self, b: &mut FunctionBuilder<'_>, v: Value) -> Value {
        b.ins().bitcast(self.i_ty, MachMemFlags::new(), v)
    }

    pub(crate) fn to_float_bits(self, b: &mut FunctionBuilder<'_>, v: Value) -> Value {
        b.ins().bitcast(self.f_ty, MachMemFlags::new(), v)
    }

    /// Portable scalar + SIMD `copysign(mag, sign_src)` using bitwise masking
    /// (works uniformly on baseline SSE2, AVX2, AArch64, and Wasm-SIMD128).
    pub(crate) fn copysign(
        self,
        b: &mut FunctionBuilder<'_>,
        mag: Value,
        sign_src: Value,
    ) -> Value {
        let (sign_mask, mag_mask) = match self.float_kind {
            ApproxFloatKind::F64 => (0x8000_0000_0000_0000_u64, 0x7fff_ffff_ffff_ffff_u64),
            ApproxFloatKind::F32 => (0x8000_0000_u64, 0x7fff_ffff_u64),
        };
        let v_sm = self.iconst(b, sign_mask);
        let v_mm = self.iconst(b, mag_mask);
        let mag_b = self.to_int_bits(b, mag);
        let sign_b = self.to_int_bits(b, sign_src);
        let lo = b.ins().band(mag_b, v_mm);
        let hi = b.ins().band(sign_b, v_sm);
        let combined = b.ins().bor(lo, hi);
        self.to_float_bits(b, combined)
    }

    pub(crate) fn select_fcmp(
        self,
        b: &mut FunctionBuilder<'_>,
        cc: FloatCC,
        lhs: Value,
        rhs: Value,
        t_val: Value,
        f_val: Value,
    ) -> Value {
        let cond = b.ins().fcmp(cc, lhs, rhs);
        if self.is_vec {
            let mv = b.ins().bitcast(self.f_ty, MachMemFlags::new(), cond);
            b.ins().bitselect(mv, t_val, f_val)
        } else {
            b.ins().select(cond, t_val, f_val)
        }
    }

    pub(crate) fn select_fcmp_int(
        self,
        b: &mut FunctionBuilder<'_>,
        cc: FloatCC,
        lhs: Value,
        rhs: Value,
        t_val: Value,
        f_val: Value,
    ) -> Value {
        let cond = b.ins().fcmp(cc, lhs, rhs);
        if self.is_vec {
            b.ins().bitselect(cond, t_val, f_val)
        } else {
            b.ins().select(cond, t_val, f_val)
        }
    }

    pub(crate) fn select_icmp_float(
        self,
        b: &mut FunctionBuilder<'_>,
        cc: IntCC,
        lhs: Value,
        rhs: Value,
        t_val: Value,
        f_val: Value,
    ) -> Value {
        let cond = b.ins().icmp(cc, lhs, rhs);
        if self.is_vec {
            let mv = b.ins().bitcast(self.f_ty, MachMemFlags::new(), cond);
            b.ins().bitselect(mv, t_val, f_val)
        } else {
            b.ins().select(cond, t_val, f_val)
        }
    }

    pub(crate) fn select_icmp_int(
        self,
        b: &mut FunctionBuilder<'_>,
        cc: IntCC,
        lhs: Value,
        rhs: Value,
        t_val: Value,
        f_val: Value,
    ) -> Value {
        let cond = b.ins().icmp(cc, lhs, rhs);
        if self.is_vec {
            b.ins().bitselect(cond, t_val, f_val)
        } else {
            b.ins().select(cond, t_val, f_val)
        }
    }

    /// Rounds finite `y` (`|y| < 2^51` f64 / `< 2^22` f32) to nearest integer via
    /// the pure-SSE2 magic-adder identity, returning `(k_float, k_int)`.
    pub(crate) fn round_nearest(self, b: &mut FunctionBuilder<'_>, y: Value) -> (Value, Value) {
        let (magic_f, magic_bits) = match self.float_kind {
            ApproxFloatKind::F64 => (6_755_399_441_055_744.0_f64, 0x4338_0000_0000_0000_u64),
            ApproxFloatKind::F32 => (12_582_912.0_f64, 0x4b40_0000_u64),
        };
        let v_magic = self.fconst(b, magic_f);
        let z = b.ins().fadd(y, v_magic);
        let k_f = b.ins().fsub(z, v_magic);
        let z_i = self.to_int_bits(b, z);
        let m_i = self.iconst(b, magic_bits);
        let k_i = b.ins().isub(z_i, m_i);
        (k_f, k_i)
    }

    /// Scales `val` by exact `2^k` using split `2^k1 * 2^k2` (`k1 + k2 == k`) so
    /// subnormal outputs survive without premature intermediate underflow.
    pub(crate) fn scale_pow2_split(
        self,
        b: &mut FunctionBuilder<'_>,
        val: Value,
        k_i: Value,
    ) -> Value {
        let (bias_add, half_bias, exp_bias, mant_bits) = match self.float_kind {
            ApproxFloatKind::F64 => (2048u64, 1024u64, 1023u64, 52i64),
            ApproxFloatKind::F32 => (256u64, 128u64, 127u64, 23i64),
        };
        let one_s = b.ins().iconst(types::I32, 1);
        let m_s = b.ins().iconst(types::I32, mant_bits);
        let c_bias_add = self.iconst(b, bias_add);
        let c_half = self.iconst(b, half_bias);
        let c_exp = self.iconst(b, exp_bias);

        let k_pos = b.ins().iadd(k_i, c_bias_add);
        let k1_off = b.ins().ushr(k_pos, one_s);
        let k1 = b.ins().isub(k1_off, c_half);
        let k2 = b.ins().isub(k_i, k1);

        let e1 = b.ins().iadd(k1, c_exp);
        let e2 = b.ins().iadd(k2, c_exp);
        let sh1 = b.ins().ishl(e1, m_s);
        let sh2 = b.ins().ishl(e2, m_s);
        let s1 = self.to_float_bits(b, sh1);
        let s2 = self.to_float_bits(b, sh2);
        let p1 = b.ins().fmul(val, s1);
        b.ins().fmul(p1, s2)
    }
}

/// Applies branchless IEEE 754 special-value semantics (`±0`, `±∞`, `NaN`) for
/// `Exp`, `Sin`, `Cos`, `Tanh`, `Sigmoid`, and `Gelu`.
pub(crate) fn apply_elementary_specials(
    b: &mut FunctionBuilder<'_>,
    ctx: LaneCtx,
    func: RemezFuncKind,
    x: Value,
    approx: Value,
) -> Value {
    let pos_inf = ctx.fconst(b, f64::INFINITY);
    let neg_inf = ctx.fconst(b, f64::NEG_INFINITY);
    let qnan = ctx.fconst(b, f64::NAN);
    let zero = ctx.fconst(b, 0.0);
    let one = ctx.fconst(b, 1.0);
    let neg_one = ctx.fconst(b, -1.0);

    let mut out = approx;
    match func {
        RemezFuncKind::Exp => {
            out = ctx.select_fcmp(b, FloatCC::Equal, x, pos_inf, pos_inf, out);
            out = ctx.select_fcmp(b, FloatCC::Equal, x, neg_inf, zero, out);
        }
        RemezFuncKind::Sin => {
            out = ctx.select_fcmp(b, FloatCC::Equal, x, zero, x, out);
            let ax = b.ins().fabs(x);
            out = ctx.select_fcmp(b, FloatCC::Equal, ax, pos_inf, qnan, out);
        }
        RemezFuncKind::Cos => {
            let ax = b.ins().fabs(x);
            out = ctx.select_fcmp(b, FloatCC::Equal, ax, pos_inf, qnan, out);
        }
        RemezFuncKind::Tanh => {
            out = ctx.select_fcmp(b, FloatCC::Equal, x, zero, x, out);
            out = ctx.select_fcmp(b, FloatCC::Equal, x, pos_inf, one, out);
            out = ctx.select_fcmp(b, FloatCC::Equal, x, neg_inf, neg_one, out);
        }
        RemezFuncKind::Sigmoid => {
            out = ctx.select_fcmp(b, FloatCC::Equal, x, pos_inf, one, out);
            out = ctx.select_fcmp(b, FloatCC::Equal, x, neg_inf, zero, out);
        }
        RemezFuncKind::Gelu => {
            out = ctx.select_fcmp(b, FloatCC::Equal, x, zero, x, out);
            out = ctx.select_fcmp(b, FloatCC::Equal, x, pos_inf, pos_inf, out);
            out = ctx.select_fcmp(b, FloatCC::Equal, x, neg_inf, zero, out);
        }
    }
    ctx.select_fcmp(b, FloatCC::Unordered, x, x, qnan, out)
}

pub(crate) fn ptr_offset_float(
    b: &mut FunctionBuilder<'_>,
    base: Value,
    idx: Value,
    float_kind: ApproxFloatKind,
) -> Value {
    let off = b.ins().ishl_imm_s(idx, float_kind.log2_bytes());
    b.ins().iadd(base, off)
}

/// Emits a native 128-bit SIMD main loop (strictly unaligned `simd_unaligned_mem()`)
/// plus scalar remainder epilogue for any unary float kernel
/// `(in0: *const F, in1: *const u8, out0: *mut F, _out1, len: i64, arg1: i64) -> 0`.
pub(crate) fn emit_unary_simd_loop<F>(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    float_kind: ApproxFloatKind,
    use_fma: bool,
    mut emit_lane: F,
) where
    F: FnMut(&mut FunctionBuilder<'_>, LaneCtx, Value, Value, Value) -> Value,
{
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let src = b.block_params(entry)[0];
    let aux_ptr = b.block_params(entry)[1];
    let dst = b.block_params(entry)[2];
    let len = b.block_params(entry)[4];
    let aux_arg = b.block_params(entry)[5];

    let v_ctx = LaneCtx::new(float_kind, true, use_fma);
    let s_ctx = LaneCtx::new(float_kind, false, use_fma);
    let lanes = float_kind.lanes_128();

    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    let vec_body = b.create_block();
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();
    let exit = b.create_block();

    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(vec_hdr, &[zero.into()]);

    b.switch_to_block(vec_hdr);
    let iv = b.block_params(vec_hdr)[0];
    let next_v = b.ins().iadd_imm_s(iv, lanes);
    let has_v = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_v, len);
    b.ins().brif(has_v, vec_body, &[], tail_hdr, &[iv.into()]);

    b.switch_to_block(vec_body);
    let p_in = ptr_offset_float(&mut b, src, iv, float_kind);
    let p_out = ptr_offset_float(&mut b, dst, iv, float_kind);
    let vx = b.ins().load(v_ctx.f_ty, approx_unaligned_mem(), p_in, 0);
    let vy = emit_lane(&mut b, v_ctx, vx, aux_ptr, aux_arg);
    b.ins().store(approx_unaligned_mem(), vy, p_out, 0);
    b.ins().jump(vec_hdr, &[next_v.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(has_t, tail_body, &[], exit, &[]);

    b.switch_to_block(tail_body);
    let p_in_t = ptr_offset_float(&mut b, src, it, float_kind);
    let p_out_t = ptr_offset_float(&mut b, dst, it, float_kind);
    let sx = b.ins().load(s_ctx.f_ty, MachMemFlags::trusted(), p_in_t, 0);
    let sy = emit_lane(&mut b, s_ctx, sx, aux_ptr, aux_arg);
    b.ins().store(MachMemFlags::trusted(), sy, p_out_t, 0);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next_t.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
