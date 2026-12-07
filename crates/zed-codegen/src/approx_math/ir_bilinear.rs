//! Native Cranelift SSA IR builders for `BilinearCert`-verified exact-ring
//! (`GaussComplexI64`, `DeGrooteQuatI64`, `Karatsuba2LimbI64`,
//! `StrassenWinograd2x2I64`) and `@approx` float (`StrassenWinograd2x2F64`,
//! `StrassenWinograd2x2F32`) multiplication kernels (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, MachMemFlags, Type, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::types::BilinearKernelKind;

fn load_elem(b: &mut FunctionBuilder<'_>, ty: Type, base: Value, off: i32) -> Value {
    b.ins().load(ty, MachMemFlags::trusted(), base, off)
}

fn store_elem(b: &mut FunctionBuilder<'_>, val: Value, base: Value, off: i32) {
    b.ins().store(MachMemFlags::trusted(), val, base, off);
}

fn emit_gauss_complex_i64_body(b: &mut FunctionBuilder<'_>, pa: Value, pb: Value, po: Value) {
    let a0 = load_elem(b, types::I64, pa, 0);
    let a1 = load_elem(b, types::I64, pa, 8);
    let b0 = load_elem(b, types::I64, pb, 0);
    let b1 = load_elem(b, types::I64, pb, 8);

    // 3 multiplications (matching GaussComplex3Mul BilinearCert).
    let p0 = b.ins().imul(a0, b0);
    let p1 = b.ins().imul(a1, b1);
    let sa = b.ins().iadd(a0, a1);
    let sb = b.ins().iadd(b0, b1);
    let p2 = b.ins().imul(sa, sb);

    let re = b.ins().isub(p0, p1);
    let p01 = b.ins().iadd(p0, p1);
    let im = b.ins().isub(p2, p01);
    store_elem(b, re, po, 0);
    store_elem(b, im, po, 8);
}

fn emit_karatsuba_2limb_i64_body(b: &mut FunctionBuilder<'_>, pa: Value, pb: Value, po: Value) {
    let a0 = load_elem(b, types::I64, pa, 0);
    let a1 = load_elem(b, types::I64, pa, 8);
    let b0 = load_elem(b, types::I64, pb, 0);
    let b1 = load_elem(b, types::I64, pb, 8);

    // 3 multiplications (matching Karatsuba2Limb BilinearCert).
    let p0 = b.ins().imul(a0, b0);
    let p1 = b.ins().imul(a1, b1);
    let sa = b.ins().iadd(a0, a1);
    let sb = b.ins().iadd(b0, b1);
    let p2 = b.ins().imul(sa, sb);

    let p01 = b.ins().iadd(p0, p1);
    let c1 = b.ins().isub(p2, p01);
    store_elem(b, p0, po, 0);
    store_elem(b, c1, po, 8);
    store_elem(b, p1, po, 16);
}

fn iadd_imul(b: &mut FunctionBuilder<'_>, a0: Value, a1: Value, b0: Value, b1: Value) -> Value {
    let sa = b.ins().iadd(a0, a1);
    let sb = b.ins().iadd(b0, b1);
    b.ins().imul(sa, sb)
}

fn isub_isub_imul(
    b: &mut FunctionBuilder<'_>,
    a0: Value,
    a1: Value,
    b0: Value,
    b1: Value,
) -> Value {
    let sa = b.ins().isub(a0, a1);
    let sb = b.ins().isub(b0, b1);
    b.ins().imul(sa, sb)
}

fn isub_iadd_imul(
    b: &mut FunctionBuilder<'_>,
    a0: Value,
    a1: Value,
    b0: Value,
    b1: Value,
) -> Value {
    let sa = b.ins().isub(a0, a1);
    let sb = b.ins().iadd(b0, b1);
    b.ins().imul(sa, sb)
}

fn iadd_isub_imul(
    b: &mut FunctionBuilder<'_>,
    a0: Value,
    a1: Value,
    b0: Value,
    b1: Value,
) -> Value {
    let sa = b.ins().iadd(a0, a1);
    let sb = b.ins().isub(b0, b1);
    b.ins().imul(sa, sb)
}

/// Overflow-free exact floor `(x + y) / 2` in signed 64-bit two's complement
/// (`(x & y) + ((x ^ y) >> 1)`, Hacker's Delight 2-5).
fn emit_half_sum_i64(b: &mut FunctionBuilder<'_>, x: Value, y: Value) -> Value {
    let both = b.ins().band(x, y);
    let diff = b.ins().bxor(x, y);
    let half_diff = b.ins().sshr_imm_s(diff, 1);
    b.ins().iadd(both, half_diff)
}

/// Overflow-free exact floor `(x - y) / 2` in signed 64-bit two's complement
/// (`((x >> 1) - (y >> 1)) + (((x & 1) - (y & 1)) >> 1)`).
fn emit_half_diff_i64(b: &mut FunctionBuilder<'_>, x: Value, y: Value) -> Value {
    let qx = b.ins().sshr_imm_s(x, 1);
    let qy = b.ins().sshr_imm_s(y, 1);
    let qdiff = b.ins().isub(qx, qy);
    let rx = b.ins().band_imm_s(x, 1);
    let ry = b.ins().band_imm_s(y, 1);
    let rdiff = b.ins().isub(rx, ry);
    let rcorr = b.ins().sshr_imm_s(rdiff, 1);
    b.ins().iadd(qdiff, rcorr)
}

fn emit_de_groote_quat_i64_body(b: &mut FunctionBuilder<'_>, pa: Value, pb: Value, po: Value) {
    let a0 = load_elem(b, types::I64, pa, 0);
    let a1 = load_elem(b, types::I64, pa, 8);
    let a2 = load_elem(b, types::I64, pa, 16);
    let a3 = load_elem(b, types::I64, pa, 24);
    let b0 = load_elem(b, types::I64, pb, 0);
    let b1 = load_elem(b, types::I64, pb, 8);
    let b2 = load_elem(b, types::I64, pb, 16);
    let b3 = load_elem(b, types::I64, pb, 24);

    // 8 multiplications + overflow-free exact / 2 (matching DeGrooteQuat8Mul BilinearCert, D = 2).
    let m0 = iadd_imul(b, a0, a1, b0, b1);
    let m1 = isub_isub_imul(b, a3, a2, b2, b3);
    let m2 = isub_iadd_imul(b, a0, a1, b2, b3);
    let m3 = iadd_isub_imul(b, a2, a3, b0, b1);
    let m4 = iadd_imul(b, a1, a3, b1, b2);
    let m5 = isub_isub_imul(b, a1, a3, b1, b2);
    let m6 = iadd_isub_imul(b, a0, a2, b0, b3);
    let m7 = isub_iadd_imul(b, a0, a2, b0, b3);

    let ef_p = emit_half_sum_i64(b, m4, m5);
    let ef_m = emit_half_diff_i64(b, m4, m5);
    let gh_p = emit_half_sum_i64(b, m6, m7);
    let gh_m = emit_half_diff_i64(b, m6, m7);

    let t0 = b.ins().isub(m1, ef_p);
    let c0 = b.ins().iadd(t0, gh_p);
    let t1 = b.ins().isub(m0, ef_p);
    let c1 = b.ins().isub(t1, gh_p);
    let t2 = b.ins().iadd(m2, ef_m);
    let c2 = b.ins().iadd(t2, gh_m);
    let t3 = b.ins().iadd(m3, ef_m);
    let c3 = b.ins().isub(t3, gh_m);
    store_elem(b, c0, po, 0);
    store_elem(b, c1, po, 8);
    store_elem(b, c2, po, 16);
    store_elem(b, c3, po, 24);
}

fn emit_strassen_2x2_body(
    b: &mut FunctionBuilder<'_>,
    ty: Type,
    stride_bytes: i32,
    is_float: bool,
    pa: Value,
    pb: Value,
    po: Value,
) {
    let add = |b: &mut FunctionBuilder<'_>, x: Value, y: Value| {
        if is_float {
            b.ins().fadd(x, y)
        } else {
            b.ins().iadd(x, y)
        }
    };
    let sub = |b: &mut FunctionBuilder<'_>, x: Value, y: Value| {
        if is_float {
            b.ins().fsub(x, y)
        } else {
            b.ins().isub(x, y)
        }
    };
    let mul = |b: &mut FunctionBuilder<'_>, x: Value, y: Value| {
        if is_float {
            b.ins().fmul(x, y)
        } else {
            b.ins().imul(x, y)
        }
    };

    let a0 = load_elem(b, ty, pa, 0);
    let a1 = load_elem(b, ty, pa, stride_bytes);
    let a2 = load_elem(b, ty, pa, stride_bytes * 2);
    let a3 = load_elem(b, ty, pa, stride_bytes * 3);
    let b0 = load_elem(b, ty, pb, 0);
    let b1 = load_elem(b, ty, pb, stride_bytes);
    let b2 = load_elem(b, ty, pb, stride_bytes * 2);
    let b3 = load_elem(b, ty, pb, stride_bytes * 3);

    // Winograd 7-mul / 15-add schedule (1-to-1 with StrassenWinograd2x2 BilinearCert & FPTaylor DAG).
    let s1 = add(b, a2, a3);
    let s2 = sub(b, s1, a0);
    let s3 = sub(b, a0, a2);
    let s4 = sub(b, a1, s2);
    let t1 = sub(b, b1, b0);
    let t2 = sub(b, b3, t1);
    let t3 = sub(b, b3, b1);
    let t4 = sub(b, t2, b2);

    let p0 = mul(b, a0, b0);
    let p1 = mul(b, a1, b2);
    let p2 = mul(b, s1, t1);
    let p3 = mul(b, s2, t2);
    let p4 = mul(b, s3, t3);
    let p5 = mul(b, s4, b3);
    let p6 = mul(b, a3, t4);

    let u2 = add(b, p0, p3);
    let c0 = add(b, p0, p1);
    let u4 = add(b, u2, p2);
    let c1 = add(b, u4, p5);
    let u3 = add(b, u2, p4);
    let c2 = sub(b, u3, p6);
    let c3 = add(b, u3, p2);

    store_elem(b, c0, po, 0);
    store_elem(b, c1, po, stride_bytes);
    store_elem(b, c2, po, stride_bytes * 2);
    store_elem(b, c3, po, stride_bytes * 3);
}

/// Lowers a validated `ApproxMathOp::Bilinear` batch loop
/// `(a_ptr, b_ptr, out_ptr, _unused, count, _unused) -> 0` into Cranelift IR.
pub(crate) fn build_bilinear_kernel_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    kind: BilinearKernelKind,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let a_ptr = b.block_params(entry)[0];
    let b_ptr = b.block_params(entry)[1];
    let o_ptr = b.block_params(entry)[2];
    let count = b.block_params(entry)[4];

    let elem_bytes = match kind {
        BilinearKernelKind::StrassenWinograd2x2F32 => 4i64,
        _ => 8i64,
    };
    let in_step = (kind.in_stride() as i64) * elem_bytes;
    let out_step = (kind.out_stride() as i64) * elem_bytes;

    let ptr_ty = target_cfg.pointer_type();
    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, ptr_ty);
    b.append_block_param(hdr, ptr_ty);
    b.append_block_param(hdr, ptr_ty);
    let body = b.create_block();
    let exit = b.create_block();

    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(
        hdr,
        &[zero.into(), a_ptr.into(), b_ptr.into(), o_ptr.into()],
    );

    b.switch_to_block(hdr);
    let idx = b.block_params(hdr)[0];
    let pa = b.block_params(hdr)[1];
    let pb = b.block_params(hdr)[2];
    let po = b.block_params(hdr)[3];
    let has_more = b.ins().icmp(IntCC::SignedLessThan, idx, count);
    b.ins().brif(has_more, body, &[], exit, &[]);

    b.switch_to_block(body);

    match kind {
        BilinearKernelKind::GaussComplexI64 => emit_gauss_complex_i64_body(&mut b, pa, pb, po),
        BilinearKernelKind::DeGrooteQuatI64 => emit_de_groote_quat_i64_body(&mut b, pa, pb, po),
        BilinearKernelKind::Karatsuba2LimbI64 => emit_karatsuba_2limb_i64_body(&mut b, pa, pb, po),
        BilinearKernelKind::StrassenWinograd2x2I64 => {
            emit_strassen_2x2_body(&mut b, types::I64, 8, false, pa, pb, po);
        }
        BilinearKernelKind::StrassenWinograd2x2F64 => {
            emit_strassen_2x2_body(&mut b, types::F64, 8, true, pa, pb, po);
        }
        BilinearKernelKind::StrassenWinograd2x2F32 => {
            emit_strassen_2x2_body(&mut b, types::F32, 4, true, pa, pb, po);
        }
    }

    let next = b.ins().iadd_imm_s(idx, 1);
    let pa_next = b.ins().iadd_imm_s(pa, in_step);
    let pb_next = b.ins().iadd_imm_s(pb, in_step);
    let po_next = b.ins().iadd_imm_s(po, out_step);
    b.ins().jump(
        hdr,
        &[next.into(), pa_next.into(), pb_next.into(), po_next.into()],
    );
    b.seal_block(body);
    b.seal_block(hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
