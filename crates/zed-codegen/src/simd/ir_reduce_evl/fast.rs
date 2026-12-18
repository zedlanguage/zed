//! 256-bit dual-128b SIMD horizontal reductions (`DotProduct`, `ReduceSumFast`,
//! `ReduceXorInt`) with zero internal NaN canonicalization (canonicalizing once
//! after final horizontal reduction) and branch-compact scalar epilogues.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::super::ir_vec::{emit_add, emit_mul, ptr_at, scalar_ty, simd_unaligned_mem, vec_ty};
use super::super::types::SimdElem;
use super::{encode_scalar_ret, zero_scalar};

fn emit_vec_combine(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    a: Value,
    c: Value,
    is_xor: bool,
) -> Value {
    if is_xor {
        b.ins().bxor(a, c)
    } else {
        emit_add(b, elem, a, c)
    }
}

fn horizontal_reduce_vec(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    v: Value,
    is_xor: bool,
) -> Value {
    match elem {
        SimdElem::F64 | SimdElem::I64 => {
            let l0 = b.ins().extractlane(v, 0);
            let l1 = b.ins().extractlane(v, 1);
            emit_vec_combine(b, elem, l0, l1, is_xor)
        }
        SimdElem::F32 | SimdElem::I32 => {
            let l0 = b.ins().extractlane(v, 0);
            let l1 = b.ins().extractlane(v, 1);
            let l2 = b.ins().extractlane(v, 2);
            let l3 = b.ins().extractlane(v, 3);
            let p01 = emit_vec_combine(b, elem, l0, l1, is_xor);
            let p23 = emit_vec_combine(b, elem, l2, l3, is_xor);
            emit_vec_combine(b, elem, p01, p23, is_xor)
        }
    }
}

fn load_vec_term(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    ptrs: (Value, Option<Value>),
    off: i32,
) -> Value {
    let v_ty = vec_ty(elem);
    let v0 = b.ins().load(v_ty, simd_unaligned_mem(), ptrs.0, off);
    match ptrs.1 {
        Some(py) => {
            let v1 = b.ins().load(v_ty, simd_unaligned_mem(), py, off);
            emit_mul(b, elem, v0, v1)
        }
        None => v0,
    }
}

fn finish_scalar_reduce_tail(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    tail_hdr: Block,
    ptrs: (Value, Option<Value>),
    len: Value,
    is_xor: bool,
) {
    let s_ty = scalar_ty(elem);
    let (tail_body, exit) = (b.create_block(), b.create_block());

    b.switch_to_block(tail_hdr);
    let (it, s_acc) = (b.block_params(tail_hdr)[0], b.block_params(tail_hdr)[1]);
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(has_t, tail_body, &[], exit, &[]);

    b.switch_to_block(tail_body);
    let p0 = ptr_at(b, ptrs.0, it, elem);
    let sv0 = b.ins().load(s_ty, MachMemFlags::trusted(), p0, 0);
    let term = match ptrs.1 {
        Some(y_ptr) => {
            let p1 = ptr_at(b, y_ptr, it, elem);
            let sv1 = b.ins().load(s_ty, MachMemFlags::trusted(), p1, 0);
            emit_mul(b, elem, sv0, sv1)
        }
        None => sv0,
    };
    let next_s = emit_vec_combine(b, elem, s_acc, term, is_xor);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next_t.into(), next_s.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let ret = encode_scalar_ret(b, elem, s_acc);
    b.ins().return_(&[ret]);
}

fn emit_rem_vec_reduce(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    (rem_vec, tail_hdr): (Block, Block),
    (x_ptr, y_opt): (Value, Option<Value>),
    (iv, len, acc0, acc1): (Value, Value, Value, Value),
    is_xor: bool,
) {
    let rem_vec_body = b.create_block();
    b.switch_to_block(rem_vec);
    b.seal_block(rem_vec);
    let merged_v = emit_vec_combine(b, elem, acc0, acc1, is_xor);
    let next_one = b.ins().iadd_imm_s(iv, elem.lanes_128());
    let has_one = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_one, len);
    let h_pre = horizontal_reduce_vec(b, elem, merged_v, is_xor);
    b.ins().brif(
        has_one,
        rem_vec_body,
        &[],
        tail_hdr,
        &[iv.into(), h_pre.into()],
    );

    b.switch_to_block(rem_vec_body);
    b.seal_block(rem_vec_body);
    let px_r = ptr_at(b, x_ptr, iv, elem);
    let py_r = y_opt.map(|y| ptr_at(b, y, iv, elem));
    let tr = load_vec_term(b, elem, (px_r, py_r), 0);
    let merged_rem = emit_vec_combine(b, elem, merged_v, tr, is_xor);
    let h_rem = horizontal_reduce_vec(b, elem, merged_rem, is_xor);
    b.ins().jump(tail_hdr, &[next_one.into(), h_rem.into()]);
}

fn emit_dual_reduce_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
    is_dot: bool,
    is_xor: bool,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let x_ptr = b.block_params(entry)[0];
    let y_opt = is_dot.then(|| b.block_params(entry)[1]);
    let len = b.block_params(entry)[4];
    let (s_ty, v_ty, lanes) = (scalar_ty(elem), vec_ty(elem), elem.lanes_128());
    let zero_i = b.ins().iconst(types::I64, 0);
    let s_zero = zero_scalar(&mut b, elem);
    let v_zero = b.ins().splat(v_ty, s_zero);

    let (dual_hdr, dual_body) = (b.create_block(), b.create_block());
    let (rem_vec, tail_hdr) = (b.create_block(), b.create_block());
    for (blk, ty) in [
        (dual_hdr, types::I64),
        (dual_hdr, v_ty),
        (dual_hdr, v_ty),
        (tail_hdr, types::I64),
        (tail_hdr, s_ty),
    ] {
        b.append_block_param(blk, ty);
    }

    b.ins()
        .jump(dual_hdr, &[zero_i.into(), v_zero.into(), v_zero.into()]);

    b.switch_to_block(dual_hdr);
    let bp = b.block_params(dual_hdr);
    let (iv, acc0, acc1) = (bp[0], bp[1], bp[2]);
    let next_dual = b.ins().iadd_imm_s(iv, lanes * 2);
    let has_dual = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_dual, len);
    b.ins().brif(has_dual, dual_body, &[], rem_vec, &[]);

    b.switch_to_block(dual_body);
    let px = ptr_at(&mut b, x_ptr, iv, elem);
    let py = y_opt.map(|y| ptr_at(&mut b, y, iv, elem));
    let t0 = load_vec_term(&mut b, elem, (px, py), 0);
    let t1 = load_vec_term(&mut b, elem, (px, py), 16);
    let n_acc0 = emit_vec_combine(&mut b, elem, acc0, t0, is_xor);
    let n_acc1 = emit_vec_combine(&mut b, elem, acc1, t1, is_xor);
    b.ins()
        .jump(dual_hdr, &[next_dual.into(), n_acc0.into(), n_acc1.into()]);
    b.seal_block(dual_body);
    b.seal_block(dual_hdr);

    emit_rem_vec_reduce(
        &mut b,
        elem,
        (rem_vec, tail_hdr),
        (x_ptr, y_opt),
        (iv, len, acc0, acc1),
        is_xor,
    );

    finish_scalar_reduce_tail(&mut b, elem, tail_hdr, (x_ptr, y_opt), len, is_xor);
    b.finalize(target_cfg);
}

/// Emits a 256-bit (dual-128b accumulator) SIMD horizontal sum reduction with
/// zero internal NaN canonicalization and a single canonicalization at exit.
pub(crate) fn build_reduce_sum_fast_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
) {
    emit_dual_reduce_ir(func, target_cfg, elem, false, false);
}

/// Emits a 256-bit (dual-128b accumulator) SIMD horizontal XOR reduction for
/// contiguous `[i64]` or `[i32]` slices.
pub(crate) fn build_reduce_xor_int_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem_is_i64: bool,
) {
    let elem = if elem_is_i64 {
        SimdElem::I64
    } else {
        SimdElem::I32
    };
    emit_dual_reduce_ir(func, target_cfg, elem, false, true);
}

/// Emits a 256-bit (dual-128b accumulator) SIMD contiguous dot product
/// `sum_i (x[i] * y[i])` with zero internal NaN canonicalization and a single
/// final canonicalization after horizontal reduction.
pub(crate) fn build_dot_product_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
) {
    emit_dual_reduce_ir(func, target_cfg, elem, true, false);
}
