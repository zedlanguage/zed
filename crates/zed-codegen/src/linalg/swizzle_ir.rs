//! Exact Cranelift SSA IR emission for two-level affine + GF(2) XOR bit-swizzle
//! address computation and scalar typed memory/arithmetic helpers
//! (`R6-02a/linalg-lower`, `design/04-05 §8.4`, `design/03-03 §3.2`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, BlockArg, Function, InstBuilder, MachMemFlags, Signature, Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use zed_zir::layout::{LayoutSwizzle, width_mask};

use super::desc::ScalarElemType;
use super::tiling::{LayoutAccessPlan, SwizzleAddrMode};

/// Declares `(p0, ..., p_{n-1}) -> i64` C-ABI signature.
pub(super) fn init_i64_sig(sig: &mut Signature, param_count: usize) {
    for _ in 0..param_count {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
}

/// Emits typed zero constant (`+0.0f64`, `+0.0f32`, or `0i64`).
pub(super) fn emit_typed_zero(b: &mut FunctionBuilder<'_>, elem: ScalarElemType) -> Value {
    match elem {
        ScalarElemType::F64 => b.ins().f64const(0.0f64),
        ScalarElemType::F32 => b.ins().f32const(0.0f32),
        ScalarElemType::I64 => b.ins().iconst(types::I64, 0),
    }
}

/// Emits strict non-reassociated scalar multiply (`fmul` or `imul`).
pub(super) fn emit_typed_mul(
    b: &mut FunctionBuilder<'_>,
    elem: ScalarElemType,
    lhs: Value,
    rhs: Value,
) -> Value {
    match elem {
        ScalarElemType::F64 | ScalarElemType::F32 => b.ins().fmul(lhs, rhs),
        ScalarElemType::I64 => b.ins().imul(lhs, rhs),
    }
}

/// Emits strict IEEE `acc + (lhs * rhs)` (separate `fmul` + `fadd` matching
/// exact left-to-right `zed-kernel` semantics without FMA contraction or reassociation).
pub(super) fn emit_typed_mul_add(
    b: &mut FunctionBuilder<'_>,
    elem: ScalarElemType,
    acc: Value,
    lhs: Value,
    rhs: Value,
) -> Value {
    let prod = emit_typed_mul(b, elem, lhs, rhs);
    match elem {
        ScalarElemType::F64 | ScalarElemType::F32 => b.ins().fadd(acc, prod),
        ScalarElemType::I64 => b.ins().iadd(acc, prod),
    }
}

/// Loads `base_ptr[elem_idx]` for scalar carrier `elem`.
pub(super) fn emit_typed_load(
    b: &mut FunctionBuilder<'_>,
    elem: ScalarElemType,
    base_ptr: Value,
    elem_idx: Value,
) -> Value {
    let byte_off = b.ins().ishl_imm_u(elem_idx, elem.log2_bytes());
    let addr = b.ins().iadd(base_ptr, byte_off);
    b.ins()
        .load(elem.clif_type(), MachMemFlags::trusted(), addr, 0)
}

/// Stores `val` into `base_ptr[elem_idx]` for scalar carrier `elem`.
pub(super) fn emit_typed_store(
    b: &mut FunctionBuilder<'_>,
    elem: ScalarElemType,
    base_ptr: Value,
    elem_idx: Value,
    val: Value,
) {
    let byte_off = b.ins().ishl_imm_u(elem_idx, elem.log2_bytes());
    let addr = b.ins().iadd(base_ptr, byte_off);
    b.ins().store(MachMemFlags::trusted(), val, addr, 0);
}

/// Computes signed `min(a, b)` branchlessly in Cranelift SSA IR.
pub(super) fn emit_smin(b: &mut FunctionBuilder<'_>, a: Value, c: Value) -> Value {
    let lt = b.ins().icmp(IntCC::SignedLessThan, a, c);
    b.ins().select(lt, a, c)
}

/// Computes signed `max(a, b)` branchlessly in Cranelift SSA IR.
pub(super) fn emit_smax(b: &mut FunctionBuilder<'_>, a: Value, c: Value) -> Value {
    let gt = b.ins().icmp(IntCC::SignedGreaterThan, a, c);
    b.ins().select(gt, a, c)
}

/// Emits a structured SSA `for idx in (start..end).step_by(step)` loop, leaving
/// `b` positioned at the sealed post-loop `exit` block.
pub(super) fn emit_range_loop(
    b: &mut FunctionBuilder<'_>,
    start: Value,
    end: Value,
    step: i64,
    body_fn: impl FnOnce(&mut FunctionBuilder<'_>, Value),
) {
    let header = b.create_block();
    b.append_block_param(header, types::I64);
    let body = b.create_block();
    let exit = b.create_block();
    b.ins().jump(header, &[BlockArg::Value(start)]);

    b.switch_to_block(header);
    let idx = b.block_params(header)[0];
    let cond = b.ins().icmp(IntCC::SignedLessThan, idx, end);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    b.seal_block(body);
    body_fn(b, idx);
    let next = b.ins().iadd_imm_s(idx, step);
    b.ins().jump(header, &[BlockArg::Value(next)]);
    b.seal_block(header);

    b.switch_to_block(exit);
    b.seal_block(exit);
}

/// Emits a structured SSA reduction loop `for idx in start..end` threading a
/// typed scalar accumulator `acc`, returning the final `acc` at the sealed `exit` block.
pub(super) fn emit_accum_loop(
    b: &mut FunctionBuilder<'_>,
    elem: ScalarElemType,
    start: Value,
    end: Value,
    init_acc: Value,
    step_fn: impl FnOnce(&mut FunctionBuilder<'_>, Value, Value) -> Value,
) -> Value {
    let header = b.create_block();
    b.append_block_param(header, types::I64);
    b.append_block_param(header, elem.clif_type());
    let body = b.create_block();
    let exit = b.create_block();
    b.ins()
        .jump(header, &[BlockArg::Value(start), BlockArg::Value(init_acc)]);

    b.switch_to_block(header);
    let idx = b.block_params(header)[0];
    let acc = b.block_params(header)[1];
    let cond = b.ins().icmp(IntCC::SignedLessThan, idx, end);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    b.seal_block(body);
    let next_acc = step_fn(b, idx, acc);
    let next_idx = b.ins().iadd_imm_s(idx, 1);
    b.ins().jump(
        header,
        &[BlockArg::Value(next_idx), BlockArg::Value(next_acc)],
    );
    b.seal_block(header);

    b.switch_to_block(exit);
    b.seal_block(exit);
    acc
}

/// Computes `r * row_stride + c * col_stride` in element units using `i64` SSA ops.
pub(super) fn emit_affine_2d_offset(
    b: &mut FunctionBuilder<'_>,
    r: Value,
    c: Value,
    row_stride: usize,
    col_stride: usize,
) -> Value {
    let r_part = if row_stride == 1 {
        r
    } else {
        let rs = b.ins().iconst(types::I64, row_stride as i64);
        b.ins().imul(r, rs)
    };
    let c_part = if col_stride == 1 {
        c
    } else {
        let cs = b.ins().iconst(types::I64, col_stride as i64);
        b.ins().imul(c, cs)
    };
    b.ins().iadd(r_part, c_part)
}

/// Emits exact GF(2) bit-swizzle address transformation in Cranelift SSA IR,
/// matching [`LayoutSwizzle::apply`] bit-for-bit for BOTH parametric
/// `SwizzleSpec(bits, base, shift)` and arbitrary full-rank `basis_masks`.
pub(super) fn emit_swizzle_offset_ir(
    b: &mut FunctionBuilder<'_>,
    raw_off: Value,
    sw: &LayoutSwizzle,
) -> Value {
    let wmask_u64 = width_mask(sw.width_bits);
    let wmask = b.ins().iconst(types::I64, wmask_u64 as i64);
    let hi_mask = b.ins().iconst(types::I64, (!wmask_u64) as i64);
    let lo = b.ins().band(raw_off, wmask);
    let hi = b.ins().band(raw_off, hi_mask);

    let sw_lo = if let Some(sp) = sw.spec {
        let field_u64 = (width_mask(sp.bits) << sp.base) & wmask_u64;
        let field_mask = b.ins().iconst(types::I64, field_u64 as i64);
        let shifted = b.ins().ushr_imm_u(lo, i64::from(sp.shift));
        let masked = b.ins().band(shifted, field_mask);
        let xored = b.ins().bxor(lo, masked);
        b.ins().band(xored, wmask)
    } else {
        let zero = b.ins().iconst(types::I64, 0);
        let one = b.ins().iconst(types::I64, 1);
        let mut acc = zero;
        for (j, &col_mask) in sw.basis_masks.iter().enumerate() {
            let shifted = if j == 0 {
                lo
            } else {
                b.ins().ushr_imm_u(lo, j as i64)
            };
            let bit = b.ins().band(shifted, one);
            let sel = b.ins().isub(zero, bit);
            let mc = b.ins().iconst(types::I64, col_mask as i64);
            let contrib = b.ins().band(sel, mc);
            acc = b.ins().bxor(acc, contrib);
        }
        acc
    };
    b.ins().bor(hi, sw_lo)
}

/// Emits the complete two-level element offset for `(r, c)` under `plan`,
/// applying exact GF(2) XOR bit-swizzling whenever `ExactAffineXor` is active.
pub(super) fn emit_layout_elem_offset_ir(
    b: &mut FunctionBuilder<'_>,
    plan: &LayoutAccessPlan,
    r: Value,
    c: Value,
) -> Value {
    let mut raw = emit_affine_2d_offset(b, r, c, plan.row_stride, plan.col_stride);
    if plan.offset != 0 {
        let off = b.ins().iconst(types::I64, plan.offset as i64);
        raw = b.ins().iadd(raw, off);
    }
    match (&plan.mode, &plan.swizzle) {
        (SwizzleAddrMode::ExactAffineXor, Some(sw)) if !sw.is_affine() => {
            emit_swizzle_offset_ir(b, raw, sw)
        }
        _ => raw,
    }
}

/// Emits a standalone Cranelift function `(r: i64, c: i64) -> physical_elem_offset: i64`
/// implementing `plan` (used to directly certify native SSA swizzle parity against
/// [`zed_zir::layout::eval_layout_offset`]).
pub(super) fn build_swizzle_addr_eval_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    plan: &LayoutAccessPlan,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let r = b.block_params(entry)[0];
    let c = b.block_params(entry)[1];
    let off = emit_layout_elem_offset_ir(&mut b, plan, r, c);
    b.ins().return_(&[off]);
    b.finalize(target_cfg);
}
