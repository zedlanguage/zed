//! Native Cranelift SIMD canonical binary-tree reduction (`CanonicalTreeReduceSum`)
//! and EVL/lane-masked predicated-tail (`MaskedEvlCopyScale`) SSA IR builders
//! (`R7-02b/simd-vec`, `design/05-03 §6.4(1)`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, Function, InstBuilder, MachMemFlags, StackSlot, StackSlotData, StackSlotKind, Value,
    types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::ir_vec::{
    const_scalar_from_bits, emit_add, emit_mul, ptr_at, scalar_ty, simd_unaligned_mem, vec_ty,
};
use super::types::SimdElem;

fn zero_scalar(b: &mut FunctionBuilder<'_>, elem: SimdElem) -> Value {
    const_scalar_from_bits(b, elem, 0)
}

fn encode_scalar_ret(b: &mut FunctionBuilder<'_>, elem: SimdElem, val: Value) -> Value {
    match elem {
        SimdElem::F64 => {
            let canon = crate::abi_map::canonicalize_f64_ssa(b, val);
            b.ins().bitcast(types::I64, MachMemFlags::new(), canon)
        }
        SimdElem::F32 => {
            let canon = crate::abi_map::canonicalize_f32_ssa(b, val);
            let bits32 = b.ins().bitcast(types::I32, MachMemFlags::new(), canon);
            b.ins().uextend(types::I64, bits32)
        }
        SimdElem::I64 => val,
        SimdElem::I32 => b.ins().sextend(types::I64, val),
    }
}

fn emit_carry_push(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    slot_base: Value,
    init_mask: Value,
    init_lvl: i64,
    init_val: Value,
) -> Value {
    let s_ty = scalar_ty(elem);
    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, s_ty);
    let merge_blk = b.create_block();
    let store_blk = b.create_block();

    let lvl0 = b.ins().iconst(types::I64, init_lvl);
    b.ins()
        .jump(hdr, &[init_mask.into(), lvl0.into(), init_val.into()]);

    b.switch_to_block(hdr);
    let mask = b.block_params(hdr)[0];
    let lvl = b.block_params(hdr)[1];
    let cur = b.block_params(hdr)[2];
    let one = b.ins().iconst(types::I64, 1);
    let bit = b.ins().ishl(one, lvl);
    let occupied = b.ins().band(mask, bit);
    let is_occ = b.ins().icmp_imm_s(IntCC::NotEqual, occupied, 0);
    b.ins().brif(is_occ, merge_blk, &[], store_blk, &[]);

    b.switch_to_block(merge_blk);
    let off = b.ins().ishl_imm_s(lvl, 3);
    let addr = b.ins().iadd(slot_base, off);
    let prev = b.ins().load(s_ty, MachMemFlags::trusted(), addr, 0);
    let combined = emit_add(b, elem, prev, cur);
    let next_mask = b.ins().bxor(mask, bit);
    let next_lvl = b.ins().iadd_imm_s(lvl, 1);
    b.ins()
        .jump(hdr, &[next_mask.into(), next_lvl.into(), combined.into()]);
    b.seal_block(merge_blk);
    b.seal_block(hdr);

    b.switch_to_block(store_blk);
    b.seal_block(store_blk);
    let off_s = b.ins().ishl_imm_s(lvl, 3);
    let addr_s = b.ins().iadd(slot_base, off_s);
    b.ins().store(MachMemFlags::trusted(), cur, addr_s, 0);
    b.ins().bor(mask, bit)
}

fn emit_simd_chunk4_sum(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    src: Value,
    idx: Value,
) -> Value {
    let v_ty = vec_ty(elem);
    match elem {
        SimdElem::F64 | SimdElem::I64 => {
            let p0 = ptr_at(b, src, idx, elem);
            let idx2 = b.ins().iadd_imm_s(idx, 2);
            let p1 = ptr_at(b, src, idx2, elem);
            let v0 = b.ins().load(v_ty, simd_unaligned_mem(), p0, 0);
            let v1 = b.ins().load(v_ty, simd_unaligned_mem(), p1, 0);
            let a0 = b.ins().extractlane(v0, 0);
            let a1 = b.ins().extractlane(v0, 1);
            let a2 = b.ins().extractlane(v1, 0);
            let a3 = b.ins().extractlane(v1, 1);
            let v_even = b.ins().splat(v_ty, a0);
            let v_even = b.ins().insertlane(v_even, a2, 1);
            let v_odd = b.ins().splat(v_ty, a1);
            let v_odd = b.ins().insertlane(v_odd, a3, 1);
            let v_pairs = emit_add(b, elem, v_even, v_odd);
            let p01 = b.ins().extractlane(v_pairs, 0);
            let p23 = b.ins().extractlane(v_pairs, 1);
            emit_add(b, elem, p01, p23)
        }
        SimdElem::F32 | SimdElem::I32 => {
            let p0 = ptr_at(b, src, idx, elem);
            let v = b.ins().load(v_ty, simd_unaligned_mem(), p0, 0);
            let a0 = b.ins().extractlane(v, 0);
            let a1 = b.ins().extractlane(v, 1);
            let a2 = b.ins().extractlane(v, 2);
            let a3 = b.ins().extractlane(v, 3);
            let v_even = b.ins().splat(v_ty, a0);
            let v_even = b.ins().insertlane(v_even, a2, 1);
            let v_odd = b.ins().splat(v_ty, a1);
            let v_odd = b.ins().insertlane(v_odd, a3, 1);
            let v_pairs = emit_add(b, elem, v_even, v_odd);
            let p01 = b.ins().extractlane(v_pairs, 0);
            let p23 = b.ins().extractlane(v_pairs, 1);
            emit_add(b, elem, p01, p23)
        }
    }
}

fn emit_carry_collapse(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    slot_base: Value,
    final_mask: Value,
) -> Value {
    let s_ty = scalar_ty(elem);
    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::I8);
    b.append_block_param(hdr, s_ty);
    let check_bit = b.create_block();
    let take_slot = b.create_block();
    let step_blk = b.create_block();
    b.append_block_param(step_blk, types::I8);
    b.append_block_param(step_blk, s_ty);
    let done = b.create_block();

    let zero64 = b.ins().iconst(types::I64, 0);
    let false8 = b.ins().iconst(types::I8, 0);
    let init_acc = zero_scalar(b, elem);
    b.ins()
        .jump(hdr, &[zero64.into(), false8.into(), init_acc.into()]);

    b.switch_to_block(hdr);
    let lvl = b.block_params(hdr)[0];
    let has = b.block_params(hdr)[1];
    let acc = b.block_params(hdr)[2];
    let in_range = b.ins().icmp_imm_s(IntCC::SignedLessThan, lvl, 64);
    b.ins().brif(in_range, check_bit, &[], done, &[]);

    b.switch_to_block(check_bit);
    let one = b.ins().iconst(types::I64, 1);
    let bit = b.ins().ishl(one, lvl);
    let occ = b.ins().band(final_mask, bit);
    let is_occ = b.ins().icmp_imm_s(IntCC::NotEqual, occ, 0);
    b.ins()
        .brif(is_occ, take_slot, &[], step_blk, &[has.into(), acc.into()]);

    b.switch_to_block(take_slot);
    let off = b.ins().ishl_imm_s(lvl, 3);
    let addr = b.ins().iadd(slot_base, off);
    let slot_val = b.ins().load(s_ty, MachMemFlags::trusted(), addr, 0);
    let summed = emit_add(b, elem, slot_val, acc);
    let next_acc = b.ins().select(has, summed, slot_val);
    let true8 = b.ins().iconst(types::I8, 1);
    b.ins().jump(step_blk, &[true8.into(), next_acc.into()]);

    b.switch_to_block(step_blk);
    let has_next = b.block_params(step_blk)[0];
    let acc_next = b.block_params(step_blk)[1];
    let next_lvl = b.ins().iadd_imm_s(lvl, 1);
    b.ins()
        .jump(hdr, &[next_lvl.into(), has_next.into(), acc_next.into()]);

    b.seal_block(check_bit);
    b.seal_block(take_slot);
    b.seal_block(step_blk);
    b.seal_block(hdr);

    b.switch_to_block(done);
    b.seal_block(done);
    acc
}

/// Emits zero-allocation Cranelift SIMD canonical binary-tree sum reduction
/// (`O(N)` work, `64`-slot stack carry tree, bit-identical to canonical binary
/// tree oracle for strict IEEE `f64`/`f32` and `i64`/`i32`).
pub(crate) fn build_canonical_tree_reduce_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let src = b.block_params(entry)[0];
    let len = b.block_params(entry)[4];
    let s_ty = scalar_ty(elem);

    let stack_slot: StackSlot =
        b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 64 * 8, 3));
    let slot_base = b.ins().stack_addr(target_cfg.pointer_type(), stack_slot, 0);

    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    b.append_block_param(vec_hdr, types::I64);
    let vec_body = b.create_block();
    let tail_hdr = b.create_block();
    b.append_block_param(tail_hdr, types::I64);
    b.append_block_param(tail_hdr, types::I64);
    let tail_body = b.create_block();
    let collapse_blk = b.create_block();

    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(vec_hdr, &[zero.into(), zero.into()]);

    b.switch_to_block(vec_hdr);
    let iv = b.block_params(vec_hdr)[0];
    let mv = b.block_params(vec_hdr)[1];
    let next_v = b.ins().iadd_imm_s(iv, 4);
    let has_v = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_v, len);
    b.ins()
        .brif(has_v, vec_body, &[], tail_hdr, &[iv.into(), mv.into()]);

    b.switch_to_block(vec_body);
    let chunk4 = emit_simd_chunk4_sum(&mut b, elem, src, iv);
    let mv_next = emit_carry_push(&mut b, elem, slot_base, mv, 2, chunk4);
    b.ins().jump(vec_hdr, &[next_v.into(), mv_next.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(tail_hdr);
    let it = b.block_params(tail_hdr)[0];
    let mt = b.block_params(tail_hdr)[1];
    let has_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(has_t, tail_body, &[], collapse_blk, &[]);

    b.switch_to_block(tail_body);
    let p_tail = ptr_at(&mut b, src, it, elem);
    let elem_val = b.ins().load(s_ty, MachMemFlags::trusted(), p_tail, 0);
    let mt_next = emit_carry_push(&mut b, elem, slot_base, mt, 0, elem_val);
    let next_t = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[next_t.into(), mt_next.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(collapse_blk);
    b.seal_block(collapse_blk);
    let total = emit_carry_collapse(&mut b, elem, slot_base, mt);
    let ret_i64 = encode_scalar_ret(&mut b, elem, total);
    b.ins().return_(&[ret_i64]);
    b.finalize(target_cfg);
}

fn emit_lane_mask_vec(b: &mut FunctionBuilder<'_>, elem: SimdElem, rem: Value) -> Value {
    match elem {
        SimdElem::F64 | SimdElem::I64 => {
            let c0 = b.ins().iconst(types::I64, 0);
            let c1 = b.ins().iconst(types::I64, 1);
            let idx_v = b.ins().splat(types::I64X2, c0);
            let idx_v = b.ins().insertlane(idx_v, c1, 1);
            let rem_v = b.ins().splat(types::I64X2, rem);
            let mask_i = b.ins().icmp(IntCC::UnsignedLessThan, idx_v, rem_v);
            if elem == SimdElem::F64 {
                b.ins().bitcast(types::F64X2, MachMemFlags::new(), mask_i)
            } else {
                mask_i
            }
        }
        SimdElem::F32 | SimdElem::I32 => {
            let rem32 = b.ins().ireduce(types::I32, rem);
            let c0 = b.ins().iconst(types::I32, 0);
            let c1 = b.ins().iconst(types::I32, 1);
            let c2 = b.ins().iconst(types::I32, 2);
            let c3 = b.ins().iconst(types::I32, 3);
            let idx_v = b.ins().splat(types::I32X4, c0);
            let idx_v = b.ins().insertlane(idx_v, c1, 1);
            let idx_v = b.ins().insertlane(idx_v, c2, 2);
            let idx_v = b.ins().insertlane(idx_v, c3, 3);
            let rem_v = b.ins().splat(types::I32X4, rem32);
            let mask_i = b.ins().icmp(IntCC::UnsignedLessThan, idx_v, rem_v);
            if elem == SimdElem::F32 {
                b.ins().bitcast(types::F32X4, MachMemFlags::new(), mask_i)
            } else {
                mask_i
            }
        }
    }
}

fn emit_elem_copy_loop(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    from: (Value, Option<Value>),
    to: (Value, Option<Value>),
    count: Value,
    next_blk: Block,
) {
    let s_ty = scalar_ty(elem);
    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    let body = b.create_block();
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(hdr, &[zero.into()]);

    b.switch_to_block(hdr);
    let k = b.block_params(hdr)[0];
    let more = b.ins().icmp(IntCC::SignedLessThan, k, count);
    b.ins().brif(more, body, &[], next_blk, &[]);

    b.switch_to_block(body);
    let f_idx = from.1.map_or(k, |base| b.ins().iadd(base, k));
    let t_idx = to.1.map_or(k, |base| b.ins().iadd(base, k));
    let p_from = ptr_at(b, from.0, f_idx, elem);
    let p_to = ptr_at(b, to.0, t_idx, elem);
    let v = b.ins().load(s_ty, MachMemFlags::trusted(), p_from, 0);
    b.ins().store(MachMemFlags::trusted(), v, p_to, 0);
    let k_next = b.ins().iadd_imm_s(k, 1);
    b.ins().jump(hdr, &[k_next.into()]);
    b.seal_block(body);
    b.seal_block(hdr);
}

fn emit_masked_evl_tail(
    b: &mut FunctionBuilder<'_>,
    elem: SimdElem,
    ptrs: [Value; 3],
    bounds: [Value; 2],
    vecs: [Value; 2],
    exit: Block,
) {
    let [src, dst, stage_ptr] = ptrs;
    let [iv, len] = bounds;
    let [v_scale, v_zero] = vecs;
    let v_ty = vec_ty(elem);
    let stage_entry = b.create_block();
    let masked_op = b.create_block();

    let rem = b.ins().isub(len, iv);
    let has_rem = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, rem, 0);
    b.ins().brif(has_rem, stage_entry, &[], exit, &[]);

    b.switch_to_block(stage_entry);
    b.seal_block(stage_entry);
    b.ins().store(simd_unaligned_mem(), v_zero, stage_ptr, 0);
    emit_elem_copy_loop(b, elem, (src, Some(iv)), (stage_ptr, None), rem, masked_op);

    b.switch_to_block(masked_op);
    b.seal_block(masked_op);
    let v_stage = b.ins().load(v_ty, simd_unaligned_mem(), stage_ptr, 0);
    let v_scaled = emit_mul(b, elem, v_stage, v_scale);
    let mask_v = emit_lane_mask_vec(b, elem, rem);
    let v_masked = b.ins().bitselect(mask_v, v_scaled, v_zero);
    b.ins().store(simd_unaligned_mem(), v_masked, stage_ptr, 0);
    emit_elem_copy_loop(b, elem, (stage_ptr, None), (dst, Some(iv)), rem, exit);
}

/// Emits native Cranelift 128-bit SIMD vector main loop plus a lane-masked
/// (`icmp` + `bitselect`) predicated EVL tail using a 16-byte stack staging buffer
/// so zero out-of-bounds memory accesses ever occur.
pub(crate) fn build_masked_evl_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    elem: SimdElem,
    scale_bits: u64,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let src = b.block_params(entry)[0];
    let dst = b.block_params(entry)[2];
    let len = b.block_params(entry)[4];

    let v_ty = vec_ty(elem);
    let lanes = elem.lanes_128();
    let s_scale = const_scalar_from_bits(&mut b, elem, scale_bits);
    let v_scale = b.ins().splat(v_ty, s_scale);
    let s_zero = zero_scalar(&mut b, elem);
    let v_zero = b.ins().splat(v_ty, s_zero);

    let stage_slot =
        b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 4));
    let stage_ptr = b.ins().stack_addr(target_cfg.pointer_type(), stage_slot, 0);

    let vec_hdr = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    let vec_body = b.create_block();
    let tail_check = b.create_block();
    let exit = b.create_block();

    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(vec_hdr, &[zero.into()]);

    b.switch_to_block(vec_hdr);
    let iv = b.block_params(vec_hdr)[0];
    let next_v = b.ins().iadd_imm_s(iv, lanes);
    let has_v = b.ins().icmp(IntCC::SignedLessThanOrEqual, next_v, len);
    b.ins().brif(has_v, vec_body, &[], tail_check, &[]);

    b.switch_to_block(vec_body);
    let p_in = ptr_at(&mut b, src, iv, elem);
    let p_out = ptr_at(&mut b, dst, iv, elem);
    let v_in = b.ins().load(v_ty, simd_unaligned_mem(), p_in, 0);
    let v_res = emit_mul(&mut b, elem, v_in, v_scale);
    b.ins().store(simd_unaligned_mem(), v_res, p_out, 0);
    b.ins().jump(vec_hdr, &[next_v.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(tail_check);
    b.seal_block(tail_check);
    emit_masked_evl_tail(
        &mut b,
        elem,
        [src, dst, stage_ptr],
        [iv, len],
        [v_scale, v_zero],
        exit,
    );

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}
