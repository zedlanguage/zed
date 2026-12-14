//! Native Cranelift 128-bit SIMD (`I64X2` / `I32X4`) SSA IR builders for
//! [`super::ssa_loop_vec_par`] (`Wave O23`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use crate::simd::ir_vec::simd_unaligned_mem;
use crate::ssa_loop_vec_par::{LoopIntElem, LoopVecParOp};

pub(crate) fn build_kernel_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    op: LoopVecParOp,
) {
    match op {
        LoopVecParOp::WrapModSum { elem } => build_wrap_mod_sum_ir(func, target_cfg, elem),
        LoopVecParOp::ArrayMulAddMap { .. }
        | LoopVecParOp::ArrayAddScalar { .. }
        | LoopVecParOp::DotProductReduce { .. } => build_array_op_ir(func, target_cfg, op),
    }
}

fn iconst_s(b: &mut FunctionBuilder<'_>, elem: LoopIntElem, v: i64) -> Value {
    b.ins().iconst(elem.scalar_ty(), v)
}

fn reduce_s(b: &mut FunctionBuilder<'_>, elem: LoopIntElem, v: Value) -> Value {
    match elem {
        LoopIntElem::I64 => v,
        LoopIntElem::I32 => b.ins().ireduce(types::I32, v),
    }
}

fn extend_i64(b: &mut FunctionBuilder<'_>, elem: LoopIntElem, v: Value) -> Value {
    match elem {
        LoopIntElem::I64 => v,
        LoopIntElem::I32 => b.ins().sextend(types::I64, v),
    }
}

fn hsum_vec(b: &mut FunctionBuilder<'_>, elem: LoopIntElem, acc_v: Value) -> Value {
    let l0 = b.ins().extractlane(acc_v, 0);
    let l1 = b.ins().extractlane(acc_v, 1);
    let s01 = b.ins().iadd(l0, l1);
    match elem {
        LoopIntElem::I64 => s01,
        LoopIntElem::I32 => {
            let l2 = b.ins().extractlane(acc_v, 2);
            let l3 = b.ins().extractlane(acc_v, 3);
            let s23 = b.ins().iadd(l2, l3);
            b.ins().iadd(s01, s23)
        }
    }
}

fn build_init_rem_vec(
    b: &mut FunctionBuilder<'_>,
    elem: LoopIntElem,
    rem0_s: Value,
    u_s: Value,
) -> Value {
    let mut v = b.ins().splat(elem.vec_ty(), rem0_s);
    for lane in 1..elem.lanes() {
        let off = iconst_s(b, elem, lane);
        let cand = b.ins().iadd(rem0_s, off);
        let ge = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, cand, u_s);
        let sub = b.ins().isub(cand, u_s);
        let wrapped = b.ins().select(ge, sub, cand);
        v = b.ins().insertlane(v, wrapped, lane as u8);
    }
    v
}

fn emit_wrap_mod_vec_and_tail(
    b: &mut FunctionBuilder<'_>,
    elem: LoopIntElem,
    (n_val, rem0_s, u_s, zs, z64): (Value, Value, Value, Value, Value),
    (vec_pre, tail_hdr, exit_blk): (Block, Block, Block),
) {
    let v_ty = elem.vec_ty();
    let w = elem.lanes();
    let (vec_hdr, vec_body, vec_done, tail_body) = (
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
    );
    for ty in [types::I64, v_ty, v_ty] {
        b.append_block_param(vec_hdr, ty);
    }

    b.switch_to_block(vec_pre);
    b.seal_block(vec_pre);
    let init_rv = build_init_rem_vec(b, elem, rem0_s, u_s);
    let u_vec = b.ins().splat(v_ty, u_s);
    let w_s = iconst_s(b, elem, w);
    let w_vec = b.ins().splat(v_ty, w_s);
    let z_vec = b.ins().splat(v_ty, zs);
    b.ins()
        .jump(vec_hdr, &[z64.into(), z_vec.into(), init_rv.into()]);

    b.switch_to_block(vec_hdr);
    let jv = b.block_params(vec_hdr)[0];
    let av = b.block_params(vec_hdr)[1];
    let rv = b.block_params(vec_hdr)[2];
    let jv_next = b.ins().iadd_imm_s(jv, w);
    let more_v = b.ins().icmp(IntCC::SignedLessThanOrEqual, jv_next, n_val);
    b.ins().brif(more_v, vec_body, &[], vec_done, &[]);

    b.switch_to_block(vec_body);
    let av_next = b.ins().iadd(av, rv);
    let cand_v = b.ins().iadd(rv, w_vec);
    let mask_v = b
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, cand_v, u_vec);
    let sub_v = b.ins().isub(cand_v, u_vec);
    let rv_next = b.ins().bitselect(mask_v, sub_v, cand_v);
    b.ins()
        .jump(vec_hdr, &[jv_next.into(), av_next.into(), rv_next.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(vec_done);
    b.seal_block(vec_done);
    let hs = hsum_vec(b, elem, av);
    let r_tail = b.ins().extractlane(rv, 0);
    b.ins()
        .jump(tail_hdr, &[jv.into(), hs.into(), r_tail.into()]);

    b.switch_to_block(tail_hdr);
    let jt = b.block_params(tail_hdr)[0];
    let at = b.block_params(tail_hdr)[1];
    let rt = b.block_params(tail_hdr)[2];
    let more_t = b.ins().icmp(IntCC::SignedLessThan, jt, n_val);
    let ret_val = extend_i64(b, elem, at);
    b.ins()
        .brif(more_t, tail_body, &[], exit_blk, &[ret_val.into()]);

    b.switch_to_block(tail_body);
    let at_next = b.ins().iadd(at, rt);
    let one_s = iconst_s(b, elem, 1);
    let nr = b.ins().iadd(rt, one_s);
    let eq_u = b.ins().icmp(IntCC::Equal, nr, u_s);
    let rt_next = b.ins().select(eq_u, zs, nr);
    let jt_next = b.ins().iadd_imm_s(jt, 1);
    b.ins()
        .jump(tail_hdr, &[jt_next.into(), at_next.into(), rt_next.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);
}

fn build_wrap_mod_sum_ir(func: &mut Function, target_cfg: TargetFrontendConfig, elem: LoopIntElem) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let s_ty = elem.scalar_ty();
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    let chk_u = b.create_block();
    let trap_blk = b.create_block();
    let run_blk = b.create_block();
    let vec_pre = b.create_block();
    let tail_hdr = b.create_block();
    let empty_blk = b.create_block();
    let exit_blk = b.create_block();
    for ty in [types::I64, s_ty, s_ty] {
        b.append_block_param(tail_hdr, ty);
    }
    b.append_block_param(exit_blk, types::I64);

    b.switch_to_block(entry);
    b.seal_block(entry);
    let state_ptr = b.block_params(entry)[2];
    let n_val = b.block_params(entry)[4];
    let u_val = b.block_params(entry)[5];
    let z64 = b.ins().iconst(types::I64, 0);
    let has_n = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, n_val, 0);
    b.ins().brif(has_n, chk_u, &[], empty_blk, &[]);

    b.switch_to_block(empty_blk);
    b.seal_block(empty_blk);
    b.ins().return_(&[z64]);

    b.switch_to_block(chk_u);
    b.seal_block(chk_u);
    let u_ok = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, u_val, 0);
    b.ins().brif(u_ok, run_blk, &[], trap_blk, &[]);

    b.switch_to_block(trap_blk);
    b.seal_block(trap_blk);
    let one64 = b.ins().iconst(types::I64, 1);
    b.ins().store(MachMemFlags::trusted(), one64, state_ptr, 8);
    b.ins().return_(&[z64]);

    b.switch_to_block(run_blk);
    b.seal_block(run_blk);
    let rem0_raw = b
        .ins()
        .load(types::I64, MachMemFlags::trusted(), state_ptr, 0);
    let rem0_s = reduce_s(&mut b, elem, rem0_raw);
    let u_s = reduce_s(&mut b, elem, u_val);
    let zs = iconst_s(&mut b, elem, 0);
    let u_ge_w = b
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, u_val, elem.lanes());
    b.ins().brif(
        u_ge_w,
        vec_pre,
        &[],
        tail_hdr,
        &[z64.into(), zs.into(), rem0_s.into()],
    );

    emit_wrap_mod_vec_and_tail(
        &mut b,
        elem,
        (n_val, rem0_s, u_s, zs, z64),
        (vec_pre, tail_hdr, exit_blk),
    );

    b.switch_to_block(exit_blk);
    b.seal_block(exit_blk);
    let out_i64 = b.block_params(exit_blk)[0];
    b.ins().return_(&[out_i64]);
    b.finalize(target_cfg);
}

fn ptr_elem(b: &mut FunctionBuilder<'_>, base: Value, idx: Value, elem: LoopIntElem) -> Value {
    let shift = match elem {
        LoopIntElem::I64 => 3,
        LoopIntElem::I32 => 2,
    };
    let off = b.ins().ishl_imm_s(idx, shift);
    b.ins().iadd(base, off)
}

fn emit_array_step(
    b: &mut FunctionBuilder<'_>,
    op: LoopVecParOp,
    is_vec: bool,
    ptrs: [Value; 4],
    (idx, acc, bcast_val): (Value, Value, Value),
) -> Value {
    let elem = op.elem();
    let ty = if is_vec {
        elem.vec_ty()
    } else {
        elem.scalar_ty()
    };
    let flags = if is_vec {
        simd_unaligned_mem()
    } else {
        MachMemFlags::trusted()
    };
    let [in0, in1, out0, out1] = ptrs;
    match op {
        LoopVecParOp::ArrayMulAddMap { .. } => {
            let pb = ptr_elem(b, in0, idx, elem);
            let pc = ptr_elem(b, in1, idx, elem);
            let pd = ptr_elem(b, out0, idx, elem);
            let pa = ptr_elem(b, out1, idx, elem);
            let vb = b.ins().load(ty, flags, pb, 0);
            let vc = b.ins().load(ty, flags, pc, 0);
            let vd = b.ins().load(ty, flags, pd, 0);
            let prod = b.ins().imul(vb, vc);
            let res = b.ins().iadd(prod, vd);
            b.ins().store(flags, res, pa, 0);
            acc
        }
        LoopVecParOp::ArrayAddScalar { .. } => {
            let pa = ptr_elem(b, out0, idx, elem);
            let va = b.ins().load(ty, flags, pa, 0);
            let res = b.ins().iadd(va, bcast_val);
            b.ins().store(flags, res, pa, 0);
            acc
        }
        LoopVecParOp::DotProductReduce { .. } | LoopVecParOp::WrapModSum { .. } => {
            let pb = ptr_elem(b, in0, idx, elem);
            let pc = ptr_elem(b, in1, idx, elem);
            let vb = b.ins().load(ty, flags, pb, 0);
            let vc = b.ins().load(ty, flags, pc, 0);
            let prod = b.ins().imul(vb, vc);
            b.ins().iadd(acc, prod)
        }
    }
}

fn build_array_op_ir(func: &mut Function, target_cfg: TargetFrontendConfig, op: LoopVecParOp) {
    let elem = op.elem();
    let (s_ty, v_ty, w) = (elem.scalar_ty(), elem.vec_ty(), elem.lanes());
    let is_red = matches!(op, LoopVecParOp::DotProductReduce { .. });
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    let vec_hdr = b.create_block();
    let vec_body = b.create_block();
    let vec_done = b.create_block();
    let tail_hdr = b.create_block();
    let tail_body = b.create_block();
    let exit_blk = b.create_block();
    b.append_block_param(vec_hdr, types::I64);
    b.append_block_param(vec_hdr, v_ty);
    b.append_block_param(tail_hdr, types::I64);
    b.append_block_param(tail_hdr, s_ty);

    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let ptrs = [ps[0], ps[1], ps[2], ps[3]];
    let (len, a1) = (ps[4], ps[5]);
    let z64 = b.ins().iconst(types::I64, 0);
    let zs = iconst_s(&mut b, elem, 0);
    let val_s = reduce_s(&mut b, elem, a1);
    let z_vec = b.ins().splat(v_ty, zs);
    let val_vec = b.ins().splat(v_ty, val_s);
    b.ins().jump(vec_hdr, &[z64.into(), z_vec.into()]);

    b.switch_to_block(vec_hdr);
    let (iv, av) = (b.block_params(vec_hdr)[0], b.block_params(vec_hdr)[1]);
    let iv_next = b.ins().iadd_imm_s(iv, w);
    let more_v = b.ins().icmp(IntCC::SignedLessThanOrEqual, iv_next, len);
    b.ins().brif(more_v, vec_body, &[], vec_done, &[]);

    b.switch_to_block(vec_body);
    let av_next = emit_array_step(&mut b, op, true, ptrs, (iv, av, val_vec));
    b.ins().jump(vec_hdr, &[iv_next.into(), av_next.into()]);
    b.seal_block(vec_body);
    b.seal_block(vec_hdr);

    b.switch_to_block(vec_done);
    b.seal_block(vec_done);
    let init_t = if is_red {
        hsum_vec(&mut b, elem, av)
    } else {
        zs
    };
    b.ins().jump(tail_hdr, &[iv.into(), init_t.into()]);

    b.switch_to_block(tail_hdr);
    let (it, at) = (b.block_params(tail_hdr)[0], b.block_params(tail_hdr)[1]);
    let more_t = b.ins().icmp(IntCC::SignedLessThan, it, len);
    b.ins().brif(more_t, tail_body, &[], exit_blk, &[]);

    b.switch_to_block(tail_body);
    let at_next = emit_array_step(&mut b, op, false, ptrs, (it, at, val_s));
    let it_next = b.ins().iadd_imm_s(it, 1);
    b.ins().jump(tail_hdr, &[it_next.into(), at_next.into()]);
    b.seal_block(tail_body);
    b.seal_block(tail_hdr);

    b.switch_to_block(exit_blk);
    b.seal_block(exit_blk);
    let ret = if is_red {
        extend_i64(&mut b, elem, at)
    } else {
        len
    };
    b.ins().return_(&[ret]);
    b.finalize(target_cfg);
}
