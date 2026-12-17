//! Pure safe Cranelift SSA IR builders (`#![forbid(unsafe_code)]`) for `W7` / `O20`
//! inline serial ring-2 fallback kernels and automatic work-quantum / target-aware
//! dispatch wrappers.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, FuncRef, Function, InstBuilder, MachMemFlags, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};

const TRUSTED: MachMemFlags = MachMemFlags::trusted();
const MAX_SAFE_DIM: i64 = i64::MAX >> 3;

fn idx_addr(b: &mut FunctionBuilder<'_>, base: Value, idx: Value) -> Value {
    let off = b.ins().ishl_imm_u(idx, 3);
    b.ins().iadd(base, off)
}

pub(crate) fn load_i64(b: &mut FunctionBuilder<'_>, base: Value, idx: Value) -> Value {
    let addr = idx_addr(b, base, idx);
    b.ins().load(types::I64, TRUSTED, addr, 0)
}

fn store_i64(b: &mut FunctionBuilder<'_>, base: Value, idx: Value, val: Value) {
    let addr = idx_addr(b, base, idx);
    b.ins().store(TRUSTED, val, addr, 0);
}

fn emit_copy_i64_loop(b: &mut FunctionBuilder<'_>, src: Value, dst: Value, count: Value) {
    let zero = b.ins().iconst(types::I64, 0);
    let (hdr, body, done) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(hdr, types::I64);
    b.ins().jump(hdr, &[BlockArg::Value(zero)]);
    b.switch_to_block(hdr);
    let idx = b.block_params(hdr)[0];
    let cond = b.ins().icmp(IntCC::SignedLessThan, idx, count);
    b.ins().brif(cond, body, &[], done, &[]);
    b.switch_to_block(body);
    b.seal_block(body);
    let v = load_i64(b, src, idx);
    store_i64(b, dst, idx, v);
    let next = b.ins().iadd_imm_s(idx, 1);
    b.ins().jump(hdr, &[BlockArg::Value(next)]);
    b.seal_block(hdr);
    b.switch_to_block(done);
    b.seal_block(done);
}

pub(crate) fn emit_guarded_store_idx(
    b: &mut FunctionBuilder<'_>,
    base: Value,
    idx: Value,
    val: Value,
) {
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, base, 0);
    let (do_store, cont) = (b.create_block(), b.create_block());
    b.ins().brif(non_null, do_store, &[], cont, &[]);
    b.switch_to_block(do_store);
    b.seal_block(do_store);
    store_i64(b, base, idx, val);
    b.ins().jump(cont, &[]);
    b.switch_to_block(cont);
    b.seal_block(cont);
}

fn emit_guarded_copy_i64_loop(b: &mut FunctionBuilder<'_>, src: Value, dst: Value, len: Value) {
    let nz = b.ins().icmp_imm_s(IntCC::NotEqual, dst, 0);
    let (do_b, done_b) = (b.create_block(), b.create_block());
    b.ins().brif(nz, do_b, &[], done_b, &[]);
    b.switch_to_block(do_b);
    b.seal_block(do_b);
    emit_copy_i64_loop(b, src, dst, len);
    b.ins().jump(done_b, &[]);
    b.switch_to_block(done_b);
    b.seal_block(done_b);
}

fn emit_require_non_null(b: &mut FunctionBuilder<'_>, ptrs: &[Value], exit: Block, err_val: Value) {
    let mut any_null = b.ins().icmp_imm_s(IntCC::Equal, ptrs[0], 0);
    for &p in &ptrs[1..] {
        let z = b.ins().icmp_imm_s(IntCC::Equal, p, 0);
        any_null = b.ins().bor(any_null, z);
    }
    let ok_blk = b.create_block();
    b.ins()
        .brif(any_null, exit, &[BlockArg::Value(err_val)], ok_blk, &[]);
    b.switch_to_block(ok_blk);
    b.seal_block(ok_blk);
}

fn emit_serial_n0(
    b: &mut FunctionBuilder<'_>,
    ps: &[Value],
    exit: Block,
    ok_val: Value,
    err_val: Value,
) {
    let (m, left_col, last_row_out, last_col_out, result_out) = (ps[0], ps[3], ps[4], ps[5], ps[7]);
    emit_require_non_null(b, &[left_col], exit, err_val);
    let zero = b.ins().iconst(types::I64, 0);
    let m_p1 = b.ins().iadd_imm_s(m, 1);
    let corner = load_i64(b, left_col, m);
    emit_guarded_store_idx(b, last_row_out, zero, corner);
    emit_guarded_copy_i64_loop(b, left_col, last_col_out, m_p1);
    emit_guarded_store_idx(b, result_out, zero, corner);
    b.ins().jump(exit, &[BlockArg::Value(ok_val)]);
}

fn emit_serial_work_call(
    b: &mut FunctionBuilder<'_>,
    tile_ref: FuncRef,
    ps: &[Value],
    exit: Block,
    ok_val: Value,
    err_val: Value,
) {
    let (m, n, top_row, left_col, last_row_out) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let (last_col_out, env_ptr, result_out, fail_cell_out) = (ps[5], ps[6], ps[7], ps[8]);
    emit_require_non_null(b, &[top_row, left_col, last_row_out], exit, err_val);
    let zero = b.ins().iconst(types::I64, 0);
    let n_p1 = b.ins().iadd_imm_s(n, 1);
    emit_copy_i64_loop(b, top_row, last_row_out, n_p1);
    let top_corner = load_i64(b, top_row, n);
    emit_guarded_store_idx(b, last_col_out, zero, top_corner);
    let left_in = b.ins().iadd_imm_s(left_col, 8);
    let has_lc = b.ins().icmp_imm_s(IntCC::NotEqual, last_col_out, 0);
    let lc_plus8 = b.ins().iadd_imm_s(last_col_out, 8);
    let right_out = b.ins().select(has_lc, lc_plus8, zero);
    let args = [
        zero,
        m,
        zero,
        n,
        last_row_out,
        left_in,
        right_out,
        env_ptr,
        fail_cell_out,
    ];
    let call = b.ins().call(tile_ref, &args);
    let rc = b.inst_results(call)[0];
    let ok = b.ins().icmp_imm_s(IntCC::Equal, rc, -1);
    let ok_blk = b.create_block();
    b.ins().brif(ok, ok_blk, &[], exit, &[BlockArg::Value(rc)]);
    b.switch_to_block(ok_blk);
    b.seal_block(ok_blk);
    let corner = load_i64(b, last_row_out, n);
    emit_guarded_store_idx(b, result_out, zero, corner);
    b.ins().jump(exit, &[BlockArg::Value(ok_val)]);
}

/// Emits native Cranelift SSA for inline serial single-row / ring-2 2D execution:
/// `(m, n, top, left, last_row, last_col, env, result_out, fail_cell_out) -> i64`.
pub(crate) fn build_wavefront_serial_ring2_ir<M: Module>(
    module: &mut M,
    func: &mut Function,
    tile_cb_fid: ClifFuncId,
) {
    let target_cfg = module.target_config();
    let tile_ref = module.declare_func_in_func(tile_cb_fid, func);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps: Vec<Value> = b.block_params(entry).to_vec();
    let (m, n, top_row, last_row_out, last_col_out, result_out) =
        (ps[0], ps[1], ps[2], ps[4], ps[5], ps[7]);
    let (ok_val, err_val, zero) = (
        b.ins().iconst(types::I64, -1),
        b.ins().iconst(types::I64, -2),
        b.ins().iconst(types::I64, 0),
    );
    let (exit, chk_m0, chk_n0) = (b.create_block(), b.create_block(), b.create_block());
    let (m0_blk, n0_blk, work_blk) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(exit, types::I64);
    let (m_neg, n_neg) = (
        b.ins().icmp_imm_s(IntCC::SignedLessThan, m, 0),
        b.ins().icmp_imm_s(IntCC::SignedLessThan, n, 0),
    );
    let (m_max, n_max) = (
        b.ins().icmp_imm_s(IntCC::Equal, m, i64::MAX),
        b.ins().icmp_imm_s(IntCC::Equal, n, i64::MAX),
    );
    let (m_ovf, n_ovf) = (
        b.ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, m, MAX_SAFE_DIM),
        b.ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, n, MAX_SAFE_DIM),
    );
    let maxd_hi = b.ins().bor(m_max, n_max);
    let maxd_ovf = b.ins().bor(m_ovf, n_ovf);
    let (neg, maxd) = (b.ins().bor(m_neg, n_neg), b.ins().bor(maxd_hi, maxd_ovf));
    let bad = b.ins().bor(neg, maxd);
    b.ins()
        .brif(bad, exit, &[BlockArg::Value(err_val)], chk_m0, &[]);

    b.switch_to_block(chk_m0);
    b.seal_block(chk_m0);
    let n_p1 = b.ins().iadd_imm_s(n, 1);
    let is_m0 = b.ins().icmp_imm_s(IntCC::Equal, m, 0);
    b.ins().brif(is_m0, m0_blk, &[], chk_n0, &[]);

    b.switch_to_block(m0_blk);
    b.seal_block(m0_blk);
    emit_require_non_null(&mut b, &[top_row], exit, err_val);
    emit_guarded_copy_i64_loop(&mut b, top_row, last_row_out, n_p1);
    let m0_corner = load_i64(&mut b, top_row, n);
    emit_guarded_store_idx(&mut b, last_col_out, zero, m0_corner);
    emit_guarded_store_idx(&mut b, result_out, zero, m0_corner);
    b.ins().jump(exit, &[BlockArg::Value(ok_val)]);

    b.switch_to_block(chk_n0);
    b.seal_block(chk_n0);
    let is_n0 = b.ins().icmp_imm_s(IntCC::Equal, n, 0);
    b.ins().brif(is_n0, n0_blk, &[], work_blk, &[]);

    b.switch_to_block(n0_blk);
    b.seal_block(n0_blk);
    emit_serial_n0(&mut b, &ps, exit, ok_val, err_val);

    b.switch_to_block(work_blk);
    b.seal_block(work_blk);
    emit_serial_work_call(&mut b, tile_ref, &ps, exit, ok_val, err_val);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let ret = b.block_params(exit)[0];
    b.ins().return_(&[ret]);
    b.finalize(target_cfg);
}

/// Optional parallel dispatch target configuration for [`build_wavefront_auto_dispatch_ir`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct ParallelDispatchTarget {
    pub(crate) rt_tiled_2d_fid: ClifFuncId,
    pub(crate) tile_cb_fid: ClifFuncId,
    pub(crate) tile_r: usize,
    pub(crate) tile_c: usize,
    pub(crate) min_work_quantum: usize,
}

fn emit_serial_dispatch_call(b: &mut FunctionBuilder<'_>, ser_ref: FuncRef, ps: &[Value]) -> Value {
    let call = b.ins().call(
        ser_ref,
        &[
            ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[7], ps[8], ps[10],
        ],
    );
    b.inst_results(call)[0]
}

fn emit_auto_dispatch_branches(
    b: &mut FunctionBuilder<'_>,
    ser_ref: FuncRef,
    rt_ref: FuncRef,
    cb_ref: FuncRef,
    p: ParallelDispatchTarget,
    ps: &[Value],
) {
    let (m, n, workers) = (ps[0], ps[1], ps[6]);
    let m_pos = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, m, 0);
    let n_pos = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, n, 0);
    let not_one = b.ins().icmp_imm_s(IntCC::NotEqual, workers, 1);
    let cells = b.ins().imul(m, n);
    let hi = b.ins().umulhi(m, n);
    let hi_nz = b.ins().icmp_imm_s(IntCC::NotEqual, hi, 0);
    let min_q = b.ins().iconst(types::I64, p.min_work_quantum as i64);
    let ge_q = b
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, cells, min_q);
    let over_q = b.ins().bor(hi_nz, ge_q);
    let c0 = b.ins().band(m_pos, n_pos);
    let c1 = b.ins().band(c0, not_one);
    let take_par = b.ins().band(c1, over_q);

    let (par_blk, ser_blk) = (b.create_block(), b.create_block());
    b.ins().brif(take_par, par_blk, &[], ser_blk, &[]);

    b.switch_to_block(par_blk);
    b.seal_block(par_blk);
    let tile_r_v = b.ins().iconst(types::I64, p.tile_r as i64);
    let tile_c_v = b.ins().iconst(types::I64, p.tile_c as i64);
    let cb_addr = b.ins().func_addr(types::I64, cb_ref);
    let par_call = b.ins().call(
        rt_ref,
        &[
            ps[0], ps[1], tile_r_v, tile_c_v, ps[2], ps[3], ps[4], ps[5], ps[6], cb_addr, ps[7],
            ps[8], ps[9], ps[10],
        ],
    );
    let par_rc = b.inst_results(par_call)[0];
    b.ins().return_(&[par_rc]);

    b.switch_to_block(ser_blk);
    b.seal_block(ser_blk);
    let ser_rc = emit_serial_dispatch_call(b, ser_ref, ps);
    b.ins().return_(&[ser_rc]);
}

/// Emits native Cranelift SSA for the automatic 2D wavefront dispatch wrapper:
/// `(m, n, top, left, last_row, last_col, workers, env, res, fail_w, fail_c) -> i64`.
pub(crate) fn build_wavefront_auto_dispatch_ir<M: Module>(
    module: &mut M,
    func: &mut Function,
    serial_fid: ClifFuncId,
    parallel: Option<ParallelDispatchTarget>,
) {
    let target_cfg = module.target_config();
    let ser_ref = module.declare_func_in_func(serial_fid, func);
    let par_refs = parallel.map(|p| {
        (
            module.declare_func_in_func(p.rt_tiled_2d_fid, func),
            module.declare_func_in_func(p.tile_cb_fid, func),
            p,
        )
    });
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps: Vec<Value> = b.block_params(entry).to_vec();
    match par_refs {
        Some((rt_ref, cb_ref, p)) => {
            emit_auto_dispatch_branches(&mut b, ser_ref, rt_ref, cb_ref, p, &ps);
        }
        None => {
            let rc = emit_serial_dispatch_call(&mut b, ser_ref, &ps);
            b.ins().return_(&[rc]);
        }
    }
    b.finalize(target_cfg);
}
