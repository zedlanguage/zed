//! Pure safe Cranelift SSA IR builders (`#![forbid(unsafe_code)]`) for `W7`
//! `R x C` anti-diagonal tiled 2D wavefront callbacks, inline serial ring-2
//! fallback kernels, and automatic work-quantum / target-aware dispatch wrappers.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, FuncRef, Function, InstBuilder, MachMemFlags, Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};

use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_body_ssa::{FailSink, emit_body_ssa};

fn load_i64(b: &mut FunctionBuilder<'_>, base: Value, idx: Value) -> Value {
    let off = b.ins().ishl_imm_u(idx, 3);
    let addr = b.ins().iadd(base, off);
    b.ins().load(types::I64, MachMemFlags::trusted(), addr, 0)
}

fn store_i64(b: &mut FunctionBuilder<'_>, base: Value, idx: Value, val: Value) {
    let off = b.ins().ishl_imm_u(idx, 3);
    let addr = b.ins().iadd(base, off);
    b.ins().store(MachMemFlags::trusted(), val, addr, 0);
}

#[expect(
    clippy::too_many_arguments,
    reason = "cell evaluation helper threads builder, optional ZIR body, inputs, neighbor values, coordinates, and fail sink"
)]
fn emit_2d_cell_val(
    b: &mut FunctionBuilder<'_>,
    body: Option<&LoopBodyProgram>,
    ca: Value,
    cb: Value,
    up: Value,
    left: Value,
    diag: Value,
    r: Value,
    c: Value,
    sink: FailSink,
) -> Value {
    if let Some(prog) = body {
        return emit_body_ssa(b, prog, &[ca, cb, up, left, diag, r, c], sink);
    }
    let neq = b.ins().icmp(IntCC::NotEqual, ca, cb);
    let cost = b.ins().uextend(types::I64, neq);
    let sub = b.ins().iadd(diag, cost);
    let ul = b.ins().smin(up, left);
    let ul_p1 = b.ins().iadd_imm_s(ul, 1);
    b.ins().smin(sub, ul_p1)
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

fn emit_guarded_store_idx(b: &mut FunctionBuilder<'_>, base: Value, idx: Value, val: Value) {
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

struct TileLoopVals {
    c0: Value,
    w: Value,
    b_ptr: Value,
    row_buf: Value,
    fail_cell_out: Value,
    r: Value,
    ca: Value,
    r_stride: Value,
    exit: Block,
}

fn emit_tile_col_loop(
    b: &mut FunctionBuilder<'_>,
    body: Option<&LoopBodyProgram>,
    tv: &TileLoopVals,
    diag0: Value,
    left0: Value,
) -> Value {
    let one = b.ins().iconst(types::I64, 1);
    let (col_hdr, col_body, row_tail) = (b.create_block(), b.create_block(), b.create_block());
    for _ in 0..3 {
        b.append_block_param(col_hdr, types::I64);
    }
    b.append_block_param(row_tail, types::I64);
    b.ins().jump(
        col_hdr,
        &[
            BlockArg::Value(one),
            BlockArg::Value(diag0),
            BlockArg::Value(left0),
        ],
    );
    b.switch_to_block(col_hdr);
    let cps = b.block_params(col_hdr);
    let (x, diag, left) = (cps[0], cps[1], cps[2]);
    let col_cond = b.ins().icmp(IntCC::SignedLessThanOrEqual, x, tv.w);
    b.ins()
        .brif(col_cond, col_body, &[], row_tail, &[BlockArg::Value(left)]);

    b.switch_to_block(col_body);
    b.seal_block(col_body);
    let c = b.ins().iadd(tv.c0, x);
    let cm1 = b.ins().iadd_imm_s(c, -1);
    let b_addr = b.ins().iadd(tv.b_ptr, cm1);
    let cb = b
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), b_addr, 0);
    let up = load_i64(b, tv.row_buf, x);
    let cell_idx = b.ins().iadd(tv.r_stride, c);
    let val = emit_2d_cell_val(
        b,
        body,
        tv.ca,
        cb,
        up,
        left,
        diag,
        tv.r,
        c,
        FailSink::LoopExit {
            exit_blk: tv.exit,
            fail_idx_out: tv.fail_cell_out,
            idx_val: cell_idx,
        },
    );
    store_i64(b, tv.row_buf, x, val);
    let next_x = b.ins().iadd_imm_s(x, 1);
    b.ins().jump(
        col_hdr,
        &[
            BlockArg::Value(next_x),
            BlockArg::Value(up),
            BlockArg::Value(val),
        ],
    );
    b.seal_block(col_hdr);

    b.switch_to_block(row_tail);
    b.seal_block(row_tail);
    b.block_params(row_tail)[0]
}

/// Emits native Cranelift SSA for a `WavefrontTile2DCb` tile kernel:
/// `(r0, r1, c0, c1, row_buf, left_in, right_out, env_ptr, fail_cell_out) -> i64`.
pub(crate) fn build_wavefront_tile_2d_cb_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    body: Option<&LoopBodyProgram>,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (r0, r1, c0, c1) = (ps[0], ps[1], ps[2], ps[3]);
    let (row_buf, left_in, right_out, env_ptr, fail_cell_out) = (ps[4], ps[5], ps[6], ps[7], ps[8]);
    let (h, w) = (b.ins().isub(r1, r0), b.ins().isub(c1, c0));
    let a_ptr = b
        .ins()
        .load(types::I64, MachMemFlags::trusted(), env_ptr, 0);
    let b_ptr = b
        .ins()
        .load(types::I64, MachMemFlags::trusted(), env_ptr, 8);
    let cols_stride = b
        .ins()
        .load(types::I64, MachMemFlags::trusted(), env_ptr, 16);
    let (ok_val, zero) = (
        b.ins().iconst(types::I64, -1),
        b.ins().iconst(types::I64, 0),
    );
    let (row_hdr, row_body, exit) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(row_hdr, types::I64);
    b.append_block_param(exit, types::I64);
    b.ins().jump(row_hdr, &[BlockArg::Value(zero)]);

    b.switch_to_block(row_hdr);
    let k = b.block_params(row_hdr)[0];
    let row_cond = b.ins().icmp(IntCC::SignedLessThan, k, h);
    b.ins()
        .brif(row_cond, row_body, &[], exit, &[BlockArg::Value(ok_val)]);

    b.switch_to_block(row_body);
    b.seal_block(row_body);
    let r_base = b.ins().iadd(r0, k);
    let r = b.ins().iadd_imm_s(r_base, 1);
    let diag0 = b
        .ins()
        .load(types::I64, MachMemFlags::trusted(), row_buf, 0);
    let left0 = load_i64(&mut b, left_in, k);
    b.ins().store(MachMemFlags::trusted(), left0, row_buf, 0);
    let a_addr = b.ins().iadd(a_ptr, r_base);
    let ca = b
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), a_addr, 0);
    let tv = TileLoopVals {
        c0,
        w,
        b_ptr,
        row_buf,
        fail_cell_out,
        r,
        ca,
        r_stride: b.ins().imul(r, cols_stride),
        exit,
    };
    let row_end_val = emit_tile_col_loop(&mut b, body, &tv, diag0, left0);
    emit_guarded_store_idx(&mut b, right_out, k, row_end_val);
    let next_k = b.ins().iadd_imm_s(k, 1);
    b.ins().jump(row_hdr, &[BlockArg::Value(next_k)]);
    b.seal_block(row_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let ret = b.block_params(exit)[0];
    b.ins().return_(&[ret]);
    b.finalize(target_cfg);
}

#[expect(
    clippy::too_many_arguments,
    reason = "degenerate n==0 serial boundary helper threads builder, dims, boundary pointers, exit block, and ok sentinel"
)]
fn emit_serial_n0(
    b: &mut FunctionBuilder<'_>,
    m: Value,
    left_col: Value,
    last_row_out: Value,
    last_col_out: Value,
    result_out: Value,
    exit: Block,
    ok_val: Value,
) {
    let zero = b.ins().iconst(types::I64, 0);
    let m_p1 = b.ins().iadd_imm_s(m, 1);
    let corner = load_i64(b, left_col, m);
    b.ins()
        .store(MachMemFlags::trusted(), corner, last_row_out, 0);
    let has_lc = b.ins().icmp_imm_s(IntCC::NotEqual, last_col_out, 0);
    let (copy_lc, after_lc) = (b.create_block(), b.create_block());
    b.ins().brif(has_lc, copy_lc, &[], after_lc, &[]);
    b.switch_to_block(copy_lc);
    b.seal_block(copy_lc);
    emit_copy_i64_loop(b, left_col, last_col_out, m_p1);
    b.ins().jump(after_lc, &[]);
    b.switch_to_block(after_lc);
    b.seal_block(after_lc);
    emit_guarded_store_idx(b, result_out, zero, corner);
    b.ins().jump(exit, &[BlockArg::Value(ok_val)]);
}

fn emit_serial_work_call(
    b: &mut FunctionBuilder<'_>,
    tile_ref: FuncRef,
    ps: &[Value],
    exit: Block,
    ok_val: Value,
) {
    let (m, n, top_row, left_col, last_row_out, last_col_out, env_ptr, result_out, fail_cell_out) = (
        ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[6], ps[7], ps[8],
    );
    let zero = b.ins().iconst(types::I64, 0);
    let n_p1 = b.ins().iadd_imm_s(n, 1);
    emit_copy_i64_loop(b, top_row, last_row_out, n_p1);
    let top_corner = load_i64(b, top_row, n);
    emit_guarded_store_idx(b, last_col_out, zero, top_corner);
    let left_in = b.ins().iadd_imm_s(left_col, 8);
    let has_lc = b.ins().icmp_imm_s(IntCC::NotEqual, last_col_out, 0);
    let lc_plus8 = b.ins().iadd_imm_s(last_col_out, 8);
    let right_out = b.ins().select(has_lc, lc_plus8, zero);
    let call = b.ins().call(
        tile_ref,
        &[
            zero,
            m,
            zero,
            n,
            last_row_out,
            left_in,
            right_out,
            env_ptr,
            fail_cell_out,
        ],
    );
    let rc = b.inst_results(call)[0];
    let ok = b.ins().icmp_imm_s(IntCC::SignedLessThan, rc, 0);
    let ok_blk = b.create_block();
    b.ins().brif(ok, ok_blk, &[], exit, &[BlockArg::Value(rc)]);
    b.switch_to_block(ok_blk);
    b.seal_block(ok_blk);
    let corner = load_i64(b, last_row_out, n);
    emit_guarded_store_idx(b, result_out, zero, corner);
    b.ins().jump(exit, &[BlockArg::Value(ok_val)]);
}

/// Emits native Cranelift SSA for inline serial single-row / ring-2 2D execution:
/// `(m, n, top_row, left_col, last_row_out, last_col_out, env_ptr, result_out, fail_cell_out) -> i64`.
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
    let (m, n, top_row, left_col, last_row_out, last_col_out, result_out) =
        (ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[7]);
    let (ok_val, zero) = (
        b.ins().iconst(types::I64, -1),
        b.ins().iconst(types::I64, 0),
    );
    let n_p1 = b.ins().iadd_imm_s(n, 1);
    let (exit, chk_n0, m0_blk, n0_blk, work_blk) = (
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
    );
    b.append_block_param(exit, types::I64);
    let is_m0 = b.ins().icmp_imm_s(IntCC::Equal, m, 0);
    b.ins().brif(is_m0, m0_blk, &[], chk_n0, &[]);

    b.switch_to_block(m0_blk);
    b.seal_block(m0_blk);
    emit_copy_i64_loop(&mut b, top_row, last_row_out, n_p1);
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
    emit_serial_n0(
        &mut b,
        m,
        left_col,
        last_row_out,
        last_col_out,
        result_out,
        exit,
        ok_val,
    );

    b.switch_to_block(work_blk);
    b.seal_block(work_blk);
    emit_serial_work_call(&mut b, tile_ref, &ps, exit, ok_val);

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
    let min_q = b.ins().iconst(types::I64, p.min_work_quantum as i64);
    let over_q = b
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, cells, min_q);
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
/// `(m, n, top_row, left_col, last_row_out, last_col_out, workers, env_ptr, result_out, fail_wave_out, fail_cell_out) -> i64`.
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
