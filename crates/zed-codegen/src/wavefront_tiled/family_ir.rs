//! Pure safe Cranelift SSA IR builders (`#![forbid(unsafe_code)]`) for
//! declarative 2D wavefront family tile callbacks (with Audit #41 interior-tile
//! boundary unswitching) and `col0` boundary initializers.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_body_ssa::{FailSink, emit_body_ssa};

use super::unswitch::{SeqElemKind, WavefrontTileInputSpec, unswitch_wavefront_2d_interior_body};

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

fn load_seq_elem(b: &mut FunctionBuilder<'_>, base: Value, idx: Value, kind: SeqElemKind) -> Value {
    match kind {
        SeqElemKind::None => b.ins().iconst(types::I64, 0),
        SeqElemKind::U8 => {
            let addr = b.ins().iadd(base, idx);
            b.ins().uload8(types::I64, MachMemFlags::trusted(), addr, 0)
        }
        SeqElemKind::I64 => load_i64(b, base, idx),
    }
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

struct TileEmitCtx<'a> {
    r0: Value,
    c0: Value,
    h: Value,
    w: Value,
    a_ptr: Value,
    b_ptr: Value,
    cols_stride: Value,
    row_buf: Value,
    left_in: Value,
    right_out: Value,
    fail_cell_out: Value,
    extras: &'a [Value],
    spec: WavefrontTileInputSpec,
    exit: Block,
    ok_val: Value,
}

fn emit_cell_val(
    b: &mut FunctionBuilder<'_>,
    body: Option<&LoopBodyProgram>,
    args: &[Value],
    sink: FailSink,
) -> Value {
    if let Some(prog) = body {
        return emit_body_ssa(b, prog, args, sink);
    }
    let (ca, cb, up, left, diag) = (args[0], args[1], args[2], args[3], args[4]);
    let neq = b.ins().icmp(IntCC::NotEqual, ca, cb);
    let cost = b.ins().uextend(types::I64, neq);
    let sub = b.ins().iadd(diag, cost);
    let ul = b.ins().smin(up, left);
    let ul_p1 = b.ins().iadd_imm_s(ul, 1);
    b.ins().smin(sub, ul_p1)
}

fn emit_tile_row_loop(
    b: &mut FunctionBuilder<'_>,
    tc: &TileEmitCtx<'_>,
    body: Option<&LoopBodyProgram>,
) {
    let (zero, one) = (b.ins().iconst(types::I64, 0), b.ins().iconst(types::I64, 1));
    let (row_hdr, row_body) = (b.create_block(), b.create_block());
    b.append_block_param(row_hdr, types::I64);
    b.ins().jump(row_hdr, &[BlockArg::Value(zero)]);

    b.switch_to_block(row_hdr);
    let k = b.block_params(row_hdr)[0];
    let row_cond = b.ins().icmp(IntCC::SignedLessThan, k, tc.h);
    b.ins().brif(
        row_cond,
        row_body,
        &[],
        tc.exit,
        &[BlockArg::Value(tc.ok_val)],
    );

    b.switch_to_block(row_body);
    b.seal_block(row_body);
    let r_base = b.ins().iadd(tc.r0, k);
    let r = b.ins().iadd_imm_s(r_base, 1);
    let diag0 = b
        .ins()
        .load(types::I64, MachMemFlags::trusted(), tc.row_buf, 0);
    let left0 = load_i64(b, tc.left_in, k);
    b.ins().store(MachMemFlags::trusted(), left0, tc.row_buf, 0);
    let ca = load_seq_elem(b, tc.a_ptr, r_base, tc.spec.a_kind);
    let r_stride = b.ins().imul(r, tc.cols_stride);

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
    let col_cond = b.ins().icmp(IntCC::SignedLessThanOrEqual, x, tc.w);
    b.ins()
        .brif(col_cond, col_body, &[], row_tail, &[BlockArg::Value(left)]);

    b.switch_to_block(col_body);
    b.seal_block(col_body);
    let c = b.ins().iadd(tc.c0, x);
    let cm1 = b.ins().iadd_imm_s(c, -1);
    let cb = load_seq_elem(b, tc.b_ptr, cm1, tc.spec.b_kind);
    let up = load_i64(b, tc.row_buf, x);
    let cell_idx = b.ins().iadd(r_stride, c);
    let mut cell_args = Vec::with_capacity(7 + tc.extras.len());
    cell_args.extend_from_slice(&[ca, cb, up, left, diag, r, c]);
    cell_args.extend_from_slice(tc.extras);
    let val = emit_cell_val(
        b,
        body,
        &cell_args,
        FailSink::LoopExit {
            exit_blk: tc.exit,
            fail_idx_out: tc.fail_cell_out,
            idx_val: cell_idx,
        },
    );
    store_i64(b, tc.row_buf, x, val);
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
    let row_end = b.block_params(row_tail)[0];
    emit_guarded_store_idx(b, tc.right_out, k, row_end);
    let next_k = b.ins().iadd_imm_s(k, 1);
    b.ins().jump(row_hdr, &[BlockArg::Value(next_k)]);
    b.seal_block(row_hdr);
}

/// Emits native Cranelift SSA for a `WavefrontTile2DCb` tile kernel with
/// interior-tile boundary unswitching (`r0 > 0 && c0 > 0` fast path) and
/// hoisted `extras[0..extra_count]` scalar loads.
pub(crate) fn build_wavefront_tile_2d_family_cb_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    body: Option<&LoopBodyProgram>,
    spec: WavefrontTileInputSpec,
) {
    let unswitch = body.map(unswitch_wavefront_2d_interior_body);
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
    let mut extras = Vec::with_capacity(spec.extra_count);
    if spec.extra_count > 0 {
        let ep = b
            .ins()
            .load(types::I64, MachMemFlags::trusted(), env_ptr, 24);
        for idx in 0..spec.extra_count {
            extras.push(
                b.ins()
                    .load(types::I64, MachMemFlags::trusted(), ep, (idx * 8) as i32),
            );
        }
    }
    let exit = b.create_block();
    b.append_block_param(exit, types::I64);
    let ok_val = b.ins().iconst(types::I64, -1);
    let tc = TileEmitCtx {
        r0,
        c0,
        h,
        w,
        a_ptr,
        b_ptr,
        cols_stride,
        row_buf,
        left_in,
        right_out,
        fail_cell_out,
        extras: &extras,
        spec,
        exit,
        ok_val,
    };

    if let Some(int_body) = unswitch.as_ref().and_then(|u| u.interior_body.as_ref()) {
        let r0_pos = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, r0, 0);
        let c0_pos = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, c0, 0);
        let is_int = b.ins().band(r0_pos, c0_pos);
        let (int_blk, brd_blk) = (b.create_block(), b.create_block());
        b.ins().brif(is_int, int_blk, &[], brd_blk, &[]);

        b.switch_to_block(int_blk);
        b.seal_block(int_blk);
        emit_tile_row_loop(&mut b, &tc, Some(int_body));

        b.switch_to_block(brd_blk);
        b.seal_block(brd_blk);
        emit_tile_row_loop(&mut b, &tc, body);
    } else {
        emit_tile_row_loop(&mut b, &tc, body);
    }

    b.switch_to_block(exit);
    b.seal_block(exit);
    let ret = b.block_params(exit)[0];
    b.ins().return_(&[ret]);
    b.finalize(target_cfg);
}

/// Emits native Cranelift SSA for `WavefrontCol0Cb`: `(i: i64, extras_ptr: *const i64) -> i64`.
pub(crate) fn build_wavefront_col0_cb_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    col0_body: &LoopBodyProgram,
    extra_count: usize,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let (i_val, extras_ptr) = {
        let ps = b.block_params(entry);
        (ps[0], ps[1])
    };
    let mut args = Vec::with_capacity(1 + extra_count);
    args.push(i_val);
    for idx in 0..extra_count {
        args.push(b.ins().load(
            types::I64,
            MachMemFlags::trusted(),
            extras_ptr,
            (idx * 8) as i32,
        ));
    }
    let res = emit_body_ssa(&mut b, col0_body, &args, FailSink::None);
    b.ins().return_(&[res]);
    b.finalize(target_cfg);
}
