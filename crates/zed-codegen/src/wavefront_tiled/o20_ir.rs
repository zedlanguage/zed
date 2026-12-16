//! Pure safe Cranelift SSA IR builder (`#![forbid(unsafe_code)]`) for `O20`
//! 4x-unrolled, hoisted-pointer, critical-path-shortened `WavefrontTile2DCb` kernels
//! parameterized by [`WavefrontElemKind`] (`BytesU8` or `DenseI64`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_body_ssa::{FailSink, emit_body_ssa};
use crate::wavefront_tiled::WavefrontElemKind;
use crate::wavefront_tiled_ir::{emit_guarded_store_idx, load_i64};

const TRUSTED: MachMemFlags = MachMemFlags::trusted();

fn load_sym_at(
    b: &mut FunctionBuilder<'_>,
    ptr: Value,
    off: i32,
    kind: WavefrontElemKind,
) -> Value {
    match kind {
        WavefrontElemKind::BytesU8 => b.ins().uload8(types::I64, TRUSTED, ptr, off),
        WavefrontElemKind::DenseI64 => b.ins().load(types::I64, TRUSTED, ptr, off),
    }
}

fn scale_sym_idx(b: &mut FunctionBuilder<'_>, idx: Value, kind: WavefrontElemKind) -> Value {
    match kind {
        WavefrontElemKind::BytesU8 => idx,
        WavefrontElemKind::DenseI64 => b.ins().ishl_imm_u(idx, 3),
    }
}

/// Computes `min(diag + (ca != cb), up + 1)` completely off the `left` critical path.
fn emit_edit_off_path(
    b: &mut FunctionBuilder<'_>,
    ca: Value,
    cb: Value,
    diag: Value,
    up: Value,
) -> Value {
    let neq = b.ins().icmp(IntCC::NotEqual, ca, cb);
    let cost = b.ins().uextend(types::I64, neq);
    let sub = b.ins().iadd(diag, cost);
    let up_p1 = b.ins().iadd_imm_s(up, 1);
    b.ins().smin(sub, up_p1)
}

fn step_left(b: &mut FunctionBuilder<'_>, best_off: Value, left: Value) -> Value {
    let lp1 = b.ins().iadd_imm_s(left, 1);
    b.ins().smin(best_off, lp1)
}

struct TileLoopVals {
    c0: Value,
    w: Value,
    b_base: Value,
    row_start: Value,
    fail_cell_out: Value,
    r: Value,
    ca: Value,
    r_stride: Value,
    exit: Block,
    elem_kind: WavefrontElemKind,
}

fn emit_unroll4_cells(
    b: &mut FunctionBuilder<'_>,
    tv: &TileLoopVals,
    rptr: Value,
    bptr: Value,
    diag: Value,
    left: Value,
) -> (Value, Value) {
    let s = tv.elem_kind.byte_size() as i32;
    let cb0 = load_sym_at(b, bptr, 0, tv.elem_kind);
    let cb1 = load_sym_at(b, bptr, s, tv.elem_kind);
    let cb2 = load_sym_at(b, bptr, s * 2, tv.elem_kind);
    let cb3 = load_sym_at(b, bptr, s * 3, tv.elem_kind);
    let up0 = b.ins().load(types::I64, TRUSTED, rptr, 0);
    let up1 = b.ins().load(types::I64, TRUSTED, rptr, 8);
    let up2 = b.ins().load(types::I64, TRUSTED, rptr, 16);
    let up3 = b.ins().load(types::I64, TRUSTED, rptr, 24);
    let o0 = emit_edit_off_path(b, tv.ca, cb0, diag, up0);
    let o1 = emit_edit_off_path(b, tv.ca, cb1, up0, up1);
    let o2 = emit_edit_off_path(b, tv.ca, cb2, up1, up2);
    let o3 = emit_edit_off_path(b, tv.ca, cb3, up2, up3);
    let v0 = step_left(b, o0, left);
    let v1 = step_left(b, o1, v0);
    let v2 = step_left(b, o2, v1);
    let v3 = step_left(b, o3, v2);
    b.ins().store(TRUSTED, v0, rptr, 0);
    b.ins().store(TRUSTED, v1, rptr, 8);
    b.ins().store(TRUSTED, v2, rptr, 16);
    b.ins().store(TRUSTED, v3, rptr, 24);
    (up3, v3)
}

fn jump5(b: &mut FunctionBuilder<'_>, dst: Block, a: [Value; 5]) {
    let args = a.map(BlockArg::Value);
    b.ins().jump(dst, &args);
}

/// Emits a 4x-unrolled, pointer-stepped, critical-path-shortened Levenshtein column sweep
/// with a scalar tail for `w % 4` remaining columns (zero bounds/tag/RC checks).
fn emit_tile_col_loop_fast(
    b: &mut FunctionBuilder<'_>,
    tv: &TileLoopVals,
    diag0: Value,
    left0: Value,
) -> Value {
    let s = tv.elem_kind.byte_size();
    let (u4_hdr, u4_body) = (b.create_block(), b.create_block());
    let (tail_hdr, tail_body, done) = (b.create_block(), b.create_block(), b.create_block());
    for blk in [u4_hdr, tail_hdr] {
        for _ in 0..5 {
            b.append_block_param(blk, types::I64);
        }
    }
    b.append_block_param(done, types::I64);
    jump5(b, u4_hdr, [tv.w, tv.row_start, tv.b_base, diag0, left0]);

    b.switch_to_block(u4_hdr);
    let p = b.block_params(u4_hdr);
    let (rem, rptr, bptr, diag, left) = (p[0], p[1], p[2], p[3], p[4]);
    let has4 = b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, rem, 4);
    let tail_args = [rem, rptr, bptr, diag, left].map(BlockArg::Value);
    b.ins().brif(has4, u4_body, &[], tail_hdr, &tail_args);

    b.switch_to_block(u4_body);
    b.seal_block(u4_body);
    let (up3, v3) = emit_unroll4_cells(b, tv, rptr, bptr, diag, left);
    let next = [
        b.ins().iadd_imm_s(rem, -4),
        b.ins().iadd_imm_s(rptr, 32),
        b.ins().iadd_imm_s(bptr, s * 4),
        up3,
        v3,
    ];
    jump5(b, u4_hdr, next);
    b.seal_block(u4_hdr);

    b.switch_to_block(tail_hdr);
    let tp = b.block_params(tail_hdr);
    let (trem, trptr, tbptr, tdiag, tleft) = (tp[0], tp[1], tp[2], tp[3], tp[4]);
    let has1 = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, trem, 0);
    b.ins()
        .brif(has1, tail_body, &[], done, &[BlockArg::Value(tleft)]);

    b.switch_to_block(tail_body);
    b.seal_block(tail_body);
    let cb = load_sym_at(b, tbptr, 0, tv.elem_kind);
    let up = b.ins().load(types::I64, TRUSTED, trptr, 0);
    let off = emit_edit_off_path(b, tv.ca, cb, tdiag, up);
    let val = step_left(b, off, tleft);
    b.ins().store(TRUSTED, val, trptr, 0);
    let trem_n = b.ins().iadd_imm_s(trem, -1);
    let trptr_n = b.ins().iadd_imm_s(trptr, 8);
    let tbptr_n = b.ins().iadd_imm_s(tbptr, s);
    jump5(b, tail_hdr, [trem_n, trptr_n, tbptr_n, up, val]);
    b.seal_block(tail_hdr);

    b.switch_to_block(done);
    b.seal_block(done);
    b.block_params(done)[0]
}

fn emit_tile_col_loop_body(
    b: &mut FunctionBuilder<'_>,
    prog: &LoopBodyProgram,
    tv: &TileLoopVals,
    diag0: Value,
    left0: Value,
) -> Value {
    let one = b.ins().iconst(types::I64, 1);
    let step_b = tv.elem_kind.byte_size();
    let (col_hdr, col_body, row_tail) = (b.create_block(), b.create_block(), b.create_block());
    for _ in 0..5 {
        b.append_block_param(col_hdr, types::I64);
    }
    b.append_block_param(row_tail, types::I64);
    jump5(b, col_hdr, [one, tv.row_start, tv.b_base, diag0, left0]);
    b.switch_to_block(col_hdr);
    let cps = b.block_params(col_hdr);
    let (x, rptr, bptr, diag, left) = (cps[0], cps[1], cps[2], cps[3], cps[4]);
    let col_cond = b.ins().icmp(IntCC::SignedLessThanOrEqual, x, tv.w);
    b.ins()
        .brif(col_cond, col_body, &[], row_tail, &[BlockArg::Value(left)]);

    b.switch_to_block(col_body);
    b.seal_block(col_body);
    let c = b.ins().iadd(tv.c0, x);
    let cb = load_sym_at(b, bptr, 0, tv.elem_kind);
    let up = b.ins().load(types::I64, TRUSTED, rptr, 0);
    let cell_idx = b.ins().iadd(tv.r_stride, c);
    let sink = FailSink::LoopExit {
        exit_blk: tv.exit,
        fail_idx_out: tv.fail_cell_out,
        idx_val: cell_idx,
    };
    let val = emit_body_ssa(b, prog, &[tv.ca, cb, up, left, diag, tv.r, c], sink);
    b.ins().store(TRUSTED, val, rptr, 0);
    let next_x = b.ins().iadd_imm_s(x, 1);
    let next_r = b.ins().iadd_imm_s(rptr, 8);
    let next_b = b.ins().iadd_imm_s(bptr, step_b);
    jump5(b, col_hdr, [next_x, next_r, next_b, up, val]);
    b.seal_block(col_hdr);

    b.switch_to_block(row_tail);
    b.seal_block(row_tail);
    b.block_params(row_tail)[0]
}

/// Emits native Cranelift SSA for a `WavefrontTile2DCb` tile kernel parameterized by `elem_kind`:
/// `(r0, r1, c0, c1, row_buf, left_in, right_out, env_ptr, fail_cell_out) -> i64`.
pub(crate) fn build_wavefront_tile_2d_cb_ir_typed(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    body: Option<&LoopBodyProgram>,
    elem_kind: WavefrontElemKind,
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
    let a_ptr = b.ins().load(types::I64, TRUSTED, env_ptr, 0);
    let b_ptr = b.ins().load(types::I64, TRUSTED, env_ptr, 8);
    let cols_stride = b.ins().load(types::I64, TRUSTED, env_ptr, 16);
    let r0_off = scale_sym_idx(&mut b, r0, elem_kind);
    let c0_off = scale_sym_idx(&mut b, c0, elem_kind);
    let (a_start, b_base) = (b.ins().iadd(a_ptr, r0_off), b.ins().iadd(b_ptr, c0_off));
    let row_start = b.ins().iadd_imm_s(row_buf, 8);
    let (ok_val, zero) = (
        b.ins().iconst(types::I64, -1),
        b.ins().iconst(types::I64, 0),
    );
    let (row_hdr, row_body, exit) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(row_hdr, types::I64);
    b.append_block_param(row_hdr, types::I64);
    b.append_block_param(exit, types::I64);
    b.ins()
        .jump(row_hdr, &[BlockArg::Value(zero), BlockArg::Value(a_start)]);

    b.switch_to_block(row_hdr);
    let (k, a_cur) = (b.block_params(row_hdr)[0], b.block_params(row_hdr)[1]);
    let row_cond = b.ins().icmp(IntCC::SignedLessThan, k, h);
    b.ins()
        .brif(row_cond, row_body, &[], exit, &[BlockArg::Value(ok_val)]);

    b.switch_to_block(row_body);
    b.seal_block(row_body);
    let r0k = b.ins().iadd(r0, k);
    let r = b.ins().iadd_imm_s(r0k, 1);
    let diag0 = b.ins().load(types::I64, TRUSTED, row_buf, 0);
    let left0 = load_i64(&mut b, left_in, k);
    b.ins().store(TRUSTED, left0, row_buf, 0);
    let ca = load_sym_at(&mut b, a_cur, 0, elem_kind);
    let r_stride = body.map_or(zero, |_| b.ins().imul(r, cols_stride));
    let tv = TileLoopVals {
        c0,
        w,
        b_base,
        row_start,
        fail_cell_out,
        r,
        ca,
        r_stride,
        exit,
        elem_kind,
    };
    let row_end_val = match body {
        Some(prog) => emit_tile_col_loop_body(&mut b, prog, &tv, diag0, left0),
        None => emit_tile_col_loop_fast(&mut b, &tv, diag0, left0),
    };
    emit_guarded_store_idx(&mut b, right_out, k, row_end_val);
    let next_k = b.ins().iadd_imm_s(k, 1);
    let next_a = b.ins().iadd_imm_s(a_cur, elem_kind.byte_size());
    b.ins()
        .jump(row_hdr, &[BlockArg::Value(next_k), BlockArg::Value(next_a)]);
    b.seal_block(row_hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let ret = b.block_params(exit)[0];
    b.ins().return_(&[ret]);
    b.finalize(target_cfg);
}
