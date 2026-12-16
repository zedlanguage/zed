//! Pure safe Cranelift SSA IR builders (`#![forbid(unsafe_code)]`) for
//! declarative 2D wavefront family tile callbacks (with Audit #41 interior-tile
//! boundary unswitching, general-purpose critical-path reassociation, hoisted
//! pointer stepping, and 4x unrolling) and `col0` boundary initializers.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, Function, InstBuilder, MachMemFlags, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_body_ssa::{FailSink, emit_body_ssa};

use super::unswitch::{SeqElemKind, WavefrontTileInputSpec, unswitch_wavefront_2d_interior_body};

#[path = "family_opt.rs"]
pub(super) mod opt;

const TRUSTED: MachMemFlags = MachMemFlags::trusted();

fn seq_stride(kind: SeqElemKind) -> i64 {
    match kind {
        SeqElemKind::None => 0,
        SeqElemKind::U8 => 1,
        SeqElemKind::I64 => 8,
    }
}

fn scale_seq_idx(b: &mut FunctionBuilder<'_>, idx: Value, kind: SeqElemKind) -> Value {
    match kind {
        SeqElemKind::None => b.ins().iconst(types::I64, 0),
        SeqElemKind::U8 => idx,
        SeqElemKind::I64 => b.ins().ishl_imm_u(idx, 3),
    }
}

fn load_seq_at(b: &mut FunctionBuilder<'_>, ptr: Value, off: i32, kind: SeqElemKind) -> Value {
    match kind {
        SeqElemKind::None => b.ins().iconst(types::I64, 0),
        SeqElemKind::U8 => b.ins().uload8(types::I64, TRUSTED, ptr, off),
        SeqElemKind::I64 => b.ins().load(types::I64, TRUSTED, ptr, off),
    }
}

fn load_i64(b: &mut FunctionBuilder<'_>, base: Value, idx: Value) -> Value {
    let off = b.ins().ishl_imm_u(idx, 3);
    let addr = b.ins().iadd(base, off);
    b.ins().load(types::I64, TRUSTED, addr, 0)
}

fn store_i64(b: &mut FunctionBuilder<'_>, base: Value, idx: Value, val: Value) {
    let off = b.ins().ishl_imm_u(idx, 3);
    let addr = b.ins().iadd(base, off);
    b.ins().store(TRUSTED, val, addr, 0);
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
    a_start: Value,
    b_base: Value,
    row_start: Value,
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

fn emit_fast_cell(
    b: &mut FunctionBuilder<'_>,
    body: Option<&LoopBodyProgram>,
    args: &[Value],
) -> Value {
    if let Some(prog) = body {
        return opt::emit_wavefront_body_ssa(b, prog, args);
    }
    let (ca, cb, up, left, diag) = (args[0], args[1], args[2], args[3], args[4]);
    let neq = b.ins().icmp(IntCC::NotEqual, ca, cb);
    let cost = b.ins().uextend(types::I64, neq);
    let sub = b.ins().iadd(diag, cost);
    let up_p1 = b.ins().iadd_imm_s(up, 1);
    let off = b.ins().smin(sub, up_p1);
    let lp1 = b.ins().iadd_imm_s(left, 1);
    b.ins().smin(off, lp1)
}

fn jump6(b: &mut FunctionBuilder<'_>, dst: Block, a: [Value; 6]) {
    let args = a.map(BlockArg::Value);
    b.ins().jump(dst, &args);
}

fn emit_col_loop_unroll4(
    b: &mut FunctionBuilder<'_>,
    tc: &TileEmitCtx<'_>,
    body: Option<&LoopBodyProgram>,
    r: Value,
    ca: Value,
    diag0: Value,
    left0: Value,
) -> Value {
    let sb = seq_stride(tc.spec.b_kind);
    let sb_i32 = sb as i32;
    let uses_c = body.is_some_and(|p| opt::body_uses_param(p, 6));
    let c_init = b.ins().iadd_imm_s(tc.c0, 1);
    let (u4_hdr, u4_body) = (b.create_block(), b.create_block());
    let (tail_hdr, tail_body, done) = (b.create_block(), b.create_block(), b.create_block());
    for blk in [u4_hdr, tail_hdr] {
        for _ in 0..6 {
            b.append_block_param(blk, types::I64);
        }
    }
    b.append_block_param(done, types::I64);
    jump6(
        b,
        u4_hdr,
        [tc.w, tc.row_start, tc.b_base, diag0, left0, c_init],
    );

    b.switch_to_block(u4_hdr);
    let p = b.block_params(u4_hdr);
    let (rem, rptr, bptr, diag, left, c_cur) = (p[0], p[1], p[2], p[3], p[4], p[5]);
    let has4 = b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, rem, 4);
    let tail_args = [rem, rptr, bptr, diag, left, c_cur].map(BlockArg::Value);
    b.ins().brif(has4, u4_body, &[], tail_hdr, &tail_args);

    b.switch_to_block(u4_body);
    b.seal_block(u4_body);
    let cbs = [
        load_seq_at(b, bptr, 0, tc.spec.b_kind),
        load_seq_at(b, bptr, sb_i32, tc.spec.b_kind),
        load_seq_at(b, bptr, sb_i32 * 2, tc.spec.b_kind),
        load_seq_at(b, bptr, sb_i32 * 3, tc.spec.b_kind),
    ];
    let ups = [
        b.ins().load(types::I64, TRUSTED, rptr, 0),
        b.ins().load(types::I64, TRUSTED, rptr, 8),
        b.ins().load(types::I64, TRUSTED, rptr, 16),
        b.ins().load(types::I64, TRUSTED, rptr, 24),
    ];
    let mut cell_args = Vec::with_capacity(7 + tc.extras.len());
    let mut cur_d = diag;
    let mut cur_l = left;
    let mut vs = [left; 4];
    for lane in 0..4usize {
        let c_lane = if uses_c && lane > 0 {
            b.ins().iadd_imm_s(c_cur, lane as i64)
        } else {
            c_cur
        };
        cell_args.clear();
        cell_args.extend_from_slice(&[ca, cbs[lane], ups[lane], cur_l, cur_d, r, c_lane]);
        cell_args.extend_from_slice(tc.extras);
        let v = emit_fast_cell(b, body, &cell_args);
        vs[lane] = v;
        cur_d = ups[lane];
        cur_l = v;
    }
    b.ins().store(TRUSTED, vs[0], rptr, 0);
    b.ins().store(TRUSTED, vs[1], rptr, 8);
    b.ins().store(TRUSTED, vs[2], rptr, 16);
    b.ins().store(TRUSTED, vs[3], rptr, 24);
    let next_c = if uses_c {
        b.ins().iadd_imm_s(c_cur, 4)
    } else {
        c_cur
    };
    let next_u4 = [
        b.ins().iadd_imm_s(rem, -4),
        b.ins().iadd_imm_s(rptr, 32),
        b.ins().iadd_imm_s(bptr, sb * 4),
        ups[3],
        vs[3],
        next_c,
    ];
    jump6(b, u4_hdr, next_u4);
    b.seal_block(u4_hdr);

    b.switch_to_block(tail_hdr);
    let tp = b.block_params(tail_hdr);
    let (trem, trptr, tbptr, tdiag, tleft, tc_cur) = (tp[0], tp[1], tp[2], tp[3], tp[4], tp[5]);
    let has1 = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, trem, 0);
    b.ins()
        .brif(has1, tail_body, &[], done, &[BlockArg::Value(tleft)]);

    b.switch_to_block(tail_body);
    b.seal_block(tail_body);
    let cb = load_seq_at(b, tbptr, 0, tc.spec.b_kind);
    let up = b.ins().load(types::I64, TRUSTED, trptr, 0);
    cell_args.clear();
    cell_args.extend_from_slice(&[ca, cb, up, tleft, tdiag, r, tc_cur]);
    cell_args.extend_from_slice(tc.extras);
    let val = emit_fast_cell(b, body, &cell_args);
    b.ins().store(TRUSTED, val, trptr, 0);
    let next_tc = if uses_c {
        b.ins().iadd_imm_s(tc_cur, 1)
    } else {
        tc_cur
    };
    let next_tail = [
        b.ins().iadd_imm_s(trem, -1),
        b.ins().iadd_imm_s(trptr, 8),
        b.ins().iadd_imm_s(tbptr, sb),
        up,
        val,
        next_tc,
    ];
    jump6(b, tail_hdr, next_tail);
    b.seal_block(tail_hdr);

    b.switch_to_block(done);
    b.seal_block(done);
    b.block_params(done)[0]
}

fn emit_col_loop_guarded(
    b: &mut FunctionBuilder<'_>,
    tc: &TileEmitCtx<'_>,
    prog: &LoopBodyProgram,
    r: Value,
    ca: Value,
    diag0: Value,
    left0: Value,
) -> Value {
    let sb = seq_stride(tc.spec.b_kind);
    let r_stride = b.ins().imul(r, tc.cols_stride);
    let one = b.ins().iconst(types::I64, 1);
    let (col_hdr, col_body, row_tail) = (b.create_block(), b.create_block(), b.create_block());
    for _ in 0..5 {
        b.append_block_param(col_hdr, types::I64);
    }
    b.append_block_param(row_tail, types::I64);
    let init = [one, tc.row_start, tc.b_base, diag0, left0].map(BlockArg::Value);
    b.ins().jump(col_hdr, &init);

    b.switch_to_block(col_hdr);
    let cps = b.block_params(col_hdr);
    let (x, rptr, bptr, diag, left) = (cps[0], cps[1], cps[2], cps[3], cps[4]);
    let col_cond = b.ins().icmp(IntCC::SignedLessThanOrEqual, x, tc.w);
    b.ins()
        .brif(col_cond, col_body, &[], row_tail, &[BlockArg::Value(left)]);

    b.switch_to_block(col_body);
    b.seal_block(col_body);
    let c = b.ins().iadd(tc.c0, x);
    let cb = load_seq_at(b, bptr, 0, tc.spec.b_kind);
    let up = b.ins().load(types::I64, TRUSTED, rptr, 0);
    let cell_idx = b.ins().iadd(r_stride, c);
    let mut cell_args = Vec::with_capacity(7 + tc.extras.len());
    cell_args.extend_from_slice(&[ca, cb, up, left, diag, r, c]);
    cell_args.extend_from_slice(tc.extras);
    let val = emit_body_ssa(
        b,
        prog,
        &cell_args,
        FailSink::LoopExit {
            exit_blk: tc.exit,
            fail_idx_out: tc.fail_cell_out,
            idx_val: cell_idx,
        },
    );
    b.ins().store(TRUSTED, val, rptr, 0);
    let next = [
        b.ins().iadd_imm_s(x, 1),
        b.ins().iadd_imm_s(rptr, 8),
        b.ins().iadd_imm_s(bptr, sb),
        up,
        val,
    ]
    .map(BlockArg::Value);
    b.ins().jump(col_hdr, &next);
    b.seal_block(col_hdr);

    b.switch_to_block(row_tail);
    b.seal_block(row_tail);
    b.block_params(row_tail)[0]
}

fn emit_tile_row_loop(
    b: &mut FunctionBuilder<'_>,
    tc: &TileEmitCtx<'_>,
    body: Option<&LoopBodyProgram>,
) {
    let reassociated = body.map(opt::reassociate_left_critical_path);
    let eff_body = reassociated.as_ref();
    let fast_ok = eff_body.is_none_or(opt::body_can_fast_emit);
    let sa = seq_stride(tc.spec.a_kind);
    let zero = b.ins().iconst(types::I64, 0);
    let (row_hdr, row_body) = (b.create_block(), b.create_block());
    b.append_block_param(row_hdr, types::I64);
    b.append_block_param(row_hdr, types::I64);
    b.ins().jump(
        row_hdr,
        &[BlockArg::Value(zero), BlockArg::Value(tc.a_start)],
    );

    b.switch_to_block(row_hdr);
    let (k, a_cur) = (b.block_params(row_hdr)[0], b.block_params(row_hdr)[1]);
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
    let diag0 = b.ins().load(types::I64, TRUSTED, tc.row_buf, 0);
    let left0 = load_i64(b, tc.left_in, k);
    b.ins().store(TRUSTED, left0, tc.row_buf, 0);
    let ca = load_seq_at(b, a_cur, 0, tc.spec.a_kind);

    let row_end = if fast_ok {
        emit_col_loop_unroll4(b, tc, eff_body, r, ca, diag0, left0)
    } else if let Some(prog) = eff_body {
        emit_col_loop_guarded(b, tc, prog, r, ca, diag0, left0)
    } else {
        left0
    };
    emit_guarded_store_idx(b, tc.right_out, k, row_end);
    let next_k = b.ins().iadd_imm_s(k, 1);
    let next_a = b.ins().iadd_imm_s(a_cur, sa);
    b.ins()
        .jump(row_hdr, &[BlockArg::Value(next_k), BlockArg::Value(next_a)]);
    b.seal_block(row_hdr);
}

/// Emits native Cranelift SSA for a `WavefrontTile2DCb` tile kernel with
/// interior-tile boundary unswitching (`r0 > 0 && c0 > 0` fast path),
/// critical-path `min`/`max` reassociation, 4x unrolling, and hoisted `extras`.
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
    let a_ptr = b.ins().load(types::I64, TRUSTED, env_ptr, 0);
    let b_ptr = b.ins().load(types::I64, TRUSTED, env_ptr, 8);
    let cols_stride = b.ins().load(types::I64, TRUSTED, env_ptr, 16);
    let r0_off = scale_seq_idx(&mut b, r0, spec.a_kind);
    let c0_off = scale_seq_idx(&mut b, c0, spec.b_kind);
    let a_start = b.ins().iadd(a_ptr, r0_off);
    let b_base = b.ins().iadd(b_ptr, c0_off);
    let row_start = b.ins().iadd_imm_s(row_buf, 8);
    let mut extras = Vec::with_capacity(spec.extra_count);
    if spec.extra_count > 0 {
        let ep = b.ins().load(types::I64, TRUSTED, env_ptr, 24);
        for idx in 0..spec.extra_count {
            extras.push(b.ins().load(types::I64, TRUSTED, ep, (idx * 8) as i32));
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
        a_start,
        b_base,
        row_start,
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
        args.push(
            b.ins()
                .load(types::I64, TRUSTED, extras_ptr, (idx * 8) as i32),
        );
    }
    let res = emit_body_ssa(&mut b, col0_body, &args, FailSink::None);
    b.ins().return_(&[res]);
    b.finalize(target_cfg);
}
