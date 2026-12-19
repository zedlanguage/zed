//! General 2D row-swapping `Theta` nest versioning (`#![forbid(unsafe_code)]`).
//!
//! When an outer counted `Theta` carries a 1D flat array (`row`) whose next value is
//! produced by a counted inner `Theta` pushing `FlatI64`/`FlatF64` elements into a
//! small seed array (`seed_elems`), this pass versions the outer loop into a fast
//! ping-pong path using a stack-allocated scratch buffer (`cap <= 64`) or a single
//! heap scratch buffer (`cap > 64`), eliminating per-row allocations and RC traffic.

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_2d_inner.rs"]
pub(crate) mod inner;
#[path = "ssa_fast_loop_2d_plan.rs"]
pub(crate) mod plan;
#[path = "ssa_fast_loop_2d_skew.rs"]
pub(super) mod ssa_fast_loop_2d_skew;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeId, RegionId, ValueId};

pub(crate) use inner::collect_row_aliases;
pub(crate) use plan::{BoundVal, Fast2dPlan, const_i64_pub};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, canonicalize_f64_ssa};
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::{FuncLowerCtx, lower_node};
use crate::tail_lower::jump_with_results;
use plan::OuterArrayRead;

pub(super) const MAX_2D_OUTER_NODES: usize = 32;
pub(super) const MAX_2D_INNER_NODES: usize = 64;
pub(super) const MAX_2D_SEED_ELEMS: usize = 4;
const MAX_STACK_SCRATCH_ELEMS: i64 = 64;

#[expect(
    clippy::too_many_arguments,
    reason = "2D fast-loop entry threads Theta node, body, params, reprs, and entry/exit blocks"
)]
pub(crate) fn try_emit_fast_2d_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<bool, CodegenError> {
    let Some(plan) = plan::analyze_fast_2d_theta(fl, nid, body, body_params, init_vals) else {
        return Ok(false);
    };
    let ok = emit_2d_preheader_check(fl, &plan);
    let fast_entry = fl.builder.create_block();
    let slow_entry = fl.builder.create_block();
    fl.builder.set_cold_block(slow_entry);
    fl.builder.ins().brif(ok, fast_entry, &[], slow_entry, &[]);

    fl.builder.switch_to_block(fast_entry);
    fl.builder.seal_block(fast_entry);
    emit_2d_fast_body(fl, body, body_params, init_vals, out_reprs, &plan, exit_blk)?;

    fl.builder.switch_to_block(slow_entry);
    fl.builder.seal_block(slow_entry);
    jump_with_results(&mut fl.builder, header_blk, init_vals, param_reprs);
    Ok(true)
}

fn check_hoisted_reads(
    b: &mut FunctionBuilder<'_>,
    reads: &[OuterArrayRead],
    bound_excl: Value,
    row_init_ptr: Value,
    mut ok: Value,
) -> Value {
    for r in reads {
        let need = if r.max_off > 0 {
            b.ins().iadd_imm_s(bound_excl, r.max_off)
        } else {
            bound_excl
        };
        let len_ok = b
            .ins()
            .icmp(IntCC::UnsignedLessThanOrEqual, need, r.eff_len);
        let no_alias = b.ins().icmp(IntCC::NotEqual, r.ptr, row_init_ptr);
        ok = b.ins().band(ok, len_ok);
        ok = b.ins().band(ok, no_alias);
    }
    ok
}

fn check_init_row_header(
    b: &mut FunctionBuilder<'_>,
    plan: &Fast2dPlan,
    inner_excl: Value,
    need_cap: Value,
    ok: Value,
) -> Value {
    let is_heap = b
        .ins()
        .icmp_imm_s(IntCC::Equal, plan.row_init_tag, tag::HEAP_PTR as i64);
    let pre_ok = b.ins().band(ok, is_heap);
    let chk_blk = b.create_block();
    let done_blk = b.create_block();
    b.append_block_param(done_blk, types::I8);
    let zero8 = b.ins().iconst(types::I8, 0);
    b.ins()
        .brif(pre_ok, chk_blk, &[], done_blk, &[BlockArg::Value(zero8)]);

    b.switch_to_block(chk_blk);
    b.seal_block(chk_blk);
    let mf = MachMemFlags::trusted();
    let rc = b.ins().load(types::I64, mf, plan.row_init_ptr, FLAT_RC_OFF);
    let otag = b
        .ins()
        .uload8(types::I64, mf, plan.row_init_ptr, FLAT_TAG_OFF);
    let rlen = b.ins().uload32(mf, plan.row_init_ptr, FLAT_LEN_OFF);
    let rcap = b.ins().uload32(mf, plan.row_init_ptr, FLAT_CAP_OFF);
    let rc_eq1 = b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
    let rc_ok = if plan.row_init_stack_uniq {
        let rc_stk =
            b.ins()
                .icmp_imm_s(IntCC::Equal, rc, super::ssa_fast_loop_stack::STACK_UNIQ_RC);
        b.ins().bor(rc_eq1, rc_stk)
    } else {
        rc_eq1
    };
    let tag_ok = b.ins().icmp_imm_s(IntCC::Equal, otag, plan.want_tag as i64);
    let row_need_read = b.ins().iadd_imm_s(inner_excl, plan.inner_row_max_off);
    let rlen_ok = b
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, row_need_read, rlen);
    let rcap_ok = b.ins().icmp(IntCC::UnsignedLessThanOrEqual, need_cap, rcap);
    let mut row_ok = b.ins().band(rc_ok, tag_ok);
    row_ok = b.ins().band(row_ok, rlen_ok);
    row_ok = b.ins().band(row_ok, rcap_ok);
    b.ins().jump(done_blk, &[BlockArg::Value(row_ok)]);

    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
    b.block_params(done_blk)[0]
}

fn emit_2d_preheader_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dPlan,
) -> Value {
    let b = &mut fl.builder;
    let seed_len = plan.seed_elems.len() as i64;
    let outer_b = plan.outer_bound.materialize(b);
    let inner_b = plan.inner_bound.materialize(b);
    let outer_excl = if plan.outer_inclusive {
        b.ins().iadd_imm_s(outer_b, 1)
    } else {
        outer_b
    };
    let inner_excl = if plan.inner_inclusive {
        b.ins().iadd_imm_s(inner_b, 1)
    } else {
        inner_b
    };
    let mut ok = b
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, plan.outer_iv0, 0);
    let m_gt = b
        .ins()
        .icmp(IntCC::SignedGreaterThan, outer_excl, plan.outer_iv0);
    let m_hi = b
        .ins()
        .icmp_imm_s(IntCC::SignedLessThanOrEqual, outer_b, i64::MAX - 32);
    let n_pos = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, inner_excl, 0);
    let need_cap = b.ins().iadd_imm_s(inner_excl, seed_len);
    let cap_fits_stack = b.ins().icmp_imm_s(
        IntCC::SignedLessThanOrEqual,
        need_cap,
        MAX_STACK_SCRATCH_ELEMS,
    );
    for c in [m_gt, m_hi, n_pos, cap_fits_stack] {
        ok = b.ins().band(ok, c);
    }
    if let Some(gv) = plan.inner_guard {
        ok = b.ins().band(ok, gv);
    }
    ok = check_hoisted_reads(b, &plan.outer_reads, outer_excl, plan.row_init_ptr, ok);
    ok = check_hoisted_reads(b, &plan.inner_ext_reads, inner_excl, plan.row_init_ptr, ok);
    check_init_row_header(b, plan, inner_excl, need_cap, ok)
}

fn emit_2d_skew_entry<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    init_vals: &[SsaVal],
    plan: &Fast2dPlan,
    (scratch_ptr, inner_excl, need_cap): (Value, Value, Value),
    (outer_hdr, outer_exit): (Block, Block),
) -> Result<(), CodegenError> {
    let b = &mut fl.builder;
    let outer_b0 = plan.outer_bound.materialize(b);
    let outer_excl = if plan.outer_inclusive {
        b.ins().iadd_imm_s(outer_b0, 1)
    } else {
        outer_b0
    };
    let iv0_p1 = b.ins().iadd_imm_s(plan.outer_iv0, 1);
    let has_2_rows = b.ins().icmp(IntCC::SignedLessThan, iv0_p1, outer_excl);
    let has_2_cols = b
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, inner_excl, 2);
    let use_skew = b.ins().band(has_2_rows, has_2_cols);
    let skew_outer = b.create_block();
    for _ in 0..3 {
        b.append_block_param(skew_outer, types::I64);
    }
    let init_args = [
        BlockArg::Value(plan.outer_iv0),
        BlockArg::Value(plan.row_init_ptr),
        BlockArg::Value(scratch_ptr),
    ];
    fl.builder
        .ins()
        .brif(use_skew, skew_outer, &init_args, outer_hdr, &init_args);

    fl.builder.switch_to_block(skew_outer);
    let sp = fl.builder.block_params(skew_outer).to_vec();
    let (si, srow, sout) = (sp[0], sp[1], sp[2]);
    let heap_tag_s = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
    for (k, (&bp, &iv)) in outer_params.iter().zip(init_vals.iter()).enumerate() {
        if k != plan.outer_iv_idx && k != plan.row_slot {
            fl.set_val(bp, iv);
        }
    }
    ssa_fast_loop_2d_skew::emit_2d_skewed_pair(
        fl,
        outer_body,
        outer_params,
        plan,
        (si, srow, sout, heap_tag_s, inner_excl, need_cap),
    )?;
    let b = &mut fl.builder;
    let si_next = b.ins().iadd_imm_s(si, 2);
    let si_next_p1 = b.ins().iadd_imm_s(si_next, 1);
    let more_pairs = b.ins().icmp(IntCC::SignedLessThan, si_next_p1, outer_excl);
    let skew_rem = b.create_block();
    let step_args = [
        BlockArg::Value(si_next),
        BlockArg::Value(sout),
        BlockArg::Value(srow),
    ];
    b.ins()
        .brif(more_pairs, skew_outer, &step_args, skew_rem, &[]);
    b.seal_block(skew_outer);
    b.switch_to_block(skew_rem);
    b.seal_block(skew_rem);
    let has_rem = b.ins().icmp(IntCC::SignedLessThan, si_next, outer_excl);
    b.ins().brif(
        has_rem,
        outer_hdr,
        &step_args,
        outer_exit,
        &[BlockArg::Value(si_next), BlockArg::Value(sout)],
    );
    Ok(())
}

fn alloc_stack_scratch<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, want_tag: ObjTag) -> Value {
    let slot_bytes = (FLAT_DATA_OFF as u32) + (MAX_STACK_SCRATCH_ELEMS as u32) * 8;
    let ss = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        slot_bytes,
        3,
    ));
    let scratch_ptr = fl.builder.ins().stack_addr(types::I64, ss, 0);
    let mf = MachMemFlags::trusted();
    let one64 = fl.builder.ins().iconst(types::I64, 1);
    let tag_zero_len64 = fl.builder.ins().iconst(types::I64, want_tag as i64);
    let cap64 = fl.builder.ins().iconst(types::I64, MAX_STACK_SCRATCH_ELEMS);
    fl.builder.ins().store(mf, one64, scratch_ptr, FLAT_RC_OFF);
    fl.builder
        .ins()
        .store(mf, tag_zero_len64, scratch_ptr, FLAT_TAG_OFF);
    fl.builder.ins().store(mf, cap64, scratch_ptr, FLAT_CAP_OFF);
    scratch_ptr
}

fn emit_2d_seed_stores<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dPlan,
    out_ptr: Value,
    heap_tag: Value,
) {
    let mf = MachMemFlags::trusted();
    for (k, &ev) in plan.seed_elems.iter().enumerate() {
        let disp = FLAT_DATA_OFF + (k as i32) * 8;
        match fl.val(ev) {
            SsaVal::I64(v) => {
                fl.builder.ins().store(mf, v, out_ptr, disp);
            }
            SsaVal::F64(v) => {
                let c = canonicalize_f64_ssa(&mut fl.builder, v);
                fl.builder.ins().store(mf, c, out_ptr, disp);
            }
            _ => {}
        }
    }
    if let Some(&seed_out) = fl
        .mctx
        .zir
        .node_outputs(plan.seed_make_nid)
        .and_then(|s| s.first())
    {
        fl.set_val(seed_out, SsaVal::Word(heap_tag, out_ptr));
    }
}

fn emit_2d_outer_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (outer_exit, exit_blk): (Block, Block),
    (scratch_ptr, need_cap): (Value, Value),
    init_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    plan: &Fast2dPlan,
) {
    let (b, mf) = (&mut fl.builder, MachMemFlags::trusted());
    b.switch_to_block(outer_exit);
    b.seal_block(outer_exit);
    let ex_ps = b.block_params(outer_exit).to_vec();
    let (i_end, final_row_ptr) = (ex_ps[0], ex_ps[1]);
    let is_scratch = b.ins().icmp(IntCC::Equal, final_row_ptr, scratch_ptr);
    let (copy_hdr, done_exit) = (b.create_block(), b.create_block());
    b.append_block_param(copy_hdr, types::I64);
    let zero64 = b.ins().iconst(types::I64, 0);
    b.ins().brif(
        is_scratch,
        copy_hdr,
        &[BlockArg::Value(zero64)],
        done_exit,
        &[],
    );

    b.switch_to_block(copy_hdr);
    let ci = b.block_params(copy_hdr)[0];
    let coff = b.ins().ishl_imm_s(ci, 3);
    let (src, dst) = (
        b.ins().iadd(scratch_ptr, coff),
        b.ins().iadd(plan.row_init_ptr, coff),
    );
    let w = b.ins().load(types::I64, mf, src, FLAT_DATA_OFF);
    b.ins().store(mf, w, dst, FLAT_DATA_OFF);
    let ci_next = b.ins().iadd_imm_s(ci, 1);
    let cmore = b.ins().icmp(IntCC::SignedLessThan, ci_next, need_cap);
    b.ins()
        .brif(cmore, copy_hdr, &[BlockArg::Value(ci_next)], done_exit, &[]);
    b.seal_block(copy_hdr);

    b.switch_to_block(done_exit);
    b.seal_block(done_exit);
    let need_cap32 = b.ins().ireduce(types::I32, need_cap);
    b.ins()
        .store(mf, need_cap32, plan.row_init_ptr, FLAT_LEN_OFF);

    let mut exit_vals = init_vals.to_vec();
    exit_vals[plan.outer_iv_idx] = SsaVal::I64(i_end);
    exit_vals[plan.row_slot] = SsaVal::Word(plan.row_init_tag, plan.row_init_ptr);
    jump_with_results(&mut fl.builder, exit_blk, &exit_vals, out_reprs);
}

fn emit_2d_outer_step<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    plan: &Fast2dPlan,
    (outer_hdr, outer_exit): (Block, Block),
    (i_val, row_ptr, out_ptr, heap_tag, need_cap): (Value, Value, Value, Value, Value),
) -> Result<(), CodegenError> {
    let prev_arrs = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_arrs);
    fl.mctx
        .ext
        .o15b
        .fast_loop_arrs
        .extend(plan.outer_reads.iter().map(|r| r.ptr));
    fl.mctx.ext.theta_depth += 1;
    for &nid in &plan.pre_nodes {
        lower_node(fl, outer_body, nid)?;
    }
    emit_2d_seed_stores(fl, plan, out_ptr, heap_tag);
    inner::emit_2d_inner_fast_loop(fl, plan, row_ptr, out_ptr, heap_tag, need_cap)?;
    let b = &mut fl.builder;
    let i_next = b.ins().iadd_imm_s(i_val, 1);
    let outer_b = plan.outer_bound.materialize(b);
    let cc = if plan.outer_inclusive {
        IntCC::SignedLessThanOrEqual
    } else {
        IntCC::SignedLessThan
    };
    let cond = b.ins().icmp(cc, i_next, outer_b);
    let _ = (plan.outer_cond_vid, plan.outer_next_iv_vid);
    b.ins().brif(
        cond,
        outer_hdr,
        &[
            BlockArg::Value(i_next),
            BlockArg::Value(out_ptr),
            BlockArg::Value(row_ptr),
        ],
        outer_exit,
        &[BlockArg::Value(i_next), BlockArg::Value(out_ptr)],
    );
    b.seal_block(outer_hdr);
    fl.mctx.ext.theta_depth -= 1;
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    Ok(())
}

fn emit_2d_fast_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    init_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    plan: &Fast2dPlan,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    let seed_len = plan.seed_elems.len() as i64;
    let inner_b = plan.inner_bound.materialize(&mut fl.builder);
    let inner_excl = if plan.inner_inclusive {
        fl.builder.ins().iadd_imm_s(inner_b, 1)
    } else {
        inner_b
    };
    let need_cap = fl.builder.ins().iadd_imm_s(inner_excl, seed_len);
    let scratch_ptr = alloc_stack_scratch(fl, plan.want_tag);

    let outer_hdr = fl.builder.create_block();
    let outer_exit = fl.builder.create_block();
    for _ in 0..3 {
        fl.builder.append_block_param(outer_hdr, types::I64);
    }
    for _ in 0..2 {
        fl.builder.append_block_param(outer_exit, types::I64);
    }

    if ssa_fast_loop_2d_skew::can_skew_2x(fl.mctx.zir, plan) {
        emit_2d_skew_entry(
            fl,
            outer_body,
            outer_params,
            init_vals,
            plan,
            (scratch_ptr, inner_excl, need_cap),
            (outer_hdr, outer_exit),
        )?;
    } else {
        fl.builder.ins().jump(
            outer_hdr,
            &[
                BlockArg::Value(plan.outer_iv0),
                BlockArg::Value(plan.row_init_ptr),
                BlockArg::Value(scratch_ptr),
            ],
        );
    }

    fl.builder.switch_to_block(outer_hdr);
    let o_ps = fl.builder.block_params(outer_hdr).to_vec();
    let (i_val, row_ptr, out_ptr) = (o_ps[0], o_ps[1], o_ps[2]);
    let heap_tag = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);

    for (k, (&bp, &iv)) in outer_params.iter().zip(init_vals.iter()).enumerate() {
        if k != plan.outer_iv_idx && k != plan.row_slot {
            fl.set_val(bp, iv);
        }
    }
    fl.set_val(outer_params[plan.outer_iv_idx], SsaVal::I64(i_val));
    fl.set_val(plan.row_pvid, SsaVal::Word(heap_tag, row_ptr));

    emit_2d_outer_step(
        fl,
        outer_body,
        plan,
        (outer_hdr, outer_exit),
        (i_val, row_ptr, out_ptr, heap_tag, need_cap),
    )?;
    emit_2d_outer_exit(
        fl,
        (outer_exit, exit_blk),
        (scratch_ptr, need_cap),
        init_vals,
        out_reprs,
        plan,
    );
    Ok(())
}
