//! General 1-step skewed 2x outer-loop unroll-and-jam for 2D row-swapping `Theta` loop nests.
//!
//! For any preheader-verified 2D row-swapping `Theta` nest where row `i` produces
//! `mid[j+1] = F(row[j], row[j+1], b[j], a[i], left1)` and row `i+1` produces
//! `out[j+1] = F(mid[j], mid[j+1], b[j], a[i+1], left2)`, unrolling the outer loop by 2
//! and skewing row `i+1` by 1 inner iteration (`j` for row `i`, `j-1` for row `i+1`)
//! makes the two inner loop-carried chains completely independent per iteration while
//! scalar-replacing the entire intermediate row `mid` in two registers (`mid0`, `mid1`).

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_2d_skew_step.rs"]
pub(in crate::ssa_ctrl::ssa_theta_fast_loop) mod step;
pub(crate) use step::can_skew_2x;
use step::{build_skew_ctx, eval_outer_row_setup, install_row_licm, run_inner_step, unpack_slice};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_rt::ObjTag;
use zed_zir::{RegionId, ValueId};

use super::super::ssa_fast_loop_opt::{ShiftReadAction, pack_ssa_block_args};
use super::Fast2dPlan;
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_flat_licm::FlatLicmScope;
use crate::ssa_flat_vec::FLAT_DATA_OFF;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_o15b_push::FastPushGuard;
use crate::tail_lower::append_merge_params;

pub(super) struct SkewInnerCtx {
    pub(super) inner_params: Vec<ValueId>,
    pub(super) carried_slots: Vec<usize>,
    pub(super) carried_preprs: Vec<ValRepr>,
    pub(super) inner_iv_pvid: ValueId,
    pub(super) push_pvid: ValueId,
    pub(super) ext_ptr: Option<Value>,
    pub(super) elem_ty: types::Type,
    pub(super) out_data_ptr: Value,
    pub(super) guard: FastPushGuard,
    pub(super) carried_is_push_elem: bool,
}

/// Emits one paired outer step `(i, i + 1)` using 1-step skewed 2x unroll-and-jam.
/// Requires `inner_excl >= 2` and `i + 1 < outer_excl`.
type PreVals<'a> = &'a [(ValueId, SsaVal)];

struct SkewStepOut {
    v1_j: Value,
    diag1_next: Value,
    bj_next: Option<Value>,
    c1_next: Vec<SsaVal>,
    c2_next: Vec<SsaVal>,
}

pub(crate) fn emit_2d_skewed_pair<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    plan: &Fast2dPlan,
    (i_val, row_ptr, out_ptr, heap_tag, inner_excl, need_cap): (
        Value,
        Value,
        Value,
        Value,
        Value,
        Value,
    ),
) -> Result<(), CodegenError> {
    let mf = MachMemFlags::trusted();
    let i_plus_1 = fl.builder.ins().iadd_imm_s(i_val, 1);
    let (pre0, seed0, inits0) = eval_outer_row_setup(
        fl,
        outer_body,
        outer_params,
        plan,
        i_val,
        row_ptr,
        out_ptr,
        heap_tag,
    )?;
    let (pre1, seed1, inits1) = eval_outer_row_setup(
        fl,
        outer_body,
        outer_params,
        plan,
        i_plus_1,
        row_ptr,
        out_ptr,
        heap_tag,
    )?;
    fl.builder.ins().store(mf, seed1, out_ptr, FLAT_DATA_OFF);

    let ctx = build_skew_ctx(fl, plan, &inits0, out_ptr)?;
    let licm_saved = install_row_licm(fl, plan, row_ptr, need_cap);
    let o15b = &mut fl.mctx.ext.o15b;
    let (prev_arrs, prev_pushes) = (
        std::mem::take(&mut o15b.fast_loop_arrs),
        std::mem::take(&mut o15b.fast_loop_pushes),
    );
    let prev_guard = o15b.fast_push_guards.insert(ctx.push_pvid, ctx.guard);
    o15b.fast_loop_arrs
        .extend([Some(row_ptr), ctx.ext_ptr].into_iter().flatten());
    o15b.fast_loop_pushes.insert(ctx.push_pvid);
    fl.mctx.ext.theta_depth += 1;

    let vals = (
        row_ptr, heap_tag, out_ptr, inner_excl, i_val, i_plus_1, seed0,
    );
    let res = emit_skew_loop_body(
        fl,
        outer_params[plan.outer_iv_idx],
        plan,
        &ctx,
        vals,
        (&pre0, &pre1),
        (&inits0, &inits1),
    );

    fl.mctx.ext.theta_depth -= 1;
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    fl.mctx.ext.o15b.fast_loop_pushes = prev_pushes;
    crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_stack::restore_opt_entry(
        &mut fl.mctx.ext.o15b.fast_push_guards,
        ctx.push_pvid,
        prev_guard,
    );
    fl.mctx
        .ext
        .active_frame_slots
        .flat_licm
        .restore(FlatLicmScope::from_saved(licm_saved));
    res
}

fn unpack_skew_hdr(
    b: &cranelift_frontend::FunctionBuilder<'_>,
    skew_hdr: Block,
    want_tag: ObjTag,
    ctx: &SkewInnerCtx,
) -> (
    Value,
    Value,
    Value,
    Value,
    Option<Value>,
    Vec<SsaVal>,
    Vec<SsaVal>,
) {
    let hps = b.block_params(skew_hdr).to_vec();
    let mut cur = 4usize;
    let bj = ctx.ext_ptr.map(|_| {
        let v = hps[cur];
        cur += 1;
        v
    });
    let (c1, cur) = if ctx.carried_is_push_elem {
        let v = if want_tag == ObjTag::FlatF64 {
            SsaVal::F64(hps[2])
        } else {
            SsaVal::I64(hps[2])
        };
        (vec![v], cur)
    } else {
        unpack_slice(&hps, cur, &ctx.carried_preprs)
    };
    let (c2, _) = unpack_slice(&hps, cur, &ctx.carried_preprs);
    (hps[0], hps[1], hps[2], hps[3], bj, c1, c2)
}

fn pack_skew_hdr_args<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ctx: &SkewInnerCtx,
    (j, m0, m1, d1): (Value, Value, Value, Value),
    bj: Option<Value>,
    c1: &[SsaVal],
    c2: &[SsaVal],
) -> Vec<BlockArg> {
    let mut args = vec![
        BlockArg::Value(j),
        BlockArg::Value(m0),
        BlockArg::Value(m1),
        BlockArg::Value(d1),
    ];
    if let Some(bv) = bj {
        args.push(BlockArg::Value(bv));
    }
    if !ctx.carried_is_push_elem {
        args.extend(pack_ssa_block_args(fl, c1, &ctx.carried_preprs));
    }
    args.extend(pack_ssa_block_args(fl, c2, &ctx.carried_preprs));
    args
}

fn make_carried_shifts(
    row_ptr: Value,
    v0: Value,
    v1: Value,
    ext_ptr: Option<Value>,
    bj: Option<Value>,
    tag: ObjTag,
) -> FastHashMap<(Value, i64), ShiftReadAction> {
    let mut m = FastHashMap::default();
    m.insert((row_ptr, 0), ShiftReadAction::UseCarried(v0, tag));
    m.insert((row_ptr, 1), ShiftReadAction::UseCarried(v1, tag));
    if let (Some(ep), Some(bv)) = (ext_ptr, bj) {
        m.insert((ep, 0), ShiftReadAction::UseCarried(bv, tag));
    }
    m
}

fn create_skew_blocks<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ctx: &SkewInnerCtx,
) -> (Block, Block) {
    let b = &mut fl.builder;
    let (skew_hdr, skew_epi) = (b.create_block(), b.create_block());
    for ty in [types::I64, ctx.elem_ty, ctx.elem_ty, ctx.elem_ty] {
        b.append_block_param(skew_hdr, ty);
    }
    if ctx.ext_ptr.is_some() {
        b.append_block_param(skew_hdr, ctx.elem_ty);
    }
    if !ctx.carried_is_push_elem {
        append_merge_params(b, skew_hdr, &ctx.carried_preprs);
    }
    append_merge_params(b, skew_hdr, &ctx.carried_preprs);
    for _ in 0..(2 + usize::from(ctx.ext_ptr.is_some())) {
        b.append_block_param(skew_epi, ctx.elem_ty);
    }
    append_merge_params(b, skew_epi, &ctx.carried_preprs);
    (skew_hdr, skew_epi)
}

#[expect(
    clippy::too_many_arguments,
    reason = "skew prologue lowers row i at j = 0 and loads initial diagonal/ext values"
)]
fn emit_skew_prologue<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_iv_pvid: ValueId,
    i_val: Value,
    plan: &Fast2dPlan,
    ctx: &SkewInnerCtx,
    row_ptr: Value,
    pre0: &[(ValueId, SsaVal)],
    inits0: &[SsaVal],
) -> Result<(Value, Value, Option<Value>, Vec<SsaVal>), CodegenError> {
    let mf = MachMemFlags::trusted();
    let zero64 = fl.builder.ins().iconst(types::I64, 0);
    let diag0 = fl
        .builder
        .ins()
        .load(ctx.elem_ty, mf, row_ptr, FLAT_DATA_OFF);
    let diag1_init = fl
        .builder
        .ins()
        .load(ctx.elem_ty, mf, row_ptr, FLAT_DATA_OFF + 8);
    let bj0 = ctx
        .ext_ptr
        .map(|ep| fl.builder.ins().load(ctx.elem_ty, mf, ep, FLAT_DATA_OFF));
    let p0_shifts =
        make_carried_shifts(row_ptr, diag0, diag1_init, ctx.ext_ptr, bj0, plan.want_tag);
    let c1_init_vals: Vec<SsaVal> = ctx.carried_slots.iter().map(|&k| inits0[k]).collect();
    let (v1_0, c1_after_0, _) = run_inner_step(
        fl,
        outer_iv_pvid,
        i_val,
        plan,
        ctx,
        pre0,
        zero64,
        &c1_init_vals,
        p0_shifts,
        0,
        true,
    )?;
    Ok((v1_0, diag1_init, bj0, c1_after_0))
}

#[expect(
    clippy::too_many_arguments,
    reason = "skew main step lowers paired row i (j) and row i+1 (j-1)"
)]
fn emit_skew_main_step<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_iv_pvid: ValueId,
    plan: &Fast2dPlan,
    ctx: &SkewInnerCtx,
    (row_ptr, i_val, i_plus_1): (Value, Value, Value),
    (pre0, pre1): (PreVals<'_>, PreVals<'_>),
    (j_val, mid0, mid1, diag1, bj_prev): (Value, Value, Value, Value, Option<Value>),
    (c1_cur, c2_cur): (&[SsaVal], &[SsaVal]),
) -> Result<SkewStepOut, CodegenError> {
    let mut p1_shifts = FastHashMap::default();
    p1_shifts.insert(
        (row_ptr, 0),
        ShiftReadAction::UseCarried(diag1, plan.want_tag),
    );
    p1_shifts.insert(
        (row_ptr, 1),
        ShiftReadAction::LoadAndFeed {
            slot: 0,
            disp: FLAT_DATA_OFF + 8,
            want_tag: plan.want_tag,
        },
    );
    let n_feeds = if let Some(ep) = ctx.ext_ptr {
        p1_shifts.insert(
            (ep, 0),
            ShiftReadAction::LoadAndFeed {
                slot: 1,
                disp: FLAT_DATA_OFF,
                want_tag: plan.want_tag,
            },
        );
        2
    } else {
        1
    };
    let (v1_j, c1_next, feeds) = run_inner_step(
        fl,
        outer_iv_pvid,
        i_val,
        plan,
        ctx,
        pre0,
        j_val,
        c1_cur,
        p1_shifts,
        n_feeds,
        true,
    )?;
    let diag1_next = feeds.first().copied().flatten().unwrap_or(diag1);
    let bj_next = feeds.get(1).copied().flatten().or(bj_prev);
    let p2_shifts = make_carried_shifts(row_ptr, mid0, mid1, ctx.ext_ptr, bj_prev, plan.want_tag);
    let (_, c2_next, _) = run_inner_step(
        fl,
        outer_iv_pvid,
        i_plus_1,
        plan,
        ctx,
        pre1,
        j_val,
        c2_cur,
        p2_shifts,
        0,
        false,
    )?;
    Ok(SkewStepOut {
        v1_j,
        diag1_next,
        bj_next,
        c1_next,
        c2_next,
    })
}

fn emit_skew_epilogue<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    skew_epi: Block,
    outer_iv_pvid: ValueId,
    (i_plus_1, row_ptr, inner_excl): (Value, Value, Value),
    plan: &Fast2dPlan,
    ctx: &SkewInnerCtx,
    pre1: &[(ValueId, SsaVal)],
) -> Result<(), CodegenError> {
    fl.builder.switch_to_block(skew_epi);
    fl.builder.seal_block(skew_epi);
    let eps = fl.builder.block_params(skew_epi).to_vec();
    let (mid0_end, mid1_end) = (eps[0], eps[1]);
    let mut ecur = 2usize;
    let bj_end = if ctx.ext_ptr.is_some() {
        let v = eps[ecur];
        ecur += 1;
        Some(v)
    } else {
        None
    };
    let (c2_end, _) = unpack_slice(&eps, ecur, &ctx.carried_preprs);
    let epi_shifts = make_carried_shifts(
        row_ptr,
        mid0_end,
        mid1_end,
        ctx.ext_ptr,
        bj_end,
        plan.want_tag,
    );
    let _ = run_inner_step(
        fl,
        outer_iv_pvid,
        i_plus_1,
        plan,
        ctx,
        pre1,
        inner_excl,
        &c2_end,
        epi_shifts,
        0,
        false,
    )?;
    Ok(())
}

fn emit_skew_loop_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_iv_pvid: ValueId,
    plan: &Fast2dPlan,
    ctx: &SkewInnerCtx,
    (row_ptr, heap_tag, out_ptr, inner_excl, i_val, i_plus_1, seed0): (
        Value,
        Value,
        Value,
        Value,
        Value,
        Value,
        Value,
    ),
    (pre0, pre1): (PreVals<'_>, PreVals<'_>),
    (inits0, inits1): (&[SsaVal], &[SsaVal]),
) -> Result<(), CodegenError> {
    for (k, (&pvid, &iv)) in ctx.inner_params.iter().zip(inits0.iter()).enumerate() {
        if k != plan.inner_iv_idx && !ctx.carried_slots.contains(&k) {
            fl.set_val(pvid, iv);
        }
    }
    fl.set_val(ctx.push_pvid, SsaVal::Word(heap_tag, out_ptr));
    let (v1_0, diag1_init, bj0, c1_after_0) =
        emit_skew_prologue(fl, outer_iv_pvid, i_val, plan, ctx, row_ptr, pre0, inits0)?;
    let c2_init_vals: Vec<SsaVal> = ctx.carried_slots.iter().map(|&k| inits1[k]).collect();
    let (skew_hdr, skew_epi) = create_skew_blocks(fl, ctx);

    let one64 = fl.builder.ins().iconst(types::I64, 1);
    let ht = (one64, seed0, v1_0, diag1_init);
    let hdr_args = pack_skew_hdr_args(fl, ctx, ht, bj0, &c1_after_0, &c2_init_vals);
    fl.builder.ins().jump(skew_hdr, &hdr_args);

    fl.builder.switch_to_block(skew_hdr);
    let (j_val, mid0, mid1, diag1, bj_prev, c1_cur, c2_cur) =
        unpack_skew_hdr(&fl.builder, skew_hdr, plan.want_tag, ctx);
    let row_is = (row_ptr, i_val, i_plus_1);
    let step_vs = (j_val, mid0, mid1, diag1, bj_prev);
    let out = emit_skew_main_step(
        fl,
        outer_iv_pvid,
        plan,
        ctx,
        row_is,
        (pre0, pre1),
        step_vs,
        (&c1_cur, &c2_cur),
    )?;
    let j_next = fl.builder.ins().iadd_imm_s(j_val, 1);
    let more = fl
        .builder
        .ins()
        .icmp(IntCC::SignedLessThan, j_next, inner_excl);
    let bt = (j_next, mid1, out.v1_j, out.diag1_next);
    let back_args = pack_skew_hdr_args(fl, ctx, bt, out.bj_next, &out.c1_next, &out.c2_next);
    let mut epi_args = vec![BlockArg::Value(mid1), BlockArg::Value(out.v1_j)];
    if let Some(bv) = out.bj_next {
        epi_args.push(BlockArg::Value(bv));
    }
    epi_args.extend(pack_ssa_block_args(fl, &out.c2_next, &ctx.carried_preprs));
    fl.builder
        .ins()
        .brif(more, skew_hdr, &back_args, skew_epi, &epi_args);
    fl.builder.seal_block(skew_hdr);
    emit_skew_epilogue(
        fl,
        skew_epi,
        outer_iv_pvid,
        (i_plus_1, row_ptr, inner_excl),
        plan,
        ctx,
        pre1,
    )
}
