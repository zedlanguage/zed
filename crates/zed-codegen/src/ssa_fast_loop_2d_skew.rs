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
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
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
#[expect(
    clippy::too_many_arguments,
    reason = "skewed 2x emission threads outer body, params, plan, pingpong ptrs, and bounds"
)]
pub(crate) fn emit_2d_skewed_pair<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    plan: &Fast2dPlan,
    i_val: Value,
    row_ptr: Value,
    out_ptr: Value,
    heap_tag: Value,
    inner_excl: Value,
    need_cap: Value,
) -> Result<(), CodegenError> {
    let mf = MachMemFlags::trusted();
    let i_plus_1 = fl.builder.ins().iadd_imm_s(i_val, 1);

    // Lower outer pre-nodes for row `i` and row `i + 1`, capturing outputs & initial inner inputs.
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

    // Store row `i + 1`'s seed element at `out[0]`.
    fl.builder.ins().store(mf, seed1, out_ptr, FLAT_DATA_OFF);

    let ctx = build_skew_ctx(fl, plan, &inits0, out_ptr)?;
    let licm_saved = install_row_licm(fl, plan, row_ptr, need_cap);
    let prev_arrs = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_arrs);
    let prev_pushes = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_pushes);
    let prev_guard = fl
        .mctx
        .ext
        .o15b
        .fast_push_guards
        .insert(ctx.push_pvid, ctx.guard);
    fl.mctx.ext.o15b.fast_loop_arrs.insert(row_ptr);
    if let Some(ep) = ctx.ext_ptr {
        fl.mctx.ext.o15b.fast_loop_arrs.insert(ep);
    }
    fl.mctx.ext.o15b.fast_loop_pushes.insert(ctx.push_pvid);
    fl.mctx.ext.theta_depth += 1;

    let res = emit_skew_loop_body(
        fl,
        outer_params,
        plan,
        &ctx,
        row_ptr,
        heap_tag,
        out_ptr,
        inner_excl,
        i_val,
        i_plus_1,
        &pre0,
        &pre1,
        seed0,
        &inits0,
        &inits1,
    );

    fl.mctx.ext.theta_depth -= 1;
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    fl.mctx.ext.o15b.fast_loop_pushes = prev_pushes;
    if let Some(pg) = prev_guard {
        fl.mctx.ext.o15b.fast_push_guards.insert(ctx.push_pvid, pg);
    } else {
        fl.mctx.ext.o15b.fast_push_guards.remove(&ctx.push_pvid);
    }
    fl.mctx
        .ext
        .active_frame_slots
        .flat_licm
        .restore(FlatLicmScope::from_saved(licm_saved));
    res
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates outer pre-nodes for one row index"
)]
fn emit_skew_loop_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_params: &[ValueId],
    plan: &Fast2dPlan,
    ctx: &SkewInnerCtx,
    row_ptr: Value,
    heap_tag: Value,
    out_ptr: Value,
    inner_excl: Value,
    i_val: Value,
    i_plus_1: Value,
    pre0: &[(ValueId, SsaVal)],
    pre1: &[(ValueId, SsaVal)],
    seed0: Value,
    inits0: &[SsaVal],
    inits1: &[SsaVal],
) -> Result<(), CodegenError> {
    let mf = MachMemFlags::trusted();
    // Bind invariant inner params once.
    for (k, (&pvid, &iv)) in ctx.inner_params.iter().zip(inits0.iter()).enumerate() {
        if k != plan.inner_iv_idx && !ctx.carried_slots.contains(&k) {
            fl.set_val(pvid, iv);
        }
    }
    fl.set_val(ctx.push_pvid, SsaVal::Word(heap_tag, out_ptr));

    // Prologue: Pass 1 at j = 0.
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
    let mut p0_shifts = FastHashMap::default();
    p0_shifts.insert(
        (row_ptr, 0),
        ShiftReadAction::UseCarried(diag0, plan.want_tag),
    );
    p0_shifts.insert(
        (row_ptr, 1),
        ShiftReadAction::UseCarried(diag1_init, plan.want_tag),
    );
    if let (Some(ep), Some(bv)) = (ctx.ext_ptr, bj0) {
        p0_shifts.insert((ep, 0), ShiftReadAction::UseCarried(bv, plan.want_tag));
    }
    let c1_init_vals: Vec<SsaVal> = ctx.carried_slots.iter().map(|&k| inits0[k]).collect();
    let (v1_0, c1_after_0, _) = run_inner_step(
        fl,
        outer_params[plan.outer_iv_idx],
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
    let c2_init_vals: Vec<SsaVal> = ctx.carried_slots.iter().map(|&k| inits1[k]).collect();

    // Create skewed main loop header (`j = 1 .. inner_excl`) and epilogue block.
    let skew_hdr = fl.builder.create_block();
    let skew_epi = fl.builder.create_block();
    fl.builder.append_block_param(skew_hdr, types::I64); // j
    fl.builder.append_block_param(skew_hdr, ctx.elem_ty); // mid0
    fl.builder.append_block_param(skew_hdr, ctx.elem_ty); // mid1
    fl.builder.append_block_param(skew_hdr, ctx.elem_ty); // diag1
    if ctx.ext_ptr.is_some() {
        fl.builder.append_block_param(skew_hdr, ctx.elem_ty); // bj_prev
    }
    if !ctx.carried_is_push_elem {
        append_merge_params(&mut fl.builder, skew_hdr, &ctx.carried_preprs); // c1
    }
    append_merge_params(&mut fl.builder, skew_hdr, &ctx.carried_preprs); // c2

    fl.builder.append_block_param(skew_epi, ctx.elem_ty); // mid0_end
    fl.builder.append_block_param(skew_epi, ctx.elem_ty); // mid1_end
    if ctx.ext_ptr.is_some() {
        fl.builder.append_block_param(skew_epi, ctx.elem_ty); // bj_end
    }
    append_merge_params(&mut fl.builder, skew_epi, &ctx.carried_preprs); // c2_end

    let one64 = fl.builder.ins().iconst(types::I64, 1);
    let mut hdr_args = vec![
        BlockArg::Value(one64),
        BlockArg::Value(seed0),
        BlockArg::Value(v1_0),
        BlockArg::Value(diag1_init),
    ];
    if let Some(bv) = bj0 {
        hdr_args.push(BlockArg::Value(bv));
    }
    if !ctx.carried_is_push_elem {
        hdr_args.extend(pack_ssa_block_args(fl, &c1_after_0, &ctx.carried_preprs));
    }
    hdr_args.extend(pack_ssa_block_args(fl, &c2_init_vals, &ctx.carried_preprs));
    fl.builder.ins().jump(skew_hdr, &hdr_args);

    // Skewed main loop body: Pass 1 (row i, j) + Pass 2 (row i+1, j-1 -> store out[j]).
    fl.builder.switch_to_block(skew_hdr);
    let hps = fl.builder.block_params(skew_hdr).to_vec();
    let (j_val, mid0, mid1, diag1) = (hps[0], hps[1], hps[2], hps[3]);
    let mut cur = 4usize;
    let bj_prev = if ctx.ext_ptr.is_some() {
        let v = hps[cur];
        cur += 1;
        Some(v)
    } else {
        None
    };
    let (c1_cur, cur) = if ctx.carried_is_push_elem {
        let v = match plan.want_tag {
            ObjTag::FlatF64 => SsaVal::F64(mid1),
            _ => SsaVal::I64(mid1),
        };
        (vec![v], cur)
    } else {
        unpack_slice(&hps, cur, &ctx.carried_preprs)
    };
    let (c2_cur, _) = unpack_slice(&hps, cur, &ctx.carried_preprs);

    // Pass 1: row i at j (loads row[j+1] and b[j], captures v1_j without storing).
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
    let mut n_feeds = 1usize;
    if let Some(ep) = ctx.ext_ptr {
        p1_shifts.insert(
            (ep, 0),
            ShiftReadAction::LoadAndFeed {
                slot: 1,
                disp: FLAT_DATA_OFF,
                want_tag: plan.want_tag,
            },
        );
        n_feeds = 2;
    }
    let (v1_j, c1_next, feeds) = run_inner_step(
        fl,
        outer_params[plan.outer_iv_idx],
        i_val,
        plan,
        ctx,
        pre0,
        j_val,
        &c1_cur,
        p1_shifts,
        n_feeds,
        true,
    )?;
    let diag1_next = feeds.first().copied().flatten().unwrap_or(diag1);
    let bj_next = feeds.get(1).copied().flatten().or(bj_prev);

    // Pass 2: row i+1 at j-1 (0 loads, stores directly to out[j]!).
    let mut p2_shifts = FastHashMap::default();
    p2_shifts.insert(
        (row_ptr, 0),
        ShiftReadAction::UseCarried(mid0, plan.want_tag),
    );
    p2_shifts.insert(
        (row_ptr, 1),
        ShiftReadAction::UseCarried(mid1, plan.want_tag),
    );
    if let (Some(ep), Some(bv)) = (ctx.ext_ptr, bj_prev) {
        p2_shifts.insert((ep, 0), ShiftReadAction::UseCarried(bv, plan.want_tag));
    }
    let (_, c2_next, _) = run_inner_step(
        fl,
        outer_params[plan.outer_iv_idx],
        i_plus_1,
        plan,
        ctx,
        pre1,
        j_val,
        &c2_cur,
        p2_shifts,
        0,
        false,
    )?;

    let j_next = fl.builder.ins().iadd_imm_s(j_val, 1);
    let more = fl
        .builder
        .ins()
        .icmp(IntCC::SignedLessThan, j_next, inner_excl);
    let mut back_args = vec![
        BlockArg::Value(j_next),
        BlockArg::Value(mid1),
        BlockArg::Value(v1_j),
        BlockArg::Value(diag1_next),
    ];
    if let Some(bv) = bj_next {
        back_args.push(BlockArg::Value(bv));
    }
    if !ctx.carried_is_push_elem {
        back_args.extend(pack_ssa_block_args(fl, &c1_next, &ctx.carried_preprs));
    }
    back_args.extend(pack_ssa_block_args(fl, &c2_next, &ctx.carried_preprs));

    let mut epi_args = vec![BlockArg::Value(mid1), BlockArg::Value(v1_j)];
    if let Some(bv) = bj_next {
        epi_args.push(BlockArg::Value(bv));
    }
    epi_args.extend(pack_ssa_block_args(fl, &c2_next, &ctx.carried_preprs));
    fl.builder
        .ins()
        .brif(more, skew_hdr, &back_args, skew_epi, &epi_args);
    fl.builder.seal_block(skew_hdr);

    // Epilogue: final cell of row i+1 (stores directly to out[inner_excl]).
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
    let mut epi_shifts = FastHashMap::default();
    epi_shifts.insert(
        (row_ptr, 0),
        ShiftReadAction::UseCarried(mid0_end, plan.want_tag),
    );
    epi_shifts.insert(
        (row_ptr, 1),
        ShiftReadAction::UseCarried(mid1_end, plan.want_tag),
    );
    if let (Some(ep), Some(bv)) = (ctx.ext_ptr, bj_end) {
        epi_shifts.insert((ep, 0), ShiftReadAction::UseCarried(bv, plan.want_tag));
    }
    let _ = run_inner_step(
        fl,
        outer_params[plan.outer_iv_idx],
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
