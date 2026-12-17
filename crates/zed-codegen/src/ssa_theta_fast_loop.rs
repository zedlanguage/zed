//! Preheader-unswitched zero-call fast-path `Theta` loop versioning (`0` `unsafe`).
//!
//! For small, pure, simple-induction `Theta` loops (`j = iv0; j' = j + 1; while j < bound`
//! or `j <= bound`) with pre-verified `FastPushGuard`s and/or loop-invariant
//! `HoistedFlatArray` reads at `j + c` (`0 <= c <= 8`), emits a single preheader
//! guard branching to a call-free fast loop where:
//! - Every verified `ArrayGet` omits per-iteration bounds checks and cold slow blocks.
//! - Every verified `ArrayPush` omits per-iteration guard branches, cold slow calls,
//!   and per-iteration `len` stores (writing the final `len = base_off + j_exit` once
//!   on the fast-loop exit edge).
//!
//! Failing any preheader check falls back to the exact general loop with full
//! `#outOfBounds`, COW, and arbitrary-precision semantics.

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_2d.rs"]
pub(crate) mod ssa_fast_loop_2d;
#[path = "ssa_fast_loop_opt.rs"]
pub(crate) mod ssa_fast_loop_opt;
#[path = "ssa_fast_loop_stack.rs"]
pub(crate) mod ssa_fast_loop_stack;
pub(crate) use ssa_fast_loop_opt::{match_iv_plus_const, record_param_aliases};
#[path = "ssa_min_reassoc.rs"]
pub(crate) mod ssa_min_reassoc;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_vec::FLAT_LEN_OFF;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_lower_frame::push_child_regions;
use crate::ssa_o15b_push::{FastPushGuard, detect_simple_induction, resolve_bound_i64};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

const MAX_FAST_LOOP_NODES: usize = 64;
pub(super) const MAX_CONST_IDX_OFFSET: i64 = 8;

/// Preheader-verified fast-loop plan for a single `Theta` body.
type FastArrMap = FastHashMap<Value, (Value, Value, i64)>;

struct FastLoopPlan {
    iv_idx: usize,
    iv0: Value,
    bound_v: Value,
    inclusive: bool,
    /// `(slot_idx, push_pvid, guard)` for each pre-verified `FastPushGuard` in this `Theta`.
    pushes: Vec<(usize, ValueId, FastPushGuard)>,
    /// `(arr_ptr, eff_len, max_const_offset)` for each hoisted flat array whose every
    /// `ArrayGet` in `body` uses `j + c` (`0 <= c <= MAX_CONST_IDX_OFFSET`).
    arrays: Vec<(Value, Value, i64)>,
}

/// Attempts to emit a preheader-unswitched fast-path loop before the general
/// `header_blk`, jumping to `exit_blk` on fast-path completion or falling through
/// to `header_blk` if any preheader check fails.
///
/// Returns `Ok(true)` if the preheader branch to `header_blk` was already emitted
/// (so the caller should switch directly to `header_blk` without another entry jump).
#[expect(
    clippy::too_many_arguments,
    reason = "Fast-loop versioning threads Theta body, params, reprs, and entry/exit blocks"
)]
pub(crate) fn try_emit_unswitched_fast_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<bool, CodegenError> {
    let Some(plan) = analyze_fast_loop(fl, body, body_params, init_vals) else {
        return Ok(false);
    };
    let iv_pvid = body_params[plan.iv_idx];
    let opt_plan = ssa_fast_loop_opt::plan_fast_loop_opt(
        fl,
        body,
        body_params,
        init_vals,
        iv_pvid,
        &plan.pushes,
        &plan.arrays,
    );
    let pre_ok = emit_preheader_check(fl, &plan);
    let all_fast = ssa_fast_loop_opt::and_shift_alias_guards(fl, pre_ok, &opt_plan);
    let (fast_header, base_param_count, fast_exit, slow_entry) = emit_fast_entry_blocks(
        fl,
        &plan,
        &opt_plan,
        init_vals,
        (param_reprs, out_reprs),
        all_fast,
    );

    fl.builder.switch_to_block(fast_header);
    let carried = unpack_block_results(&fl.builder, fast_header, param_reprs)?;
    for (&pvid, val) in body_params.iter().zip(carried) {
        fl.set_val(pvid, val);
    }
    let opt_scope =
        ssa_fast_loop_opt::enter_fast_header_opt(fl, fast_header, base_param_count, &opt_plan);
    let body_res = lower_fast_theta_body(fl, body, &plan);
    let has_extra = fl.builder.block_params(fast_header).len() > base_param_count;
    let body_res = match body_res {
        Ok(res) => res,
        Err(err) => {
            opt_scope.restore(fl);
            return Err(err);
        }
    };
    crate::ssa_theta_thread::finish_fast_theta_branch(
        fl,
        body,
        &body_res,
        body_params,
        param_reprs,
        out_reprs,
        fast_header,
        fast_exit,
        has_extra,
        opt_scope,
    )?;
    finish_fast_theta_exits(
        fl,
        &plan,
        init_vals,
        param_reprs,
        out_reprs,
        (fast_header, fast_exit, slow_entry, header_blk, exit_blk),
    )?;
    Ok(true)
}

fn emit_fast_entry_blocks<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &FastLoopPlan,
    opt_plan: &ssa_fast_loop_opt::FastLoopOptPlan,
    init_vals: &[SsaVal],
    (param_reprs, out_reprs): (&[ValRepr], &[ValRepr]),
    all_fast: Value,
) -> (Block, usize, Block, Block) {
    let fast_header = fl.builder.create_block();
    append_merge_params(&mut fl.builder, fast_header, param_reprs);
    let base_param_count = fl.builder.block_params(fast_header).len();
    ssa_fast_loop_opt::append_fast_header_opt_params(fl, fast_header, opt_plan);
    let fast_exit = fl.builder.create_block();
    append_merge_params(&mut fl.builder, fast_exit, out_reprs);
    let slow_entry = fl.builder.create_block();
    fl.builder.set_cold_block(slow_entry);
    let fast_entry = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(all_fast, fast_entry, &[], slow_entry, &[]);
    fl.builder.switch_to_block(fast_entry);
    fl.builder.seal_block(fast_entry);
    let mut entry_args = ssa_fast_loop_opt::pack_ssa_block_args(fl, init_vals, param_reprs);
    entry_args.extend(ssa_fast_loop_opt::emit_fast_entry_opt_args(
        fl, plan.iv0, opt_plan,
    ));
    fl.builder.ins().jump(fast_header, &entry_args);
    (fast_header, base_param_count, fast_exit, slow_entry)
}

fn finish_fast_theta_exits<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &FastLoopPlan,
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    blks: (Block, Block, Block, Block, Block),
) -> Result<(), CodegenError> {
    let (fast_header, fast_exit, slow_entry, header_blk, exit_blk) = blks;
    fl.builder.seal_block(fast_header);
    fl.builder.switch_to_block(fast_exit);
    fl.builder.seal_block(fast_exit);
    let exit_vals = unpack_block_results(&fl.builder, fast_exit, out_reprs)?;
    commit_fast_push_lengths(fl, plan, &exit_vals);
    jump_with_results(&mut fl.builder, exit_blk, &exit_vals, out_reprs);
    fl.builder.switch_to_block(slow_entry);
    fl.builder.seal_block(slow_entry);
    jump_with_results(&mut fl.builder, header_blk, init_vals, param_reprs);
    Ok(())
}

fn lower_fast_theta_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    plan: &FastLoopPlan,
) -> Result<Vec<SsaVal>, CodegenError> {
    let prev_arrs = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_arrs);
    let prev_pushes = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_pushes);
    fl.mctx
        .ext
        .o15b
        .fast_loop_arrs
        .extend(plan.arrays.iter().map(|&(p, _, _)| p));
    fl.mctx
        .ext
        .o15b
        .fast_loop_pushes
        .extend(plan.pushes.iter().map(|&(_, v, _)| v));
    fl.mctx
        .ext
        .active_frame_slots
        .init_scope_slots(&mut fl.builder, body);
    fl.mctx.ext.theta_depth += 1;
    let res = lower_region(fl, body);
    fl.mctx.ext.theta_depth -= 1;
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    fl.mctx.ext.o15b.fast_loop_pushes = prev_pushes;
    res
}

fn commit_fast_push_lengths<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &FastLoopPlan,
    exit_vals: &[SsaVal],
) {
    if let Some(SsaVal::I64(iv_exit)) = exit_vals.get(plan.iv_idx).copied() {
        let mf = MachMemFlags::trusted();
        for &(slot_idx, _, guard) in &plan.pushes {
            if let Some(arr_v) = exit_vals.get(slot_idx).copied() {
                let (_, ap) = box_to_word(&mut fl.builder, arr_v);
                let final_len64 = fl.builder.ins().iadd(guard.base_off, iv_exit);
                let final_len32 = fl.builder.ins().ireduce(types::I32, final_len64);
                fl.builder.ins().store(mf, final_len32, ap, FLAT_LEN_OFF);
            }
        }
    }
}

fn emit_preheader_check<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, plan: &FastLoopPlan) -> Value {
    let b = &mut fl.builder;
    let mut ok = b.ins().iconst(types::I8, 1);
    for &(_, _, guard) in &plan.pushes {
        ok = b.ins().band(ok, guard.fast_ok);
    }
    if !plan.arrays.is_empty() {
        let iv_nonneg = b
            .ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, plan.iv0, 0);
        let b_safe_hi =
            b.ins()
                .icmp_imm_s(IntCC::SignedLessThanOrEqual, plan.bound_v, i64::MAX - 32);
        let iv_safe_hi = b
            .ins()
            .icmp_imm_s(IntCC::SignedLessThanOrEqual, plan.iv0, i64::MAX - 32);
        ok = b.ins().band(ok, iv_nonneg);
        ok = b.ins().band(ok, b_safe_hi);
        ok = b.ins().band(ok, iv_safe_hi);

        let bound_excl = if plan.inclusive {
            b.ins().iadd_imm_s(plan.bound_v, 1)
        } else {
            plan.bound_v
        };
        let iv_p1 = b.ins().iadd_imm_s(plan.iv0, 1);
        let b_gt = b.ins().icmp(IntCC::SignedGreaterThan, bound_excl, iv_p1);
        let max_j_p1 = b.ins().select(b_gt, bound_excl, iv_p1);

        for &(_, eff_len, max_off) in &plan.arrays {
            let need_len = if max_off > 0 {
                b.ins().iadd_imm_s(max_j_p1, max_off)
            } else {
                max_j_p1
            };
            let arr_ok = b
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, need_len, eff_len);
            ok = b.ins().band(ok, arr_ok);
        }
    }
    ok
}

fn analyze_fast_loop<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
) -> Option<FastLoopPlan> {
    let zir = fl.mctx.zir;
    if !fl.mctx.opt.enabled || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(body) {
        return None;
    }
    let (iv_idx, bound_vid, inclusive, next_vids) =
        detect_simple_induction(zir, body, body_params)?;
    let SsaVal::I64(iv0) = init_vals.get(iv_idx).copied()? else {
        return None;
    };
    let bound_v = resolve_bound_i64(fl, body, body_params, &next_vids, init_vals, bound_vid)?;
    let iv_pvid = body_params[iv_idx];

    let mut pushes = Vec::new();
    for (slot, &pvid) in body_params.iter().enumerate() {
        if let Some(&g) = fl.mctx.ext.o15b.fast_push_guards.get(&pvid)
            && g.iv_pvid == iv_pvid
        {
            pushes.push((slot, pvid, g));
        }
    }

    let (ok_body, arr_offsets) = scan_body_for_fast_arrays(fl, body, iv_pvid)?;
    if !ok_body || (pushes.is_empty() && arr_offsets.is_empty()) {
        return None;
    }
    let arrays = arr_offsets.into_values().collect();
    Some(FastLoopPlan {
        iv_idx,
        iv0,
        bound_v,
        inclusive,
        pushes,
        arrays,
    })
}

/// Scans `body` (and nested `Gamma`/`ElseHandle` regions) to verify it is a small
/// call-free inner loop and collects hoisted `FlatI64`/`FlatF64` arrays whose every
/// `ArrayGet` index is `iv_pvid + c` (`0 <= c <= MAX_CONST_IDX_OFFSET`).
fn scan_body_for_fast_arrays<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    iv_pvid: ValueId,
) -> Option<(bool, FastArrMap)> {
    let zir = fl.mctx.zir;
    let mut stack = vec![body];
    let mut node_count = 0usize;
    let mut best: FastHashMap<Value, (Value, Value, i64)> = FastHashMap::default();
    let mut disqualified: FastHashSet<Value> = FastHashSet::default();
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();

    while let Some(rid) = stack.pop() {
        let reg = zir.regions.get(rid)?;
        for &nid in &reg.nodes {
            node_count += 1;
            if node_count > MAX_FAST_LOOP_NODES {
                return None;
            }
            let node = zir.nodes.get(nid)?;
            match node.kind {
                NodeKind::Theta { .. }
                | NodeKind::Apply { .. }
                | NodeKind::PortCall { .. }
                | NodeKind::ParBool { .. } => return None,
                NodeKind::Gamma { branches } => {
                    let ins = zir.node_inputs(nid).unwrap_or(&[]);
                    let fwd = ins.get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        record_param_aliases(zir, br, fwd, &mut aliases);
                    }
                    push_child_regions(zir, node.kind, &mut stack);
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    let ins = zir.node_inputs(nid).unwrap_or(&[]);
                    record_param_aliases(zir, eb, ins, &mut aliases);
                    for a in zir.else_arms(arms).unwrap_or(&[]) {
                        record_param_aliases(zir, a.handler, ins, &mut aliases);
                    }
                    if let Some(da) = default_arm {
                        record_param_aliases(zir, da, ins, &mut aliases);
                    }
                    push_child_regions(zir, node.kind, &mut stack);
                }
                NodeKind::Prim(PrimOp::ArrayGet) => {
                    record_fast_array_get(fl, nid, iv_pvid, &aliases, &mut best, &mut disqualified);
                }
                _ => {}
            }
        }
    }
    for ptr in disqualified {
        best.remove(&ptr);
    }
    Some((true, best))
}

fn record_fast_array_get<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: zed_zir::NodeId,
    iv_pvid: ValueId,
    aliases: &FastHashMap<ValueId, ValueId>,
    best: &mut FastArrMap,
    disqualified: &mut FastHashSet<Value>,
) {
    let zir = fl.mctx.zir;
    let ins = zir.node_inputs(nid).unwrap_or(&[]);
    let outs = zir.node_outputs(nid).unwrap_or(&[]);
    let (Some(&arr_v), Some(&idx_v), Some(&out_v)) = (ins.first(), ins.get(1), outs.first()) else {
        return;
    };
    let Some(h) = fl
        .mctx
        .ext
        .active_frame_slots
        .flat_licm
        .lookup(arr_v, fl.mctx.opt.repr(out_v))
    else {
        return;
    };
    if fl.mctx.opt.repr(idx_v) != ValRepr::UnboxedI64 {
        disqualified.insert(h.ptr);
    } else if let Some(off) = match_iv_plus_const(zir, idx_v, iv_pvid, aliases) {
        best.entry(h.ptr)
            .and_modify(|e| e.2 = e.2.max(off))
            .or_insert((h.ptr, h.eff_len, off));
    } else {
        disqualified.insert(h.ptr);
    }
}

/// Emits either the preheader-unswitched fast `Theta` loop or delegates to
/// `wavefront_tiled::emit_theta_entry_or_wf_fast_path`.
#[expect(
    clippy::too_many_arguments,
    reason = "Theta entry dispatch threads node, body, params, reprs, and entry/exit blocks"
)]
pub(crate) fn emit_theta_entry_or_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: zed_zir::NodeId,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    if ssa_fast_loop_2d::try_emit_fast_2d_theta(
        fl,
        nid,
        body,
        body_params,
        init_vals,
        param_reprs,
        out_reprs,
        header_blk,
        exit_blk,
    )? {
        return Ok(());
    }
    if !try_emit_unswitched_fast_theta(
        fl,
        body,
        body_params,
        init_vals,
        param_reprs,
        out_reprs,
        header_blk,
        exit_blk,
    )? {
        crate::wavefront_tiled::emit_theta_entry_or_wf_fast_path(
            fl,
            nid,
            init_vals,
            param_reprs,
            out_reprs,
            header_blk,
            exit_blk,
        )?;
    }
    Ok(())
}

#[cfg(test)]
#[path = "theta_fast_loop_tests.rs"]
mod theta_fast_loop_tests;

#[cfg(test)]
#[path = "fast_loop_beat_c_tests.rs"]
mod fast_loop_beat_c_tests;

#[cfg(test)]
#[path = "fast_loop_beat_c_ext_tests.rs"]
mod fast_loop_beat_c_ext_tests;
