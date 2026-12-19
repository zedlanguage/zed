//! Exact Perceus live-RC early-exit cleanup for tripped `@fuel(n)` `Theta`
//! back-edges and intra-SCC recursive/mutual calls (`0` `unsafe`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_intern::SymId;
use zed_zir::{FuncId, NodeId, RegionId, ValueId};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::drop_all_frame_slots;
use crate::ssa_restitute::atom_untouched_mask;
use crate::tail_call::value_needs_rc;

use super::{emit_dec_ssa_val, emit_fuel_exhausted_return};

/// Takes one guarded entry shadow reference on every RC parameter proven
/// untouched on `#fuelExhausted` when `(rest_mask & (1 << idx)) != 0`, keeping
/// `rc >= 2` across the body so in-place Perceus updates copy-on-write and
/// mid-body fuel exhaustion returns an unmutated, live reference (`rc == 1`).
pub(crate) fn emit_fuel_shadow_inc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    param_vids: &[ValueId],
    rest_mask: Value,
    shadow_mask: u64,
) {
    for (idx, &pvid) in param_vids.iter().enumerate() {
        if idx < 64 && (shadow_mask & (1u64 << idx)) != 0 && value_needs_rc(fl.mctx.zir, pvid) {
            let bit = fl.builder.ins().iconst(types::I64, 1i64 << idx);
            let masked = fl.builder.ins().band(rest_mask, bit);
            let is_set = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, masked, 0);
            let inc_blk = fl.builder.create_block();
            let cont_blk = fl.builder.create_block();
            fl.builder.ins().brif(is_set, inc_blk, &[], cont_blk, &[]);
            fl.builder.switch_to_block(inc_blk);
            fl.builder.seal_block(inc_blk);
            let val = fl.val(pvid);
            let (wt, wp) = box_to_word(&mut fl.builder, val);
            let sym = fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, pvid);
            let inc = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            fl.builder.ins().call(inc, &[fl.ctx_val, wt, wp]);
            fl.builder.ins().jump(cont_blk, &[]);
            fl.builder.switch_to_block(cont_blk);
            fl.builder.seal_block(cont_blk);
        }
    }
}

/// Drops the guarded entry shadow reference(s) on normal non-tripped return.
pub(crate) fn emit_fuel_shadow_drops<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fbody: RegionId,
    rest_mask: Value,
    shadow_mask: u64,
) {
    let param_vids: Vec<ValueId> = fl
        .mctx
        .zir
        .regions
        .get(fbody)
        .map_or(&[][..], |r| &r.params)
        .to_vec();
    for (idx, pvid) in param_vids.into_iter().enumerate() {
        if idx < 64
            && (shadow_mask & (1u64 << idx)) != 0
            && value_needs_rc(fl.mctx.zir, pvid)
            && let Some(&val) = fl.val_map.get(pvid)
        {
            let bit = fl.builder.ins().iconst(types::I64, 1i64 << idx);
            let masked = fl.builder.ins().band(rest_mask, bit);
            let is_set = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, masked, 0);
            emit_cond_dec_rc(fl, is_set, pvid, val);
        }
    }
}

/// Emits immediate early-exit cleanup on a tripped `Theta` back-edge, releasing
/// carried `next_vals`, all live owned outer RC values, active `tail_loop`
/// borrowed slots, and `FrameCallable` stack slots before returning `#fuelExhausted`.
pub(crate) fn emit_theta_early_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    _theta_body: RegionId,
    body_params: &[ValueId],
    next_vals: &[SsaVal],
) {
    for (&pvid, &val) in body_params.iter().zip(next_vals.iter()) {
        if value_needs_rc(fl.mctx.zir, pvid) {
            emit_dec_ssa_val(fl, pvid, val);
        }
    }
    emit_ledger_early_exit(fl, None);
}

/// Emits immediate early-exit cleanup on a tripped intra-SCC `Apply` site,
/// either before the call (`post_call == false`) or right after a tripped callee
/// returns (`post_call == true`). When `rest_callee` is `Some(callee_fid)`,
/// slots restituted by `fueled_rest_workers[callee_fid]` on `#fuelExhausted`
/// are kept unconsumed (or conditionally dropped for mismatched propagated masks).
pub(crate) fn emit_apply_early_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    apply_nid: NodeId,
    post_call: bool,
    rest_callee: Option<FuncId>,
) {
    let rest_tag = rest_callee.map(|cfid| (cfid, SymId(fl.mctx.atoms.fuel_exhausted)));
    emit_ledger_early_exit(fl, post_call.then_some((apply_nid, rest_tag)));
}

/// Emits immediate early-exit cleanup right after a restituted non-SCC callee
/// `cfid` returns failure atom `tag` while the enclosing fueled SCC is tripped,
/// releasing both statically restituted and dynamically propagated arguments
/// proven untouched on `tag`.
pub(crate) fn emit_apply_early_exit_for_atom<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    apply_nid: NodeId,
    cfid: FuncId,
    tag: SymId,
) {
    emit_ledger_early_exit(fl, Some((apply_nid, Some((cfid, tag)))));
}

fn emit_ledger_early_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    post_apply: Option<(NodeId, Option<(FuncId, SymId)>)>,
) {
    if let Some((af, fbody)) = fl
        .mctx
        .ext
        .active_fuel
        .and_then(|af| fl.mctx.zir.funcs.get(af.func_id).map(|f| (af, f.body)))
    {
        let (skip_consume_mask, callee_untouched) = post_apply
            .and_then(|(nid, rc)| rc.map(|(cfid, tag)| (nid, cfid, tag)))
            .map_or((0u64, 0u64), |(nid, cfid, tag)| {
                let argc = fl
                    .mctx
                    .zir
                    .funcs
                    .get(cfid)
                    .and_then(|f| fl.mctx.zir.regions.get(f.body))
                    .map_or(0, |r| r.params.len());
                let c_unt = atom_untouched_mask(fl.mctx.rc, cfid, argc, tag);
                let s_mask = fl
                    .mctx
                    .rc
                    .restituted_call(nid)
                    .map_or(0u64, |s| s.slot_mask);
                (s_mask & c_unt, c_unt)
            });
        let snap_arg = post_apply.map(|(nid, _)| (nid, skip_consume_mask));
        let (live_drops, guarded_skipped) =
            fl.rc_ledger
                .snapshot_for_early_exit(fl.mctx.zir, fl.mctx.rc, snap_arg);
        let prop_ctx =
            post_apply.and_then(|(nid, rc)| rc.map(|_| (nid, skip_consume_mask, callee_untouched)));
        finish_early_exit(
            fl,
            fbody,
            af.needs_stack_guard,
            &live_drops,
            &guarded_skipped,
            prop_ctx,
        );
    }
}

fn finish_early_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fbody: RegionId,
    needs_stack_guard: bool,
    live_drops: &[(ValueId, u32)],
    guarded_skipped: &[(ValueId, u32)],
    prop_ctx: Option<(NodeId, u64, u64)>,
) {
    let active_drops: Vec<(ValueId, u32)> = live_drops
        .iter()
        .copied()
        .filter(|&(v, _)| fl.val_map.get(v).is_some())
        .collect();
    // Every parameter in `fuel_untouched` already holds an entry shadow reference
    // when `(rest_mask & (1 << idx)) != 0`, so every body-local live reference
    // (including multi-count `Dup`s) must be dropped unconditionally here.
    for (vid, count) in active_drops {
        let val = fl.val(vid);
        for _ in 0..count {
            emit_dec_ssa_val(fl, vid, val);
        }
    }
    let extra_words = fl.rc_ledger.extra_owned_words().to_vec();
    for (wt, wp) in extra_words {
        let dec = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
        fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
    }
    if let Some(pmask) = fl.restitute_mask {
        for &(vid, p_idx) in guarded_skipped {
            if p_idx < 64
                && let Some(&val) = fl.val_map.get(vid)
            {
                let bit = fl.builder.ins().iconst(types::I64, 1i64 << p_idx);
                let masked = fl.builder.ins().band(pmask, bit);
                let is_set = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, masked, 0);
                emit_cond_dec_rc(fl, is_set, vid, val);
            }
        }
    }
    if let Some((apply_nid, skip_mask, callee_untouched)) = prop_ctx
        && let Some(pmask) = fl.restitute_mask
    {
        emit_prop_restitute_drops(fl, apply_nid, pmask, skip_mask, callee_untouched);
    }
    emit_drop_tail_borrowed_slots(fl);
    crate::ssa_lower_ext::ssa_ump_arena::emit_arena_leave_all_active(fl);
    drop_all_frame_slots(fl);
    let result_reprs: Vec<ValRepr> = fl
        .mctx
        .zir
        .regions
        .get(fbody)
        .map_or(&[][..], |r| &r.results)
        .iter()
        .map(|&r| fl.mctx.opt.repr(r))
        .collect();
    emit_fuel_exhausted_return(fl, needs_stack_guard, &result_reprs);
}

fn emit_prop_restitute_drops<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    apply_nid: NodeId,
    pmask: Value,
    skip_mask: u64,
    callee_untouched: u64,
) {
    let inputs = fl.mctx.zir.node_inputs(apply_nid).unwrap_or(&[]);
    let mut drops: Vec<(ValueId, u32, SsaVal)> = Vec::new();
    for (&(_, slot), &parent_p) in fl
        .mctx
        .rc
        .callee_restitute()
        .propagated_calls
        .range((apply_nid, 0)..=(apply_nid, u32::MAX))
    {
        let callee_kept = slot < 64
            && parent_p < 64
            && (skip_mask & (1u64 << slot)) == 0
            && (callee_untouched & (1u64 << slot)) != 0;
        if callee_kept
            && let Some(&vid) = inputs.get(slot as usize)
            && value_needs_rc(fl.mctx.zir, vid)
            && let Some(&sv) = fl.val_map.get(vid)
        {
            drops.push((vid, parent_p, sv));
        }
    }
    for (vid, parent_p, val) in drops {
        let bit = fl.builder.ins().iconst(types::I64, 1i64 << parent_p);
        let masked = fl.builder.ins().band(pmask, bit);
        let is_set = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, masked, 0);
        emit_cond_dec_rc(fl, is_set, vid, val);
    }
}

fn emit_drop_tail_borrowed_slots<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) {
    let slots: Vec<(ValueId, Value, SsaVal)> = fl
        .tail_loop
        .as_ref()
        .into_iter()
        .flat_map(|tl| tl.borrowed_slots.iter())
        .filter_map(|s| {
            fl.val_map
                .get(s.param_vid)
                .map(|&v| (s.param_vid, s.owned_flag, v))
        })
        .collect();
    for (pvid, flag, val) in slots {
        emit_cond_dec_rc(fl, flag, pvid, val);
    }
}

fn emit_cond_dec_rc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    flag: Value,
    vid: ValueId,
    val: SsaVal,
) {
    let d_blk = fl.builder.create_block();
    let n_blk = fl.builder.create_block();
    fl.builder.ins().brif(flag, d_blk, &[], n_blk, &[]);
    fl.builder.switch_to_block(d_blk);
    fl.builder.seal_block(d_blk);
    emit_dec_ssa_val(fl, vid, val);
    fl.builder.ins().jump(n_blk, &[]);
    fl.builder.switch_to_block(n_blk);
    fl.builder.seal_block(n_blk);
}

#[cfg(test)]
#[path = "../pmu_sweep_cov_tests.rs"]
mod pmu_sweep_cov_tests;
