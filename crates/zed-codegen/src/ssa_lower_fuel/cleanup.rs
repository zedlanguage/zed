//! Exact Perceus live-RC early-exit cleanup for tripped `@fuel(n)` `Theta`
//! back-edges and intra-SCC recursive/mutual calls (`0` `unsafe`).

use std::collections::BTreeMap;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_intern::SymId;
use zed_zir::{
    FuncId, ModuleRcPlan, NodeId, NodeKind, OwnershipMode, RcOp, RegionId, ValueId, ZirModule,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::{drop_all_frame_slots, push_child_regions};
use crate::ssa_restitute::{atom_untouched_mask, emit_unconditional_dec_rc};
use crate::tail_call::value_needs_rc;

use super::{emit_dec_ssa_val, emit_fuel_exhausted_return};

#[derive(Clone, Copy)]
struct PathStep {
    region: RegionId,
    node: NodeId,
}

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
    theta_body: RegionId,
    body_params: &[ValueId],
    next_vals: &[SsaVal],
) {
    for (&pvid, &val) in body_params.iter().zip(next_vals.iter()) {
        if value_needs_rc(fl.mctx.zir, pvid) {
            emit_dec_ssa_val(fl, pvid, val);
        }
    }
    emit_path_early_exit(
        fl,
        |_, kind| matches!(kind, NodeKind::Theta { body } if body == theta_body),
        true,
        None,
    );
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
    emit_path_early_exit(
        fl,
        |nid, _| nid == apply_nid,
        post_call,
        post_call
            .then_some(rest_callee)
            .flatten()
            .map(|c| (apply_nid, c)),
    );
}

fn emit_path_early_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    matches_target: impl Fn(NodeId, NodeKind) -> bool,
    consume_target_inputs: bool,
    post_rest_call: Option<(NodeId, FuncId)>,
) {
    if let Some((af, fbody)) = fl
        .mctx
        .ext
        .active_fuel
        .and_then(|af| fl.mctx.zir.funcs.get(af.func_id).map(|f| (af, f.body)))
    {
        let (skip_consume_mask, callee_untouched) =
            post_rest_call.map_or((0u64, 0u64), |(nid, cfid)| {
                let argc = fl
                    .mctx
                    .zir
                    .funcs
                    .get(cfid)
                    .and_then(|f| fl.mctx.zir.regions.get(f.body))
                    .map_or(0, |r| r.params.len());
                let c_unt = atom_untouched_mask(
                    fl.mctx.rc,
                    cfid,
                    argc,
                    SymId(fl.mctx.atoms.fuel_exhausted),
                );
                let s_mask = fl
                    .mctx
                    .rc
                    .restituted_call(nid)
                    .map_or(0u64, |s| s.slot_mask);
                (s_mask & c_unt, c_unt)
            });
        let path = find_path_impl(fl.mctx.zir, fbody, matches_target);
        let (live_drops, guarded_skipped) = simulate_rc_path(
            fl.mctx.zir,
            fl.mctx.rc,
            &path,
            consume_target_inputs,
            skip_consume_mask,
        );
        let prop_ctx = post_rest_call.map(|(nid, _)| (nid, skip_consume_mask, callee_untouched));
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
        for _ in 0..count {
            emit_unconditional_dec_rc(fl, vid);
        }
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

fn find_path_impl(
    zir: &ZirModule,
    root: RegionId,
    matches_target: impl Fn(NodeId, NodeKind) -> bool,
) -> Vec<PathStep> {
    let mut stack: Vec<(RegionId, Vec<PathStep>)> = vec![(root, Vec::new())];
    let mut children: Vec<RegionId> = Vec::new();
    let mut found = Vec::new();
    while let Some((rid, prefix)) = stack.pop() {
        let nodes = zir.regions.get(rid).map_or(&[][..], |r| &r.nodes);
        for (nid, kind) in nodes
            .iter()
            .filter_map(|&nid| zir.nodes.get(nid).map(|n| (nid, n.kind)))
        {
            if matches_target(nid, kind) {
                found = prefix;
                found.push(PathStep {
                    region: rid,
                    node: nid,
                });
                stack.clear();
                break;
            }
            children.clear();
            push_child_regions(zir, kind, &mut children);
            for &child in &children {
                let mut next = prefix.clone();
                next.push(PathStep {
                    region: rid,
                    node: nid,
                });
                stack.push((child, next));
            }
        }
    }
    found
}

type SimulatedDrops = (Vec<(ValueId, u32)>, Vec<(ValueId, u32)>);

fn simulate_rc_path(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    path: &[PathStep],
    consume_target_inputs: bool,
    target_skip_consume_mask: u64,
) -> SimulatedDrops {
    let mut owned: BTreeMap<ValueId, u32> = BTreeMap::new();
    let mut guarded_skipped: Vec<(ValueId, u32)> = Vec::new();
    for (idx, step, reg, rplan) in path.iter().enumerate().filter_map(|(i, s)| {
        zir.regions
            .get(s.region)
            .zip(rc.region(s.region))
            .map(|(r, p)| (i, s, r, p))
    }) {
        let is_last = idx + 1 == path.len();
        for (&pvid, &mode) in reg.params.iter().zip(rplan.param_modes.iter()) {
            if mode == OwnershipMode::Owned && value_needs_rc(zir, pvid) {
                *owned.entry(pvid).or_insert(0) += 1;
            }
        }
        apply_rc_ops_ledger(
            rc,
            step.region,
            &rplan.entry_ops,
            &mut owned,
            &mut guarded_skipped,
        );
        for (nid, nops) in rplan
            .node_order
            .iter()
            .filter_map(|&nid| rc.node(nid).map(|nops| (nid, nops)))
        {
            apply_rc_ops_ledger(rc, step.region, &nops.pre, &mut owned, &mut guarded_skipped);
            if nid == step.node {
                if !is_last || consume_target_inputs {
                    let skip = if is_last { target_skip_consume_mask } else { 0 };
                    consume_owned_inputs(zir, nid, &nops.input_modes, skip, &mut owned);
                }
                break;
            }
            consume_owned_inputs(zir, nid, &nops.input_modes, 0, &mut owned);
            apply_completed_node_effects(
                zir,
                rc,
                (step.region, reg, nid),
                &nops.post,
                &mut owned,
                &mut guarded_skipped,
            );
        }
    }
    (
        owned.into_iter().filter(|&(_, c)| c > 0).collect(),
        guarded_skipped,
    )
}

fn apply_completed_node_effects(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    ctx: (RegionId, &zed_zir::Region, NodeId),
    post_ops: &[RcOp],
    owned: &mut BTreeMap<ValueId, u32>,
    guarded_skipped: &mut Vec<(ValueId, u32)>,
) {
    let (rid, reg, nid) = ctx;
    let consumed_param = zir.nodes.get(nid).and_then(|n| match n.kind {
        NodeKind::LoadParam { index } => reg.params.get(index as usize).copied(),
        _ => None,
    });
    for mv in consumed_param
        .into_iter()
        .chain(rc.moved_outer_values(nid).iter().copied())
    {
        dec_owned(owned, mv);
    }
    for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
        if value_needs_rc(zir, ov) {
            *owned.entry(ov).or_insert(0) += 1;
        }
    }
    apply_rc_ops_ledger(rc, rid, post_ops, owned, guarded_skipped);
}

fn consume_owned_inputs(
    zir: &ZirModule,
    nid: NodeId,
    input_modes: &[OwnershipMode],
    skip_mask: u64,
    owned: &mut BTreeMap<ValueId, u32>,
) {
    let inputs = zir.node_inputs(nid).unwrap_or(&[]);
    for (slot, (&inp, &mode)) in inputs.iter().zip(input_modes.iter()).enumerate() {
        let skipped = slot < 64 && (skip_mask & (1u64 << slot)) != 0;
        if !skipped && mode == OwnershipMode::Owned && value_needs_rc(zir, inp) {
            dec_owned(owned, inp);
        }
    }
}

fn apply_rc_ops_ledger(
    rc: &ModuleRcPlan,
    rid: RegionId,
    ops: &[RcOp],
    owned: &mut BTreeMap<ValueId, u32>,
    guarded_skipped: &mut Vec<(ValueId, u32)>,
) {
    for &op in ops {
        match op {
            RcOp::Dup(v) | RcOp::Restitute { value: v, .. } => {
                *owned.entry(v).or_insert(0) += 1;
            }
            RcOp::Drop(v) => {
                dec_owned(owned, v);
                if let Some(&p_idx) = rc.callee_restitute().guarded_drops.get(&(rid, v)) {
                    guarded_skipped.push((v, p_idx));
                }
            }
            RcOp::DropResidual { agg: v, .. } | RcOp::TryReuse { from: v, .. } => {
                dec_owned(owned, v);
            }
            RcOp::DismantleTake { .. } => {}
        }
    }
}

fn dec_owned(owned: &mut BTreeMap<ValueId, u32>, vid: ValueId) {
    owned.entry(vid).and_modify(|s| *s = s.saturating_sub(1));
}
