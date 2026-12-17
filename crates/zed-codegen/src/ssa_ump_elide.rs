//! Unified Memory Plan (`UMP-1B`) static Perceus elision lowering for Cranelift SSA.
//! Fail-closed under `@cryptosafe`, atomic `SharePlan`, restitution guards, and stack RC slots;
//! under `ZED_RT_ASSERT_UNIQUE=1`, emits `zed_rt_assert_unique` checks at elided sites.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::heap::heap_unique_drop::env_assert_unique_enabled;
use zed_rt::{ObjTag, tag};
use zed_zir::{
    ModuleRcPlan, NodeId, NodeKind, RcOp, RegionId, StaticMemoryPlan, ValueId, ValueOrigin,
    ZirModule, plan_static_memory,
};

use crate::abi_map::SsaVal;
use crate::ssa_flat_vec::{FLAT_RC_OFF, FLAT_TAG_OFF, FlatElemSsa, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::FrameLowerIndex;

/// Counters recording statically elided Perceus checks during module lowering.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UmpElisionStats {
    /// Number of CoW `rc == 1` header loads/branches statically elided.
    pub cow_checks_elided: usize,
    /// Number of `DismantleTake` `rc == 1` checks statically elided.
    pub dismantle_checks_elided: usize,
    /// Number of `RcOp::Drop` sites lowered directly to `zed_rt_drop_unique`.
    pub unique_drops_elided: usize,
    /// Number of `RcOp::Drop` sites lowered to branchless `KnownShared` `rc -= 1`.
    pub shared_drops_elided: usize,
}

/// Paired bitmasks identifying `Unique` and `KnownShared` `RcOp::Drop` slots.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct UmpDropMasks {
    pub(crate) unique: u64,
    pub(crate) shared: u64,
}
fn mask_of<F: FnOnce(&StaticMemoryPlan) -> (u64, u64)>(
    plan: &Option<StaticMemoryPlan>,
    f: F,
) -> UmpDropMasks {
    plan.as_ref().map_or_default(|p| {
        let (unique, shared) = f(p);
        UmpDropMasks { unique, shared }
    })
}

/// Per-module UMP-1B static memory plan and synthetic stack-object exclusion state.
#[derive(Default)]
pub(crate) struct UmpLowerState {
    pub(crate) plan: Option<StaticMemoryPlan>,
    pub(crate) poison_assert: bool,
    pub(crate) active_node: Option<NodeId>,
    frame_excluded: FastHashSet<ValueId>,
    func_stack_excluded: FastHashSet<ValueId>,
    theta_of_body: FastHashMap<RegionId, NodeId>,
    pub(crate) stats: UmpElisionStats,
}

impl UmpLowerState {
    /// Builds a fail-closed [`UmpLowerState`] for `zir` and `rc`.
    pub(crate) fn build(zir: &ZirModule, rc: &ModuleRcPlan, frame_index: &FrameLowerIndex) -> Self {
        let plan = plan_static_memory(zir, rc).ok();
        let mut frame_excluded = FastHashSet::default();
        let mut theta_of_body = FastHashMap::default();
        for (nid, node) in zir.nodes.iter_enumerated() {
            match node.kind {
                NodeKind::Lambda { .. } if frame_index.is_frame_callable(nid) => {
                    for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
                        frame_excluded.insert(ov);
                    }
                }
                NodeKind::Theta { body } => {
                    theta_of_body.insert(body, nid);
                }
                _ => {}
            }
        }
        Self {
            plan,
            poison_assert: env_assert_unique_enabled(),
            active_node: None,
            frame_excluded,
            func_stack_excluded: FastHashSet::default(),
            theta_of_body,
            stats: UmpElisionStats::default(),
        }
    }

    pub(crate) fn clear_func(&mut self) {
        self.active_node = None;
        self.func_stack_excluded.clear();
    }

    /// Marks `vid` as backed by a stack slot (`STACK_UNIQ_RC`) within the active function.
    pub(crate) fn mark_func_stack_resident(&mut self, vid: ValueId) {
        self.func_stack_excluded.insert(vid);
    }

    pub(crate) fn is_stack_excluded(
        &self,
        zir: &ZirModule,
        o15b_stack_uniq: &FastHashSet<ValueId>,
        vid: ValueId,
    ) -> bool {
        (!self.frame_excluded.is_empty()
            || !self.func_stack_excluded.is_empty()
            || !o15b_stack_uniq.is_empty())
            && self.may_originate_on_stack(zir, o15b_stack_uniq, vid, 8)
    }

    fn may_originate_on_stack(
        &self,
        zir: &ZirModule,
        o15b_ex: &FastHashSet<ValueId>,
        vid: ValueId,
        depth: u8,
    ) -> bool {
        if self.frame_excluded.contains(&vid)
            || self.func_stack_excluded.contains(&vid)
            || o15b_ex.contains(&vid)
        {
            return true;
        }
        let Some(vdef) = (depth > 0).then(|| zir.values.get(vid)).flatten() else {
            return false;
        };
        let rec = |v: ValueId| self.may_originate_on_stack(zir, o15b_ex, v, depth - 1);
        let reg_res = |r: RegionId, idx: usize| {
            zir.regions
                .get(r)
                .and_then(|reg| reg.results.get(idx).copied())
                .is_some_and(rec)
        };
        match vdef.origin {
            ValueOrigin::RegionParam { index, .. } => {
                self.theta_of_body.get(&vdef.region).is_some_and(|&nid| {
                    zir.node_inputs(nid)
                        .and_then(|ins| ins.get(index as usize).copied())
                        .is_some_and(rec)
                })
            }
            ValueOrigin::NodeOutput { node: nid, index } => {
                let idx = index as usize;
                match zir.nodes.get(nid).map(|n| (n.region, n.kind)) {
                    Some((_, NodeKind::Gamma { branches })) => zir
                        .gamma_branches(branches)
                        .unwrap_or(&[])
                        .iter()
                        .any(|&br| reg_res(br, idx)),
                    Some((_, NodeKind::Theta { body })) => reg_res(body, idx + 1),
                    Some((
                        _,
                        NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        },
                    )) => {
                        reg_res(body, idx)
                            || zir
                                .else_arms(arms)
                                .unwrap_or(&[])
                                .iter()
                                .any(|a| reg_res(a.handler, idx))
                            || default_arm.is_some_and(|dr| reg_res(dr, idx))
                    }
                    Some((nreg, NodeKind::LoadParam { index: pi })) => zir
                        .regions
                        .get(nreg)
                        .and_then(|r| r.params.get(pi as usize).copied())
                        .is_some_and(rec),
                    _ => false,
                }
            }
        }
    }

    pub(crate) fn node_masks(&self, nid: NodeId, post: bool) -> UmpDropMasks {
        mask_of(&self.plan, |p| {
            let e = p.node_elision(nid);
            if post {
                (e.unique_post_drop_mask, e.shared_post_drop_mask)
            } else {
                (e.unique_pre_drop_mask, e.shared_pre_drop_mask)
            }
        })
    }

    pub(crate) fn region_masks(&self, rid: RegionId, exit: bool) -> UmpDropMasks {
        mask_of(&self.plan, |p| {
            let e = p.region_elision(rid);
            if exit {
                (e.unique_exit_drop_mask, e.shared_exit_drop_mask)
            } else {
                (e.unique_entry_drop_mask, e.shared_entry_drop_mask)
            }
        })
    }
}

fn can_elide_node_flag<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: Option<NodeId>,
    container_vid: Option<ValueId>,
    is_dismantle: bool,
) -> bool {
    let (Some(nid), Some(vid)) = (nid.or(fl.mctx.ext.ump.active_node), container_vid) else {
        return false;
    };
    let Some(plan) = fl.mctx.ext.ump.plan.as_ref() else {
        return false;
    };
    let el = plan.node_elision(nid);
    let flag = if is_dismantle {
        el.unconditional_dismantle
    } else {
        el.elide_cow_check
    };
    flag && !fl
        .mctx
        .ext
        .ump
        .is_stack_excluded(fl.mctx.zir, &fl.mctx.ext.o15b.stack_uniq_vids, vid)
        && !fl.mctx.ct_rc_scopes.is_ct(fl.mctx.zir, vid)
        && !fl.mctx.share.is_atomic(fl.mctx.zir, vid)
}

/// Returns `true` iff `nid` is certified for static CoW `rc == 1` elision on `container_vid`.
#[must_use]
pub(crate) fn should_elide_cow<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: Option<NodeId>,
    container_vid: Option<ValueId>,
) -> bool {
    can_elide_node_flag(fl, nid, container_vid, false)
}

/// Returns `true` iff `nid` is certified for static `DismantleTake` `rc == 1` elision.
#[must_use]
pub(crate) fn should_elide_dismantle<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: Option<NodeId>,
    container_vid: Option<ValueId>,
) -> bool {
    can_elide_node_flag(fl, nid, container_vid, true)
}

/// Under `ZED_RT_ASSERT_UNIQUE=1`, emits a poisoned-heap `zed_rt_assert_unique` audit call.
pub(crate) fn emit_ump_assert_unique_if_poison<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
) {
    if !fl.mctx.ext.ump.poison_assert {
        return;
    }
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.ump.assert_unique, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
}

/// Emits `rc == 1 && obj_tag == want` check on `ap`, eliding `FLAT_RC_OFF` load + compare
/// whenever `should_elide_cow(fl, nid, container_vid)` holds.
pub(crate) fn guard_uniq_and_tag_ump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: Option<NodeId>,
    container_vid: Option<ValueId>,
    at: Value,
    ap: Value,
    elem: FlatElemSsa,
    slow_blk: cranelift_codegen::ir::Block,
) {
    let elide = should_elide_cow(fl, nid, container_vid);
    if elide {
        fl.mctx.ext.ump.stats.cow_checks_elided += 1;
        emit_ump_assert_unique_if_poison(fl, at, ap);
    }
    let b = &mut fl.builder;
    let mf = MachMemFlags::trusted();
    let obj_tag = b.ins().uload8(types::I64, mf, ap, FLAT_TAG_OFF);
    let hdr_ok = match elem {
        FlatElemSsa::I64(_) | FlatElemSsa::F64(_) => {
            let want = if matches!(elem, FlatElemSsa::I64(_)) {
                ObjTag::FlatI64 as i64
            } else {
                ObjTag::FlatF64 as i64
            };
            if elide {
                b.ins().icmp_imm_s(IntCC::Equal, obj_tag, want)
            } else {
                let rc = b.ins().load(types::I64, mf, ap, FLAT_RC_OFF);
                let rc_bad = b.ins().bxor_imm_s(rc, 1);
                let tag_bad = b.ins().bxor_imm_s(obj_tag, want);
                let both_bad = b.ins().bor(rc_bad, tag_bad);
                b.ins().icmp_imm_s(IntCC::Equal, both_bad, 0)
            }
        }
        FlatElemSsa::Word(vt, _) => {
            if !elide {
                let rc = b.ins().load(types::I64, mf, ap, FLAT_RC_OFF);
                let is_uniq = b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
                guard_step(b, is_uniq, slow_blk);
            }
            let delta = b.ins().iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
            let is_flat = b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
            let exp_vt = b
                .ins()
                .iadd_imm_s(obj_tag, (tag::INT as i64) - (ObjTag::FlatI64 as i64));
            let vt_ok = b.ins().icmp(IntCC::Equal, vt, exp_vt);
            b.ins().band(is_flat, vt_ok)
        }
    };
    guard_step(b, hdr_ok, slow_blk);
}

/// Emits an `rc == 1` guard on `(wt, wp)` or elides it when certified by `StaticMemoryPlan`.
pub(crate) fn emit_ump_cow_guard_or_elide<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: Option<NodeId>,
    container_vid: Option<ValueId>,
    wt: Value,
    wp: Value,
    is_dismantle: bool,
    slow_blk: cranelift_codegen::ir::Block,
) {
    let elide = if is_dismantle {
        should_elide_dismantle(fl, nid, container_vid)
    } else {
        should_elide_cow(fl, nid, container_vid)
    };
    if elide {
        if is_dismantle {
            fl.mctx.ext.ump.stats.dismantle_checks_elided += 1;
        } else {
            fl.mctx.ext.ump.stats.cow_checks_elided += 1;
        }
        emit_ump_assert_unique_if_poison(fl, wt, wp);
        return;
    }
    let mf = MachMemFlags::trusted();
    let rc = fl.builder.ins().load(types::I64, mf, wp, FLAT_RC_OFF);
    let is_uniq = fl.builder.ins().icmp_imm_s(IntCC::Equal, rc, 1);
    guard_step(&mut fl.builder, is_uniq, slow_blk);
}

/// Lowers `RcOp::Drop(vid)` at `orig_idx` via UMP-1B fast paths when eligible.
/// Returns `true` when emitted, or `false` to fall through to standard `emit_guarded_drop`.
pub(crate) fn emit_ump_drop_if_eligible<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    vid: ValueId,
    orig_idx: usize,
    masks: UmpDropMasks,
) -> bool {
    if orig_idx >= 64 || (masks.unique == 0 && masks.shared == 0) {
        return false;
    }
    let bit = 1u64 << orig_idx;
    let is_unique = (masks.unique & bit) != 0;
    let is_shared = !is_unique && (masks.shared & bit) != 0;
    if !is_unique && !is_shared {
        return false;
    }
    let SsaVal::Word(wt, wp) = fl.val(vid) else {
        return false;
    };
    if fl
        .mctx
        .ext
        .ump
        .is_stack_excluded(fl.mctx.zir, &fl.mctx.ext.o15b.stack_uniq_vids, vid)
        || fl.mctx.ct_rc_scopes.is_ct(fl.mctx.zir, vid)
        || fl.mctx.share.is_atomic(fl.mctx.zir, vid)
        || (fl.restitute_mask.is_some()
            && fl
                .mctx
                .rc
                .callee_restitute()
                .guarded_drops
                .contains_key(&(rid, vid)))
    {
        return false;
    }
    if is_unique {
        fl.mctx.ext.ump.stats.unique_drops_elided += 1;
    } else {
        fl.mctx.ext.ump.stats.shared_drops_elided += 1;
    }
    emit_heap_guarded_drop(fl, wt, wp, is_unique);
    true
}

fn emit_heap_guarded_drop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    is_unique: bool,
) {
    let body_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    let live = fl.builder.ins().band(is_heap, non_null);
    fl.builder.ins().brif(live, body_blk, &[], done_blk, &[]);
    fl.builder.switch_to_block(body_blk);
    fl.builder.seal_block(body_blk);
    if is_unique {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.ump.drop_unique, fl.builder.func);
        fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
    } else {
        let mf = MachMemFlags::trusted();
        let rc = fl.builder.ins().load(types::I64, mf, wp, FLAT_RC_OFF);
        let is_imm = fl.builder.ins().icmp_imm_s(IntCC::Equal, rc, -1);
        let dec = fl.builder.ins().iadd_imm_s(rc, -1);
        let next_rc = fl.builder.ins().select(is_imm, rc, dec);
        fl.builder.ins().store(mf, next_rc, wp, FLAT_RC_OFF);
    }
    fl.builder.ins().jump(done_blk, &[]);
    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
}

/// Emits `ops` with both ping-pong drop suppression AND UMP-1B drop elision while
/// preserving original bit indices `0..ops.len()`.
pub(crate) fn emit_rc_ops_ump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    ops: &[RcOp],
    active_reuse: Option<ValueId>,
    masks: UmpDropMasks,
) {
    for (orig_idx, &op) in ops.iter().enumerate() {
        match op {
            _ if crate::scalar_ret_lower::is_scalar_pair_rc_op(fl, op)
                || matches!(
                    op,
                    RcOp::Drop(v)
                        if fl.mctx.ext.o15b.borrowed_tuple_gets.contains(&v)
                            || fl.mctx.ext.pingpong.suppressed_drops.contains(&v)
                ) => {}
            RcOp::Dup(vid) => crate::ssa_niche_pair::emit_heap_or_niched_inc_rc(fl, vid),
            RcOp::Drop(vid) => {
                if !emit_ump_drop_if_eligible(fl, rid, vid, orig_idx, masks) {
                    crate::ssa_restitute::emit_guarded_drop(fl, rid, vid);
                }
            }
            RcOp::DropResidual { agg, .. } => {
                crate::ssa_restitute::emit_unconditional_dec_rc(fl, agg);
            }
            RcOp::TryReuse { from, .. } if active_reuse != Some(from) => {
                crate::ssa_restitute::emit_unconditional_dec_rc(fl, from);
            }
            RcOp::TryReuse { .. } | RcOp::Restitute { .. } | RcOp::DismantleTake { .. } => {}
        }
    }
}

#[cfg(test)]
#[path = "ssa_ump_elide_tests.rs"]
mod tests;
