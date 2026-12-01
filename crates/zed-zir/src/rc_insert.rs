//! Exact Perceus reference-count (`Dup` / `Drop` / `TryReuse` / `Restitute` /
//! `DismantleTake` / `DropResidual`) insertion planner.
//!
//! Reference: A. Reinking, N. Xie, L. de Moura, and D. Leijen, "Perceus:
//! Garbage Free Reference Counting with Reuse", PLDI 2021,
//! DOI: `10.1145/3453483.3454032` (checked 2026-11-29): Sections 2.2–2.4,
//! extended with §2.4.1 outcome-conditioned argument restitution and §2.4.2
//! residual-shell field dismantling.

use std::collections::BTreeMap;

use zed_ds::{BitSet, DenseMap, Id};

use crate::error::ZirError;
use crate::facts::AliasClass;
use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
pub use crate::rc_alias::apply_alias_facts;
use crate::rc_alias::refine_all_aliases;
use crate::rc_borrow::{BorrowPlan, infer_borrows_with_liveness, value_needs_rc};
use crate::rc_dismantle::{DismantleCtx, plan_module_dismantle};
use crate::rc_liveness::{LastUseSite, ModuleLiveness, analyze_liveness, collect_child_regions};
pub use crate::rc_model::{ModuleRcPlan, NodeRcOps, RcOpStats, RcPlanError, RegionRcPlan};
use crate::rc_outcomes::{analyze_outcomes, compute_callee_restitute_map_with_calls};
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::{
    RestitutionPlan, compute_local_outer_last_use, is_live_after_in, plan_restitutions,
};
use crate::rc_reuse::{RcOp, infer_value_layouts, run_module_reuse_pairing};
use crate::rc_verify::check_no_uncaptured_lambda_refs;
pub use crate::rc_verify::verify_rc_balance;
use crate::validate::validate_module;

/// Computes a complete, exact Perceus borrow, RC insertion, outcome restitution,
/// dying-aggregate dismantle, alias refinement, and in-place reuse plan for `module`.
pub fn plan_module_rc(module: &ZirModule) -> Result<ModuleRcPlan, RcPlanError> {
    validate_module(module)?;
    let liveness = analyze_liveness(module)?;
    check_no_uncaptured_lambda_refs(module, &liveness)?;
    let mut borrows = infer_borrows_with_liveness(module, &liveness)?;
    let outcomes = analyze_outcomes(module, &liveness, &borrows)?;
    let mut rest = plan_restitutions(module, &liveness, &mut borrows, &outcomes);
    let layouts = infer_value_layouts(module, &liveness);
    let mut bufs = init_module_buffers(module);
    let mut regions = DenseMap::with_capacity(module.regions.len());
    let mut scratch = RegionInsertScratch::new(module.values.len());
    let mut child_buf = Vec::new();

    for &rid in &liveness.region_postorder {
        let mut pctx = RegionPlanCtx {
            module,
            liveness: &liveness,
            borrows: &borrows,
            rest: &rest,
            pre_map: &mut bufs.pre_map,
            post_map: &mut bufs.post_map,
            scratch: &mut scratch,
            child_buf: &mut child_buf,
        };
        regions.insert(rid, plan_single_region(&mut pctx, rid)?);
    }

    refine_all_aliases(
        module,
        &liveness,
        &borrows,
        &regions,
        &scratch.was_duped,
        &mut bufs.inferred_alias,
    );
    let callee_restitute = compute_callee_restitute_map_with_calls(
        module,
        &borrows,
        &outcomes,
        &rest.restituted_calls,
    );
    let mut refill_sites = BTreeMap::new();
    plan_module_dismantle(&mut DismantleCtx {
        module,
        liveness: &liveness,
        outcomes: &outcomes,
        callee_restitute: &callee_restitute,
        aliases: &bufs.inferred_alias,
        regions: &mut regions,
        pre_map: &mut bufs.pre_map,
        post_map: &mut bufs.post_map,
        moved_outer: &rest.moved_outer,
        restituted_calls: &mut rest.restituted_calls,
        refill_sites: &mut refill_sites,
    });
    run_module_reuse_pairing(
        module,
        &liveness,
        &layouts,
        &bufs.inferred_alias,
        &callee_restitute,
        &mut regions,
        &mut bufs.pre_map,
        &mut bufs.post_map,
    );
    let node_ops = assemble_node_ops(module, &borrows, &mut bufs.pre_map, &mut bufs.post_map);
    Ok(ModuleRcPlan {
        regions,
        node_ops,
        func_param_modes: borrows.func_param_modes,
        inferred_alias: bufs.inferred_alias,
        outcomes,
        moved_outer: rest.moved_outer,
        restituted_calls: rest.restituted_calls,
        refill_sites,
        callee_restitute,
    })
}

struct ModuleBuffers {
    pre_map: DenseMap<NodeId, Vec<RcOp>>,
    post_map: DenseMap<NodeId, Vec<RcOp>>,
    inferred_alias: DenseMap<ValueId, AliasClass>,
}

fn init_module_buffers(module: &ZirModule) -> ModuleBuffers {
    let mut pre_map = DenseMap::with_capacity(module.nodes.len());
    let mut post_map = DenseMap::with_capacity(module.nodes.len());
    for (nid, _) in module.nodes.iter_enumerated() {
        pre_map.insert(nid, Vec::new());
        post_map.insert(nid, Vec::new());
    }
    let mut inferred_alias = DenseMap::with_capacity(module.values.len());
    for (vid, _) in module.values.iter_enumerated() {
        let alias = module
            .edge_fact(vid)
            .map_or(AliasClass::Unknown, |f| f.alias);
        inferred_alias.insert(vid, alias);
    }
    ModuleBuffers {
        pre_map,
        post_map,
        inferred_alias,
    }
}

struct RegionPlanCtx<'a> {
    module: &'a ZirModule,
    liveness: &'a ModuleLiveness,
    borrows: &'a BorrowPlan,
    rest: &'a RestitutionPlan,
    pre_map: &'a mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &'a mut DenseMap<NodeId, Vec<RcOp>>,
    scratch: &'a mut RegionInsertScratch,
    child_buf: &'a mut Vec<RegionId>,
}

fn assemble_node_ops(
    module: &ZirModule,
    borrows: &BorrowPlan,
    pre_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &mut DenseMap<NodeId, Vec<RcOp>>,
) -> DenseMap<NodeId, NodeRcOps> {
    let mut node_ops = DenseMap::with_capacity(module.nodes.len());
    for (nid, _) in module.nodes.iter_enumerated() {
        node_ops.insert(
            nid,
            NodeRcOps {
                pre: pre_map.remove(nid).unwrap_or_default(),
                post: post_map.remove(nid).unwrap_or_default(),
                input_modes: borrows.node_inputs(nid).to_vec(),
            },
        );
    }
    node_ops
}

struct RegionInsertScratch {
    stamp: Vec<u64>,
    cur_stamp: u64,
    owned_cnt: Vec<u32>,
    borrow_cnt: Vec<u32>,
    used_vals: Vec<ValueId>,
    was_duped: BitSet,
}

impl RegionInsertScratch {
    fn new(v_count: usize) -> Self {
        Self {
            stamp: vec![0u64; v_count],
            cur_stamp: 0,
            owned_cnt: vec![0u32; v_count],
            borrow_cnt: vec![0u32; v_count],
            used_vals: Vec::new(),
            was_duped: BitSet::with_capacity(v_count),
        }
    }

    fn begin_step(&mut self) {
        self.cur_stamp += 1;
        self.used_vals.clear();
    }

    fn tally(&mut self, vid: ValueId, mode: OwnershipMode) {
        let idx = vid.index();
        if self.stamp[idx] != self.cur_stamp {
            self.stamp[idx] = self.cur_stamp;
            self.owned_cnt[idx] = 0;
            self.borrow_cnt[idx] = 0;
            self.used_vals.push(vid);
        }
        match mode {
            OwnershipMode::Owned => self.owned_cnt[idx] = self.owned_cnt[idx].saturating_add(1),
            OwnershipMode::Borrowed => {
                self.borrow_cnt[idx] = self.borrow_cnt[idx].saturating_add(1);
            }
        }
    }
}

fn plan_single_region(
    pctx: &mut RegionPlanCtx<'_>,
    rid: RegionId,
) -> Result<RegionRcPlan, RcPlanError> {
    let region = pctx
        .module
        .regions
        .get(rid)
        .ok_or(ZirError::RegionOutOfBounds {
            region: rid,
            count: pctx.module.regions.len(),
        })?;
    let reg_live = pctx
        .liveness
        .region(rid)
        .ok_or(RcPlanError::MissingRegionPlan { region: rid })?;
    let param_modes = pctx.borrows.region_params(rid).to_vec();

    let mut tracked_outer: Vec<ValueId> = pctx
        .rest
        .region_owned_outer
        .get(rid)
        .cloned()
        .unwrap_or_default();
    if let Some(rs) = pctx.rest.region_restituted.get(rid) {
        for r in rs {
            if pctx
                .module
                .values
                .get(r.value)
                .is_some_and(|d| d.region != rid)
            {
                tracked_outer.push(r.value);
            }
        }
    }
    let outer_last = compute_local_outer_last_use(pctx.module, rid, pctx.liveness, &tracked_outer);
    let entry_ops = build_region_entry_ops(
        pctx.module,
        rid,
        &region.params,
        &param_modes,
        pctx.liveness,
        pctx.rest,
        &outer_last,
    );

    for (pos_usize, &nid) in reg_live.node_order.iter().enumerate() {
        let pos = u32::try_from(pos_usize).unwrap_or(u32::MAX);
        plan_single_node(pctx, rid, nid, pos, &param_modes, &outer_last)?;
    }

    let exit_ops = plan_region_exit(
        pctx.module,
        rid,
        &region.results,
        &param_modes,
        pctx.rest,
        pctx.scratch,
    );
    Ok(RegionRcPlan {
        region: rid,
        node_order: reg_live.node_order.clone(),
        param_modes,
        entry_ops,
        exit_ops,
    })
}

fn build_region_entry_ops(
    module: &ZirModule,
    rid: RegionId,
    params: &[ValueId],
    param_modes: &[OwnershipMode],
    liveness: &ModuleLiveness,
    rest: &RestitutionPlan,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
) -> Vec<RcOp> {
    let mut entry_ops: Vec<RcOp> = Vec::new();
    let is_unused = |vid: ValueId| -> bool {
        if module.values.get(vid).is_some_and(|d| d.region == rid) {
            liveness.last_use(vid) == LastUseSite::Unused
        } else {
            outer_last.get(&vid).copied() == Some(LastUseSite::Unused)
        }
    };
    if let Some(rs) = rest.region_restituted.get(rid) {
        for r in rs {
            entry_ops.push(RcOp::Restitute {
                value: r.value,
                source_node: r.source_node,
                tag: r.tag,
            });
            if is_unused(r.value) {
                entry_ops.push(RcOp::Drop(r.value));
            }
        }
    }
    for (idx, &param) in params.iter().enumerate() {
        if value_needs_rc(module, param)
            && param_modes.get(idx).copied() == Some(OwnershipMode::Owned)
            && !rest.is_restituted_in(rid, param)
            && !rest.is_dead_in(rid, param)
            && liveness.last_use(param) == LastUseSite::Unused
        {
            entry_ops.push(RcOp::Drop(param));
        }
    }
    if let Some(owned_outer) = rest.region_owned_outer.get(rid) {
        for &ov in owned_outer {
            if value_needs_rc(module, ov) && is_unused(ov) {
                entry_ops.push(RcOp::Drop(ov));
            }
        }
    }
    entry_ops
}

fn plan_region_exit(
    module: &ZirModule,
    rid: RegionId,
    results: &[ValueId],
    param_modes: &[OwnershipMode],
    rest: &RestitutionPlan,
    scratch: &mut RegionInsertScratch,
) -> Vec<RcOp> {
    let mut exit_ops: Vec<RcOp> = Vec::new();
    scratch.begin_step();
    for &res in results {
        if value_needs_rc(module, res) {
            scratch.tally(res, OwnershipMode::Owned);
        }
    }
    for &vid in &scratch.used_vals {
        let needed = scratch.owned_cnt[vid.index()];
        let borrowed = is_borrowed_in_region(module, rid, vid, param_modes, rest);
        let dups = if borrowed {
            needed
        } else {
            needed.saturating_sub(1)
        };
        if dups > 0 {
            scratch.was_duped.insert(vid.index());
            for _ in 0..dups {
                exit_ops.push(RcOp::Dup(vid));
            }
        }
    }
    exit_ops
}

fn plan_single_node(
    pctx: &mut RegionPlanCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    pos: u32,
    param_modes: &[OwnershipMode],
    outer_last: &BTreeMap<ValueId, LastUseSite>,
) -> Result<(), RcPlanError> {
    tally_node_uses(pctx, rid, nid)?;
    if let (Some(pre), Some(post)) = (pctx.pre_map.get_mut(nid), pctx.post_map.get_mut(nid)) {
        let src_moves = pctx.rest.gamma_source_moves.get(&nid);
        for &vid in &pctx.scratch.used_vals {
            let owned_u = pctx.scratch.owned_cnt[vid.index()];
            let borrow_u = pctx.scratch.borrow_cnt[vid.index()];
            let is_borrowed = is_borrowed_in_region(pctx.module, rid, vid, param_modes, pctx.rest);
            let live_after = if src_moves.is_some_and(|s| s.contains(&vid)) {
                false
            } else {
                !is_borrowed
                    && is_live_after_in(pctx.module, rid, pctx.liveness, outer_last, vid, pos)
            };

            let (dups, drop_after) = if is_borrowed {
                (owned_u, false)
            } else if owned_u > 0 && borrow_u == 0 && !live_after {
                (owned_u - 1, false)
            } else {
                (owned_u, !live_after)
            };

            if dups > 0 {
                pctx.scratch.was_duped.insert(vid.index());
                for _ in 0..dups {
                    pre.push(RcOp::Dup(vid));
                }
            }
            if drop_after {
                post.push(RcOp::Drop(vid));
            }
        }

        for &out in pctx.module.node_outputs(nid).unwrap_or(&[]) {
            if value_needs_rc(pctx.module, out)
                && pctx.liveness.last_use(out) == LastUseSite::Unused
            {
                post.push(RcOp::Drop(out));
            }
        }
    }
    Ok(())
}

fn tally_node_uses(
    pctx: &mut RegionPlanCtx<'_>,
    rid: RegionId,
    nid: NodeId,
) -> Result<(), RcPlanError> {
    let node = pctx
        .module
        .nodes
        .get(nid)
        .ok_or(ZirError::NodeOutOfBounds {
            node: nid,
            count: pctx.module.nodes.len(),
        })?;
    let inputs = pctx.module.node_inputs(nid).unwrap_or(&[]);
    let in_modes = pctx.borrows.node_inputs(nid);
    let consumed_by_src = pctx.rest.gamma_consumed_by_source.get(&nid);
    let moved_outer = pctx
        .rest
        .moved_outer
        .get(&nid)
        .map_or(&[][..], Vec::as_slice);

    pctx.scratch.begin_step();
    for (slot, &inp) in inputs.iter().enumerate() {
        if value_needs_rc(pctx.module, inp) && !consumed_by_src.is_some_and(|s| s.contains(&inp)) {
            let mode = in_modes
                .get(slot)
                .copied()
                .unwrap_or(OwnershipMode::Borrowed);
            pctx.scratch.tally(inp, mode);
        }
    }
    if let NodeKind::LoadParam { index } = node.kind
        && let Some(reg) = pctx.module.regions.get(rid)
        && let Some(&param_vid) = reg.params.get(index as usize)
        && value_needs_rc(pctx.module, param_vid)
    {
        pctx.scratch.tally(param_vid, OwnershipMode::Owned);
    }
    for &ov in moved_outer {
        if value_needs_rc(pctx.module, ov) {
            pctx.scratch.tally(ov, OwnershipMode::Owned);
        }
    }
    pctx.child_buf.clear();
    collect_child_regions(pctx.module, node.kind, pctx.child_buf)?;
    for &child in pctx.child_buf.iter() {
        if let Some(child_live) = pctx.liveness.region(child) {
            for &ov in &child_live.outer_live_in {
                if value_needs_rc(pctx.module, ov)
                    && !moved_outer.contains(&ov)
                    && !consumed_by_src.is_some_and(|s| s.contains(&ov))
                {
                    pctx.scratch.tally(ov, OwnershipMode::Borrowed);
                }
            }
        }
    }
    Ok(())
}

fn is_borrowed_in_region(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
    param_modes: &[OwnershipMode],
    rest: &RestitutionPlan,
) -> bool {
    if rest.is_owned_outer(rid, vid) || rest.is_restituted_in(rid, vid) {
        return false;
    }
    module.values.get(vid).is_some_and(|def| {
        if def.region != rid {
            return true;
        }
        matches!(
            def.origin,
            ValueOrigin::RegionParam { index, .. }
                if param_modes.get(index as usize).copied() == Some(OwnershipMode::Borrowed)
        )
    })
}
