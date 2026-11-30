//! Exact Perceus reference-count (`Dup` / `Drop` / `TryReuse`) insertion planner.
//!
//! Reference: A. Reinking, N. Xie, L. de Moura, and D. Leijen, "Perceus:
//! Garbage Free Reference Counting with Reuse", PLDI 2021,
//! DOI: `10.1145/3453483.3454032` (checked 2026-11-29): Sections 2.2–2.4.
//!
//! Combines iterative liveness ([`crate::rc_liveness`]), interprocedural borrow
//! inference ([`crate::rc_borrow`]), uniqueness alias refinement, and in-place
//! reuse pairing ([`crate::rc_reuse`]) in strict `O(V + E)` time.

use zed_ds::{BitSet, DenseMap, Id};

use crate::error::ZirError;
use crate::facts::AliasClass;
use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
pub use crate::rc_alias::apply_alias_facts;
use crate::rc_alias::refine_all_aliases;
use crate::rc_borrow::{BorrowPlan, infer_borrows, value_needs_rc};
use crate::rc_liveness::{LastUseSite, ModuleLiveness, analyze_liveness, collect_child_regions};
pub use crate::rc_model::{ModuleRcPlan, NodeRcOps, RcPlanError, RegionRcPlan};
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::{RcOp, ReusePool, infer_value_layouts, pair_region_reuse};
use crate::rc_verify::check_no_uncaptured_lambda_refs;
pub use crate::rc_verify::verify_rc_balance;
use crate::validate::validate_module;

/// Computes a complete, exact Perceus borrow, RC insertion, alias refinement,
/// and in-place reuse plan for `module` in `O(V + E)` time.
pub fn plan_module_rc(module: &ZirModule) -> Result<ModuleRcPlan, RcPlanError> {
    validate_module(module)?;
    let liveness = analyze_liveness(module)?;
    check_no_uncaptured_lambda_refs(module, &liveness)?;
    let borrows = infer_borrows(module)?;
    let layouts = infer_value_layouts(module, &liveness);

    let (mut pre_map, mut post_map, mut inferred_alias) = init_plan_tables(module);
    let mut regions: DenseMap<RegionId, RegionRcPlan> =
        DenseMap::with_capacity(module.regions.len());
    let mut scratch = RegionInsertScratch::new(module.values.len());
    let mut child_buf: Vec<RegionId> = Vec::new();

    for &rid in &liveness.region_postorder {
        let reg_plan = plan_single_region(
            module,
            rid,
            &liveness,
            &borrows,
            &mut pre_map,
            &mut post_map,
            &mut scratch,
            &mut child_buf,
        )?;
        regions.insert(rid, reg_plan);
    }

    refine_all_aliases(
        module,
        &liveness,
        &borrows,
        &regions,
        &scratch.was_duped,
        &mut inferred_alias,
    );
    let mut reuse_pool = ReusePool::new(module.values.len());
    for &rid in &liveness.region_postorder {
        if let Some(reg_plan) = regions.get_mut(rid) {
            pair_region_reuse(
                module,
                rid,
                &reg_plan.node_order,
                &layouts,
                &inferred_alias,
                &mut reuse_pool,
                &mut reg_plan.entry_ops,
                &mut pre_map,
                &mut post_map,
            );
        }
    }

    let node_ops = assemble_node_ops(module, &borrows, &mut pre_map, &mut post_map);
    Ok(ModuleRcPlan {
        regions,
        node_ops,
        func_param_modes: borrows.func_param_modes,
        inferred_alias,
    })
}

type PlanTables = (
    DenseMap<NodeId, Vec<RcOp>>,
    DenseMap<NodeId, Vec<RcOp>>,
    DenseMap<ValueId, AliasClass>,
);

fn init_plan_tables(module: &ZirModule) -> PlanTables {
    let n_count = module.nodes.len();
    let v_count = module.values.len();
    let mut pre_map = DenseMap::with_capacity(n_count);
    let mut post_map = DenseMap::with_capacity(n_count);
    for (nid, _) in module.nodes.iter_enumerated() {
        pre_map.insert(nid, Vec::new());
        post_map.insert(nid, Vec::new());
    }
    let mut inferred_alias = DenseMap::with_capacity(v_count);
    for (vid, _) in module.values.iter_enumerated() {
        let init = module
            .edge_fact(vid)
            .map_or(AliasClass::Unknown, |f| f.alias);
        inferred_alias.insert(vid, init);
    }
    (pre_map, post_map, inferred_alias)
}

fn assemble_node_ops(
    module: &ZirModule,
    borrows: &BorrowPlan,
    pre_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &mut DenseMap<NodeId, Vec<RcOp>>,
) -> DenseMap<NodeId, NodeRcOps> {
    let mut node_ops = DenseMap::with_capacity(module.nodes.len());
    for (nid, _) in module.nodes.iter_enumerated() {
        let pre = pre_map.remove(nid).unwrap_or_default();
        let post = post_map.remove(nid).unwrap_or_default();
        let input_modes = borrows.node_inputs(nid).to_vec();
        node_ops.insert(
            nid,
            NodeRcOps {
                pre,
                post,
                input_modes,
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

#[expect(
    clippy::too_many_arguments,
    reason = "region RC planner shares liveness, borrow plan, pre/post maps, and scratch buffers"
)]
fn plan_single_region(
    module: &ZirModule,
    rid: RegionId,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    pre_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    scratch: &mut RegionInsertScratch,
    child_buf: &mut Vec<RegionId>,
) -> Result<RegionRcPlan, RcPlanError> {
    let region = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })?;
    let reg_live = liveness
        .region(rid)
        .ok_or(RcPlanError::MissingRegionPlan { region: rid })?;
    let param_modes = borrows.region_params(rid).to_vec();

    let mut entry_ops: Vec<RcOp> = Vec::new();
    for (idx, &param) in region.params.iter().enumerate() {
        if value_needs_rc(module, param)
            && param_modes.get(idx).copied() == Some(OwnershipMode::Owned)
            && liveness.last_use(param) == LastUseSite::Unused
        {
            entry_ops.push(RcOp::Drop(param));
        }
    }

    for (pos_usize, &nid) in reg_live.node_order.iter().enumerate() {
        let pos = u32::try_from(pos_usize).unwrap_or(u32::MAX);
        plan_single_node(
            module,
            rid,
            nid,
            pos,
            &param_modes,
            liveness,
            borrows,
            pre_map,
            post_map,
            scratch,
            child_buf,
        )?;
    }

    let exit_ops = plan_region_exit(module, rid, &region.results, &param_modes, scratch);
    Ok(RegionRcPlan {
        region: rid,
        node_order: reg_live.node_order.clone(),
        param_modes,
        entry_ops,
        exit_ops,
    })
}

fn plan_region_exit(
    module: &ZirModule,
    rid: RegionId,
    results: &[ValueId],
    param_modes: &[OwnershipMode],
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
        let borrowed = is_borrowed_in_region(module, rid, vid, param_modes);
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

#[expect(
    clippy::too_many_arguments,
    reason = "node RC planner coordinates liveness, borrow modes, pre/post maps, and reusable scratch"
)]
fn plan_single_node(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    pos: u32,
    param_modes: &[OwnershipMode],
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    pre_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    scratch: &mut RegionInsertScratch,
    child_buf: &mut Vec<RegionId>,
) -> Result<(), RcPlanError> {
    tally_node_uses(module, rid, nid, liveness, borrows, scratch, child_buf)?;
    if let (Some(pre), Some(post)) = (pre_map.get_mut(nid), post_map.get_mut(nid)) {
        for &vid in &scratch.used_vals {
            let owned_u = scratch.owned_cnt[vid.index()];
            let borrow_u = scratch.borrow_cnt[vid.index()];
            let is_borrowed = is_borrowed_in_region(module, rid, vid, param_modes);
            let live_after = !is_borrowed && liveness.is_live_after(vid, pos);

            let (dups, drop_after) = if is_borrowed {
                (owned_u, false)
            } else if owned_u > 0 && borrow_u == 0 && !live_after {
                (owned_u - 1, false)
            } else {
                (owned_u, !live_after)
            };

            if dups > 0 {
                scratch.was_duped.insert(vid.index());
                for _ in 0..dups {
                    pre.push(RcOp::Dup(vid));
                }
            }
            if drop_after {
                post.push(RcOp::Drop(vid));
            }
        }

        for &out in module.node_outputs(nid).unwrap_or(&[]) {
            if value_needs_rc(module, out) && liveness.last_use(out) == LastUseSite::Unused {
                post.push(RcOp::Drop(out));
            }
        }
    }
    Ok(())
}

fn tally_node_uses(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    scratch: &mut RegionInsertScratch,
    child_buf: &mut Vec<RegionId>,
) -> Result<(), RcPlanError> {
    let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })?;
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let in_modes = borrows.node_inputs(nid);

    scratch.begin_step();
    for (slot, &inp) in inputs.iter().enumerate() {
        if value_needs_rc(module, inp) {
            let mode = in_modes
                .get(slot)
                .copied()
                .unwrap_or(OwnershipMode::Borrowed);
            scratch.tally(inp, mode);
        }
    }
    // LoadParam produces an Owned output from `region.params[index]`, so it consumes
    // 1 Owned credit (moving on last use, or emitting explicit Dup if Borrowed/still live).
    if let NodeKind::LoadParam { index } = node.kind
        && let Some(reg) = module.regions.get(rid)
        && let Some(&param_vid) = reg.params.get(index as usize)
        && value_needs_rc(module, param_vid)
    {
        scratch.tally(param_vid, OwnershipMode::Owned);
    }
    child_buf.clear();
    collect_child_regions(module, node.kind, child_buf)?;
    for &child in child_buf.iter() {
        if let Some(child_live) = liveness.region(child) {
            for &ov in &child_live.outer_live_in {
                if value_needs_rc(module, ov) {
                    scratch.tally(ov, OwnershipMode::Borrowed);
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
) -> bool {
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
