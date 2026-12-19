//! `O(V + E)` call-site ownership signature analysis and candidate grouping
//! for [`super`] (`UMP-2`).
//!
//! Uses a single shared `tainted: BitSet` with an `O(touched)` undo log so
//! nested regions never clone the module-wide bitset.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::{BitSet, Id};
use zed_zir::{
    ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, OwnershipMode, RcOp, RegionId, StaticCard,
    StaticMemoryPlan, ValueId, ZirModule,
};

use super::profit::{build_forbidden_mask, callee_benefits_from_unique_param, count_func_nodes};
use super::{RcSpecConfig, RcSpecStats};

/// Candidate specialization target `(base_func, param_sig)` and its matching call sites.
#[derive(Clone, Debug)]
pub(super) struct SpecCandidate {
    pub(super) base_func: FuncId,
    pub(super) param_sig: Vec<StaticCard>,
    pub(super) call_sites: Vec<NodeId>,
}

type CallGroupMap = BTreeMap<(u32, Vec<u8>), (FuncId, Vec<StaticCard>, Vec<NodeId>)>;

struct ScanCtx<'a> {
    module: &'a ZirModule,
    rc: &'a ModuleRcPlan,
    plan: &'a StaticMemoryPlan,
    enclosing_fid: FuncId,
    tainted: BitSet,
    taint_undo: Vec<usize>,
    groups: CallGroupMap,
}

impl ScanCtx<'_> {
    fn taint(&mut self, vid: ValueId) {
        let idx = vid.index();
        if !self.tainted.contains(idx) {
            self.tainted.insert(idx);
            self.taint_undo.push(idx);
        }
    }

    fn taint_ops(&mut self, ops: &[RcOp]) {
        for &op in ops {
            if let RcOp::Dup(v) | RcOp::Restitute { value: v, .. } = op {
                self.taint(v);
            }
        }
    }

    fn rollback_taint(&mut self, mark: usize) {
        while self.taint_undo.len() > mark {
            if let Some(idx) = self.taint_undo.pop() {
                self.tainted.remove(idx);
            }
        }
    }
}

fn call_site_live_sig(
    ctx: &ScanCtx<'_>,
    caller_rid: RegionId,
    nid: NodeId,
    callee: FuncId,
    in_theta: bool,
) -> Vec<StaticCard> {
    let (module, rc, plan) = (ctx.module, ctx.rc, ctx.plan);
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let pmodes = rc.func_params(callee);
    let nmodes = rc
        .node(nid)
        .map(|n| n.input_modes.as_slice())
        .unwrap_or(&[]);
    let mut sig = Vec::with_capacity(ins.len());
    for (idx, &arg) in ins.iter().enumerate() {
        let pmode = pmodes.get(idx).copied().unwrap_or(OwnershipMode::Owned);
        let nmode = nmodes.get(idx).copied().unwrap_or(OwnershipMode::Owned);
        let base_c = plan.card(arg);
        if matches!(base_c, StaticCard::Scalar) {
            sig.push(StaticCard::Scalar);
        } else if pmode == OwnershipMode::Borrowed || nmode == OwnershipMode::Borrowed {
            sig.push(StaticCard::Borrowed);
        } else {
            let outer_in_theta = in_theta
                && module
                    .values
                    .get(arg)
                    .is_some_and(|d| d.region != caller_rid);
            let dup_slot = ins.iter().enumerate().any(|(j, &v)| j != idx && v == arg);
            if base_c.is_unique()
                && !outer_in_theta
                && !dup_slot
                && !ctx.tainted.contains(arg.index())
            {
                sig.push(StaticCard::Unique);
            } else {
                sig.push(StaticCard::Dynamic);
            }
        }
    }
    sig
}

fn scan_region_calls(ctx: &mut ScanCtx<'_>, rid: RegionId, in_par: bool, in_theta: bool) {
    let Some(rplan) = ctx.rc.region(rid) else {
        return;
    };
    let mark = ctx.taint_undo.len();
    ctx.taint_ops(&rplan.entry_ops);
    for &nid in &rplan.node_order {
        if let Some(nops) = ctx.rc.node(nid) {
            ctx.taint_ops(&nops.pre);
        }
        let kind = ctx
            .module
            .nodes
            .get(nid)
            .map_or(NodeKind::Return, |n| n.kind);
        match kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } if !in_par && callee != ctx.enclosing_fid => {
                let sig = call_site_live_sig(ctx, rid, nid, callee, in_theta);
                let key_bytes: Vec<u8> = sig.iter().map(|c| c.tag_u8()).collect();
                let entry = ctx
                    .groups
                    .entry((callee.to_u32(), key_bytes))
                    .or_insert_with(|| (callee, sig, Vec::new()));
                entry.2.push(nid);
            }
            NodeKind::Gamma { branches } => {
                for &br in ctx.module.gamma_branches(branches).unwrap_or(&[]) {
                    scan_region_calls(ctx, br, in_par, in_theta);
                }
            }
            NodeKind::Theta { body } => {
                scan_region_calls(ctx, body, in_par, true);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                scan_region_calls(ctx, body, in_par, in_theta);
                for arm in ctx.module.else_arms(arms).unwrap_or(&[]) {
                    scan_region_calls(ctx, arm.handler, in_par, in_theta);
                }
                if let Some(dr) = default_arm {
                    scan_region_calls(ctx, dr, in_par, in_theta);
                }
            }
            NodeKind::Lambda { body, .. } => {
                scan_region_calls(ctx, body, in_par, false);
            }
            NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                for &br in ctx.module.gamma_branches(branches).unwrap_or(&[]) {
                    scan_region_calls(ctx, br, true, false);
                }
            }
            _ => {}
        }
        if let Some(nops) = ctx.rc.node(nid) {
            ctx.taint_ops(&nops.post);
        }
        taint_owned_node_inputs(ctx, nid);
    }
    ctx.rollback_taint(mark);
}

/// Discovers profitable polyvariant specialization candidates respecting `K_spec_rc`,
/// node-growth budgets, and `@cryptosafe` / `@memoized` isolation boundaries.
pub(super) fn discover_spec_candidates(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    plan: &StaticMemoryPlan,
    cfg: &RcSpecConfig,
    stats: &mut RcSpecStats,
) -> Vec<SpecCandidate> {
    let (crypto, memo, special) = build_forbidden_mask(module);
    let mut ctx = ScanCtx {
        module,
        rc,
        plan,
        enclosing_fid: FuncId(0),
        tainted: BitSet::with_capacity(module.values.len()),
        taint_undo: Vec::new(),
        groups: BTreeMap::new(),
    };
    for (fid, fdef) in module.funcs.iter_enumerated() {
        ctx.enclosing_fid = fid;
        scan_region_calls(&mut ctx, fdef.body, false, false);
    }

    let mut per_func_clones: Vec<usize> = vec![0; module.funcs.len()];
    let mut total_growth = 0usize;
    let module_budget = cfg.effective_module_budget(module.nodes.len());
    let mut out = Vec::new();

    for ((_, _), (callee, sig, sites)) in ctx.groups {
        let new_unique_slots = collect_new_unique_slots(plan, callee, &sig);
        if new_unique_slots.is_empty() {
            continue;
        }
        if crypto.contains(callee.index()) {
            stats.skipped_cryptosafe += 1;
            continue;
        }
        if memo.contains(callee.index()) || special.contains(callee.index()) {
            stats.skipped_memoized += 1;
            continue;
        }
        let body_rid = module.funcs.get(callee).map_or(RegionId(0), |f| f.body);
        let ncount = count_func_nodes(module, body_rid);
        if ncount == 0
            || ncount > cfg.max_callee_nodes
            || per_func_clones[callee.index()] >= cfg.max_clones_per_func
            || total_growth.saturating_add(ncount) > module_budget
        {
            stats.skipped_budget += 1;
            continue;
        }
        if !new_unique_slots
            .iter()
            .any(|&pi| callee_benefits_from_unique_param(module, rc, callee, pi))
        {
            stats.skipped_unprofitable += 1;
            continue;
        }
        per_func_clones[callee.index()] += 1;
        total_growth += ncount;
        out.push(SpecCandidate {
            base_func: callee,
            param_sig: sig,
            call_sites: sites,
        });
    }
    out
}

fn taint_owned_node_inputs(ctx: &mut ScanCtx<'_>, nid: NodeId) {
    for (idx, &iv) in ctx
        .module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .enumerate()
    {
        let mode = ctx
            .rc
            .node(nid)
            .and_then(|n| n.input_modes.get(idx).copied())
            .unwrap_or(OwnershipMode::Owned);
        if mode == OwnershipMode::Owned {
            ctx.taint(iv);
        }
    }
}

fn collect_new_unique_slots(
    plan: &StaticMemoryPlan,
    callee: FuncId,
    sig: &[StaticCard],
) -> Vec<usize> {
    let base_seeds = plan
        .func_param_seeds
        .get(callee)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    sig.iter()
        .enumerate()
        .filter_map(|(i, &c)| {
            if c.is_unique()
                && !base_seeds
                    .get(i)
                    .copied()
                    .is_some_and(StaticCard::is_unique)
            {
                Some(i)
            } else {
                None
            }
        })
        .collect()
}
