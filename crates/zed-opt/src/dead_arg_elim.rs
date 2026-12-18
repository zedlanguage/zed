//! Interprocedural dead-argument and unused-return-slot elimination across
//! private direct calls (`O(|V| + |E|)` per bounded round, `#![forbid(unsafe_code)]`).
//!
//! For every closed-world private function (`!exported`, not `entry`, not
//! `@cryptosafe`, not `@memoized`, not an intrinsic/linalg/tier/FFI/AD target)
//! with at least one direct `NodeKind::Apply { target: ApplyTarget::Direct(fid) }`
//! call site:
//! 1. Drops any non-`State` parameter whose `RegionParam` `ValueId` (and any
//!    `LoadParam` reading it) has zero live uses in the callee body, removing the
//!    corresponding argument from every direct call site.
//! 2. Drops any non-`State` unused return slot from multi-result functions
//!    (`results.len() > 1`, always keeping at least one return slot) when every
//!    direct call site leaves that output `ValueId` unused.
//! 3. Compacts the module via `crate::laws::compact::compact_module`, re-validates
//!    ZIR structure and Perceus RC balance (`plan_module_rc` + `verify_rc_balance`),
//!    and rolls back fail-closed if any invariant fails.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

/// Maximum transitive fixed-point rounds for cascading dead arguments across helpers.
const MAX_ROUNDS: usize = 4;

/// Summary metrics produced by [`eliminate_dead_args`] and [`eliminate_dead_args_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeadArgElimReport {
    /// Number of private functions whose signature was narrowed across all rounds.
    pub funcs_rewritten: usize,
    /// Total dead parameters removed from private callees.
    pub params_eliminated: usize,
    /// Total unused return slots removed from multi-return private callees.
    pub return_slots_eliminated: usize,
    /// Total direct `Apply` call sites updated.
    pub call_sites_updated: usize,
    /// Number of `@cryptosafe` functions skipped.
    pub cryptosafe_skipped: usize,
}

impl DeadArgElimReport {
    /// Returns `true` iff at least one parameter or return slot was eliminated.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.params_eliminated > 0 || self.return_slots_eliminated > 0
    }

    /// Total parameter and return-slot rewrites applied.
    #[must_use]
    pub const fn total_rewrites(self) -> usize {
        self.params_eliminated + self.return_slots_eliminated
    }
}

struct FuncShrinkPlan {
    fid: FuncId,
    body: RegionId,
    keep_params: Vec<bool>,
    keep_results: Vec<bool>,
    dropped_params: usize,
    dropped_results: usize,
}

/// Runs interprocedural dead-argument and unused-return-slot elimination on `module`,
/// validating ZIR structure before and after.
///
/// # Errors
/// Returns [`ZirError`] if the input or rewritten module fails validation.
pub fn eliminate_dead_args(module: &mut ZirModule) -> Result<DeadArgElimReport, ZirError> {
    validate_module(module)?;
    let report = eliminate_dead_args_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs interprocedural dead-argument and unused-return-slot elimination on an
/// already-validated [`ZirModule`], failing closed on any ZIR or Perceus RC error.
pub fn eliminate_dead_args_validated(module: &mut ZirModule) -> DeadArgElimReport {
    let mut total = DeadArgElimReport::default();
    for round in 0..MAX_ROUNDS {
        let mut round_rep = DeadArgElimReport::default();
        if !run_single_round(module, round == 0, &mut round_rep) {
            if round == 0 {
                total.cryptosafe_skipped = round_rep.cryptosafe_skipped;
            }
            break;
        }
        if round == 0 {
            total.cryptosafe_skipped = round_rep.cryptosafe_skipped;
        }
        total.funcs_rewritten += round_rep.funcs_rewritten;
        total.params_eliminated += round_rep.params_eliminated;
        total.return_slots_eliminated += round_rep.return_slots_eliminated;
        total.call_sites_updated += round_rep.call_sites_updated;
    }
    total
}

fn collect_pinned_funcs(
    module: &ZirModule,
    count_crypto: bool,
    report: &mut DeadArgElimReport,
) -> Vec<bool> {
    let n = module.funcs.len();
    let mut pinned = vec![false; n];
    let mut mark = |fid: FuncId| {
        if let Some(slot) = pinned.get_mut(fid.index()) {
            *slot = true;
        }
    };
    if let Some(entry) = module.entry {
        mark(entry);
    }
    for (fid, f) in module.funcs.iter_enumerated() {
        if f.exported {
            mark(fid);
        }
        if module.is_cryptosafe_func(fid) {
            mark(fid);
            if count_crypto {
                report.cryptosafe_skipped += 1;
            }
        }
        if module.is_memoized_func(fid) {
            mark(fid);
        }
    }
    for t in &module.intrinsics {
        mark(t.func);
    }
    for t in &module.linalg_tags {
        mark(t.func);
    }
    for tv in &module.tier_variants {
        mark(tv.base_func);
        mark(tv.variant_func);
    }
    for fi in &module.foreign_imports {
        mark(fi.func);
    }
    for ce in &module.c_exports {
        mark(ce.func);
    }
    for s in &module.ad_sites {
        mark(s.func);
        mark(s.primal_func);
    }
    pinned
}

fn scan_uses_and_calls(module: &ZirModule) -> (Vec<usize>, Vec<Vec<NodeId>>) {
    let mut uses = vec![0usize; module.values.len()];
    let mut direct_calls: Vec<Vec<NodeId>> = vec![Vec::new(); module.funcs.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            if let Some(c) = uses.get_mut(rv.index()) {
                *c += 1;
            }
        }
        for &nid in &reg.nodes {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(c) = uses.get_mut(iv.index()) {
                    *c += 1;
                }
            }
            if let Some(NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            }) = module.nodes.get(nid).map(|n| n.kind)
                && let Some(sites) = direct_calls.get_mut(callee.index())
            {
                sites.push(nid);
            }
        }
    }
    (uses, direct_calls)
}

fn is_state_value(module: &ZirModule, v: ValueId) -> bool {
    module
        .edge_fact(v)
        .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
}

fn plan_func_shrink(
    module: &ZirModule,
    fid: FuncId,
    body: RegionId,
    sites: &[NodeId],
    uses: &[usize],
) -> Option<FuncShrinkPlan> {
    let reg = module.regions.get(body)?;
    let n_params = reg.params.len();
    let n_results = reg.results.len();

    let mut live_load_param = vec![false; n_params];
    for &nid in &reg.nodes {
        if let Some(NodeKind::LoadParam { index }) = module.nodes.get(nid).map(|n| n.kind)
            && let Some(&lp_out) = module.node_outputs(nid).and_then(|o| o.first())
            && uses.get(lp_out.index()).copied().unwrap_or(0) > 0
            && let Some(slot) = live_load_param.get_mut(index as usize)
        {
            *slot = true;
        }
    }

    let mut keep_params = Vec::with_capacity(n_params);
    let mut dropped_params = 0usize;
    for (i, &pvid) in reg.params.iter().enumerate() {
        let used = uses.get(pvid.index()).copied().unwrap_or(0) > 0
            || live_load_param[i]
            || is_state_value(module, pvid);
        keep_params.push(used);
        if !used {
            dropped_params += 1;
        }
    }

    let mut keep_results = vec![true; n_results];
    let mut dropped_results = 0usize;
    if n_results > 1 {
        let mut kept = n_results;
        for (r, &rvid) in reg.results.iter().enumerate() {
            if kept <= 1 || is_state_value(module, rvid) {
                continue;
            }
            let any_used = sites.iter().any(|&call_nid| {
                module
                    .node_outputs(call_nid)
                    .and_then(|outs| outs.get(r))
                    .is_some_and(|&ov| uses.get(ov.index()).copied().unwrap_or(0) > 0)
            });
            if !any_used {
                keep_results[r] = false;
                kept -= 1;
                dropped_results += 1;
            }
        }
    }

    (dropped_params > 0 || dropped_results > 0).then_some(FuncShrinkPlan {
        fid,
        body,
        keep_params,
        keep_results,
        dropped_params,
        dropped_results,
    })
}

fn run_single_round(
    module: &mut ZirModule,
    count_crypto: bool,
    report: &mut DeadArgElimReport,
) -> bool {
    let pinned = collect_pinned_funcs(module, count_crypto, report);
    let (uses, direct_calls) = scan_uses_and_calls(module);
    let mut plans = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        if pinned.get(fid.index()).copied().unwrap_or(true) {
            continue;
        }
        let sites = &direct_calls[fid.index()];
        if sites.is_empty() {
            continue;
        }
        if let Some(plan) = plan_func_shrink(module, fid, func.body, sites, &uses) {
            plans.push(plan);
        }
    }
    if plans.is_empty() {
        return false;
    }

    let before = module.clone();
    let mut batch = RewriteBatch::new(module, usize::MAX);
    for plan in &plans {
        apply_func_shrink(module, &mut batch, plan, &direct_calls[plan.fid.index()]);
        report.funcs_rewritten += 1;
        report.params_eliminated += plan.dropped_params;
        report.return_slots_eliminated += plan.dropped_results;
        report.call_sites_updated += direct_calls[plan.fid.index()].len();
    }
    mark_dead_pure_nodes(module, &mut batch);

    let compacted = match compact_module(module, &mut batch) {
        Ok(c) => c,
        Err(_) => {
            *module = before;
            return false;
        }
    };
    let rc_ok = plan_module_rc(&compacted)
        .and_then(|rc| verify_rc_balance(&compacted, &rc))
        .is_ok();
    if validate_module(&compacted).is_err() || !rc_ok {
        *module = before;
        return false;
    }
    *module = compacted;
    module.ddg_ranks.clear();
    true
}

fn push_pool_slice(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    let len = u32::try_from(vals.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(vals);
    IdSpan::new(start, len)
}

fn apply_func_shrink(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    plan: &FuncShrinkPlan,
    sites: &[NodeId],
) {
    let (old_params, old_results, body_nodes) = match module.regions.get(plan.body) {
        Some(r) => (r.params.clone(), r.results.clone(), r.nodes.clone()),
        None => return,
    };

    let mut new_params = Vec::with_capacity(old_params.len());
    let mut param_remap: Vec<Option<u32>> = vec![None; old_params.len()];
    for (old_i, &pvid) in old_params.iter().enumerate() {
        if plan.keep_params[old_i] {
            let new_i = u32::try_from(new_params.len()).unwrap_or(u32::MAX);
            param_remap[old_i] = Some(new_i);
            if let Some(def) = module.values.get_mut(pvid) {
                def.origin = ValueOrigin::RegionParam {
                    region: plan.body,
                    index: new_i,
                };
            }
            new_params.push(pvid);
        }
    }

    let new_results: Vec<ValueId> = old_results
        .iter()
        .enumerate()
        .filter_map(|(i, &v)| plan.keep_results[i].then_some(v))
        .collect();

    if let Some(reg) = module.regions.get_mut(plan.body) {
        reg.params = new_params;
        reg.results.clone_from(&new_results);
    }

    for nid in body_nodes {
        let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        match kind {
            NodeKind::LoadParam { index } => {
                match param_remap.get(index as usize).copied().flatten() {
                    Some(new_idx) => {
                        if let Some(node) = module.nodes.get_mut(nid) {
                            node.kind = NodeKind::LoadParam { index: new_idx };
                        }
                    }
                    None => batch.mark_dead(nid),
                }
            }
            NodeKind::Return if plan.dropped_results > 0 => {
                let ret_span = push_pool_slice(module, &new_results);
                if let Some(node) = module.nodes.get_mut(nid) {
                    node.inputs = ret_span;
                }
            }
            _ => {}
        }
    }

    rewrite_call_sites(module, plan, sites);
}

fn rewrite_call_sites(module: &mut ZirModule, plan: &FuncShrinkPlan, sites: &[NodeId]) {
    for &call_nid in sites {
        if plan.dropped_params > 0 {
            let new_ins: Vec<ValueId> = module
                .node_inputs(call_nid)
                .unwrap_or(&[])
                .iter()
                .enumerate()
                .filter_map(|(i, &v)| {
                    plan.keep_params
                        .get(i)
                        .copied()
                        .unwrap_or(true)
                        .then_some(v)
                })
                .collect();
            let in_span = push_pool_slice(module, &new_ins);
            if let Some(node) = module.nodes.get_mut(call_nid) {
                node.inputs = in_span;
            }
        }
        if plan.dropped_results > 0 {
            let new_outs: Vec<ValueId> = module
                .node_outputs(call_nid)
                .unwrap_or(&[])
                .iter()
                .enumerate()
                .filter_map(|(r, &v)| {
                    plan.keep_results
                        .get(r)
                        .copied()
                        .unwrap_or(true)
                        .then_some(v)
                })
                .collect();
            for (new_r, &ov) in new_outs.iter().enumerate() {
                if let Some(def) = module.values.get_mut(ov) {
                    def.origin = ValueOrigin::NodeOutput {
                        node: call_nid,
                        index: u32::try_from(new_r).unwrap_or(u32::MAX),
                    };
                }
            }
            let out_span = push_pool_slice(module, &new_outs);
            if let Some(node) = module.nodes.get_mut(call_nid) {
                node.outputs = out_span;
            }
        }
    }
}

fn mark_dead_pure_nodes(module: &ZirModule, batch: &mut RewriteBatch) {
    let (preorder, in_crypto) = crate::wave_o8_util::compute_region_preorder_and_crypto(module);
    let (mut uses, _) = scan_uses_and_calls(module);
    for &rid in preorder.iter().rev() {
        if in_crypto.get(rid.index()).copied().unwrap_or(true) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in reg.nodes.iter().rev() {
            let is_pure = module.nodes.get(nid).is_some_and(|n| {
                matches!(
                    n.kind,
                    NodeKind::Const(_)
                        | NodeKind::Prim(
                            zed_zir::PrimOp::Add
                                | zed_zir::PrimOp::Sub
                                | zed_zir::PrimOp::Mul
                                | zed_zir::PrimOp::Neg
                                | zed_zir::PrimOp::Abs
                                | zed_zir::PrimOp::BitAnd
                                | zed_zir::PrimOp::BitOr
                                | zed_zir::PrimOp::BitXor
                                | zed_zir::PrimOp::BitNot
                                | zed_zir::PrimOp::Eq
                                | zed_zir::PrimOp::Ne
                                | zed_zir::PrimOp::Lt
                                | zed_zir::PrimOp::Le
                                | zed_zir::PrimOp::Gt
                                | zed_zir::PrimOp::Ge
                                | zed_zir::PrimOp::And
                                | zed_zir::PrimOp::Or
                                | zed_zir::PrimOp::Not
                                | zed_zir::PrimOp::TupleMake
                                | zed_zir::PrimOp::RecordMake
                                | zed_zir::PrimOp::TupleGet(_)
                                | zed_zir::PrimOp::RecordGet(_)
                        )
                )
            });
            if !is_pure {
                continue;
            }
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            if !outs.is_empty()
                && outs
                    .iter()
                    .all(|v| uses.get(v.index()).copied().unwrap_or(0) == 0)
            {
                batch.mark_dead(nid);
                for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                    if let Some(c) = uses.get_mut(iv.index()) {
                        *c = c.saturating_sub(1);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
