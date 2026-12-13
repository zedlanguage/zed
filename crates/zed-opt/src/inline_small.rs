//! Deterministic `O(V + E)` small pure non-recursive helper inlining and
//! immediate tuple/record projection folding (`Wave O12`).
//!
//! Inlines small acyclic pure helper callees (`<= 24` ZIR nodes, bounded
//! expansion budget, zero ports, no `@cryptosafe` boundary crossings, no
//! recursive SCCs) into `Theta` loop bodies and callers, then folds
//! `TupleGet(TupleMake)` / `RecordGet(RecordMake)` projections and prunes dead
//! pure allocations so downstream scalar unboxing, BCE, and CSE fire across
//! the call boundary with zero heap traffic.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirModule};

use crate::inline_small_clone::{
    apply_subst_in_region_tree, clone_region_nodes, commit_inlined_module,
    fold_projections_and_dce_in_func, push_child_regions, resolve_subst,
};

/// Default maximum total ZIR node count for an inlinable small pure helper.
pub const DEFAULT_MAX_INLINE_NODES: usize = 24;

/// Default maximum `Gamma` branch nodes permitted inside an inlinable helper.
pub const DEFAULT_MAX_GAMMA_PER_CALLEE: usize = 1;

/// Configuration bounds for [`inline_small_helpers`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InlineSmallConfig {
    /// Maximum total ZIR nodes across a callee's body and nested regions.
    pub max_callee_nodes: usize,
    /// Maximum `Gamma` nodes allowed in a single inlinable callee.
    pub max_gamma_nodes: usize,
    /// Maximum net added nodes across the entire module (`0` = auto `max(256, 2 * V)`).
    pub max_module_growth: usize,
    /// Maximum net added nodes for any single caller function.
    pub max_caller_growth: usize,
    /// When `true`, fold `TupleGet(TupleMake)` and `RecordGet(RecordMake)` after inlining.
    pub fold_projections: bool,
}

impl Default for InlineSmallConfig {
    fn default() -> Self {
        Self {
            max_callee_nodes: DEFAULT_MAX_INLINE_NODES,
            max_gamma_nodes: DEFAULT_MAX_GAMMA_PER_CALLEE,
            max_module_growth: 0,
            max_caller_growth: 128,
            fold_projections: true,
        }
    }
}

/// Summary counters returned by [`inline_small_helpers`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InlineSmallStats {
    /// Total direct helper calls inlined.
    pub inlined_calls: usize,
    /// Subset of inlined calls that resided inside a `Theta` loop body.
    pub inlined_in_theta: usize,
    /// `TupleGet(TupleMake(..))` projections folded to direct element edges.
    pub folded_tuple_gets: usize,
    /// `RecordGet(f)(RecordMake(..))` projections folded to direct field edges.
    pub folded_record_gets: usize,
    /// Dead pure allocation/projection nodes pruned after folding.
    pub dce_removed: usize,
    /// Call sites skipped because the callee belongs to a recursive SCC.
    pub skipped_recursive: usize,
    /// Call sites skipped due to a mismatched `@cryptosafe` boundary.
    pub skipped_cryptosafe: usize,
    /// Call sites skipped because the callee uses ports, loops, or disallowed ops.
    pub skipped_impure_or_ports: usize,
    /// Call sites skipped because the callee exceeded node or `Gamma` limits.
    pub skipped_too_large: usize,
    /// Call sites skipped because module or per-caller expansion budget was reached.
    pub skipped_budget: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CalleeEligibility {
    Eligible(usize, bool),
    Recursive,
    ImpureOrSpecial,
    TooLarge,
}

struct InlineEnv<'a> {
    cfg: &'a InlineSmallConfig,
    recursive: Vec<bool>,
    cryptosafe: Vec<bool>,
    eligibility: Vec<CalleeEligibility>,
    module_budget: usize,
    module_growth: usize,
}

fn compute_recursive_funcs(module: &ZirModule) -> Vec<bool> {
    let n = module.funcs.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self = vec![false; n];
    let mut work = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let u = fid.index();
        work.clear();
        work.push(fdef.body);
        while let Some(rid) = work.pop() {
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        if let NodeKind::Apply {
                            target: ApplyTarget::Direct(callee),
                        } = node.kind
                        {
                            let v = callee.index();
                            if v < n {
                                has_self[u] |= u == v;
                                adj[u].push(v);
                            }
                        }
                        push_child_regions(module, node.kind, &mut work);
                    }
                }
            }
        }
    }
    tarjan_recursive_mask(&adj, &has_self)
}

fn tarjan_recursive_mask(adj: &[Vec<usize>], has_self: &[bool]) -> Vec<bool> {
    let n = adj.len();
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut recursive = has_self.to_vec();
    let mut next_idx = 0u32;
    let mut dfs: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        on_stack[start] = true;
        stack.push(start);
        dfs.push((start, 0));

        while let Some((u, ei)) = dfs.last_mut() {
            let u = *u;
            if *ei < adj[u].len() {
                let v = adj[u][*ei];
                *ei += 1;
                if index[v] == u32::MAX {
                    index[v] = next_idx;
                    low[v] = next_idx;
                    next_idx += 1;
                    on_stack[v] = true;
                    stack.push(v);
                    dfs.push((v, 0));
                } else if on_stack[v] {
                    low[u] = low[u].min(index[v]);
                }
            } else {
                dfs.pop();
                if let Some(&(parent, _)) = dfs.last() {
                    low[parent] = low[parent].min(low[u]);
                }
                if low[u] == index[u] {
                    let mut members = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        members.push(w);
                        if w == u {
                            break;
                        }
                    }
                    if members.len() > 1 {
                        for m in members {
                            recursive[m] = true;
                        }
                    }
                }
            }
        }
    }
    recursive
}

fn build_special_func_mask(module: &ZirModule) -> Vec<bool> {
    let n = module.funcs.len();
    let mut special = vec![false; n];
    let mut mark = |fid: FuncId| {
        if fid.index() < n {
            special[fid.index()] = true;
        }
    };
    for &fid in &module.memoized_funcs {
        mark(fid);
    }
    for tag in &module.intrinsics {
        mark(tag.func);
    }
    for exp in &module.c_exports {
        mark(exp.func);
    }
    for imp in &module.foreign_imports {
        mark(imp.func);
    }
    for tag in &module.linalg_tags {
        mark(tag.func);
    }
    for site in &module.ad_sites {
        mark(site.func);
    }
    for tv in &module.tier_variants {
        mark(tv.base_func);
        mark(tv.variant_func);
    }
    special
}

fn classify_callee(
    module: &ZirModule,
    fid: FuncId,
    is_recursive: bool,
    is_special: bool,
    cfg: &InlineSmallConfig,
) -> CalleeEligibility {
    if is_recursive {
        return CalleeEligibility::Recursive;
    }
    if is_special {
        return CalleeEligibility::ImpureOrSpecial;
    }
    let Some(fdef) = module.funcs.get(fid) else {
        return CalleeEligibility::ImpureOrSpecial;
    };
    let mut work = vec![fdef.body];
    let (mut node_count, mut gamma_count, mut has_direct_calls) = (0usize, 0usize, false);
    while let Some(rid) = work.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                node_count += 1;
                match node.kind {
                    NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. } => {}
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(_),
                    } => has_direct_calls = true,
                    NodeKind::Gamma { branches } => {
                        gamma_count += 1;
                        if let Some(brs) = module.gamma_branches(branches) {
                            work.extend_from_slice(brs);
                        }
                    }
                    NodeKind::Lambda { .. }
                    | NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    }
                    | NodeKind::ParBool { .. }
                    | NodeKind::ParFork { .. }
                    | NodeKind::DagSchedule { .. }
                    | NodeKind::Theta { .. }
                    | NodeKind::ElseHandle { .. }
                    | NodeKind::PortCall { .. }
                    | NodeKind::Return => return CalleeEligibility::ImpureOrSpecial,
                }
            }
        }
    }
    if node_count > cfg.max_callee_nodes || gamma_count > cfg.max_gamma_nodes {
        return CalleeEligibility::TooLarge;
    }
    CalleeEligibility::Eligible(node_count, has_direct_calls)
}

fn collect_func_regions_with_theta(module: &ZirModule, body: RegionId) -> Vec<(RegionId, bool)> {
    let mut out = Vec::new();
    let mut work = vec![(body, false)];
    while let Some((rid, in_theta)) = work.pop() {
        out.push((rid, in_theta));
        if let Some(reg) = module.regions.get(rid) {
            let child_in_theta = in_theta || reg.kind == RegionKind::ThetaBody;
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    let mut kids = Vec::new();
                    push_child_regions(module, node.kind, &mut kids);
                    for k in kids {
                        let next_theta =
                            child_in_theta || matches!(node.kind, NodeKind::Theta { .. });
                        work.push((k, next_theta));
                    }
                }
            }
        }
    }
    out.sort_by_key(|&(_, in_theta)| !in_theta);
    out
}

fn check_call_eligible(
    env: &InlineEnv<'_>,
    caller_idx: usize,
    callee_idx: usize,
    caller_growth: usize,
    stats: &mut InlineSmallStats,
) -> Option<usize> {
    if callee_idx >= env.eligibility.len() || callee_idx == caller_idx {
        stats.skipped_recursive += usize::from(callee_idx == caller_idx);
        return None;
    }
    if env.cryptosafe[caller_idx] != env.cryptosafe[callee_idx] {
        stats.skipped_cryptosafe += 1;
        return None;
    }
    let node_count = match env.eligibility[callee_idx] {
        CalleeEligibility::Eligible(node_count, has_direct_calls) => {
            if env.recursive[caller_idx] && has_direct_calls {
                stats.skipped_recursive += 1;
                return None;
            }
            node_count
        }
        CalleeEligibility::Recursive => {
            stats.skipped_recursive += 1;
            return None;
        }
        CalleeEligibility::ImpureOrSpecial => {
            stats.skipped_impure_or_ports += 1;
            return None;
        }
        CalleeEligibility::TooLarge => {
            stats.skipped_too_large += 1;
            return None;
        }
    };
    if env.module_growth + node_count > env.module_budget
        || caller_growth + node_count > env.cfg.max_caller_growth
    {
        stats.skipped_budget += 1;
        return None;
    }
    Some(node_count)
}

fn try_clone_direct_call(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    callee_fid: FuncId,
    subst: &FastHashMap<ValueId, ValueId>,
) -> Option<(Vec<NodeId>, Vec<ValueId>, Vec<ValueId>)> {
    let callee_body = module.funcs.get(callee_fid)?.body;
    let callee_params = module.regions.get(callee_body)?.params.clone();
    let call_in: Vec<ValueId> = module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| resolve_subst(subst, v))
        .collect();
    let call_out = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    if call_in.len() != callee_params.len() {
        return None;
    }
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (&cp, &arg) in callee_params.iter().zip(call_in.iter()) {
        val_map.insert(cp, arg);
    }
    let (cloned, results) =
        clone_region_nodes(module, callee_body, rid, true, &call_in, &mut val_map)?;
    (results.len() == call_out.len()).then_some((cloned, call_out, results))
}

fn inline_calls_in_region(
    module: &mut ZirModule,
    caller_idx: usize,
    rid: RegionId,
    in_theta: bool,
    env: &mut InlineEnv<'_>,
    caller_growth: &mut usize,
    stats: &mut InlineSmallStats,
) -> bool {
    let orig_nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut new_nodes = Vec::with_capacity(orig_nodes.len());
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut changed = false;

    for nid in orig_nodes {
        let Some(NodeKind::Apply {
            target: ApplyTarget::Direct(callee_fid),
        }) = module.nodes.get(nid).map(|n| n.kind)
        else {
            new_nodes.push(nid);
            continue;
        };
        let Some(node_count) =
            check_call_eligible(env, caller_idx, callee_fid.index(), *caller_growth, stats)
        else {
            new_nodes.push(nid);
            continue;
        };
        let Some((cloned, call_out, results)) =
            try_clone_direct_call(module, rid, nid, callee_fid, &subst)
        else {
            new_nodes.push(nid);
            continue;
        };
        for (&old_o, &new_r) in call_out.iter().zip(results.iter()) {
            subst.insert(old_o, new_r);
        }
        new_nodes.extend(cloned);
        env.module_growth += node_count;
        *caller_growth += node_count;
        stats.inlined_calls += 1;
        stats.inlined_in_theta += usize::from(in_theta);
        changed = true;
    }

    if changed {
        if let Some(reg_mut) = module.regions.get_mut(rid) {
            reg_mut.nodes = new_nodes;
        }
        apply_subst_in_region_tree(module, rid, &subst);
    }
    changed
}

/// Runs deterministic `O(V + E)` small pure non-recursive helper inlining and
/// tuple/record projection folding across `module` in place.
///
/// Respects `@cryptosafe` boundaries, skips recursive SCCs and port-bearing or
/// control-flow-heavy callees, and enforces bounded module/caller expansion.
pub fn inline_small_helpers(module: &mut ZirModule, cfg: &InlineSmallConfig) -> InlineSmallStats {
    let mut stats = InlineSmallStats::default();
    let func_count = module.funcs.len();
    if func_count == 0 {
        return stats;
    }
    let recursive = compute_recursive_funcs(module);
    let special = build_special_func_mask(module);
    let mut cryptosafe = vec![false; func_count];
    for &fid in &module.cryptosafe_funcs {
        if fid.index() < func_count {
            cryptosafe[fid.index()] = true;
        }
    }
    let eligibility = (0..func_count)
        .map(|i| classify_callee(module, FuncId(i as u32), recursive[i], special[i], cfg))
        .collect();
    let module_budget = if cfg.max_module_growth == 0 {
        module.nodes.len().saturating_mul(2).max(256)
    } else {
        cfg.max_module_growth
    };
    let mut env = InlineEnv {
        cfg,
        recursive,
        cryptosafe,
        eligibility,
        module_budget,
        module_growth: 0,
    };

    for caller_idx in 0..func_count {
        if let Some(caller_body) = module.funcs.get(FuncId(caller_idx as u32)).map(|f| f.body) {
            let mut caller_growth = 0usize;
            let mut caller_changed = false;
            for (rid, in_theta) in collect_func_regions_with_theta(module, caller_body) {
                if inline_calls_in_region(
                    module,
                    caller_idx,
                    rid,
                    in_theta,
                    &mut env,
                    &mut caller_growth,
                    &mut stats,
                ) {
                    caller_changed = true;
                }
            }
            if caller_changed && cfg.fold_projections {
                fold_projections_and_dce_in_func(module, caller_body, &mut stats);
            }
        }
    }
    if stats.inlined_calls > 0 || stats.dce_removed > 0 {
        commit_inlined_module(module);
    }
    stats
}
