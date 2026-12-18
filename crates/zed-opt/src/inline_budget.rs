//! Caller-growth-bounded inlining policy and cold-branch no-inline guard.
//!
//! Prevents repeated inlining into large callers or cold `ElseHandle` error
//! arms from causing quadratic ZIR / machine-code blowup while preserving
//! hot `Theta`-loop leaf and aggregate-SROA inlining.

#![forbid(unsafe_code)]

use std::cmp::Reverse;

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{ApplyTarget, FuncId, NodeKind, PrimOp, RegionId, RegionKind, ZirModule, ZirType};

/// Default per-caller net node-growth cap for `inline_small_helpers`.
pub(crate) const DEFAULT_MAX_CALLER_GROWTH: usize = 384;

/// Hard ceiling on total ZIR nodes in a single caller after `inline_small_helpers`.
pub(crate) const MAX_CALLER_TOTAL_NODES: usize = 768;

/// Hard ceiling on total ZIR nodes in a single caller across `inline_small_leaf_calls`.
pub(crate) const MAX_LEAF_CALLER_TOTAL_NODES: usize = 640;

/// Maximum callee node count allowed to inline inside a cold `ElseHandle` handler arm.
pub(crate) const MAX_COLD_ELSE_INLINE_NODES: usize = 4;

/// Maximum callee node count for multi-use non-loop (`depth == 0`) inlining
/// unless the callee is single-use or returns an SROA-eligible aggregate.
pub(crate) const MAX_COLD_MULTIUSE_NODES: usize = 24;

/// Small hot-loop leaf/SROA helper size that receives a modest total-node reserve.
pub(crate) const HOT_SMALL_RESERVE_NODES: usize = 12;

/// Extra total-node headroom reserved for single-use callees or tiny hot-loop helpers.
pub(crate) const HOT_OR_SINGLE_USE_RESERVE: usize = 128;

/// A region inside a function annotated with loop depth and cold error-arm status.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegionVisit {
    /// Target region ID.
    pub rid: RegionId,
    /// Enclosing `Theta` loop nesting depth (`0` inside cold `ElseHandle` handlers).
    pub loop_depth: usize,
    /// `true` when inside an `ElseHandle` error/fallback arm (`arm.handler` or `default_arm`).
    pub is_cold_else: bool,
}

/// Inputs to [`allow_site_inline`] for evaluating a single direct-call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SitePolicyInput {
    /// Callee ZIR node count.
    pub node_count: usize,
    /// Enclosing `Theta` loop depth at the call site.
    pub loop_depth: usize,
    /// Whether the call site resides inside a cold `ElseHandle` handler arm.
    pub is_cold_else: bool,
    /// Total direct call sites targeting this callee across the module.
    pub call_count: usize,
    /// Whether the callee returns a tuple or record (enabling downstream SROA).
    pub returns_aggregate: bool,
    /// Current total ZIR node count of the caller function.
    pub caller_nodes: usize,
    /// Cumulative ZIR nodes already added to this caller by the inliner.
    pub caller_growth: usize,
    /// Per-caller net growth cap.
    pub caller_growth_cap: usize,
    /// Per-caller total node ceiling.
    pub caller_total_cap: usize,
}

/// Shared per-module and per-caller budget state for `inline_small` and `inline_leaf`.
pub(crate) struct InlineBudgetState {
    pub call_counts: Vec<usize>,
    pub returns_aggregate: Vec<bool>,
    pub caller_nodes: Vec<usize>,
    pub module_budget: usize,
    pub hot_module_budget: usize,
    pub module_growth: usize,
}

impl InlineBudgetState {
    /// Builds initial call-site counts, aggregate-return flags, caller sizes,
    /// and bounded module growth budgets in a single `O(V + E)` pass.
    pub(crate) fn new(module: &ZirModule, max_module_growth: usize) -> Self {
        let func_count = module.funcs.len();
        let call_counts = count_direct_call_sites(module);
        let returns_aggregate = (0..func_count)
            .map(|i| callee_returns_aggregate(module, FuncId(i as u32)))
            .collect();
        let caller_nodes = (0..func_count)
            .map(|i| {
                module
                    .funcs
                    .get(FuncId(i as u32))
                    .map_or(0, |f| count_func_nodes(module, f.body))
            })
            .collect();
        let module_budget = match max_module_growth {
            0 => module.nodes.len().max(256),
            b => b,
        };
        let hot_reserve = if max_module_growth == 0 {
            (module_budget / 4).max(64)
        } else {
            0
        };
        Self {
            call_counts,
            returns_aggregate,
            caller_nodes,
            module_budget,
            hot_module_budget: module_budget.saturating_add(hot_reserve),
            module_growth: 0,
        }
    }

    /// Returns `true` while module budget remains for the requested phase.
    pub(crate) fn has_module_budget(&self, hot_only: bool) -> bool {
        if hot_only {
            self.module_growth < self.hot_module_budget
        } else {
            self.module_growth < self.module_budget
        }
    }

    /// Evaluates module + per-caller + cold-branch budget for `inline_small_helpers`.
    pub(crate) fn can_inline_small(
        &self,
        caller_idx: usize,
        callee_idx: usize,
        node_count: usize,
        visit: RegionVisit,
        caller_growth: usize,
        caller_growth_cap: usize,
    ) -> bool {
        let mod_cap = if visit.loop_depth > 0 && !visit.is_cold_else {
            self.hot_module_budget
        } else {
            self.module_budget
        };
        if self.module_growth.saturating_add(node_count) > mod_cap {
            return false;
        }
        allow_site_inline(SitePolicyInput {
            node_count,
            loop_depth: visit.loop_depth,
            is_cold_else: visit.is_cold_else,
            call_count: self.call_counts.get(callee_idx).copied().unwrap_or(2),
            returns_aggregate: self
                .returns_aggregate
                .get(callee_idx)
                .copied()
                .unwrap_or(false),
            caller_nodes: self.caller_nodes.get(caller_idx).copied().unwrap_or(0),
            caller_growth,
            caller_growth_cap,
            caller_total_cap: MAX_CALLER_TOTAL_NODES,
        })
    }

    /// Evaluates per-caller + cold-branch budget for `inline_small_leaf_calls`.
    #[expect(
        clippy::too_many_arguments,
        reason = "leaf inliner policy requires caller, callee, cost, visit, and hot/cold caps"
    )]
    pub(crate) fn can_inline_leaf(
        &self,
        caller_idx: usize,
        callee_idx: usize,
        cost: usize,
        visit: RegionVisit,
        cum_added: usize,
        cold_cap: usize,
        hot_cap: usize,
    ) -> bool {
        let growth_cap = if visit.loop_depth > 0 && !visit.is_cold_else {
            hot_cap
        } else {
            cold_cap
        };
        allow_site_inline(SitePolicyInput {
            node_count: cost,
            loop_depth: visit.loop_depth,
            is_cold_else: visit.is_cold_else,
            call_count: self.call_counts.get(callee_idx).copied().unwrap_or(2),
            returns_aggregate: self
                .returns_aggregate
                .get(callee_idx)
                .copied()
                .unwrap_or(false),
            caller_nodes: self.caller_nodes.get(caller_idx).copied().unwrap_or(0),
            caller_growth: cum_added,
            caller_growth_cap: growth_cap,
            caller_total_cap: MAX_LEAF_CALLER_TOTAL_NODES,
        })
    }

    /// Records `node_count` cloned nodes added to `caller_idx`.
    pub(crate) fn record_inline(&mut self, caller_idx: usize, node_count: usize) {
        self.module_growth = self.module_growth.saturating_add(node_count);
        if let Some(cn) = self.caller_nodes.get_mut(caller_idx) {
            *cn = cn.saturating_add(node_count);
        }
    }
}

/// Collects all regions reachable from `root`, classifying `ElseHandle`
/// handler arms (`arm.handler`, `default_arm`) as cold (`is_cold_else = true`,
/// `loop_depth = 0`) while keeping `ElseHandle.body` at its enclosing depth.
///
/// Ordered non-cold hottest-first, with cold `ElseHandle` arms last.
pub(crate) fn collect_func_regions_classified(
    module: &ZirModule,
    root: RegionId,
) -> Vec<RegionVisit> {
    let mut out = Vec::new();
    let mut stack = vec![RegionVisit {
        rid: root,
        loop_depth: 0,
        is_cold_else: false,
    }];
    while let Some(visit) = stack.pop() {
        out.push(visit);
        let Some(reg) = module.regions.get(visit.rid) else {
            continue;
        };
        let base_depth = if visit.is_cold_else {
            0
        } else {
            visit.loop_depth + usize::from(reg.kind == RegionKind::ThetaBody)
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            push_classified_children(
                module,
                node.kind,
                base_depth,
                visit.is_cold_else,
                &mut stack,
            );
        }
    }
    out.sort_by_key(|v| (v.is_cold_else, Reverse(v.loop_depth)));
    out
}

fn push_classified_children(
    module: &ZirModule,
    kind: NodeKind,
    base_depth: usize,
    is_cold_else: bool,
    stack: &mut Vec<RegionVisit>,
) {
    match kind {
        NodeKind::Theta { body } => stack.push(RegionVisit {
            rid: body,
            loop_depth: if is_cold_else { 0 } else { base_depth + 1 },
            is_cold_else,
        }),
        NodeKind::Lambda { body, .. } => stack.push(RegionVisit {
            rid: body,
            loop_depth: base_depth,
            is_cold_else,
        }),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                stack.push(RegionVisit {
                    rid: br,
                    loop_depth: base_depth,
                    is_cold_else,
                });
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(RegionVisit {
                rid: body,
                loop_depth: base_depth,
                is_cold_else,
            });
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push(RegionVisit {
                    rid: arm.handler,
                    loop_depth: 0,
                    is_cold_else: true,
                });
            }
            if let Some(def) = default_arm {
                stack.push(RegionVisit {
                    rid: def,
                    loop_depth: 0,
                    is_cold_else: true,
                });
            }
        }
        _ => {}
    }
}

/// Counts total ZIR nodes across all regions reachable from `root`.
pub(crate) fn count_func_nodes(module: &ZirModule, root: RegionId) -> usize {
    let mut visited = FastHashSet::default();
    let mut stack = vec![root];
    let mut total = 0usize;
    while let Some(rid) = stack.pop() {
        if !visited.insert(rid) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        total += reg.nodes.len();
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                crate::inline_small_clone::push_child_regions(module, node.kind, &mut stack);
            }
        }
    }
    total
}

/// Counts direct `ApplyTarget::Direct(fid)` call sites per function across `module`.
pub(crate) fn count_direct_call_sites(module: &ZirModule) -> Vec<usize> {
    let n = module.funcs.len();
    let mut counts = vec![0usize; n];
    let mut visited = FastHashSet::default();
    let mut stack = Vec::new();
    for (_, fdef) in module.funcs.iter_enumerated() {
        stack.push(fdef.body);
        while let Some(rid) = stack.pop() {
            if !visited.insert(rid) {
                continue;
            }
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                    && let Some(slot) = counts.get_mut(callee.index())
                {
                    *slot += 1;
                }
                crate::inline_small_clone::push_child_regions(module, node.kind, &mut stack);
            }
        }
    }
    counts
}

/// Returns `true` when `fid` returns a `Tuple` or `Record` value (making inlining
/// valuable for downstream projection folding and loop-record SROA).
pub(crate) fn callee_returns_aggregate(module: &ZirModule, fid: FuncId) -> bool {
    let Some(fdef) = module.funcs.get(fid) else {
        return false;
    };
    let Some(reg) = module.regions.get(fdef.body) else {
        return false;
    };
    for &res_vid in &reg.results {
        if let Some(fact) = module.edge_fact(res_vid)
            && matches!(fact.ty, ZirType::Tuple(_) | ZirType::Record(_))
        {
            return true;
        }
        if let Some(val) = module.values.get(res_vid)
            && let zed_zir::ValueOrigin::NodeOutput { node: def_nid, .. } = val.origin
            && let Some(node) = module.nodes.get(def_nid)
            && matches!(
                node.kind,
                NodeKind::Prim(PrimOp::TupleMake | PrimOp::RecordMake | PrimOp::RecordWith(_))
            )
        {
            return true;
        }
    }
    false
}

/// Evaluates whether a direct-call site passes the cold-branch no-inline guard
/// and per-caller total node-growth cap.
pub(crate) fn allow_site_inline(p: SitePolicyInput) -> bool {
    if p.is_cold_else && p.node_count > MAX_COLD_ELSE_INLINE_NODES {
        return false;
    }
    if p.loop_depth == 0
        && !p.is_cold_else
        && p.node_count > MAX_COLD_MULTIUSE_NODES
        && p.call_count > 1
        && !p.returns_aggregate
    {
        return false;
    }
    if p.caller_growth.saturating_add(p.node_count) > p.caller_growth_cap {
        return false;
    }
    let is_hot_small = p.loop_depth > 0
        && !p.is_cold_else
        && (p.node_count <= HOT_SMALL_RESERVE_NODES || p.returns_aggregate);
    let total_cap = if is_hot_small || p.call_count <= 1 {
        p.caller_total_cap.saturating_add(HOT_OR_SINGLE_USE_RESERVE)
    } else {
        p.caller_total_cap
    };
    p.caller_nodes.saturating_add(p.node_count) <= total_cap
}

#[cfg(test)]
#[path = "inline_budget_tests.rs"]
mod tests;
