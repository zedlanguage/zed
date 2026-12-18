//! Post-fusion/post-vectorization work-quantum estimation, `ForkMode`
//! admission (`tau_fork >= 30 us`), grain-size profitability, and cheap-first
//! inline filtering for flat N-ary `ParBool` (`R7-02b/par-fork-plan`,
//! `design/05-05 §3.4–§3.5`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{CostHint, ForkMode, NodeKind, PrimOp, RegionId, WorkQuantum, ZirModule};

/// Minimum normative parallel fork threshold in microseconds (`design/05-05 §3.4`).
pub const MIN_TAU_FORK_US: u32 = 30;

/// Target oversubscription multiplier per worker for balanced work-stealing chunks.
const WORKSTEAL_CHUNKS_PER_WORKER: usize = 4;

/// Fallback direct-call quantum when a callee function or body region is absent.
pub(crate) const DEFAULT_CALL_QUANTUM: WorkQuantum = WorkQuantum {
    work_lb_us: 1,
    work_ub_us: 4,
    depth_ub_us: 4,
    alloc_bytes_ub: 0,
    super_constant: false,
};

/// Result of cheap-first inline filtering over a flat N-ary `ParBool` node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParBoolFilterPlan {
    /// Operand indices evaluated strictly inline BEFORE any parallel fork.
    pub inline_prefix: Vec<usize>,
    /// Operand indices admitted to a parallel cancel-group tail (empty when inlined).
    pub parallel_tail: Vec<usize>,
    /// Final fork mode for `parallel_tail` (`ForkMode::Inline` when `< 2` expensive operands).
    pub fork_mode: ForkMode,
}

/// Computes a deterministic grain size (items per parallel chunk) for a loop or
/// reduction of `total_items` independent iterations, each taking approximately
/// `per_item_work_us` microseconds on `worker_count` logical workers.
///
/// Guarantees zero over-forking on small workloads: returns `total_items`
/// (single sequential chunk) whenever `worker_count <= 1` or `total_items`
/// cannot form at least two chunks of work `>= tau_fork_us.max(MIN_TAU_FORK_US)`.
#[must_use]
pub fn estimate_fork_grain_size(
    total_items: usize,
    per_item_work_us: u32,
    tau_fork_us: u32,
    worker_count: u32,
) -> usize {
    if total_items <= 1 || worker_count <= 1 {
        return total_items;
    }
    let thresh = tau_fork_us.max(MIN_TAU_FORK_US);
    let item_us = per_item_work_us.max(1);
    let min_chunk = thresh.div_ceil(item_us) as usize;
    if total_items < min_chunk.saturating_mul(2) {
        return total_items;
    }
    let target_chunks = (worker_count as usize)
        .saturating_mul(WORKSTEAL_CHUNKS_PER_WORKER)
        .max(2);
    total_items.div_ceil(target_chunks).max(min_chunk)
}

/// Estimates [`WorkQuantum`] for every region in `module` via a single
/// iterative bottom-up pass in `O(V + E)` time.
#[must_use]
pub fn estimate_module_region_quanta(
    module: &ZirModule,
    overrides: &FastHashMap<RegionId, WorkQuantum>,
) -> Vec<WorkQuantum> {
    let r_count = module.regions.len();
    let order = region_postorder(module);
    let mut quanta = vec![WorkQuantum::ZERO; r_count];

    for rid in order {
        if let Some(&ov) = overrides.get(&rid) {
            quanta[rid.index()] = ov;
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        let mut acc = WorkQuantum::ZERO;
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            let nq = estimate_node_quantum(module, nid, node.kind, &quanta);
            acc = acc.saturating_add(nq);
        }
        quanta[rid.index()] = acc;
    }
    quanta
}

/// Classifies the execution mode (`Always`, `Guarded`, `Inline`) of a fork with
/// branch quanta `quanta` against threshold `tau_fork_us` (`>= 30 us`).
///
/// Rules (`design/05-05 §3.4`):
/// - `< 2` branches with `work_ub_us >= tau_fork_us` (or `super_constant`) -> [`ForkMode::Inline`].
/// - `>= 2` branches with `work_lb_us >= tau_fork_us` -> [`ForkMode::Always`].
/// - Otherwise (`>= 2` potentially heavy branches, dynamic lower bound `< tau_fork_us`):
///   - [`ForkMode::Inline`] inside `@cryptosafe` (forbids secret-dependent dynamic guard).
///   - [`ForkMode::Guarded`] outside `@cryptosafe` (runtime `ForkGuard` predicate).
#[must_use]
pub fn classify_fork_mode(
    quanta: &[WorkQuantum],
    tau_fork_us: u32,
    is_cryptosafe: bool,
) -> ForkMode {
    let thresh = tau_fork_us.max(MIN_TAU_FORK_US);
    let mut always_heavy = 0usize;
    let mut maybe_heavy = 0usize;
    for &q in quanta {
        if q.work_lb_us >= thresh {
            always_heavy += 1;
            maybe_heavy += 1;
        } else if q.work_ub_us >= thresh || q.super_constant {
            maybe_heavy += 1;
        }
    }
    if maybe_heavy < 2 {
        ForkMode::Inline
    } else if always_heavy >= 2 {
        ForkMode::Always
    } else if is_cryptosafe {
        ForkMode::Inline
    } else {
        ForkMode::Guarded
    }
}

/// Applies cheap-first inline filtering to flat N-ary `ParBool` operands.
///
/// Operands proved cheaper than `tau_fork_us` (`work_ub_us < tau && !super_constant`)
/// are hoisted into `inline_prefix` sorted by ascending `(work_ub_us, index)` so
/// fast short-circuits pay zero fork overhead. Under `@cryptosafe`
/// (`full_scan == true` or `is_cryptosafe`), all operands remain strictly inline
/// in original order (never parallel early-cancel).
#[must_use]
pub fn filter_par_bool_cheap_first(
    branch_quanta: &[WorkQuantum],
    tau_fork_us: u32,
    full_scan: bool,
    is_cryptosafe: bool,
) -> ParBoolFilterPlan {
    if full_scan || is_cryptosafe {
        return ParBoolFilterPlan {
            inline_prefix: (0..branch_quanta.len()).collect(),
            parallel_tail: Vec::new(),
            fork_mode: ForkMode::Inline,
        };
    }
    let thresh = tau_fork_us.max(MIN_TAU_FORK_US);
    let mut inline_prefix = Vec::new();
    let mut parallel_tail = Vec::new();
    let mut tail_quanta = Vec::new();
    for (idx, &q) in branch_quanta.iter().enumerate() {
        if q.work_ub_us < thresh && !q.super_constant {
            inline_prefix.push(idx);
        } else {
            parallel_tail.push(idx);
            tail_quanta.push(q);
        }
    }
    inline_prefix.sort_unstable_by_key(|&i| (branch_quanta[i].work_ub_us, i));
    if parallel_tail.len() < 2 {
        inline_prefix.append(&mut parallel_tail);
        return ParBoolFilterPlan {
            inline_prefix,
            parallel_tail,
            fork_mode: ForkMode::Inline,
        };
    }
    let fork_mode = classify_fork_mode(&tail_quanta, thresh, false);
    ParBoolFilterPlan {
        inline_prefix,
        parallel_tail,
        fork_mode,
    }
}

fn estimate_node_quantum(
    module: &ZirModule,
    nid: zed_zir::NodeId,
    kind: NodeKind,
    region_quanta: &[WorkQuantum],
) -> WorkQuantum {
    let hint_q = output_cost_hint_quantum(module, nid);
    let base = match kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => WorkQuantum::ZERO,
        NodeKind::Prim(op) => prim_base_quantum(op),
        NodeKind::Lambda { .. } => WorkQuantum::constant(1, 1, 32),
        NodeKind::Apply { target } => match target {
            zed_zir::ApplyTarget::Direct(fid) => module
                .funcs
                .get(fid)
                .and_then(|f| region_quanta.get(f.body.index()).copied())
                .unwrap_or(DEFAULT_CALL_QUANTUM),
            zed_zir::ApplyTarget::Indirect => WorkQuantum {
                work_lb_us: 1,
                work_ub_us: 128,
                depth_ub_us: 128,
                alloc_bytes_ub: 256,
                super_constant: true,
            },
        },
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            combine_choice_quanta(brs, region_quanta)
        }
        NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            combine_sum_quanta(brs, region_quanta)
        }
        NodeKind::Theta { body } => {
            let bq = region_quanta
                .get(body.index())
                .copied()
                .unwrap_or(WorkQuantum::ZERO);
            WorkQuantum {
                work_lb_us: bq.work_lb_us,
                work_ub_us: bq.work_ub_us.saturating_mul(64).max(MIN_TAU_FORK_US),
                depth_ub_us: bq.depth_ub_us.saturating_mul(64).max(MIN_TAU_FORK_US),
                alloc_bytes_ub: bq.alloc_bytes_ub.saturating_mul(64),
                super_constant: true,
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => estimate_else_quantum(module, body, arms, default_arm, region_quanta),
        NodeKind::PortCall { .. } => WorkQuantum::constant(4, 32, 0),
    };
    merge_with_cost_hint(base, hint_q)
}

fn estimate_else_quantum(
    module: &ZirModule,
    body: RegionId,
    arms: zed_zir::IdSpan,
    default_arm: Option<RegionId>,
    region_quanta: &[WorkQuantum],
) -> WorkQuantum {
    let mut acc = region_quanta
        .get(body.index())
        .copied()
        .unwrap_or(WorkQuantum::ZERO);
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        if let Some(&hq) = region_quanta.get(arm.handler.index()) {
            acc.work_ub_us = acc.work_ub_us.max(hq.work_ub_us);
            acc.depth_ub_us = acc.depth_ub_us.max(hq.depth_ub_us);
            acc.alloc_bytes_ub = acc.alloc_bytes_ub.max(hq.alloc_bytes_ub);
            acc.super_constant |= hq.super_constant;
        }
    }
    if let Some(def) = default_arm
        && let Some(&dq) = region_quanta.get(def.index())
    {
        acc.work_ub_us = acc.work_ub_us.max(dq.work_ub_us);
        acc.depth_ub_us = acc.depth_ub_us.max(dq.depth_ub_us);
        acc.alloc_bytes_ub = acc.alloc_bytes_ub.max(dq.alloc_bytes_ub);
        acc.super_constant |= dq.super_constant;
    }
    acc
}

fn prim_base_quantum(op: PrimOp) -> WorkQuantum {
    match op {
        PrimOp::ArrayMake | PrimOp::MapMake | PrimOp::Reindex => WorkQuantum::constant(2, 8, 64),
        PrimOp::TupleMake | PrimOp::AtomWrap(_) => WorkQuantum::constant(1, 2, 32),
        _ => WorkQuantum::constant(1, 1, 0),
    }
}

fn output_cost_hint_quantum(module: &ZirModule, nid: zed_zir::NodeId) -> WorkQuantum {
    let mut best = WorkQuantum::ZERO;
    for &ov in module.node_outputs(nid).unwrap_or(&[]) {
        let Some(fact) = module.edge_fact(ov) else {
            continue;
        };
        let q = match fact.cost {
            CostHint::Unknown => WorkQuantum::ZERO,
            CostHint::Constant(w) => {
                let us = u32::try_from(w).unwrap_or(u32::MAX);
                WorkQuantum::constant(us, us, 0)
            }
            CostHint::Linear => WorkQuantum {
                work_lb_us: 4,
                work_ub_us: 64,
                depth_ub_us: 64,
                alloc_bytes_ub: 256,
                super_constant: true,
            },
            CostHint::LinearLog => WorkQuantum {
                work_lb_us: 8,
                work_ub_us: 128,
                depth_ub_us: 128,
                alloc_bytes_ub: 512,
                super_constant: true,
            },
            CostHint::Bounded { work, alloc_bytes } => {
                let us = u32::try_from(work).unwrap_or(u32::MAX);
                WorkQuantum::constant(us, us, alloc_bytes)
            }
            CostHint::WorkSpan {
                work_lb,
                work_ub,
                depth_ub,
                alloc_bytes_ub,
                super_constant,
            } => {
                let lb = u32::try_from(work_lb).unwrap_or(u32::MAX);
                let ub = u32::try_from(work_ub).unwrap_or(u32::MAX).max(lb);
                let dp = u32::try_from(depth_ub).unwrap_or(u32::MAX);
                WorkQuantum {
                    work_lb_us: lb,
                    work_ub_us: ub,
                    depth_ub_us: dp,
                    alloc_bytes_ub,
                    super_constant,
                }
            }
        };
        best = merge_with_cost_hint(best, q);
    }
    best
}

fn merge_with_cost_hint(a: WorkQuantum, b: WorkQuantum) -> WorkQuantum {
    WorkQuantum {
        work_lb_us: a.work_lb_us.max(b.work_lb_us),
        work_ub_us: a.work_ub_us.max(b.work_ub_us),
        depth_ub_us: a.depth_ub_us.max(b.depth_ub_us),
        alloc_bytes_ub: a.alloc_bytes_ub.max(b.alloc_bytes_ub),
        super_constant: a.super_constant || b.super_constant,
    }
}

fn combine_choice_quanta(brs: &[RegionId], quanta: &[WorkQuantum]) -> WorkQuantum {
    let Some((&first, rest)) = brs.split_first() else {
        return WorkQuantum::ZERO;
    };
    let mut acc = quanta
        .get(first.index())
        .copied()
        .unwrap_or(WorkQuantum::ZERO);
    for &br in rest {
        let q = quanta.get(br.index()).copied().unwrap_or(WorkQuantum::ZERO);
        acc.work_lb_us = acc.work_lb_us.min(q.work_lb_us);
        acc.work_ub_us = acc.work_ub_us.max(q.work_ub_us);
        acc.depth_ub_us = acc.depth_ub_us.max(q.depth_ub_us);
        acc.alloc_bytes_ub = acc.alloc_bytes_ub.max(q.alloc_bytes_ub);
        acc.super_constant |= q.super_constant;
    }
    acc
}

fn combine_sum_quanta(brs: &[RegionId], quanta: &[WorkQuantum]) -> WorkQuantum {
    let mut acc = WorkQuantum::ZERO;
    for &br in brs {
        let q = quanta.get(br.index()).copied().unwrap_or(WorkQuantum::ZERO);
        acc = acc.saturating_add(q);
    }
    acc
}

fn region_postorder(module: &ZirModule) -> Vec<RegionId> {
    let r_count = module.regions.len();
    let mut state = vec![0u8; r_count]; // 0 = unvisited, 1 = on-stack, 2 = done
    let mut order = Vec::with_capacity(r_count);
    let mut stack: Vec<(RegionId, bool)> = Vec::with_capacity(r_count);

    for idx in 0..r_count {
        if state[idx] != 0 {
            continue;
        }
        stack.push((RegionId(idx as u32), false));
        while let Some((rid, expanded)) = stack.pop() {
            let ri = rid.index();
            if expanded {
                if state[ri] != 2 {
                    state[ri] = 2;
                    order.push(rid);
                }
                continue;
            }
            if state[ri] != 0 {
                continue;
            }
            state[ri] = 1;
            stack.push((rid, true));
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        push_direct_region_children(module, node.kind, &state, &mut stack);
                    }
                }
            }
        }
    }
    order
}

fn push_direct_region_children(
    module: &ZirModule,
    kind: NodeKind,
    state: &[u8],
    stack: &mut Vec<(RegionId, bool)>,
) {
    let mut push = |child: RegionId| {
        if let Some(&s) = state.get(child.index())
            && s == 0
        {
            stack.push((child, false));
        }
    };
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                push(arm.handler);
            }
            if let Some(def) = default_arm {
                push(def);
            }
        }
        NodeKind::Apply {
            target: zed_zir::ApplyTarget::Direct(fid),
        } => {
            if let Some(f) = module.funcs.get(fid) {
                push(f.body);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grain_size_stays_sequential_on_small_loops_and_balances_heavy_workloads() {
        assert_eq!(estimate_fork_grain_size(0, 1, MIN_TAU_FORK_US, 4), 0);
        assert_eq!(estimate_fork_grain_size(1, 100, MIN_TAU_FORK_US, 4), 1);
        assert_eq!(estimate_fork_grain_size(1000, 10, MIN_TAU_FORK_US, 1), 1000);
        assert_eq!(estimate_fork_grain_size(50, 1, MIN_TAU_FORK_US, 4), 50);
        assert_eq!(estimate_fork_grain_size(60, 1, MIN_TAU_FORK_US, 4), 30);
        assert_eq!(
            estimate_fork_grain_size(16_000, 1, MIN_TAU_FORK_US, 4),
            1_000
        );
    }

    #[test]
    fn cheap_first_filter_orders_inline_prefix_by_ascending_work() {
        let qs = [
            WorkQuantum::constant(20, 25, 0),
            WorkQuantum::constant(80, 90, 0),
            WorkQuantum::constant(2, 4, 0),
            WorkQuantum::constant(60, 70, 0),
        ];
        let plan = filter_par_bool_cheap_first(&qs, MIN_TAU_FORK_US, false, false);
        assert_eq!(plan.inline_prefix, vec![2, 0]);
        assert_eq!(plan.parallel_tail, vec![1, 3]);
        assert_eq!(plan.fork_mode, ForkMode::Always);
    }
}
