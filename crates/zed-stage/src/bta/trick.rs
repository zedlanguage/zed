//! Finite-domain specialization admission ("Jones's Trick", `design/05-02 §3.5`):
//! admits bounded `Dynamic` specialization only when fail-closed security/hint
//! isolation holds, `1 <= |D| <= max_finite_domain_cardinality`, and `|D| * cost`
//! fits within remaining `StageLimits(W, M)`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule,
};

use crate::BindingTime;
use crate::bta::trick_domain::extract_finite_domain;
use crate::bta::{BtaConfig, BtaSeeds, ValueBta};
use crate::eval_r1::const_val_mem_bytes;
use crate::residual_topo::push_child_regions;

/// Per-clone baseline arena overhead in bytes for deterministic `M` accounting.
const TRICK_CLONE_BASE_BYTES: usize = 64;

/// Static-benefiting consumer context where Jones's Trick unlocks specialization.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TrickConsumerKind {
    /// `Gamma` branch scrutinee (`inputs[0]`).
    GammaScrutinee {
        /// Consuming `Gamma` node.
        node: NodeId,
        /// Number of branch arms on the `Gamma`.
        branch_count: usize,
    },
    /// `Apply` call-site static-benefiting parameter (or indirect callee slot).
    ApplyStaticParam {
        /// Consuming `Apply` node.
        node: NodeId,
        /// Direct callee function (`None` for indirect closure dispatch).
        callee: Option<FuncId>,
        /// Zero-based argument slot.
        param_index: u32,
    },
    /// Dispatch-sensitive primitive operation (`AtomIs`, `AtomTag`, comparisons).
    PrimDispatch {
        /// Consuming `Prim` node.
        node: NodeId,
        /// Primitive opcode.
        op: PrimOp,
    },
}

impl TrickConsumerKind {
    /// Returns the consuming [`NodeId`].
    #[must_use]
    pub const fn node(self) -> NodeId {
        match self {
            Self::GammaScrutinee { node, .. }
            | Self::ApplyStaticParam { node, .. }
            | Self::PrimDispatch { node, .. } => node,
        }
    }
}

/// Admitted Jones's Trick finite-domain specialization candidate ready for `mix-eval`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteDomainTrick {
    /// Enclosing function containing the consumer.
    pub func: FuncId,
    /// Dynamic value promoted inside each finite dispatch arm.
    pub value: ValueId,
    /// Static-benefiting consumer site.
    pub consumer: TrickConsumerKind,
    /// Canonical deduplicated finite domain values `{v_1, ..., v_k}` (`1 <= k <= max_card`).
    pub domain_values: Vec<ConstVal>,
    /// Deterministic abstract work units charged to `StageLimits::work_limit`.
    pub estimated_work: u64,
    /// Deterministic memory bytes charged to `StageLimits::mem_limit_bytes`.
    pub estimated_bytes: usize,
}

/// Deterministic fail-closed refusal reason for a rejected finite-domain candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TrickRefusalReason {
    /// Value carries `#untrusted` taint (never specialized).
    UntrustedTaint,
    /// Value carries `@cryptosafe` secret taint (never branched/specialized).
    CryptosafeSecret,
    /// Value derives from a compile-time hint or proof witness.
    HintValue,
    /// Domain is bottom/unreachable (`|D| == 0`).
    EmptyDomain,
    /// Type/domain is unbounded or non-enumerable.
    NonFiniteDomain,
    /// Exact finite domain cardinality exceeds `config.max_finite_domain_cardinality`.
    CardinalityExceeded {
        /// Exact finite domain cardinality (saturated at `u64::MAX`).
        cardinality: u64,
        /// Configured deterministic cap.
        max_cardinality: usize,
    },
    /// Specialization work `|D| * body_work` exceeds remaining `StageLimits::work_limit`.
    WorkLimitExceeded {
        /// Estimated work units required.
        estimated_work: u64,
        /// Remaining available work headroom.
        remaining_work: u64,
    },
    /// Specialization memory exceeds remaining `StageLimits::mem_limit_bytes`.
    MemoryLimitExceeded {
        /// Estimated bytes required.
        estimated_bytes: usize,
        /// Remaining available memory headroom.
        remaining_bytes: usize,
    },
}

/// Recorded refusal witness for a dynamic candidate not admitted for Jones's Trick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrickRefusal {
    /// Enclosing function.
    pub func: FuncId,
    /// Dynamic value examined.
    pub value: ValueId,
    /// Consumer site.
    pub consumer: TrickConsumerKind,
    /// Deterministic reason for refusal.
    pub reason: TrickRefusalReason,
}

/// Aggregated result of Jones's Trick finite-domain admission over a module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TrickOutput {
    /// Admitted finite-domain specializations.
    pub admitted: Vec<FiniteDomainTrick>,
    /// Refused dynamic candidates with exact refusal reasons.
    pub refused: Vec<TrickRefusal>,
    /// Total work units charged to admitted specializations.
    pub work_used: u64,
    /// Total memory bytes charged to admitted specializations.
    pub bytes_used: usize,
}

/// Evaluates all static-benefiting dynamic consumers in `module` in deterministic
/// `NodeId` order and admits Jones's Trick specializations strictly within
/// security isolation bounds, `max_finite_domain_cardinality`, and `StageLimits(W, M)`.
#[must_use]
pub fn admit_finite_domain_tricks(
    module: &ZirModule,
    values: &[ValueBta],
    seeds: &BtaSeeds,
    interner: &Interner,
    config: BtaConfig,
    prior_work: u64,
    prior_bytes: usize,
) -> TrickOutput {
    let (region_owner, region_costs) = compute_region_owners_and_costs(module);
    let ctx = TrickEvalCtx {
        module,
        seeds,
        interner,
        config,
        prior_work,
        prior_bytes,
    };
    let mut out = TrickOutput::default();
    let mut cands = Vec::new();

    for (nid, node) in module.nodes.iter_enumerated() {
        cands.clear();
        collect_consumers(module, nid, node.kind, seeds, &region_costs, &mut cands);
        if cands.is_empty() {
            continue;
        }
        let func = region_owner
            .get(node.region.index())
            .copied()
            .unwrap_or(FuncId(u32::MAX));
        for &(val, consumer, body_work, body_bytes) in &cands {
            let Some(&vb) = values.get(val.index()) else {
                continue;
            };
            if !matches!(vb.bt, BindingTime::Dynamic) {
                continue;
            }
            evaluate_candidate(
                &ctx,
                TrickCandidate {
                    func,
                    val,
                    vb,
                    consumer,
                    body_work,
                    body_bytes,
                },
                &mut out,
            );
        }
    }
    out
}

struct TrickEvalCtx<'a> {
    module: &'a ZirModule,
    seeds: &'a BtaSeeds,
    interner: &'a Interner,
    config: BtaConfig,
    prior_work: u64,
    prior_bytes: usize,
}

struct TrickCandidate {
    func: FuncId,
    val: ValueId,
    vb: ValueBta,
    consumer: TrickConsumerKind,
    body_work: u64,
    body_bytes: usize,
}

fn evaluate_candidate(ctx: &TrickEvalCtx<'_>, cand: TrickCandidate, out: &mut TrickOutput) {
    if let Some(reason) = check_security_isolation(&cand, ctx.module, ctx.seeds) {
        push_refusal(out, &cand, reason);
        return;
    }
    let domain_values = match ctx.module.edge_fact(cand.val) {
        Some(ef) => {
            match extract_finite_domain(ef, ctx.interner, ctx.config.max_finite_domain_cardinality)
            {
                Ok(vals) => vals,
                Err(reason) => {
                    push_refusal(out, &cand, reason);
                    return;
                }
            }
        }
        None => {
            push_refusal(out, &cand, TrickRefusalReason::NonFiniteDomain);
            return;
        }
    };

    let card = domain_values.len();
    let val_bytes = domain_values.iter().fold(0usize, |acc, cv| {
        acc.saturating_add(const_val_mem_bytes(cv))
    });
    let est_work = (card as u64).saturating_mul(cand.body_work.max(1));
    let est_bytes = card
        .saturating_mul(cand.body_bytes.max(TRICK_CLONE_BASE_BYTES))
        .saturating_add(val_bytes);

    if let Some(reason) = check_trick_budget(ctx, out, est_work, est_bytes) {
        push_refusal(out, &cand, reason);
        return;
    }

    out.work_used = out.work_used.saturating_add(est_work);
    out.bytes_used = out.bytes_used.saturating_add(est_bytes);
    out.admitted.push(FiniteDomainTrick {
        func: cand.func,
        value: cand.val,
        consumer: cand.consumer,
        domain_values,
        estimated_work: est_work,
        estimated_bytes: est_bytes,
    });
}

fn push_refusal(out: &mut TrickOutput, cand: &TrickCandidate, reason: TrickRefusalReason) {
    out.refused.push(TrickRefusal {
        func: cand.func,
        value: cand.val,
        consumer: cand.consumer,
        reason,
    });
}

const fn check_trick_budget(
    ctx: &TrickEvalCtx<'_>,
    out: &TrickOutput,
    est_work: u64,
    est_bytes: usize,
) -> Option<TrickRefusalReason> {
    let rem_work = ctx
        .config
        .limits
        .work_limit
        .saturating_sub(ctx.prior_work.saturating_add(out.work_used));
    if est_work > rem_work {
        return Some(TrickRefusalReason::WorkLimitExceeded {
            estimated_work: est_work,
            remaining_work: rem_work,
        });
    }
    let rem_bytes = ctx
        .config
        .limits
        .mem_limit_bytes
        .saturating_sub(ctx.prior_bytes.saturating_add(out.bytes_used));
    if est_bytes > rem_bytes {
        return Some(TrickRefusalReason::MemoryLimitExceeded {
            estimated_bytes: est_bytes,
            remaining_bytes: rem_bytes,
        });
    }
    None
}

fn check_security_isolation(
    cand: &TrickCandidate,
    module: &ZirModule,
    seeds: &BtaSeeds,
) -> Option<TrickRefusalReason> {
    let targets_cs = matches!(
        cand.consumer,
        TrickConsumerKind::ApplyStaticParam { callee: Some(c), .. }
            if seeds.cryptosafe_funcs.contains(&c) || module.cryptosafe_funcs.contains(&c)
    );
    let in_cs =
        seeds.cryptosafe_funcs.contains(&cand.func) || module.cryptosafe_funcs.contains(&cand.func);
    if cand.vb.is_untrusted {
        Some(TrickRefusalReason::UntrustedTaint)
    } else if cand.vb.is_secret || in_cs || targets_cs {
        Some(TrickRefusalReason::CryptosafeSecret)
    } else if cand.vb.is_hint || cand.vb.is_proof {
        Some(TrickRefusalReason::HintValue)
    } else {
        None
    }
}

fn collect_consumers(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    seeds: &BtaSeeds,
    region_costs: &[(u64, usize)],
    out: &mut Vec<(ValueId, TrickConsumerKind, u64, usize)>,
) {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    match kind {
        NodeKind::Gamma { branches } => {
            let Some(&scrut) = ins.first() else { return };
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            let (mut bw, mut bm) = (1u64, TRICK_CLONE_BASE_BYTES);
            for &br in brs {
                if let Some(&(w, m)) = region_costs.get(br.index()) {
                    bw = bw.saturating_add(w);
                    bm = bm.saturating_add(m);
                }
            }
            let c = TrickConsumerKind::GammaScrutinee {
                node: nid,
                branch_count: brs.len(),
            };
            out.push((scrut, c, bw, bm));
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            let Some(mask) = seeds.spec_masks.get(&callee) else {
                return;
            };
            let body_rid = module.funcs.get(callee).map(|f| f.body);
            let (bw, bm) = body_rid
                .and_then(|r| region_costs.get(r.index()).copied())
                .unwrap_or((1, TRICK_CLONE_BASE_BYTES));
            for &slot in &mask.params {
                if let Some(&arg) = ins.get(slot) {
                    let c = TrickConsumerKind::ApplyStaticParam {
                        node: nid,
                        callee: Some(callee),
                        param_index: u32::try_from(slot).unwrap_or(u32::MAX),
                    };
                    out.push((arg, c, bw, bm));
                }
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => {
            if let Some(&callee_val) = ins.first() {
                let c = TrickConsumerKind::ApplyStaticParam {
                    node: nid,
                    callee: None,
                    param_index: 0,
                };
                out.push((callee_val, c, 2, TRICK_CLONE_BASE_BYTES));
            }
        }
        NodeKind::Prim(op) if is_dispatch_prim(op) => {
            for (idx, &arg) in ins.iter().enumerate() {
                if ins[..idx].contains(&arg) {
                    continue;
                }
                let c = TrickConsumerKind::PrimDispatch { node: nid, op };
                out.push((arg, c, 1, TRICK_CLONE_BASE_BYTES));
            }
        }
        _ => {}
    }
}

const fn is_dispatch_prim(op: PrimOp) -> bool {
    use PrimOp::{AtomIs, AtomTag, Eq, Ge, Gt, IsAnyAtom, Le, Lt, Ne};
    matches!(
        op,
        AtomIs(_) | AtomTag | IsAnyAtom | Eq | Ne | Lt | Le | Gt | Ge
    )
}

fn compute_region_owners_and_costs(module: &ZirModule) -> (Vec<FuncId>, Vec<(u64, usize)>) {
    let r_count = module.regions.len();
    let mut owners = vec![FuncId(u32::MAX); r_count];
    let mut costs: Vec<(u64, usize)> = module
        .regions
        .iter_enumerated()
        .map(|(_, reg)| {
            (
                (reg.nodes.len() as u64).max(1),
                reg.nodes
                    .len()
                    .saturating_mul(64)
                    .saturating_add(TRICK_CLONE_BASE_BYTES),
            )
        })
        .collect();
    let mut visited = vec![false; r_count];
    let mut stack: Vec<(RegionId, Option<RegionId>, FuncId, bool)> = Vec::new();
    let mut kids = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let bi = func.body.index();
        if bi < r_count && !visited[bi] {
            visited[bi] = true;
            stack.push((func.body, None, fid, false));
            drain_owner_cost_dfs(
                module,
                &mut stack,
                &mut visited,
                &mut owners,
                &mut costs,
                &mut kids,
            );
        }
    }
    (owners, costs)
}

fn drain_owner_cost_dfs(
    module: &ZirModule,
    stack: &mut Vec<(RegionId, Option<RegionId>, FuncId, bool)>,
    visited: &mut [bool],
    owners: &mut [FuncId],
    costs: &mut [(u64, usize)],
    kids: &mut Vec<RegionId>,
) {
    while let Some((cur, parent, fid, expanded)) = stack.pop() {
        if expanded {
            if let Some(p) = parent {
                let (cw, cb) = costs[cur.index()];
                costs[p.index()].0 = costs[p.index()].0.saturating_add(cw);
                costs[p.index()].1 = costs[p.index()].1.saturating_add(cb);
            }
            continue;
        }
        owners[cur.index()] = fid;
        stack.push((cur, parent, fid, true));
        if let Some(reg) = module.regions.get(cur) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    kids.clear();
                    push_child_regions(module, node.kind, kids);
                    for &c in kids.iter() {
                        if c.index() < visited.len() && !visited[c.index()] {
                            visited[c.index()] = true;
                            stack.push((c, Some(cur), fid, false));
                        }
                    }
                }
            }
        }
    }
}
