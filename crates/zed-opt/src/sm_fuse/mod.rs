//! Producer-Consumer State-Machine Product Co-Specialization (Law M4, UMP-5).
//!
//! Eliminates intermediate heap collections between stateful producer and
//! consumer loops (both intra-procedural and inter-procedural `consume(produce(x))`),
//! producing a single product `Theta` with zero intermediate heap allocation and
//! verifying every fusion step with the independent tiny-TCB certificate checker
//! [`zed_verify::verify_sm_fuse_cert`].

#![forbid(unsafe_code)]

mod emit;
mod emit_helpers;
mod emit_zir;
mod extract;
mod extract_consumer;
mod extract_producer;
mod product;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_cov;
#[cfg(test)]
mod tests_ext;
#[cfg(test)]
mod tests_neg;
#[cfg(test)]
mod tests_neg_extra;
#[cfg(test)]
mod tests_reversed_sc;

use zed_intern::Interner;
use zed_verify::{SmFuseCert, SmFuseCertSpec, build_sm_fuse_cert, verify_sm_fuse_cert};
use zed_zir::{FuncId, ZirModule, alpha_hash_module, validate_module};

use self::emit::{emit_fused_product, inline_direct_call_in_region};
use self::product::{find_inter_proc_candidate, find_intra_proc_candidate};

/// Default maximum callee ZIR nodes eligible for inter-procedural producer/consumer fusion.
pub const DEFAULT_SM_FUSE_MAX_CALLEE_NODES: usize = 256;
/// Default maximum combined state slots in the fused product `Theta`.
pub const DEFAULT_MAX_PRODUCT_STATE_VARS: usize = 16;
/// Default maximum `ArrayPush` emission sites per producer step.
pub const DEFAULT_MAX_EMISSION_SITES_PER_STEP: usize = 4;
/// Default maximum allowed module node growth multiplier (`1.5x`).
pub const DEFAULT_MAX_MODULE_GROWTH: f64 = 1.5;

/// Configuration budgets for [`fuse_state_machines`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SmFuseConfig {
    /// Master enable switch (`false` in `Off`/`Debug`, `true` in `Release`).
    pub enabled: bool,
    /// Maximum ZIR nodes in an inter-procedural producer or consumer callee.
    pub max_callee_nodes: usize,
    /// Maximum combined state slots `(S_A + S_B + [alive_B])` in the product loop.
    pub max_product_state_vars: usize,
    /// Maximum bounded emission sites (`ArrayPush`) inside one producer step.
    pub max_emission_sites_per_step: usize,
    /// Maximum total module node growth factor allowed per fusion step.
    pub max_module_growth: f64,
}

impl Default for SmFuseConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl SmFuseConfig {
    /// Returns a disabled configuration (used for `MiddleEndLevel::Off`/`Debug` and BEFORE benchmarks).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            max_callee_nodes: DEFAULT_SM_FUSE_MAX_CALLEE_NODES,
            max_product_state_vars: DEFAULT_MAX_PRODUCT_STATE_VARS,
            max_emission_sites_per_step: DEFAULT_MAX_EMISSION_SITES_PER_STEP,
            max_module_growth: DEFAULT_MAX_MODULE_GROWTH,
        }
    }

    /// Returns the default `MiddleEndLevel::Release` configuration.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_callee_nodes: DEFAULT_SM_FUSE_MAX_CALLEE_NODES,
            max_product_state_vars: DEFAULT_MAX_PRODUCT_STATE_VARS,
            max_emission_sites_per_step: DEFAULT_MAX_EMISSION_SITES_PER_STEP,
            max_module_growth: DEFAULT_MAX_MODULE_GROWTH,
        }
    }
}

/// Telemetry counters recorded by [`fuse_state_machines`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SmFuseStats {
    /// Number of intra-procedural producer-consumer pairs fused and certified.
    pub intra_proc_fusions: usize,
    /// Number of inter-procedural `consume(produce(x))` pipelines fused and certified.
    pub inter_proc_fusions: usize,
    /// Number of fused loops using sound early-exit short-circuiting.
    pub early_exit_short_circuits: usize,
    /// Number of speculative attempts atomically rolled back (growth, validation, or cert failure).
    pub rollbacks: usize,
}

impl SmFuseStats {
    /// Total certified state-machine fusions applied.
    #[must_use]
    pub const fn total_fusions(self) -> usize {
        self.intra_proc_fusions + self.inter_proc_fusions
    }
}

/// Output of [`fuse_state_machines`].
#[derive(Clone, Debug)]
pub struct SmFuseResult {
    /// Statistics across all functions in the module.
    pub stats: SmFuseStats,
    /// Independently verified [`SmFuseCert`] certificates for every applied fusion.
    pub certs: Vec<SmFuseCert>,
}

/// Runs Law M4 Producer-Consumer State-Machine Product Co-Specialization across `module`.
///
/// Every fusion step is validated with `validate_module` and independently certified
/// via [`zed_verify::verify_sm_fuse_cert`]; any failure atomically rolls back to the
/// pre-step module snapshot.
#[must_use]
pub fn fuse_state_machines(
    module: &mut ZirModule,
    interner: &Interner,
    config: &SmFuseConfig,
) -> SmFuseResult {
    let mut stats = SmFuseStats::default();
    let mut certs = Vec::new();
    if !config.enabled {
        return SmFuseResult { stats, certs };
    }

    let mut cached_nodes: Option<usize> = None;
    let func_ids: Vec<FuncId> = module.funcs.iter_enumerated().map(|(fid, _)| fid).collect();
    for fid in func_ids {
        // Phase 1: Intra-procedural state-machine pairs in `fid`.
        while try_fuse_intra_once(
            module,
            fid,
            interner,
            config,
            &mut cached_nodes,
            &mut stats,
            &mut certs,
        ) {}

        // Phase 2: Inter-procedural `consume(produce(x))` pipelines in `fid`.
        while try_fuse_inter_once(
            module,
            fid,
            interner,
            config,
            &mut cached_nodes,
            &mut stats,
            &mut certs,
        ) {}
    }

    SmFuseResult { stats, certs }
}

fn rollback(module: &mut ZirModule, snapshot: ZirModule, stats: &mut SmFuseStats) -> bool {
    *module = snapshot;
    stats.rollbacks += 1;
    false
}

fn emit_and_certify_candidate(
    module: &mut ZirModule,
    pre_snapshot: &ZirModule,
    pre_nodes: usize,
    pre_func_nodes: usize,
    cand: &product::ProductCandidate,
    interner: &Interner,
    config: &SmFuseConfig,
) -> Option<(SmFuseCert, usize)> {
    let pre_digest = alpha_hash_module(pre_snapshot, interner).ok()?;
    emit_fused_product(module, cand)?;
    let post_nodes = pre_nodes
        .saturating_sub(pre_func_nodes)
        .saturating_add(live_func_nodes(module, cand.func));
    if exceeds_growth_budget(pre_nodes, post_nodes, config.max_module_growth)
        || validate_module(module).is_err()
    {
        return None;
    }
    let post_digest = alpha_hash_module(module, interner).ok()?;
    let cert = build_sm_fuse_cert(SmFuseCertSpec {
        pre_module_digest: pre_digest,
        post_module_digest: post_digest,
        producer_loop_node: cand.producer.outer_node,
        consumer_loop_node: cand.consumer.outer_node,
        producer_state_arity: cand.producer.state_arity,
        consumer_state_arity: cand.consumer.state_arity,
        early_exit_short_circuit: cand.early_exit_short_circuit,
        producer_proved_total: cand.producer.proved_total,
    });
    verify_sm_fuse_cert(pre_snapshot, module, &cert, interner).ok()?;
    Some((cert, post_nodes))
}

fn try_fuse_intra_once(
    module: &mut ZirModule,
    fid: FuncId,
    interner: &Interner,
    config: &SmFuseConfig,
    cached_nodes: &mut Option<usize>,
    stats: &mut SmFuseStats,
    certs: &mut Vec<SmFuseCert>,
) -> bool {
    let Some(cand) = find_intra_proc_candidate(module, fid, config) else {
        return false;
    };
    let pre_nodes = cached_live_nodes(module, cached_nodes);
    let pre_func_nodes = live_func_nodes(module, fid);
    let snapshot = module.clone();
    let Some((cert, post_nodes)) = emit_and_certify_candidate(
        module,
        &snapshot,
        pre_nodes,
        pre_func_nodes,
        &cand,
        interner,
        config,
    ) else {
        return rollback(module, snapshot, stats);
    };
    *cached_nodes = Some(post_nodes);
    stats.intra_proc_fusions += 1;
    if cand.early_exit_short_circuit {
        stats.early_exit_short_circuits += 1;
    }
    certs.push(cert);
    true
}

fn try_fuse_inter_once(
    module: &mut ZirModule,
    fid: FuncId,
    interner: &Interner,
    config: &SmFuseConfig,
    cached_nodes: &mut Option<usize>,
    stats: &mut SmFuseStats,
    certs: &mut Vec<SmFuseCert>,
) -> bool {
    let Some(icand) = find_inter_proc_candidate(module, fid, config) else {
        return false;
    };
    if !inter_candidate_has_sm_loops(module, icand) {
        return false;
    }
    let snapshot = module.clone();
    if !inline_inter_calls(module, icand) {
        return rollback(module, snapshot, stats);
    }
    crate::inline_small_clone::commit_inlined_module(module);
    let Some(cand) = find_intra_proc_candidate(module, fid, config) else {
        return rollback(module, snapshot, stats);
    };
    let pre_nodes = cached_live_nodes(&snapshot, cached_nodes);
    let pre_func_nodes = live_func_nodes(&snapshot, fid);
    let inlined_pre = module.clone();
    let Some((cert, post_nodes)) = emit_and_certify_candidate(
        module,
        &inlined_pre,
        pre_nodes,
        pre_func_nodes,
        &cand,
        interner,
        config,
    ) else {
        return rollback(module, snapshot, stats);
    };
    *cached_nodes = Some(post_nodes);
    stats.inter_proc_fusions += 1;
    if cand.early_exit_short_circuit {
        stats.early_exit_short_circuits += 1;
    }
    certs.push(cert);
    true
}

const MIN_GROWTH_BASELINE_NODES: usize = 16;

fn exceeds_growth_budget(pre_nodes: usize, post_nodes: usize, max_growth: f64) -> bool {
    let base = pre_nodes.max(MIN_GROWTH_BASELINE_NODES) as f64;
    (post_nodes as f64) > base * max_growth
}

fn cached_live_nodes(module: &ZirModule, cache: &mut Option<usize>) -> usize {
    *cache.get_or_insert_with(|| live_module_nodes(module))
}

fn live_func_nodes(module: &ZirModule, fid: FuncId) -> usize {
    let mut total = 0usize;
    let mut stack: Vec<zed_zir::RegionId> =
        module.funcs.get(fid).map(|f| f.body).into_iter().collect();
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).into_iter() {
            total += reg.nodes.len();
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                crate::inline_small_clone::push_child_regions(module, n.kind, &mut stack);
            }
        }
    }
    total
}

fn live_module_nodes(module: &ZirModule) -> usize {
    module
        .funcs
        .iter_enumerated()
        .map(|(fid, _)| live_func_nodes(module, fid))
        .sum()
}

fn func_contains_theta(module: &ZirModule, fid: FuncId) -> bool {
    let mut stack: Vec<zed_zir::RegionId> =
        module.funcs.get(fid).map(|f| f.body).into_iter().collect();
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).into_iter() {
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                if matches!(n.kind, zed_zir::NodeKind::Theta { .. }) {
                    return true;
                }
                crate::inline_small_clone::push_child_regions(module, n.kind, &mut stack);
            }
        }
    }
    false
}

fn inter_candidate_has_sm_loops(module: &ZirModule, icand: product::InterProcCandidate) -> bool {
    let prod_ok = icand
        .prod_call
        .is_none_or(|(_, pf)| func_contains_theta(module, pf));
    let cons_ok = icand
        .cons_call
        .is_none_or(|(_, cf)| func_contains_theta(module, cf));
    let caller_ok = (icand.prod_call.is_some() && icand.cons_call.is_some())
        || func_contains_theta(module, icand.caller);
    prod_ok && cons_ok && caller_ok
}

fn inline_inter_calls(module: &mut ZirModule, icand: product::InterProcCandidate) -> bool {
    if let Some((cnid, cf)) = icand.cons_call
        && inline_direct_call_in_region(module, icand.caller, icand.region, cnid, cf).is_none()
    {
        return false;
    }
    if let Some((pnid, pf)) = icand.prod_call
        && inline_direct_call_in_region(module, icand.caller, icand.region, pnid, pf).is_none()
    {
        return false;
    }
    true
}
