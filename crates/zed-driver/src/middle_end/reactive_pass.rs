//! Production middle-end wiring for `R9-01c/reactive-engine` and
//! `R9-01c/retained-ports` (`design/05-07 §§2–8`).
//!
//! Connects:
//! 1. `zed_stage::reactive::plan_reactivity` (`ChangeStratum` `O(V + E)` hot-path
//!    partitioner + 4-axis `ReactivityProfile` fold/LUT/hoist/memo solver),
//! 2. `zed_opt::hoist::hoist_invariant_subgraphs` (trap-safe `InitOnce` /
//!    `LoopInvariant` RVSDG hoisting with `validate_module` + Perceus RC re-plan),
//! 3. `zed_rt::retained_port::plan_port_retention` (Rule-6 resource-bounded
//!    cross-port retention knapsack admission), and
//! 4. Explainable `Severity::Remark` diagnostics surfaced under `--remarks=opt`
//!    and `--remarks=reactive`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::OptError;
use zed_opt::hoist::{
    HoistDirective, HoistKind, HoistPlan, HoistReport, hoist_invariant_subgraphs,
};
use zed_rt::retained_port::{
    PortId, PortRetentionPlan, PortRetentionProfile, PortSafety, PortSiteCandidate, PortStratum,
    SiteId, plan_port_retention,
};
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityPlan, ReactivityProfile, ReactivityProfileKind,
    WaveRootSpec, plan_reactivity,
};
use zed_zir::{
    FuncId, ModuleRcPlan, NodeId, NodeKind, PortOp, RegionId, RegionKind, ValueOrigin, ZirModule,
    validate_module,
};

pub use super::reactive_remarks::{reactive_stats_to_diag_docs, render_reactive_explain_table};
use crate::DriverError;
use crate::oracle_opt::plan_and_verify_opt_rc;

/// Copyable summary counters attached to [`crate::middle_end::MiddleEndReport`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReactivePassStats {
    /// Nodes inside the forward hot-path transitive closure `Reach+(R_wave)`.
    pub hot_path_nodes: usize,
    /// Nodes hoisted out of loops (`InitOnce` + `LoopInvariant`).
    pub hoisted_nodes: usize,
    /// Nodes lowered to Rule-2 compile-time static LUTs (`EmitStaticLut`).
    pub static_luts: usize,
    /// Nodes admitted as Rule-4 bounded `@reactive` memo checkpoints.
    pub memo_checkpoints: usize,
    /// Cross-port call sites admitted by Rule-6 knapsack to retained-port mode.
    pub retained_ports_admitted: usize,
    /// Fallible invariant nodes safely kept lazy-guarded inside unproven 0-trip loops.
    pub lazy_guarded_nodes: usize,
    /// Hoist directives refused fail-closed for safety, secrecy, or loop variance.
    pub hoist_refusals: usize,
}

impl ReactivePassStats {
    /// Returns `true` when at least one optimization action worth surfacing in
    /// `--remarks=opt` or `--remarks=reactive` occurred.
    #[must_use]
    pub const fn has_remarks(self) -> bool {
        self.hoisted_nodes > 0
            || self.static_luts > 0
            || self.memo_checkpoints > 0
            || self.retained_ports_admitted > 0
    }
}

/// Complete output of running the wired reactive + hoisting + retained-port middle-end pass.
#[derive(Clone, Debug)]
pub struct ReactivePassOutput {
    /// Rewritten ZIR module and re-planned Perceus RC plan if hoisting moved `>= 1` node.
    pub rewritten: Option<(ZirModule, ModuleRcPlan)>,
    /// Five-tier `ChangeStratum` + four-axis `ReactivityProfile` placement plan.
    pub reactivity_plan: ReactivityPlan,
    /// Trap-safe RVSDG hoisting report (`None` when zero hoist directives applied).
    pub hoist_report: Option<HoistReport>,
    /// Rule-6 cross-port `RetainedPort` resource-bounded admission plan.
    pub port_plan: PortRetentionPlan,
    /// Compact summary counters for `MiddleEndReport` and `--remarks=opt`.
    pub stats: ReactivePassStats,
}

/// Exact bijection from compiler `ChangeStratum` to layer-1 runtime `PortStratum`.
#[inline]
#[must_use]
pub const fn change_to_port_stratum(s: ChangeStratum) -> PortStratum {
    match s {
        ChangeStratum::Static => PortStratum::Static,
        ChangeStratum::InitOnce => PortStratum::InitOnce,
        ChangeStratum::LoopInvariant(d) => PortStratum::LoopInvariant(d),
        ChangeStratum::WaveReactive(d) => PortStratum::WaveReactive(d),
        ChangeStratum::HotTransient => PortStratum::HotTransient,
    }
}

/// Maps a [`ReactivityProfile`] onto the matching [`PortRetentionProfile`] preset.
#[must_use]
pub fn port_profile_for_reactivity(profile: ReactivityProfile) -> PortRetentionProfile {
    match profile.kind {
        ReactivityProfileKind::Tiny => PortRetentionProfile::tiny(),
        ReactivityProfileKind::Balanced => PortRetentionProfile::balanced(),
        ReactivityProfileKind::Throughput => PortRetentionProfile::throughput(),
        ReactivityProfileKind::Playground => PortRetentionProfile::playground(),
        ReactivityProfileKind::Custom => PortRetentionProfile::custom(
            profile.memo_budget_bytes.max(1_024),
            profile.mem_weight,
            profile.max_untrusted_entries,
        ),
    }
}

/// Derives a conservative default [`WaveRootSpec`] from `module` metadata in `O(V + E)` time,
/// marking all `@cryptosafe` functions as secret and all `PortCall` sites as impure.
#[must_use]
pub fn build_default_wave_spec(module: &ZirModule) -> WaveRootSpec {
    let mut spec = WaveRootSpec::default();
    if !module.cryptosafe_funcs.is_empty() {
        mark_cryptosafe_nodes(module, &module.cryptosafe_funcs, &mut spec);
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::PortCall { .. }) {
            spec.impure_nodes.insert(nid);
        }
    }
    spec
}

fn mark_cryptosafe_nodes(module: &ZirModule, funcs: &[FuncId], spec: &mut WaveRootSpec) {
    let mut work: Vec<RegionId> = Vec::with_capacity(funcs.len());
    for &fid in funcs {
        if let Some(fdef) = module.funcs.get(fid) {
            work.push(fdef.body);
        }
    }
    let mut visited = vec![false; module.regions.len()];
    while let Some(rid) = work.pop() {
        let Some(seen) = visited.get_mut(rid.0 as usize) else {
            continue;
        };
        if *seen {
            continue;
        }
        *seen = true;
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            spec.secret_nodes.insert(nid);
            if let Some(node) = module.nodes.get(nid) {
                push_child_regions(module, node.kind, &mut work);
            }
        }
    }
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, work: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => work.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            work.push(body);
            work.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler),
            );
            work.extend(default_arm);
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

/// Runs `ChangeStratum` analysis, 4-axis `ReactivityProfile` placement, trap-safe
/// RVSDG hoisting (with full `validate_module` + Perceus RC verification), and
/// Rule-6 cross-port `RetainedPort` admission over `module` in `<= O(V + E + |M| log |M|)`.
pub fn run_reactive_middle_end_pass(
    module: &ZirModule,
    interner: &Interner,
    explicit_spec: Option<&WaveRootSpec>,
    profile: ReactivityProfile,
    port_profile: PortRetentionProfile,
    extra_port_candidates: &[PortSiteCandidate],
) -> Result<ReactivePassOutput, DriverError> {
    let default_spec;
    let spec = match explicit_spec {
        Some(s) => s,
        None => {
            default_spec = build_default_wave_spec(module);
            &default_spec
        }
    };
    let reactivity_plan = match plan_reactivity(module, spec, &profile) {
        Ok(p) => p,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "reactive staging plan failed: {e}"
            )));
        }
    };

    let mut static_luts = 0usize;
    let mut memo_checkpoints = 0usize;
    for &act in &reactivity_plan.node_actions {
        match act {
            ReactiveAction::EmitStaticLut { .. } => static_luts += 1,
            ReactiveAction::MemoCheckpoint { .. } => memo_checkpoints += 1,
            ReactiveAction::FoldStatic
            | ReactiveAction::HoistInitOnce
            | ReactiveAction::HoistLoopInvariant { .. }
            | ReactiveAction::InlineRecompute => {}
        }
    }

    let (rewritten, hoist_report) = apply_reactive_hoists(module, &reactivity_plan, spec)?;

    let mut candidates = extract_port_site_candidates(module, &reactivity_plan, spec, interner);
    candidates.extend_from_slice(extra_port_candidates);
    let port_plan = plan_port_retention(&candidates, port_profile);

    let (hoisted_nodes, lazy_guarded_nodes, hoist_refusals) =
        hoist_report.as_ref().map_or((0, 0, 0), |r| {
            (
                r.hoisted_init_once + r.hoisted_loop_invariant,
                r.lazy_guarded_nodes.len(),
                r.refused_unsafe_count,
            )
        });
    let stats = ReactivePassStats {
        hot_path_nodes: reactivity_plan.hot_path_nodes.len(),
        hoisted_nodes,
        static_luts,
        memo_checkpoints,
        retained_ports_admitted: port_plan.retained_site_count,
        lazy_guarded_nodes,
        hoist_refusals,
    };

    Ok(ReactivePassOutput {
        rewritten,
        reactivity_plan,
        hoist_report,
        port_plan,
        stats,
    })
}

type ReactiveHoistOutcome = (Option<(ZirModule, ModuleRcPlan)>, Option<HoistReport>);

fn apply_reactive_hoists(
    module: &ZirModule,
    plan: &ReactivityPlan,
    spec: &WaveRootSpec,
) -> Result<ReactiveHoistOutcome, DriverError> {
    let hoist_plan = build_hoist_plan(module, plan, spec);
    if hoist_plan.directives.is_empty() {
        return Ok((None, None));
    }
    let outcome = match hoist_invariant_subgraphs(module, &hoist_plan) {
        Ok(v) => v,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "reactive hoist pass failed: {e}"
            )));
        }
    };
    let rep = outcome.report;
    let next = if rep.witnesses.is_empty() {
        None
    } else {
        let mut hoisted_mod = outcome.module;
        validate_module(&hoisted_mod).map_err(OptError::from)?;
        let hoisted_rc = plan_and_verify_opt_rc(&mut hoisted_mod)?;
        Some((hoisted_mod, hoisted_rc))
    };
    Ok((next, Some(rep)))
}

fn build_hoist_plan(module: &ZirModule, plan: &ReactivityPlan, spec: &WaveRootSpec) -> HoistPlan {
    let mut primary_hoists = Vec::new();
    let mut queued = vec![false; module.nodes.len()];
    for (nid, node) in module.nodes.iter_enumerated() {
        let idx = nid.0 as usize;
        if module
            .regions
            .get(node.region)
            .is_none_or(|r| r.kind != RegionKind::ThetaBody)
        {
            continue;
        }
        let kind = match plan.node_actions[idx] {
            ReactiveAction::HoistInitOnce => Some(HoistKind::InitOnce),
            ReactiveAction::HoistLoopInvariant {
                target_depth,
                lazy_guarded,
            } => Some(HoistKind::LoopInvariant {
                target_depth,
                lazy_guarded,
            }),
            ReactiveAction::FoldStatic
            | ReactiveAction::EmitStaticLut { .. }
            | ReactiveAction::MemoCheckpoint { .. }
            | ReactiveAction::InlineRecompute => None,
        };
        if let Some(hk) = kind {
            queued[idx] = true;
            primary_hoists.push((nid, hk));
        }
    }
    let support = collect_hoist_support_nodes(module, plan, &primary_hoists, &mut queued);
    let mut directives = Vec::with_capacity(support.len() + primary_hoists.len());
    for src in support {
        directives.push(HoistDirective {
            node: src,
            kind: HoistKind::InitOnce,
        });
    }
    for (nid, kind) in primary_hoists {
        directives.push(HoistDirective { node: nid, kind });
    }
    let known_non_zero_trip_loops = spec
        .loop_min_trips
        .iter()
        .filter_map(|(&nid, &t)| (t >= 1).then_some(nid))
        .collect();
    HoistPlan {
        directives,
        known_non_zero_trip_loops,
        discharged_fallible_nodes: spec.discharged_fallible_nodes.clone(),
        secret_nodes: spec.secret_nodes.clone(),
        impure_nodes: spec.impure_nodes.clone(),
    }
}

fn collect_hoist_support_nodes(
    module: &ZirModule,
    plan: &ReactivityPlan,
    primary_hoists: &[(NodeId, HoistKind)],
    queued: &mut [bool],
) -> Vec<NodeId> {
    let mut stack: Vec<NodeId> = primary_hoists.iter().map(|&(n, _)| n).collect();
    let mut support_nodes = Vec::new();
    while let Some(cur) = stack.pop() {
        let Some(cur_node) = module.nodes.get(cur) else {
            continue;
        };
        for &inp in module.node_inputs(cur).unwrap_or(&[]) {
            let Some(vdef) = module.values.get(inp) else {
                continue;
            };
            if vdef.region != cur_node.region {
                continue;
            }
            if let ValueOrigin::NodeOutput { node: src, .. } = vdef.origin {
                let sidx = src.0 as usize;
                if !queued[sidx]
                    && plan.node_actions[sidx] == ReactiveAction::FoldStatic
                    && module
                        .nodes
                        .get(src)
                        .is_some_and(|n| matches!(n.kind, NodeKind::Const(_) | NodeKind::Prim(_)))
                {
                    queued[sidx] = true;
                    support_nodes.push(src);
                    stack.push(src);
                }
            }
        }
    }
    support_nodes
}

/// Extracts Rule-6 [`PortSiteCandidate`]s from all `NodeKind::PortCall` nodes in `module`.
#[must_use]
pub fn extract_port_site_candidates(
    module: &ZirModule,
    plan: &ReactivityPlan,
    spec: &WaveRootSpec,
    interner: &Interner,
) -> Vec<PortSiteCandidate> {
    let mut out = Vec::new();
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::PortCall { port, op } = node.kind else {
            continue;
        };
        let port_name = interner.resolve(port).unwrap_or("");
        let adapter_verified =
            matches!(port_name, "dom" | "gpu" | "sql") || port_name.starts_with("retained_");
        let safety = if spec.in_cryptosafe || spec.secret_nodes.contains(&nid) {
            PortSafety::SecretOrCryptosafe
        } else if spec.untrusted_nodes.contains(&nid) {
            PortSafety::Untrusted
        } else {
            PortSafety::Clean
        };
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let payload = if inputs.len() > 1 {
            &inputs[1..]
        } else {
            inputs
        };
        let (static_stratum, dynamic_stratum, hot_stratum) =
            classify_port_payload_strata(payload, &plan.value_strata);
        let cost_immediate = match op {
            PortOp::Read => 240,
            PortOp::Push => 420,
            PortOp::Sync => 600,
        };
        out.push(PortSiteCandidate {
            site_id: SiteId(nid.0),
            port_id: PortId(port.0),
            adapter_verified,
            static_stratum,
            dynamic_stratum,
            hot_stratum,
            safety,
            expected_waves: plan.profile.expected_waves.max(16),
            change_prob_ppm: 250_000,
            cost_immediate,
            cost_retain: 300,
            cost_patch: 24,
            cost_invoke: 12,
            resource_cost: 64,
        });
    }
    out
}

fn classify_port_payload_strata(
    payload: &[zed_zir::ValueId],
    value_strata: &[ChangeStratum],
) -> (PortStratum, PortStratum, PortStratum) {
    if payload.is_empty() {
        return (
            PortStratum::HotTransient,
            PortStratum::HotTransient,
            PortStratum::HotTransient,
        );
    }
    let (mut min_s, mut max_s) = (PortStratum::HotTransient, PortStratum::Static);
    for &vid in payload {
        let ps = value_strata
            .get(vid.0 as usize)
            .copied()
            .map_or(PortStratum::HotTransient, change_to_port_stratum);
        min_s = min_s.min(ps);
        max_s = max_s.max(ps);
    }
    let dyn_s = if payload.len() == 1 {
        PortStratum::WaveReactive(0)
    } else {
        max_s
    };
    (min_s, dyn_s, PortStratum::HotTransient)
}

#[cfg(test)]
#[path = "reactive_pass_tests.rs"]
mod tests;
