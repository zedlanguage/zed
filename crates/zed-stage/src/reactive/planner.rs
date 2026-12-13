//! Five closed-form placement admission rules (`design/05-07 §4`) over the
//! static variability lattice, enforcing all four resource axes and hard
//! security/trap-safety ceilings.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{Node, NodeId, NodeKind, RegionId, ZirModule};

use super::cost::{
    MAX_FINITE_LUT_CARD, estimate_code_bytes, estimate_domain_card, estimate_value_bytes,
    is_fallible_node,
};
use super::hash::compute_plan_digest;
use super::lattice::{LatticeAnalysis, analyze_lattice};
use super::memo_plan::{MemoCandidate, admit_memo_knapsack, mk_remark, stage_memo_candidate};
use super::model::{
    ChangeStratum, ReactiveAction, ReactivePlanError, ReactiveReason, ReactiveRemark,
    ReactivityPlan, ReactivityProfile, WaveRootSpec,
};

const W_FOLD_MAX: u64 = 1_024;
const C_CONST_LOAD: u64 = 1;
const C_LUT_INDEX: u64 = 4;
const C_SLOT_SPILL: u64 = 12;

struct BudgetState {
    compile_work_used: u64,
    lut_bytes_used: u64,
    memo_bytes_used: u64,
}

/// Computes the deterministic [`ReactivityPlan`] for `module` under `spec` and `profile`
/// in strictly iterative `O(V + E + |M| log |M|)` time (`design/05-07 §§2–5`).
pub fn plan_reactivity(
    module: &ZirModule,
    spec: &WaveRootSpec,
    profile: &ReactivityProfile,
) -> Result<ReactivityPlan, ReactivePlanError> {
    let lat = analyze_lattice(module, spec)?;
    let n_len = module.nodes.len();
    let mut actions = vec![ReactiveAction::InlineRecompute; n_len];
    let mut remarks: Vec<ReactiveRemark> = Vec::with_capacity(n_len);
    let mut budgets = BudgetState {
        compile_work_used: 0,
        lut_bytes_used: 0,
        memo_bytes_used: 0,
    };
    let mut memo_candidates: Vec<MemoCandidate> = Vec::new();
    let has_wave_roots = !spec.wave_values.is_empty();

    for (nid, &node) in module.nodes.iter_enumerated() {
        let idx = nid.index();
        let stratum = lat.node_strata[idx];
        let remark = decide_rules_1_to_3_or_stage_memo(
            module,
            nid,
            node,
            stratum,
            &lat,
            spec,
            profile,
            has_wave_roots,
            &mut budgets,
            &mut memo_candidates,
        );
        actions[idx] = remark.action;
        remarks.push(remark);
    }

    admit_memo_knapsack(
        profile,
        &mut budgets.memo_bytes_used,
        &mut memo_candidates,
        &mut actions,
        &mut remarks,
    );

    let mut hot_path_nodes = Vec::new();
    for (idx, &stratum) in lat.node_strata.iter().enumerate() {
        if stratum.is_hot_path(spec.wave_depth) {
            hot_path_nodes.push(NodeId(idx as u32));
        }
    }

    let plan_digest = compute_plan_digest(
        profile,
        &lat.node_strata,
        &actions,
        &remarks,
        budgets.compile_work_used,
        budgets.lut_bytes_used,
        budgets.memo_bytes_used,
    );

    Ok(ReactivityPlan {
        profile: *profile,
        node_strata: lat.node_strata,
        value_strata: lat.value_strata,
        node_actions: actions,
        hot_path_nodes,
        remarks,
        compile_work_used: budgets.compile_work_used,
        lut_bytes_used: budgets.lut_bytes_used,
        memo_bytes_used: budgets.memo_bytes_used,
        plan_digest,
    })
}

fn check_axis4_ceilings(
    nid: NodeId,
    kind: NodeKind,
    stratum: ChangeStratum,
    lat: &LatticeAnalysis,
) -> Option<ReactiveRemark> {
    let idx = nid.index();
    let reason = if lat.node_secret[idx] {
        Some(ReactiveReason::SecretOrCryptosafeCeiling)
    } else if lat.node_impure[idx] {
        Some(ReactiveReason::ImpureEffectCeiling)
    } else if !matches!(
        kind,
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::Apply { .. }
    ) {
        Some(ReactiveReason::StructuralControlNode)
    } else {
        None
    };
    reason.map(|r| mk_remark(nid, stratum, ReactiveAction::InlineRecompute, 0, 0, r))
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates Axis 4 safety ceilings and Rules 1-3 before staging Rule-4 memo candidates"
)]
fn decide_rules_1_to_3_or_stage_memo(
    module: &ZirModule,
    nid: NodeId,
    node: Node,
    stratum: ChangeStratum,
    lat: &LatticeAnalysis,
    spec: &WaveRootSpec,
    profile: &ReactivityProfile,
    has_wave_roots: bool,
    budgets: &mut BudgetState,
    memo_candidates: &mut Vec<MemoCandidate>,
) -> ReactiveRemark {
    if let Some(ceiling) = check_axis4_ceilings(nid, node.kind, stratum, lat) {
        return ceiling;
    }

    let c_eval = lat.node_costs[nid.index()];
    let s_val = estimate_value_bytes(module, nid);
    let s_code = estimate_code_bytes(node.kind);

    let is_untrusted = lat.node_untrusted[nid.index()];
    if stratum == ChangeStratum::Static {
        if is_untrusted && profile.max_untrusted_entries == 0 {
            return mk_remark(
                nid,
                stratum,
                ReactiveAction::InlineRecompute,
                0,
                0,
                ReactiveReason::MemoBudgetExhausted,
            );
        }
        return evaluate_static_node(nid, c_eval, s_val, s_code, profile, budgets);
    }
    if let Some(lut_rem) = try_finite_domain_lut(
        module,
        nid,
        stratum,
        c_eval,
        s_val,
        is_untrusted,
        spec,
        profile,
        budgets,
    ) {
        return lut_rem;
    }

    let node_depth = lat.region_loop_depth[node.region.index()];
    let eligible_init_once =
        stratum == ChangeStratum::InitOnce && (node_depth > 0 || has_wave_roots);
    let eligible_loop_inv = matches!(stratum, ChangeStratum::LoopInvariant(d) if d < node_depth);
    if eligible_init_once || eligible_loop_inv {
        return evaluate_hoist_rule(
            nid, node, stratum, node_depth, c_eval, s_val, lat, spec, profile,
        );
    }

    if stratum.is_hot_path(spec.wave_depth) {
        return stage_memo_candidate(
            module,
            nid,
            stratum,
            c_eval,
            s_val,
            lat,
            spec,
            profile,
            memo_candidates,
        );
    }

    mk_remark(
        nid,
        stratum,
        ReactiveAction::InlineRecompute,
        0,
        0,
        ReactiveReason::BelowMemoComputeFloor,
    )
}

fn evaluate_static_node(
    nid: NodeId,
    c_eval: u64,
    s_val: u64,
    s_code: u64,
    profile: &ReactivityProfile,
    budgets: &mut BudgetState,
) -> ReactiveRemark {
    if c_eval <= W_FOLD_MAX && s_val <= s_code {
        let saved = profile
            .expected_runs
            .max(1)
            .saturating_mul(c_eval.saturating_sub(C_CONST_LOAD));
        return mk_remark(
            nid,
            ChangeStratum::Static,
            ReactiveAction::FoldStatic,
            saved,
            0,
            ReactiveReason::StaticFoldProfitable,
        );
    }
    let extra_bytes = s_val.saturating_sub(s_code);
    let rem_work = profile
        .compile_work_budget
        .saturating_sub(budgets.compile_work_used);
    let rem_lut = profile
        .lut_code_budget_bytes
        .saturating_sub(budgets.lut_bytes_used);
    if c_eval > rem_work || s_val > rem_lut {
        return mk_remark(
            nid,
            ChangeStratum::Static,
            ReactiveAction::InlineRecompute,
            0,
            0,
            ReactiveReason::CompileOrLutBudgetExhausted,
        );
    }
    let benefit = profile
        .expected_runs
        .saturating_mul(c_eval.saturating_sub(C_CONST_LOAD));
    let cost = profile
        .compile_weight
        .saturating_mul(c_eval)
        .saturating_add(profile.code_size_weight.saturating_mul(extra_bytes));
    if benefit > cost {
        budgets.compile_work_used = budgets.compile_work_used.saturating_add(c_eval);
        budgets.lut_bytes_used = budgets.lut_bytes_used.saturating_add(s_val);
        mk_remark(
            nid,
            ChangeStratum::Static,
            ReactiveAction::EmitStaticLut {
                entries: 1,
                table_bytes: s_val,
            },
            benefit.saturating_sub(cost),
            s_val,
            ReactiveReason::StaticLutProfitable,
        )
    } else {
        mk_remark(
            nid,
            ChangeStratum::Static,
            ReactiveAction::InlineRecompute,
            0,
            0,
            ReactiveReason::CompileOrLutBudgetExhausted,
        )
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates Rule 2B finite-domain static LUT emission against compile and code-size budgets"
)]
fn try_finite_domain_lut(
    module: &ZirModule,
    nid: NodeId,
    stratum: ChangeStratum,
    c_eval: u64,
    s_val: u64,
    is_untrusted: bool,
    spec: &WaveRootSpec,
    profile: &ReactivityProfile,
    budgets: &mut BudgetState,
) -> Option<ReactiveRemark> {
    let card = estimate_domain_card(module, nid, spec)?;
    if card <= 1 || card > MAX_FINITE_LUT_CARD {
        return None;
    }
    if is_untrusted
        && (profile.max_untrusted_entries == 0 || card > profile.max_untrusted_entries as u64)
    {
        return None;
    }
    let s_lut = card.saturating_mul(s_val);
    let work_need = card.saturating_mul(c_eval);
    let rem_work = profile
        .compile_work_budget
        .saturating_sub(budgets.compile_work_used);
    let rem_lut = profile
        .lut_code_budget_bytes
        .saturating_sub(budgets.lut_bytes_used);
    if s_lut > rem_lut || work_need > rem_work {
        return None;
    }
    let benefit = profile
        .expected_runs
        .saturating_mul(c_eval.saturating_sub(C_LUT_INDEX));
    let cost = profile.code_size_weight.saturating_mul(s_lut);
    if benefit > cost {
        budgets.compile_work_used = budgets.compile_work_used.saturating_add(work_need);
        budgets.lut_bytes_used = budgets.lut_bytes_used.saturating_add(s_lut);
        Some(mk_remark(
            nid,
            stratum,
            ReactiveAction::EmitStaticLut {
                entries: card,
                table_bytes: s_lut,
            },
            benefit.saturating_sub(cost),
            s_lut,
            ReactiveReason::StaticLutProfitable,
        ))
    } else {
        None
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates Rule 3 trap-safe and memory-bounded InitOnce and LoopInvariant hoisting"
)]
fn evaluate_hoist_rule(
    nid: NodeId,
    node: Node,
    stratum: ChangeStratum,
    node_depth: u16,
    c_eval: u64,
    s_val: u64,
    lat: &LatticeAnalysis,
    spec: &WaveRootSpec,
    profile: &ReactivityProfile,
) -> ReactiveRemark {
    let rid = node.region;
    let eff_stratum = if stratum == ChangeStratum::InitOnce
        && node_depth > 0
        && crosses_conditional(rid, stratum, lat)
        && !crosses_conditional(rid, ChangeStratum::LoopInvariant(0), lat)
    {
        ChangeStratum::LoopInvariant(0)
    } else {
        stratum
    };
    if crosses_conditional(rid, eff_stratum, lat) {
        return mk_remark(
            nid,
            stratum,
            ReactiveAction::InlineRecompute,
            0,
            0,
            ReactiveReason::FallibleZeroTripRefused,
        );
    }
    let target_depth = match eff_stratum {
        ChangeStratum::LoopInvariant(d) => d,
        _ => 0,
    };
    let t_min = min_crossed_loop_trips(rid, target_depth, lat, spec);
    let fallible = is_fallible_node(node.kind) && !spec.discharged_fallible_nodes.contains(&nid);
    let lazy_guarded = fallible && node_depth > 0 && t_min == 0;

    let reuse_mult = if eff_stratum == ChangeStratum::InitOnce {
        profile.expected_waves.max(t_min).max(2).saturating_sub(1)
    } else {
        t_min.saturating_sub(1).max(1)
    };
    let saved = reuse_mult.saturating_mul(c_eval);
    if s_val > 32 {
        let mem_cost = C_SLOT_SPILL.saturating_add(profile.mem_weight.saturating_mul(s_val));
        if saved <= mem_cost {
            return mk_remark(
                nid,
                stratum,
                ReactiveAction::InlineRecompute,
                0,
                0,
                ReactiveReason::HoistMemoryCostTooHigh,
            );
        }
    }

    emit_hoist_remark(nid, eff_stratum, lazy_guarded, saved, s_val)
}

fn crosses_conditional(rid: RegionId, stratum: ChangeStratum, lat: &LatticeAnalysis) -> bool {
    let stop_depth = match stratum {
        ChangeStratum::LoopInvariant(d) => Some(d),
        _ => None,
    };
    let mut cur = Some(rid);
    while let Some(r) = cur {
        if let Some(d) = stop_depth
            && lat.region_loop_depth[r.index()] <= d
        {
            break;
        }
        if lat.region_in_cond[r.index()] {
            return true;
        }
        cur = lat.region_parent[r.index()];
    }
    false
}

fn min_crossed_loop_trips(
    rid: RegionId,
    target_depth: u16,
    lat: &LatticeAnalysis,
    spec: &WaveRootSpec,
) -> u64 {
    let mut cur = Some(rid);
    let mut min_trips = u64::MAX;
    while let Some(r) = cur {
        if lat.region_loop_depth[r.index()] <= target_depth {
            break;
        }
        if let Some(theta) = lat.region_enclosing_theta[r.index()] {
            let t = spec.loop_min_trips.get(&theta).copied().unwrap_or(0);
            min_trips = min_trips.min(t);
        }
        cur = lat.region_parent[r.index()];
    }
    if min_trips == u64::MAX { 0 } else { min_trips }
}

fn emit_hoist_remark(
    nid: NodeId,
    stratum: ChangeStratum,
    lazy_guarded: bool,
    saved: u64,
    s_val: u64,
) -> ReactiveRemark {
    if stratum == ChangeStratum::InitOnce && !lazy_guarded {
        return mk_remark(
            nid,
            stratum,
            ReactiveAction::HoistInitOnce,
            saved,
            s_val,
            ReactiveReason::InitOnceHoisted,
        );
    }
    let target_depth = match stratum {
        ChangeStratum::LoopInvariant(d) => d,
        _ => 0,
    };
    let reason = if lazy_guarded {
        ReactiveReason::LoopInvariantLazyGuarded
    } else {
        ReactiveReason::LoopInvariantHoisted
    };
    mk_remark(
        nid,
        stratum,
        ReactiveAction::HoistLoopInvariant {
            target_depth,
            lazy_guarded,
        },
        saved,
        s_val,
        reason,
    )
}
