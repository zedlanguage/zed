//! Rule-4 opt-in `@reactive` memo checkpoint staging, narrow-waist early-cutoff
//! density scoring, and budget-bounded knapsack admission (`design/05-07 §4`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;

use zed_ds::Id;
use zed_zir::{NodeId, ZirModule};

use super::cost::is_narrow_waist;
use super::lattice::LatticeAnalysis;
use super::model::{
    ChangeStratum, ReactiveAction, ReactiveReason, ReactiveRemark, ReactivityProfile, WaveRootSpec,
};

const C_MEMO_LOOKUP: u64 = 24;
const C_MEMO_INSERT: u64 = 48;
const DELTA_MEMO_MARGIN: u64 = 16;
const S_MEMO_KEY_BYTES: u64 = 32;
const S_MEMO_META_BYTES: u64 = 32;

pub(super) struct MemoCandidate {
    pub(super) node: NodeId,
    pub(super) entry_bytes: u64,
    pub(super) density_score: u64,
    pub(super) est_cycles_saved: u64,
    pub(super) max_entries: usize,
}

/// Evaluates Rule 4 eligibility, compute floor, and untrusted cap, staging
/// profitable candidates into `candidates` for global density knapsack selection.
#[expect(
    clippy::too_many_arguments,
    reason = "evaluates Rule 4 eligibility, compute floor, and untrusted cap before scoring"
)]
pub(super) fn stage_memo_candidate(
    module: &ZirModule,
    nid: NodeId,
    stratum: ChangeStratum,
    c_eval: u64,
    s_val: u64,
    lat: &LatticeAnalysis,
    spec: &WaveRootSpec,
    profile: &ReactivityProfile,
    candidates: &mut Vec<MemoCandidate>,
) -> ReactiveRemark {
    if !profile.reactive_enabled {
        return mk_remark(
            nid,
            stratum,
            ReactiveAction::InlineRecompute,
            0,
            0,
            ReactiveReason::ReactiveDisabled,
        );
    }
    if profile.memo_budget_bytes == 0 || profile.mem_weight == u64::MAX {
        return mk_remark(
            nid,
            stratum,
            ReactiveAction::InlineRecompute,
            0,
            0,
            ReactiveReason::MemoBudgetExhausted,
        );
    }
    let tau_memo = C_MEMO_LOOKUP
        .saturating_add(8u64.saturating_add(s_val / 8))
        .saturating_add(DELTA_MEMO_MARGIN)
        .max(48);
    if c_eval < tau_memo {
        return mk_remark(
            nid,
            stratum,
            ReactiveAction::InlineRecompute,
            0,
            0,
            ReactiveReason::BelowMemoComputeFloor,
        );
    }
    let is_untrusted = lat.node_untrusted[nid.index()];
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
    score_memo_candidate(
        module,
        nid,
        stratum,
        c_eval,
        s_val,
        lat.downstream_costs[nid.index()],
        is_untrusted,
        spec,
        profile,
        candidates,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "scores amortized memo benefit and narrow-waist early-cutoff density"
)]
fn score_memo_candidate(
    module: &ZirModule,
    nid: NodeId,
    stratum: ChangeStratum,
    c_eval: u64,
    s_val: u64,
    downstream_cost: u64,
    is_untrusted: bool,
    spec: &WaveRootSpec,
    profile: &ReactivityProfile,
    candidates: &mut Vec<MemoCandidate>,
) -> ReactiveRemark {
    let s_entry = S_MEMO_KEY_BYTES
        .saturating_add(s_val)
        .saturating_add(S_MEMO_META_BYTES);
    let narrow_waist = is_narrow_waist(module, nid, spec);
    let p_hit_pct: u64 = if narrow_waist { 75 } else { 50 };
    let p_cutoff_pct: u64 = if narrow_waist { 60 } else { 15 };
    let gross_saved = profile
        .expected_waves
        .saturating_mul(p_hit_pct)
        .saturating_mul(c_eval.saturating_sub(C_MEMO_LOOKUP))
        / 100;
    let cost = C_MEMO_INSERT.saturating_add(profile.mem_weight.saturating_mul(s_entry));
    if gross_saved <= cost {
        return mk_remark(
            nid,
            stratum,
            ReactiveAction::InlineRecompute,
            0,
            0,
            ReactiveReason::InsufficientMemoBenefit,
        );
    }
    let net_saved = gross_saved.saturating_sub(cost);
    let cutoff_bonus = downstream_cost.saturating_mul(p_cutoff_pct) / 100;
    let total_benefit = net_saved.saturating_add(cutoff_bonus);
    let density_score = total_benefit.saturating_mul(1_000) / s_entry.max(1);
    let budget_entries =
        usize::try_from((profile.memo_budget_bytes / s_entry.max(1)).max(1)).unwrap_or(usize::MAX);
    let max_entries = if is_untrusted {
        budget_entries.min(profile.max_untrusted_entries)
    } else {
        budget_entries
    };
    candidates.push(MemoCandidate {
        node: nid,
        entry_bytes: s_entry,
        density_score,
        est_cycles_saved: total_benefit,
        max_entries,
    });
    mk_remark(
        nid,
        stratum,
        ReactiveAction::InlineRecompute,
        0,
        0,
        ReactiveReason::MemoBudgetExhausted,
    )
}

/// Admits staged candidates in deterministic descending density order up to `memo_budget_bytes`.
pub(super) fn admit_memo_knapsack(
    profile: &ReactivityProfile,
    memo_bytes_used: &mut u64,
    candidates: &mut [MemoCandidate],
    actions: &mut [ReactiveAction],
    remarks: &mut [ReactiveRemark],
) {
    candidates.sort_unstable_by_key(|c| (Reverse(c.density_score), c.node));
    let share = profile.memo_budget_bytes / (candidates.len().max(1) as u64);
    for cand in candidates.iter() {
        let remaining = profile.memo_budget_bytes.saturating_sub(*memo_bytes_used);
        let alloc_budget = share.max(cand.entry_bytes).min(remaining);
        let fit = usize::try_from(alloc_budget / cand.entry_bytes.max(1)).unwrap_or(usize::MAX);
        let entries = cand.max_entries.min(fit);
        if entries == 0 {
            continue;
        }
        let spent = (entries as u64).saturating_mul(cand.entry_bytes);
        *memo_bytes_used = memo_bytes_used.saturating_add(spent);
        let action = ReactiveAction::MemoCheckpoint {
            entry_bytes: cand.entry_bytes,
            density_score: cand.density_score,
            max_entries: entries,
        };
        let idx = cand.node.index();
        actions[idx] = action;
        remarks[idx].action = action;
        remarks[idx].est_cycles_saved = cand.est_cycles_saved;
        remarks[idx].bytes_spent = spent;
        remarks[idx].reason = ReactiveReason::MemoCheckpointAdmitted;
    }
}

pub(super) const fn mk_remark(
    node: NodeId,
    stratum: ChangeStratum,
    action: ReactiveAction,
    est_cycles_saved: u64,
    bytes_spent: u64,
    reason: ReactiveReason,
) -> ReactiveRemark {
    ReactiveRemark {
        node,
        stratum,
        action,
        est_cycles_saved,
        bytes_spent,
        reason,
    }
}
