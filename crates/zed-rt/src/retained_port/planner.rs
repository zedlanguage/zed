//! Rule-6 resource-bounded cross-port retention admission solver (`design/05-07 §8.3`).
//!
//! Enforces strict stratum separation, `@cryptosafe`/`#secret` refusal,
//! `#untrusted` handle caps, exact integer profitability in parts-per-million,
//! and deterministic external-resource capacity knapsack ranking by
//! `(NetPortCyclesSaved / M_port, SiteId)` with `--remarks=reactive` telemetry
//! and canonical BLAKE3 plan digests.

#![forbid(unsafe_code)]

use alloc_shim::BTreeMap;
use core::cmp::Ordering;

use super::types::{
    PORT_PLAN_HASH_TAG, PortId, PortRetentionAction, PortRetentionProfile,
    PortRetentionRejectReason, PortSafety, PortStratum, SiteId,
};

mod alloc_shim {
    pub(super) use std::collections::BTreeMap;
}

const PPM: i128 = 1_000_000;
const PPM_U32: u32 = 1_000_000;

/// Static cost and stratum metadata describing a single port-submission call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortSiteCandidate {
    /// Stable call-site identifier used for deterministic tie-breaking and reporting.
    pub site_id: SiteId,
    /// Target capability port identifier.
    pub port_id: PortId,
    /// Whether the target port declares a verified commutation-law adapter.
    pub adapter_verified: bool,
    /// Variability stratum of the static/slowly-changing payload `S`.
    pub static_stratum: PortStratum,
    /// Variability stratum of the dynamic wave-varying payload `D`.
    pub dynamic_stratum: PortStratum,
    /// Variability stratum of the hot-transient payload `H`.
    pub hot_stratum: PortStratum,
    /// Non-overridable security/taint classification of `S`.
    pub safety: PortSafety,
    /// Expected number of waves (`E_waves`) over the handle's lifetime.
    pub expected_waves: u64,
    /// Dynamic-change probability `p_change(d)` in exact parts per million (`0..=1_000_000`).
    pub change_prob_ppm: u32,
    /// Immediate submission work cost `C_imm(s, d, h)` per wave.
    pub cost_immediate: u64,
    /// One-time handle creation/upload cost `C_retain(s)`.
    pub cost_retain: u64,
    /// Incremental `patch(h, delta_d)` work cost `C_patch`.
    pub cost_patch: u64,
    /// Retained handle `invoke(h, hot)` work cost `C_invoke`.
    pub cost_invoke: u64,
    /// External device/host resource footprint `M_port(h)` (must be `>= 1`).
    pub resource_cost: u64,
}

/// Admission decision produced by [`plan_port_retention`] for one call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortRetentionDecision {
    /// Call-site identifier.
    pub site_id: SiteId,
    /// Target capability port identifier.
    pub port_id: PortId,
    /// Chosen staging lowering (`RetainPort*` or `SubmitImmediate`).
    pub action: PortRetentionAction,
    /// Present iff `action == PortRetentionAction::SubmitImmediate`.
    pub reject_reason: Option<PortRetentionRejectReason>,
    /// Estimated net cycles saved across `expected_waves` (clamped at `0` if negative).
    pub net_cycles_saved: u64,
    /// External resource units allocated if admitted (`0` when immediate).
    pub resources_allocated: u64,
}

/// Structured `--remarks=reactive` explainability record for one port call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortRetentionRemark {
    /// Call-site identifier.
    pub site_id: SiteId,
    /// Target capability port identifier.
    pub port_id: PortId,
    /// Static payload stratum.
    pub static_stratum: PortStratum,
    /// Chosen lowering action.
    pub action: PortRetentionAction,
    /// Rejection/spill reason when lowered to `SubmitImmediate`.
    pub reject_reason: Option<PortRetentionRejectReason>,
    /// Net estimated cycles saved.
    pub net_cycles_saved: u64,
    /// External resource units reserved (`0` if immediate).
    pub resources_allocated: u64,
}

impl PortRetentionRemark {
    /// Formats this record as a canonical `--remarks=reactive` diagnostic line.
    #[must_use]
    pub fn render_remark(&self) -> String {
        match self.reject_reason {
            Some(reason) => format!(
                "reactive-port site={} port={} stratum={} action={} reason={:?} saved={} res={}",
                self.site_id.0,
                self.port_id.0,
                self.static_stratum.tag_name(),
                self.action.tag_name(),
                reason,
                self.net_cycles_saved,
                self.resources_allocated,
            ),
            None => format!(
                "reactive-port site={} port={} stratum={} action={} saved={} res={}",
                self.site_id.0,
                self.port_id.0,
                self.static_stratum.tag_name(),
                self.action.tag_name(),
                self.net_cycles_saved,
                self.resources_allocated,
            ),
        }
    }
}

/// Complete deterministic output of the Rule-6 cross-port retention planner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortRetentionPlan {
    /// Active profile governing budgets and weights.
    pub profile: PortRetentionProfile,
    /// Per-site admission decisions in input order.
    pub decisions: Vec<PortRetentionDecision>,
    /// Structured `--remarks=reactive` records in input order.
    pub remarks: Vec<PortRetentionRemark>,
    /// Total external resource units admitted across all retained sites.
    pub total_resources_allocated: u64,
    /// Total number of sites admitted to a retained lowering.
    pub retained_site_count: usize,
    /// Canonical framed BLAKE3 digest over profile + canonical decisions.
    pub plan_digest: [u8; 32],
}

#[derive(Clone, Copy)]
struct EligibleCandidate {
    input_idx: usize,
    site_id: SiteId,
    density_quot: u128,
    density_rem: u64,
    resource_cost: u64,
    action: PortRetentionAction,
}

#[derive(Clone, Copy, Default)]
struct PortUsage {
    resources: u64,
    untrusted: usize,
}

/// Solves Rule-6 resource-bounded cross-port retention admission deterministically
/// in `O(N log N)` time (`design/05-07 §8.3`).
#[must_use]
pub fn plan_port_retention(
    candidates: &[PortSiteCandidate],
    profile: PortRetentionProfile,
) -> PortRetentionPlan {
    let mut decisions = Vec::with_capacity(candidates.len());
    let mut eligible = Vec::new();

    for (idx, c) in candidates.iter().enumerate() {
        match evaluate_candidate(idx, c, profile) {
            Ok((elig, net_cycles_saved)) => {
                decisions.push(PortRetentionDecision {
                    site_id: c.site_id,
                    port_id: c.port_id,
                    action: PortRetentionAction::SubmitImmediate,
                    reject_reason: None,
                    net_cycles_saved,
                    resources_allocated: 0,
                });
                eligible.push(elig);
            }
            Err((reason, saved)) => {
                decisions.push(PortRetentionDecision {
                    site_id: c.site_id,
                    port_id: c.port_id,
                    action: PortRetentionAction::SubmitImmediate,
                    reject_reason: Some(reason),
                    net_cycles_saved: saved,
                    resources_allocated: 0,
                });
            }
        }
    }

    eligible.sort_unstable_by(cmp_eligible);

    let (total_resources_allocated, retained_site_count) =
        apply_knapsack_budget(candidates, &eligible, profile, &mut decisions);

    let remarks: Vec<PortRetentionRemark> = candidates
        .iter()
        .zip(decisions.iter())
        .map(|(c, d)| PortRetentionRemark {
            site_id: d.site_id,
            port_id: d.port_id,
            static_stratum: c.static_stratum,
            action: d.action,
            reject_reason: d.reject_reason,
            net_cycles_saved: d.net_cycles_saved,
            resources_allocated: d.resources_allocated,
        })
        .collect();

    let plan_digest = compute_plan_digest(profile, &decisions);
    PortRetentionPlan {
        profile,
        decisions,
        remarks,
        total_resources_allocated,
        retained_site_count,
        plan_digest,
    }
}

fn evaluate_candidate(
    input_idx: usize,
    c: &PortSiteCandidate,
    profile: PortRetentionProfile,
) -> Result<(EligibleCandidate, u64), (PortRetentionRejectReason, u64)> {
    if !c.adapter_verified {
        return Err((PortRetentionRejectReason::UnverifiedAdapter, 0));
    }
    if c.safety == PortSafety::SecretOrCryptosafe {
        return Err((PortRetentionRejectReason::SecretOrCryptosafeRefused, 0));
    }
    if c.resource_cost == 0 {
        return Err((PortRetentionRejectReason::ZeroResourceCost, 0));
    }
    if c.change_prob_ppm > PPM_U32 {
        return Err((PortRetentionRejectReason::InvalidChangeProbability, 0));
    }
    let action = match c.static_stratum {
        PortStratum::Static => PortRetentionAction::RetainPortStatic,
        PortStratum::InitOnce => PortRetentionAction::RetainPortInitOnce,
        PortStratum::LoopInvariant(d) => PortRetentionAction::RetainPortLoop(d),
        PortStratum::WaveReactive(_) | PortStratum::HotTransient => {
            return Err((PortRetentionRejectReason::NonRetainableStaticStratum, 0));
        }
    };
    let dyn_max = c.dynamic_stratum.join(c.hot_stratum);
    if !(c.static_stratum < dyn_max) {
        return Err((PortRetentionRejectReason::InsufficientStratumSeparation, 0));
    }

    let per_wave_ppm: i128 = i128::from(c.cost_immediate) * PPM
        - i128::from(c.cost_invoke) * PPM
        - i128::from(c.change_prob_ppm) * i128::from(c.cost_patch);
    let lhs_scaled: i128 = i128::from(c.expected_waves)
        .saturating_mul(per_wave_ppm)
        .saturating_sub(i128::from(c.cost_retain).saturating_mul(PPM));
    let net_cycles_saved = if lhs_scaled > 0 {
        u64::try_from(lhs_scaled / PPM).unwrap_or(u64::MAX)
    } else {
        0
    };

    if profile.mem_weight == u64::MAX {
        return Err((PortRetentionRejectReason::Unprofitable, net_cycles_saved));
    }
    let rhs_scaled: i128 = i128::from(profile.mem_weight)
        .saturating_mul(i128::from(c.resource_cost))
        .saturating_mul(PPM);
    if lhs_scaled <= rhs_scaled {
        return Err((PortRetentionRejectReason::Unprofitable, net_cycles_saved));
    }

    let net_saved_scaled = lhs_scaled as u128;
    let den = u128::from(c.resource_cost);
    Ok((
        EligibleCandidate {
            input_idx,
            site_id: c.site_id,
            density_quot: net_saved_scaled / den,
            density_rem: (net_saved_scaled % den) as u64,
            resource_cost: c.resource_cost,
            action,
        },
        net_cycles_saved,
    ))
}

fn apply_knapsack_budget(
    candidates: &[PortSiteCandidate],
    eligible: &[EligibleCandidate],
    profile: PortRetentionProfile,
    decisions: &mut [PortRetentionDecision],
) -> (u64, usize) {
    let mut usage_by_port: BTreeMap<PortId, PortUsage> = BTreeMap::new();
    let mut total_resources = 0u64;
    let mut retained_count = 0usize;

    for e in eligible {
        let cand = &candidates[e.input_idx];
        let usage = usage_by_port.entry(cand.port_id).or_default();
        if cand.safety == PortSafety::Untrusted && usage.untrusted >= profile.max_untrusted_handles
        {
            decisions[e.input_idx].reject_reason =
                Some(PortRetentionRejectReason::UntrustedHandleCapExceeded);
            continue;
        }
        let next_res = usage.resources.saturating_add(e.resource_cost);
        if next_res > profile.port_resource_budget {
            decisions[e.input_idx].reject_reason =
                Some(PortRetentionRejectReason::BudgetCapacitySpill);
            continue;
        }
        usage.resources = next_res;
        if cand.safety == PortSafety::Untrusted {
            usage.untrusted += 1;
        }
        decisions[e.input_idx].action = e.action;
        decisions[e.input_idx].reject_reason = None;
        decisions[e.input_idx].resources_allocated = e.resource_cost;
        total_resources = total_resources.saturating_add(e.resource_cost);
        retained_count += 1;
    }

    (total_resources, retained_count)
}

fn cmp_eligible(a: &EligibleCandidate, b: &EligibleCandidate) -> Ordering {
    if a.density_quot != b.density_quot {
        return b.density_quot.cmp(&a.density_quot);
    }
    let lhs = u128::from(a.density_rem) * u128::from(b.resource_cost);
    let rhs = u128::from(b.density_rem) * u128::from(a.resource_cost);
    if lhs != rhs {
        return rhs.cmp(&lhs);
    }
    if a.site_id != b.site_id {
        return a.site_id.cmp(&b.site_id);
    }
    a.input_idx.cmp(&b.input_idx)
}

fn decision_order_key(d: &PortRetentionDecision) -> (SiteId, PortId, u64) {
    (d.site_id, d.port_id, d.resources_allocated)
}

fn hash_decision_slice(h: &mut blake3::Hasher, decisions: &[PortRetentionDecision]) {
    h.update(&(decisions.len() as u64).to_le_bytes());
    for d in decisions {
        h.update(&d.site_id.0.to_le_bytes());
        h.update(&d.port_id.0.to_le_bytes());
        let (act_tag, act_depth) = match d.action {
            PortRetentionAction::RetainPortStatic => (0u8, 0u16),
            PortRetentionAction::RetainPortInitOnce => (1u8, 0u16),
            PortRetentionAction::RetainPortLoop(depth) => (2u8, depth),
            PortRetentionAction::SubmitImmediate => (3u8, 0u16),
        };
        h.update(&[act_tag]);
        h.update(&act_depth.to_le_bytes());
        let rej_tag = d.reject_reason.map_or(0u8, |r| (r as u8) + 1);
        h.update(&[rej_tag]);
        h.update(&d.net_cycles_saved.to_le_bytes());
        h.update(&d.resources_allocated.to_le_bytes());
    }
}

fn compute_plan_digest(
    profile: PortRetentionProfile,
    decisions: &[PortRetentionDecision],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(&(PORT_PLAN_HASH_TAG.len() as u64).to_le_bytes());
    h.update(PORT_PLAN_HASH_TAG);
    h.update(&profile.port_resource_budget.to_le_bytes());
    h.update(&profile.mem_weight.to_le_bytes());
    h.update(&(profile.max_untrusted_handles as u64).to_le_bytes());
    let already_sorted = decisions
        .windows(2)
        .all(|w| decision_order_key(&w[0]) <= decision_order_key(&w[1]));
    if already_sorted {
        hash_decision_slice(&mut h, decisions);
    } else {
        let mut sorted: Vec<PortRetentionDecision> = decisions.to_vec();
        sorted.sort_unstable_by_key(decision_order_key);
        hash_decision_slice(&mut h, &sorted);
    }
    *h.finalize().as_bytes()
}
