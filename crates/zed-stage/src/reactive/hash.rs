//! Canonical domain-separated BLAKE3 plan hashing and `--remarks=reactive` formatter.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};

use super::model::{
    ChangeStratum, ReactiveAction, ReactiveRemark, ReactivityPlan, ReactivityProfile,
};

/// Domain tag for canonical reactivity plan digests.
pub const DOM_REACTIVE_PLAN_V1: &str = "zed.stage.reactive.plan.v1";

/// Computes a deterministic BLAKE3 digest over profile, strata, actions, remarks, and budgets.
#[must_use]
pub fn compute_plan_digest(
    profile: &ReactivityProfile,
    strata: &[ChangeStratum],
    actions: &[ReactiveAction],
    remarks: &[ReactiveRemark],
    compile_work_used: u64,
    lut_bytes_used: u64,
    memo_bytes_used: u64,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(DOM_REACTIVE_PLAN_V1);
    h.write_str(profile.kind.as_str());
    h.write_u64(profile.compile_work_budget);
    h.write_u64(profile.compile_weight);
    h.write_u64(profile.lut_code_budget_bytes);
    h.write_u64(profile.code_size_weight);
    h.write_u64(profile.memo_budget_bytes);
    h.write_u64(profile.mem_weight);
    h.write_u64(profile.max_untrusted_entries as u64);
    h.write_tag(u8::from(profile.reactive_enabled));
    h.write_u64(profile.expected_runs);
    h.write_u64(profile.expected_waves);
    h.write_u64(compile_work_used);
    h.write_u64(lut_bytes_used);
    h.write_u64(memo_bytes_used);

    h.write_u64(strata.len() as u64);
    for &s in strata {
        let (tier, depth) = s.order_key();
        h.write_tag(tier);
        h.write_u64(u64::from(depth));
    }
    h.write_u64(actions.len() as u64);
    for &a in actions {
        hash_action(&mut h, a);
    }
    h.write_u64(remarks.len() as u64);
    for r in remarks {
        h.write_u64(u64::from(r.node.0));
        h.write_u64(r.est_cycles_saved);
        h.write_u64(r.bytes_spent);
        h.write_tag(r.reason as u8);
    }
    h.finish()
}

fn hash_action(h: &mut Hasher, action: ReactiveAction) {
    match action {
        ReactiveAction::FoldStatic => h.write_tag(0),
        ReactiveAction::EmitStaticLut {
            entries,
            table_bytes,
        } => {
            h.write_tag(1);
            h.write_u64(entries);
            h.write_u64(table_bytes);
        }
        ReactiveAction::HoistInitOnce => h.write_tag(2),
        ReactiveAction::HoistLoopInvariant {
            target_depth,
            lazy_guarded,
        } => {
            h.write_tag(3);
            h.write_u64(u64::from(target_depth));
            h.write_tag(u8::from(lazy_guarded));
        }
        ReactiveAction::MemoCheckpoint {
            entry_bytes,
            density_score,
            max_entries,
        } => {
            h.write_tag(4);
            h.write_u64(entry_bytes);
            h.write_u64(density_score);
            h.write_u64(max_entries as u64);
        }
        ReactiveAction::InlineRecompute => h.write_tag(5),
    }
}

/// Renders a deterministic human-readable `--remarks=reactive` explanation table.
#[must_use]
pub fn format_remarks_table(plan: &ReactivityPlan) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "reactive-plan profile=#{} compile_work={} lut_bytes={} memo_bytes={} hot_path={}",
        plan.profile.kind.as_str(),
        plan.compile_work_used,
        plan.lut_bytes_used,
        plan.memo_bytes_used,
        plan.hot_path_nodes.len(),
    );
    for r in &plan.remarks {
        let _ = writeln!(
            out,
            "  n{} stratum={} action={} saved={} bytes_spent={} reason={:?}",
            r.node.0,
            r.stratum.label(),
            r.action.label(),
            r.est_cycles_saved,
            r.bytes_spent,
            r.reason,
        );
    }
    out
}
