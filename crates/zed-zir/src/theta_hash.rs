//! Iterative α-invariant framed BLAKE3-256 content addressing for
//! [`ThetaLoopPlan`] and [`crate::theta::ThetaLoweredIr`] (`Domain::Zir`).
//!
//! All debug variable names, debug loop names, source spans, and raw `SymId`
//! numbers are excluded so renaming binders or interning in a different order
//! yields bit-identical digests.

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::hash_facts::hash_type;
use crate::ir::FuncId;
use crate::theta::{
    ThetaCheckpointSlot, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopSpec, ThetaWavefrontSpec,
};

/// Domain-separation version tag for [`ThetaLoopPlan`] BLAKE3 digests.
pub const THETA_PLAN_HASH_TAG: &str = "zed.zir.theta_plan.v1";

/// Domain-separation version tag for [`crate::theta::ThetaLoweredIr`] BLAKE3 digests.
pub const THETA_LOWER_HASH_TAG: &str = "zed.zir.theta_lower.v1";

/// Computes the α-invariant framed BLAKE3-256 digest of `plan` under `Domain::Zir`.
#[must_use]
pub fn compute_theta_plan_digest(plan: &ThetaLoopPlan, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(THETA_PLAN_HASH_TAG);
    h.write_u8(plan.kind.tag());
    h.write_u8(u8::from(plan.has_step_index));
    h.write_option(plan.demanded_bound.as_ref(), |h, &b| h.write_u32(b));

    h.write_u64(plan.gen_vars.len() as u64);
    for gv in &plan.gen_vars {
        write_gen_var(&mut h, gv, interner);
    }

    h.write_u64(plan.step_locals.len() as u64);
    for sl in &plan.step_locals {
        write_step_local(&mut h, sl, interner);
    }

    h.write_u64(plan.stops.len() as u64);
    for stop in &plan.stops {
        write_stop(&mut h, *stop);
    }

    h.write_u64(plan.checkpoints.len() as u64);
    for cp in &plan.checkpoints {
        write_checkpoint(&mut h, cp);
    }

    write_step_count(&mut h, plan.step_count);
    write_key_only_split(&mut h, &plan.key_only_split);
    if let Some(wf) = &plan.wavefront {
        write_wavefront(&mut h, wf);
    }
    h.finish()
}

fn write_wavefront(h: &mut Hasher, wf: &ThetaWavefrontSpec) {
    h.write_str("zed.zir.theta_wavefront.v1");
    h.write_u64(wf.normal.len() as u64);
    for &c in &wf.normal {
        h.write_i64(c);
    }
    h.write_u64(wf.dependence_vectors.len() as u64);
    for dep in &wf.dependence_vectors {
        h.write_u64(dep.len() as u64);
        for &c in dep {
            h.write_i64(c);
        }
    }
}

/// Computes the deterministic framed BLAKE3-256 digest of a lowered RVSDG
/// `Theta` bundle combining `plan_digest`, `driver_fn`, optional `key_only_fam_fn`,
/// and the α-invariant `module_digest`.
#[must_use]
pub fn compute_theta_lowered_digest(
    plan_digest: Digest,
    driver_fn: FuncId,
    key_only_fam_fn: Option<FuncId>,
    module_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(THETA_LOWER_HASH_TAG);
    h.write_bytes(plan_digest.as_bytes());
    h.write_u32(driver_fn.0);
    h.write_option(key_only_fam_fn.as_ref(), |h, &f| h.write_u32(f.0));
    h.write_bytes(module_digest.as_bytes());
    h.finish()
}

fn write_gen_var(h: &mut Hasher, gv: &ThetaGenVarSpec, interner: &Interner) {
    h.write_u32(gv.slot);
    hash_type(h, &gv.ty, interner);
    h.write_u8(u8::from(gv.local));
    h.write_u8(u8::from(gv.carry_forward));
    h.write_u32(gv.max_lookback);
    write_retention(h, gv.retention);
    h.write_u8(u8::from(gv.may_carry_skipped_sentinel));
}

fn write_step_local(h: &mut Hasher, sl: &ThetaStepLocalSpec, interner: &Interner) {
    h.write_u32(sl.slot);
    hash_type(h, &sl.ty, interner);
    h.write_u8(u8::from(sl.local));
    h.write_option(sl.checkpoint_level.as_ref(), |h, &lvl| h.write_u32(lvl));
    h.write_u8(u8::from(sl.skippable));
    h.write_u8(u8::from(sl.key_only));
}

fn write_retention(h: &mut Hasher, ret: ThetaRetentionSpec) {
    h.write_u8(ret.tag());
    match ret {
        ThetaRetentionSpec::InPlaceZero | ThetaRetentionSpec::FullHistory => {}
        ThetaRetentionSpec::FixedRing(k) | ThetaRetentionSpec::BoundedHistory(k) => h.write_u32(k),
    }
}

fn write_stop(h: &mut Hasher, stop: ThetaStopSpec) {
    h.write_u8(stop.kind.tag());
    h.write_u8(u8::from(stop.is_presburger));
    h.write_u8(u8::from(stop.can_bubble_atom));
    h.write_u8(u8::from(stop.reads_primed));
}

fn write_checkpoint(h: &mut Hasher, cp: &ThetaCheckpointSlot) {
    h.write_u32(cp.level);
    h.write_u32(cp.break_count);
    h.write_u8(u8::from(cp.reads_primed));
    h.write_u64(cp.new_step_locals.len() as u64);
    for &slot in &cp.new_step_locals {
        h.write_u32(slot);
    }
    h.write_u64(cp.depends_on_levels.len() as u64);
    for &dep in &cp.depends_on_levels {
        h.write_u32(dep);
    }
}

fn write_step_count(h: &mut Hasher, sc: ThetaStepCountSpec) {
    h.write_u8(sc.tag());
    match sc {
        ThetaStepCountSpec::ExactConst(c) => h.write_u64(c),
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps,
            has_upper_bound,
        } => {
            h.write_u64(min_steps);
            h.write_u8(u8::from(has_upper_bound));
        }
        ThetaStepCountSpec::DomainLen { min_steps }
        | ThetaStepCountSpec::RuntimeTested { min_steps } => h.write_u64(min_steps),
    }
}

fn write_key_only_split(h: &mut Hasher, split: &ThetaKeyOnlySplit) {
    h.write_u8(u8::from(split.enabled));
    h.write_u64(split.key_only_slots.len() as u64);
    for &slot in &split.key_only_slots {
        h.write_u32(slot);
    }
    h.write_option(split.cryptosafe_padded_bound.as_ref(), |h, &b| {
        h.write_u64(b);
    });
}
