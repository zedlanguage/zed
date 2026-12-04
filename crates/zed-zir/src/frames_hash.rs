//! Iterative α-invariant framed BLAKE3-256 content addressing for
//! [`FrameWindowPlan`] and [`crate::frames::FrameLoweredIr`] (`Domain::Zir`).
//!
//! All debug variable names and source spans are excluded so renaming binders
//! or interning symbols in a different order yields bit-identical digests.

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::frames::{FrameAccessKind, FrameAccessSite, FrameVarWindowSpec, FrameWindowPlan};
use crate::hash_facts::hash_type;
use crate::ir::FuncId;
use crate::theta::{ThetaRetentionSpec, ThetaStepCountSpec};

/// Domain-separation version tag for [`FrameWindowPlan`] BLAKE3 digests.
pub const FRAME_PLAN_HASH_TAG: &str = "zed.zir.frame_window_plan.v1";

/// Domain-separation version tag for [`crate::frames::FrameLoweredIr`] BLAKE3 digests.
pub const FRAME_LOWER_HASH_TAG: &str = "zed.zir.frame_window_lower.v1";

/// Computes the α-invariant framed BLAKE3-256 digest of `plan` under `Domain::Zir`.
#[must_use]
pub fn compute_frame_window_digest(plan: &FrameWindowPlan, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(FRAME_PLAN_HASH_TAG);
    write_step_count(&mut h, plan.step_count);
    h.write_option(plan.demanded_bound.as_ref(), |h, &b| h.write_u32(b));
    h.write_u8(u8::from(plan.has_break_checkpoints));

    h.write_u64(plan.vars.len() as u64);
    for var in &plan.vars {
        write_var_window(&mut h, var, interner);
    }

    h.write_u64(plan.access_sites.len() as u64);
    for site in &plan.access_sites {
        write_access_site(&mut h, *site);
    }
    h.finish()
}

/// Computes the deterministic framed BLAKE3-256 digest of a lowered RVSDG
/// frame-window bundle combining `plan_digest`, emitted function handles, and
/// the α-invariant `module_digest`.
#[must_use]
pub fn compute_frame_lowered_digest(
    plan_digest: Digest,
    step_fn: FuncId,
    access_fns: &[FuncId],
    snapshot_fn: FuncId,
    module_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(FRAME_LOWER_HASH_TAG);
    h.write_bytes(plan_digest.as_bytes());
    h.write_u32(step_fn.0);
    h.write_u64(access_fns.len() as u64);
    for &fid in access_fns {
        h.write_u32(fid.0);
    }
    h.write_u32(snapshot_fn.0);
    h.write_bytes(module_digest.as_bytes());
    h.finish()
}

fn write_var_window(h: &mut Hasher, var: &FrameVarWindowSpec, interner: &Interner) {
    h.write_u32(var.slot);
    hash_type(h, &var.ty, interner);
    h.write_u8(u8::from(var.local));
    h.write_u32(var.max_lookback);
    write_retention(h, var.retention);
    h.write_u32(var.sentinel_depth);
    h.write_u8(u8::from(var.may_carry_skipped_sentinel));
}

fn write_access_site(h: &mut Hasher, site: FrameAccessSite) {
    h.write_u32(site.var_slot);
    h.write_u8(site.kind.tag());
    match site.kind {
        FrameAccessKind::RelativeLookback { dist } => h.write_u32(dist),
        FrameAccessKind::AbsoluteIndex { gen_index } => h.write_u64(gen_index),
        FrameAccessKind::SliceLastK { k } => h.write_u32(k),
        FrameAccessKind::DynamicLookback { max_window } => h.write_u64(max_window),
    }
    h.write_u8(site.bounds.tag());
    h.write_u64(site.min_step_at_site);
}

fn write_retention(h: &mut Hasher, ret: ThetaRetentionSpec) {
    h.write_u8(ret.tag());
    match ret {
        ThetaRetentionSpec::InPlaceZero | ThetaRetentionSpec::FullHistory => {}
        ThetaRetentionSpec::FixedRing(k) | ThetaRetentionSpec::BoundedHistory(k) => h.write_u32(k),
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
