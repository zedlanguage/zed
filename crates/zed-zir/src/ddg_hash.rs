//! Canonical, order-independent α-invariant BLAKE3 hashing helpers for
//! [`ZirModule::ddg_ranks`] and attached specialized ZIR plans (`F-13`, `F-15`).

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::ddg_rank::{DdgEdgeRank, ValueDdgRank};
use crate::frames_hash::compute_frame_window_digest;
use crate::ir::{FuncId, ValueId, ZirModule};
use crate::patch_hash::{compute_patch_plan_alpha_digest, compute_splice_plan_alpha_digest};
use crate::stream_ir_hash::compute_stream_plan_digest;
use crate::theta_hash::compute_theta_plan_digest;

const TAG_VALUE_DDG_RANK: u8 = 0x58;
const TAG_MODULE_DDG_RANKS: u8 = 0x14;
const TAG_MODULE_ATTACHED_PLANS: u8 = 0x13;

/// Computes an α-invariant digest for a single [`ValueDdgRank`] entry using
/// finalized module `value_digests` (never raw `ValueId` integers).
fn hash_ddg_rank_entry(entry: &ValueDdgRank, value_digests: &DenseMap<ValueId, Digest>) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_VALUE_DDG_RANK);
    let val_digest = value_digests.get(entry.value).copied();
    h.write_option(val_digest.as_ref(), |h, &d| h.write_digest(d));
    let src_digest = entry.source.and_then(|s| value_digests.get(s).copied());
    h.write_option(src_digest.as_ref(), |h, &d| h.write_digest(d));
    h.write_tag(entry.edge_rank.tag());
    match entry.edge_rank {
        DdgEdgeRank::Tier1Static | DdgEdgeRank::Tier2BranchInduced => {}
        DdgEdgeRank::Tier2VersionedRead { ver_epoch } => h.write_u64(ver_epoch),
        DdgEdgeRank::Tier2DisjointWrite { witness_id } => h.write_u32(witness_id),
        DdgEdgeRank::Tier3GenLag {
            min_lag,
            max_window,
        } => {
            h.write_u32(min_lag);
            h.write_u32(max_window);
        }
        DdgEdgeRank::Tier3Hyperplane { schedule_id } => h.write_u32(schedule_id),
        DdgEdgeRank::Tier3RecCall { scc_id } => h.write_u32(scc_id),
        DdgEdgeRank::Tier3WaveDelay {
            delta_scope,
            min_delay,
        } => {
            h.write_u32(u32::from(delta_scope));
            h.write_u32(min_delay);
        }
    }
    h.write_u64(entry.version_rank.epoch);
    h.write_u64(entry.version_rank.step);
    h.finish()
}

/// Mixes `module.ddg_ranks` canonically and order-independently after all
/// module `value_digests` have been finalized.
///
/// When `module.ddg_ranks` is empty, returns `base_digest` unchanged.
#[must_use]
fn mix_ddg_ranks_digest(
    base_digest: Digest,
    module: &ZirModule,
    value_digests: &DenseMap<ValueId, Digest>,
) -> Digest {
    if module.ddg_ranks.is_empty() {
        return base_digest;
    }
    let mut entry_digests: Vec<Digest> = Vec::with_capacity(module.ddg_ranks.len());
    for entry in &module.ddg_ranks {
        entry_digests.push(hash_ddg_rank_entry(entry, value_digests));
    }
    entry_digests.sort_unstable();
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_MODULE_DDG_RANKS);
    h.write_digest(base_digest);
    h.write_u64(entry_digests.len() as u64);
    for d in entry_digests {
        h.write_digest(d);
    }
    h.finish()
}

/// Combines a base module digest with canonical α-invariant digests of
/// `module.ddg_ranks` and any attached specialized plans (`theta_plans`,
/// `frame_plans`, `patch_plans`, `splice_plans`, `stream_plans`).
///
/// Dynamic `PatchPlan` / `SplicePlan` RVSDG handles (`delta_src`, `update_lambda`,
/// `base_version_edge`, `post_version_edge`) are committed strictly via their
/// α-invariant `value_digests` and `func_digests` (never raw arena IDs).
///
/// When both `ddg_ranks` and all five attached plan tables are empty, returns
/// `base_digest` unchanged so existing module digests remain bit-identical.
#[must_use]
pub(crate) fn mix_ddg_and_attached_plans_digest(
    base_digest: Digest,
    module: &ZirModule,
    interner: &Interner,
    value_digests: &DenseMap<ValueId, Digest>,
    func_digests: &DenseMap<FuncId, Digest>,
) -> Digest {
    let with_ranks = mix_ddg_ranks_digest(base_digest, module, value_digests);
    let with_plans = if !module.has_attached_plans() {
        with_ranks
    } else {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_MODULE_ATTACHED_PLANS);
        h.write_digest(with_ranks);

        h.write_u64(module.theta_plans.len() as u64);
        for p in &module.theta_plans {
            h.write_digest(compute_theta_plan_digest(p, interner));
        }
        h.write_u64(module.frame_plans.len() as u64);
        for p in &module.frame_plans {
            h.write_digest(compute_frame_window_digest(p, interner));
        }
        h.write_u64(module.patch_plans.len() as u64);
        for p in &module.patch_plans {
            h.write_digest(compute_patch_plan_alpha_digest(
                p,
                interner,
                value_digests,
                func_digests,
            ));
        }
        h.write_u64(module.splice_plans.len() as u64);
        for p in &module.splice_plans {
            h.write_digest(compute_splice_plan_alpha_digest(
                p,
                interner,
                value_digests,
                func_digests,
            ));
        }
        h.write_u64(module.stream_plans.len() as u64);
        for p in &module.stream_plans {
            h.write_digest(compute_stream_plan_digest(p));
        }
        h.finish()
    };
    let with_pf =
        crate::par_fork_hash::mix_par_fork_plans_digest(with_plans, module, value_digests);
    let with_intr = crate::intrinsics_tiers::mix_intrinsics_digest(with_pf, module, func_digests);
    let with_ffi = crate::ffi_meta::mix_ffi_digest(with_intr, module, interner, func_digests);
    crate::linalg_ad_meta::mix_linalg_ad_digest(with_ffi, module, interner, func_digests)
}
