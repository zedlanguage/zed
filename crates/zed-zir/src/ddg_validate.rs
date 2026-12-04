//! `O(V + R + |plans|)` fail-closed validator for [`ZirModule::ddg_ranks`] and
//! all attached specialized ZIR plans (`theta_plans`, `frame_plans`,
//! `patch_plans`, `splice_plans`, `stream_plans`) invoked directly by
//! [`crate::validate_module`] (`F-13`).

use zed_ds::{BitSet, DenseMap, Id};

use crate::ddg_rank::{DdgEdgeRank, ValueDdgRank, VersionRank};
use crate::error::ZirError;
use crate::frames_validate::validate_frame_window_plan_structural;
use crate::ir::{ValueId, ZirModule};
use crate::patch_dynamic::DynamicPatchSpec;
use crate::patch_validate::{validate_patch_plan, validate_splice_plan};
use crate::stream_ir_validate::validate_stream_plan;
use crate::theta_validate::validate_theta_plan;

/// Validates `module.ddg_ranks` bounds, uniqueness, payload invariants, and
/// strict well-founded `(epoch, step)` monotonicity in `O(V + R)`, returning
/// the verified `ValueId -> VersionRank` lookup map for cross-plan validation.
pub(crate) fn check_ddg_ranks(
    module: &ZirModule,
) -> Result<DenseMap<ValueId, VersionRank>, ZirError> {
    if module.ddg_ranks.is_empty() {
        return Ok(DenseMap::new());
    }
    let val_count = module.values.len();
    let mut seen = BitSet::with_capacity(val_count);
    let mut rank_by_val: DenseMap<ValueId, VersionRank> =
        DenseMap::with_capacity(module.ddg_ranks.len());

    for entry in &module.ddg_ranks {
        if entry.value.index() >= val_count {
            return Err(ZirError::ValueOutOfBounds {
                value: entry.value,
                count: val_count,
            });
        }
        if !seen.insert(entry.value.index()) {
            return Err(ZirError::InvalidDdgRank {
                value: entry.value,
                reason: "duplicate DDG rank annotation on value",
            });
        }
        validate_ddg_rank_payload(entry)?;
        if let Some(src) = entry.source {
            if src.index() >= val_count {
                return Err(ZirError::ValueOutOfBounds {
                    value: src,
                    count: val_count,
                });
            }
            if src == entry.value {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "DDG rank source cannot self-reference value",
                });
            }
        }
        rank_by_val.insert(entry.value, entry.version_rank);
    }

    for entry in &module.ddg_ranks {
        if let Some(src) = entry.source
            && let Some(&src_rank) = rank_by_val.get(src)
        {
            if let DdgEdgeRank::Tier2VersionedRead { ver_epoch } = entry.edge_rank
                && src_rank.epoch != ver_epoch
            {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier2VersionedRead ver_epoch must match source value epoch",
                });
            }
            if !src_rank.strictly_precedes(entry.version_rank) {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "DDG version_rank must strictly exceed source version_rank",
                });
            }
        }
    }
    Ok(rank_by_val)
}

fn validate_ddg_rank_payload(entry: &ValueDdgRank) -> Result<(), ZirError> {
    match entry.edge_rank {
        DdgEdgeRank::Tier2VersionedRead { ver_epoch } => {
            if ver_epoch > entry.version_rank.epoch {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier2VersionedRead ver_epoch cannot exceed value version_rank epoch",
                });
            }
        }
        DdgEdgeRank::Tier3GenLag {
            min_lag,
            max_window,
        } => {
            if min_lag == 0 || max_window < min_lag {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier3GenLag requires 1 <= min_lag <= max_window",
                });
            }
        }
        DdgEdgeRank::Tier3WaveDelay { min_delay, .. } => {
            if min_delay == 0 {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier3WaveDelay requires min_delay >= 1",
                });
            }
        }
        DdgEdgeRank::Tier1Static
        | DdgEdgeRank::Tier2BranchInduced
        | DdgEdgeRank::Tier2DisjointWrite { .. }
        | DdgEdgeRank::Tier3Hyperplane { .. }
        | DdgEdgeRank::Tier3RecCall { .. } => {}
    }
    Ok(())
}

/// Validates every specialized plan attached to `module` fail-closed.
pub(crate) fn check_attached_plans(
    module: &ZirModule,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    for (index, plan) in module.theta_plans.iter().enumerate() {
        validate_theta_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "theta_plan",
            index,
            detail: e.to_string(),
        })?;
    }
    for (index, plan) in module.frame_plans.iter().enumerate() {
        validate_frame_window_plan_structural(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "frame_plan",
            index,
            detail: e.to_string(),
        })?;
    }
    for (index, plan) in module.patch_plans.iter().enumerate() {
        validate_patch_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "patch_plan",
            index,
            detail: e.to_string(),
        })?;
        if let Some(spec) = &plan.dynamic_delta {
            check_dynamic_patch_handles(module, spec, rank_by_val)?;
        }
    }
    for (index, plan) in module.splice_plans.iter().enumerate() {
        validate_splice_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "splice_plan",
            index,
            detail: e.to_string(),
        })?;
        if let Some(spec) = &plan.inner.dynamic_delta {
            check_dynamic_patch_handles(module, spec, rank_by_val)?;
        }
    }
    for (index, plan) in module.stream_plans.iter().enumerate() {
        validate_stream_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "stream_plan",
            index,
            detail: e.to_string(),
        })?;
    }
    Ok(())
}

fn check_dynamic_patch_handles(
    module: &ZirModule,
    spec: &DynamicPatchSpec,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    let val_count = module.values.len();
    if spec.delta_src.index() >= val_count {
        return Err(ZirError::ValueOutOfBounds {
            value: spec.delta_src,
            count: val_count,
        });
    }
    if let Some(base) = spec.base_version_edge
        && base.index() >= val_count
    {
        return Err(ZirError::ValueOutOfBounds {
            value: base,
            count: val_count,
        });
    }
    if let Some(post) = spec.post_version_edge
        && post.index() >= val_count
    {
        return Err(ZirError::ValueOutOfBounds {
            value: post,
            count: val_count,
        });
    }
    if let (Some(base), Some(post)) = (spec.base_version_edge, spec.post_version_edge)
        && let (Some(&base_rank), Some(&post_rank)) = (rank_by_val.get(base), rank_by_val.get(post))
        && !base_rank.strictly_precedes(post_rank)
    {
        return Err(ZirError::InvalidDdgRank {
            value: post,
            reason: "dynamic patch post_version_edge rank must strictly exceed base_version_edge rank",
        });
    }
    if let Some(fid) = spec.update_lambda
        && fid.index() >= module.funcs.len()
    {
        return Err(ZirError::FuncOutOfBounds {
            func: fid,
            count: module.funcs.len(),
        });
    }
    Ok(())
}
